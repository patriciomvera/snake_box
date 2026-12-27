import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s29253 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 57349) (lf 57349)) (node (lf 792726454291169416) (lf 783718704742776862) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1925323) (lf 9371864833728054919240) (lf 1925323) (lf 1925323)) (node (lf 16040943791) (lf 140754334695542) (lf 16040943791) (lf 16040943791))) (node (node (lf 11342520453) (lf 100066833752118) (lf 11342520453) (lf 11342520453)) (node (lf 11879702697) (lf 810742502201393196) (lf 11879702697) (lf 11879702697)) (node (lf 999917878962176150) (lf 1044920335097200652) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 9372058511608756486326) (lf 8560027918612425900046) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99516339626131) (lf 918834384642531382) (lf 99516339626131) (lf 99516339626131)) (node (lf 516123) (lf 7379517379178834346028) (lf 516123) (lf 516123)) (node (lf 2089183) (lf 140747554906134) (lf 2089183) (lf 2089183)) (node (lf 3326211) (lf 1107975676206039076) (lf 3326211) (lf 3326211))) (node (node (lf 12953313437) (lf 9371657643955939688476) (lf 12953313437) (lf 12953313437)) (node (lf 1441187619047702576) (lf 7896026217641687826484) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986864231) (lf 972885277557686299) (lf 7986864231) (lf 7986864231)) (node (lf 3260741) (lf 9076770969544670511172) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597579) (lf 810733699330375708) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 9297933719155262193694) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 9372081019704308629600) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906709681) (lf 882780299124572168) (lf 15906709681) (lf 15906709681))) (node (node (lf 9887797121270128132100) (lf 864785690750451747) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 92487031301390908245950482) (lf 900818892795478068) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 761939) (lf 137998239399950) (lf 761939) (lf 761939)) (node (lf 140753864818904) (lf 6125057704176870785044) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 100615985488019) (lf 1008911876090257472) (lf 100615985488019) (lf 100615985488019)) (node (lf 1400987) (lf 7896125292435443646508) (lf 1400987) (lf 1400987)) (node (lf 843877) (lf 1130533259848810532) (lf 843877) (lf 843877)) (node (lf 3162383) (lf 1153052357497307172) (lf 3162383) (lf 3162383))) (node (node (lf 1466531) (lf 7895981168451274506268) (lf 1466531) (lf 1466531)) (node (lf 11953940559313576148996) (lf 8265060178308352278580) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1621353597059760200) (lf 16844980294) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3424599) (lf 140753863868486) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000343173) (lf 1008913529384468508) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 8264952079822667284510) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1761491) (lf 137997836664840) (lf 1761491) (lf 1761491)) (node (lf 16980549875) (lf 6051207673089068548108) (lf 16980549875) (lf 16980549875))) (node (node (lf 1215997190170861578) (lf 878307492130979886) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 103915996881045) (lf 1144019869743693888) (lf 103915996881045) (lf 103915996881045)) (node (lf 1663131) (lf 85222083919892) (lf 1663131) (lf 1663131)) (node (lf 9335178535360133824700) (lf 1153011674626949142) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 172041) (lf 963882476215304259) (lf 172041) (lf 172041)) (node (lf 12953559213) (lf 9297969756748374245422) (lf 12953559213) (lf 12953559213)) (node (lf 1925315) (lf 1044926383417786406) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 1153051258119880742) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113757855906) (lf 7896017197248293535772) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453701) (lf 7896107283534492270646) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 138004279394384) (lf 16040960235) (lf 16040960235)) (lf 3260771))) (node (node (node (lf 4764852231) (lf 864777994370547742) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 7527172388865490616350) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269854691476) (lf 1130484879725854732) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 69826975162455) (lf 972854491232124940) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1171593) (lf 963869282075574307) (lf 1171593) (lf 1171593)) (node (lf 65424633159703) (lf 6641611587432091074604) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353229) (lf 1130494776001740822) (lf 16980353229) (lf 16980353229)) (node (lf 17249067201) (lf 792723699068698660) (lf 17249067201) (lf 17249067201))) (node (node (lf 10478164998020038606860) (lf 1135030264486920288) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341879) (lf 7896107279136445759534) (lf 8523341879) (lf 8523341879)) (node (lf 15906709733) (lf 972874286937866288) (lf 15906709733) (lf 15906709733)) (node (lf 3162419) (lf 1153052358302613552) (lf 3162419) (lf 3162419))) (node (node (lf 127005875314855) (lf 7527172387765978988572) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333810761) (lf 8265042170506912530496) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726061) (lf 1071984265065775208) (lf 15906726061) (lf 15906726061)) (lf 3195253)))) (node (node (node (node (lf 548871) (lf 3408255) (lf 548871) (lf 548871)) (node (lf 1044931881915957384) (lf 918826693564137502) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 59928820162629) (lf 9298167929425630068808) (lf 59928820162629) (lf 59928820162629)) (node (lf 2089199) (lf 1153002877594271752) (lf 2089199) (lf 2089199))) (node (node (lf 900812293645844612) (lf 109964250382408) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11879686313) (lf 963864889532268588) (lf 11879686313) (lf 11879686313)) (node (lf 53332287348809) (lf 1071941932861472780) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249001705) (lf 1153011674090078222) (lf 17249001705) (lf 17249001705))) (node (node (lf 10537312389) (lf 1135007172595253302) (lf 10537312389) (lf 10537312389)) (node (lf 1564861) (lf 9297978762848117375020) (lf 1564861) (lf 1564861)) (node (lf 53332690018385) (lf 792723704772952100) (lf 53332690018385) (lf 53332690018385)) (node (lf 3514795) (lf 1098968476817162276) (lf 3514795) (lf 3514795))) (node (node (lf 1581213) (lf 819747501627588636) (lf 1581213) (lf 1581213)) (node (lf 1153027620231151792) (lf 7379562419573154644020) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986798631) (lf 1130531062973005892) (lf 7986798631) (lf 7986798631)) (node (lf 3211591) (lf 118753162035270) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 864776894858919964) (lf 1089541) (lf 1089541)) (node (lf 90671650296583557193433100) (lf 7084333437505344225310) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15973728458) (lf 698139315229851656) (lf 15973728458) (lf 15973728458)) (node (lf 140753462198448) (lf 74772159971336) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 11611119757) (lf 918828892922937388) (lf 11611119757) (lf 11611119757)) (node (lf 12282388627) (lf 1135006073419169844) (lf 12282388627) (lf 12282388627)) (node (lf 1810643) (lf 1062934733740933134) (lf 1810643) (lf 1810643)) (node (lf 2089211) (lf 7969732111551181389844) (lf 2089211) (lf 2089211))) (node (node (lf 118209782210711) (lf 1135014321366990912) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548349) (lf 8265105209906579554348) (lf 1548349) (lf 1548349)) (node (lf 843843) (lf 1130538757407031332) (lf 843843) (lf 843843)) (node (lf 3424537) (lf 882796791798988838) (lf 3424537) (lf 3424537))) (node (node (lf 10773132750418740527108) (lf 6641611578635998052380) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490495621) (lf 9298122882434240004148) (lf 13490495621) (lf 13490495621)) (node (lf 15638257865) (lf 138004279394374) (lf 15638257865) (lf 15638257865)) (node (lf 3391835) (lf 140751984590928) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074117765) (lf 1144003926019784732) (lf 11074117765) (lf 11074117765)) (node (lf 26941189349415) (lf 7379517371482252951582) (lf 26941189349415) (lf 26941189349415)) (node (lf 16309182611) (lf 1130522262853320712) (lf 16309182611) (lf 16309182611)) (node (lf 16980549861) (lf 738667309400621068) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745222791) (lf 1008913530592428078) (lf 11745222791) (lf 11745222791)) (node (lf 1098981675319574692) (lf 1135017068535447624) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8389402717) (lf 1044920335634071572) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544365527102) (lf 1153040261929697302) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1261056275651919880) (lf 1135019267223158860) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12685058205) (lf 7527091332868290822190) (lf 12685058205) (lf 12685058205)) (node (lf 8929278100447367282850) (lf 1071947981182058534) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 8560172052492199690288) (lf 3326245) (lf 3326245))) (node (node (lf 1368103) (lf 7379517370382741323804) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 7896125297933001785398) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224444023324234301610) (lf 134150821412944) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211625))) (node (node (node (lf 79187223900077411688054791) (lf 918841536971112478) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8781505959783715651726) (lf 9371846796239801221150) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761367) (lf 747682759690207244) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 1044912086343876620) (lf 16577880279) (lf 16577880279))) (node (node (lf 1450125) (lf 1008905279020490804) (lf 1450125) (lf 1450125)) (node (lf 1107989974220161190) (lf 7895990184446622285868) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338135) (lf 137998776188950) (lf 6510338135) (lf 6510338135)) (node (lf 17249050817) (lf 1153018272636338212) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117414155484147122316) (lf 1144052856904466556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 8265060175009817395246) (lf 12953575607) (lf 12953575607)) (node (lf 16443613413) (lf 1062946279485440048) (lf 16443613413) (lf 16443613413)) (node (lf 3391803) (lf 1044942872669372484) (lf 3391803) (lf 3391803))) (node (node (lf 8486322024707362447522) (lf 9371846795140289593372) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107668906181) (lf 8265060184905422045248) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676909) (lf 1108013062084804712) (lf 15906676909) (lf 15906676909)) (lf 3211639)))) (node (node (node (node (lf 1204357) (lf 711654507528044572) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 6420241643651337650206) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 9298122895628379537484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718439) (lf 738665111048454152) (lf 17114718439) (lf 17114718439))) (node (node (lf 7453250302387237781643) (lf 123156577935456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953460905) (lf 810743601713020974) (lf 12953460905) (lf 12953460905)) (node (lf 14564384969) (lf 1107970729880502284) (lf 14564384969) (lf 14564384969)) (node (lf 17248985305) (lf 1153029266276384782) (lf 17248985305) (lf 17248985305))) (node (node (lf 1237015) (lf 900827140743299136) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 7896071249239915102252) (lf 2056381) (lf 2056381)) (node (lf 1585320401457315920) (lf 90170355925028) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178761) (lf 9076770951952484466724) (lf 3178761) (lf 3178761))) (node (node (lf 123158188507292) (lf 1134999475544096796) (lf 123158188507292) (lf 123158188507292)) (node (lf 680003) (lf 9298023803242437673012) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 1130534361507938372) (lf 15638257831) (lf 15638257831)) (node (lf 3375437) (lf 17180524614) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630585349) (lf 900827138327379996) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 8264925058224903012382) (lf 95119232770189) (lf 95119232770189)) (node (lf 15973728398) (lf 1130493675550572552) (lf 15973728398) (lf 15973728398)) (node (lf 7986913395) (lf 972852292208951304) (lf 7986913395) (lf 7986913395))) (node (node (lf 112711552966797) (lf 1008913530458210348) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 918834390816620598) (lf 1482805) (lf 1482805)) (node (lf 1827027) (lf 738675560972320788) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675347516) (lf 9076861015148939018260) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963870386419851410) (lf 918844288233209928) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389140541) (lf 9371954890327439704108) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 1130500274633703462) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 1044926379994955814) (lf 3490077) (lf 3490077))) (node (node (lf 88255274414894044026257412) (lf 7527055294175667142684) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 9372080995515052818484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908965) (lf 138004682096710) (lf 1908965) (lf 1908965)) (node (lf 3375457) (lf 140753461166160) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221798021) (lf 878296495940796446) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060967) (lf 9297978755151535980574) (lf 61026184060967) (lf 61026184060967)) (node (lf 16443449541) (lf 1130533257969762312) (lf 16443449541) (lf 16443449541)) (node (lf 16443547829) (lf 9076536751577721241612) (lf 16443547829) (lf 16443547829))) (node (node (lf 1433743) (lf 819754099167117364) (lf 1433743) (lf 1433743)) (node (lf 1098981675319459988) (lf 1135019267558703180) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8389369885) (lf 1071941933398343700) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099733975230) (lf 747687702794911780) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302683) (lf 1144026463994478659) (lf 1302683) (lf 1302683)) (node (lf 16980091037) (lf 9371765740242601426990) (lf 16980091037) (lf 16980091037)) (node (lf 7047258181) (lf 1130538757541249062) (lf 7047258181) (lf 7047258181)) (node (lf 3260711) (lf 1044931877553094704) (lf 3260711) (lf 3260711))) (node (node (lf 10846928735012479320070) (lf 9297978754052024352796) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964745) (lf 8265105215404137693238) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792429645) (lf 17181925456) (lf 68726792429645) (lf 68726792429645)) (lf 3178861))) (node (node (node (lf 10134610055) (lf 1134993975838007326) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622125) (lf 9371864810638310735902) (lf 35737416622125) (lf 35737416622125)) (node (lf 65427317907527) (lf 882790748511567884) (lf 65427317907527) (lf 65427317907527)) (node (lf 17114783927) (lf 1153052355886694412) (lf 17114783927) (lf 17114783927))) (node (node (lf 3422724115) (lf 1144013269854748707) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 7084360466799689891884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054815) (lf 1044920335768289302) (lf 6376054815) (lf 6376054815)) (node (lf 2105537) (lf 8560172045895129923620) (lf 2105537) (lf 2105537))) (node (node (lf 10551960982613777399830) (lf 6641539521041959993372) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 9298122879135705120814) (lf 12819292335) (lf 12819292335)) (node (lf 16443547813) (lf 1130537658700693552) (lf 16443547813) (lf 16443547813)) (node (lf 3375425) (lf 972885277557784644) (lf 3375425) (lf 3375425))) (node (node (lf 92919941079177) (lf 9371864809538799108124) (lf 92919941079177) (lf 92919941079177)) (node (lf 127557845983428) (lf 9298122889031309770816) (lf 127557845983428) (lf 127557845983428)) (node (lf 139104127590605) (lf 1130537662727225452) (lf 139104127590605) (lf 139104127590605)) (lf 3342711)))) (node (node (node (node (lf 1204359) (lf 878296495806578716) (lf 1204359) (lf 1204359)) (node (lf 15772016811) (lf 7379472335485979164702) (lf 15772016811) (lf 15772016811)) (node (lf 130305886822541) (lf 9372081008709192351820) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960177) (lf 792708305905909768) (lf 16040960177) (lf 16040960177))) (node (node (lf 42334217674757) (lf 139649252352126) (lf 42334217674757) (lf 42334217674757)) (node (lf 1466419) (lf 1008901985317683246) (lf 1466419) (lf 1466419)) (node (lf 15101272265) (lf 1130494775464869902) (lf 15101272265) (lf 15101272265)) (node (lf 140753999134952) (lf 972855590743834638) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 5838725143) (lf 963875879145439267) (lf 5838725143) (lf 5838725143)) (node (lf 2056383) (lf 7527172396562072010796) (lf 2056383) (lf 2056383)) (node (lf 15101305049) (lf 1044925283906158628) (lf 15101305049) (lf 15101305049)) (node (lf 3326217) (lf 9003056033251550101540) (lf 3326217) (lf 3326217))) (node (node (lf 417827) (lf 6715389547731715719196) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 8265042163909842763828) (lf 1613893) (lf 1613893)) (node (lf 1108016365787996326) (lf 140750642962500) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3211601) (lf 1071984262045827142) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483200005) (lf 963859940924637212) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 7084360459103108497438) (lf 130303739076749) (lf 130303739076749)) (node (lf 184724396580940) (lf 1130500272620437512) (lf 184724396580940) (lf 184724396580940)) (node (lf 16309182643) (lf 1153040260990173192) (lf 16309182643) (lf 16309182643))) (node (node (lf 25840603750407) (lf 1144008871808360492) (lf 25840603750407) (lf 25840603750407)) (node (lf 7852171301) (lf 1144014372185554998) (lf 7852171301) (lf 7852171301)) (node (lf 1728715) (lf 882790749048438804) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345131228) (lf 738672806958759958) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 188437) (lf 1008916280780783688) (lf 188437) (lf 188437)) (node (lf 4094009373) (lf 7379508373079091216430) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 137999849930790) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 8781623047872106397734) (lf 3440927) (lf 3440927))) (node (node (lf 125905424130181) (lf 9371729701549977747484) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736542807803314182) (lf 8265006136212335362102) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908905) (lf 17181925446) (lf 1908905) (lf 1908905)) (node (lf 3514795) (lf 9076870070726705397868) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 810734798842003486) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122169894) (lf 7896071241543333707806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443482261) (lf 1130538755527983112) (lf 16443482261) (lf 16443482261)) (node (lf 16443547829) (lf 882782498147827724) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671480967) (lf 918833285130780707) (lf 10671480967) (lf 10671480967)) (node (lf 7986405415) (lf 1144031964371599446) (lf 7986405415) (lf 7986405415)) (node (lf 15101304989) (lf 140754333892628) (lf 15101304989) (lf 15101304989)) (node (lf 17249067261) (lf 8707610890496253411364) (lf 17249067261) (lf 17249067261))) (node (node (lf 33537050976269) (lf 1135024762163740739) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362592287) (lf 8265006131814288850990) (lf 4362592287) (lf 4362592287)) (node (lf 7315693605) (lf 96767425691696) (lf 7315693605) (lf 7315693605)) (node (lf 3359023) (lf 140749300170800) (lf 3359023) (lf 3359023))) (node (node (lf 88859811120685952352403462) (lf 7896071240443822080028) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 9371954895824997842998) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429720636300764741676) (lf 1130538760896692312) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3285391))) (node (node (node (lf 1122313) (lf 94569274638371) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 9298167906335885885470) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748119) (lf 85221547048972) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310421687) (lf 7231862345302922264590) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1220629) (lf 864791194952532022) (lf 1220629) (lf 1220629)) (node (lf 532533) (lf 8264952087519248678956) (lf 532533) (lf 532533)) (node (lf 17114603743) (lf 1071941933532561430) (lf 17114603743) (lf 17114603743)) (node (lf 3219847) (lf 972867685371658276) (lf 3219847) (lf 3219847))) (node (node (lf 12819095703) (lf 7526983236581629083676) (lf 12819095703) (lf 12819095703)) (node (lf 17114325167) (lf 9372080992216517935150) (lf 17114325167) (lf 17114325167)) (node (lf 7449944167) (lf 107762541969476) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 1107993268392165444) (lf 3547567) (lf 3547567))) (node (node (lf 128104447402121) (lf 9298167905236374257692) (lf 128104447402121) (lf 128104447402121)) (node (lf 127557845983368) (lf 9372081002112122585152) (lf 127557845983368) (lf 127557845983368)) (node (lf 69826438291503) (lf 1108016360619688046) (lf 69826438291503) (lf 69826438291503)) (lf 3375485))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 1044931881915957412) (lf 810740302507048990) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1663115) (lf 8265105225299742343240) (lf 1663115) (lf 1663115)) (node (lf 17114718439) (lf 630578719991365640) (lf 17114718439) (lf 17114718439))) (node (node (lf 13490004101) (lf 105564391891008) (lf 13490004101) (lf 13490004101)) (node (lf 12953460911) (lf 819749701456150572) (lf 12953460911) (lf 12953460911)) (node (lf 9076798002144061571222) (lf 1130531059214909452) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249001717) (lf 8707601871202370748430) (lf 17249001717) (lf 17249001717))) (node (node (lf 10537312403) (lf 963877534855512118) (lf 10537312403) (lf 10537312403)) (node (lf 1007679) (lf 7527091331768779194412) (lf 1007679) (lf 1007679)) (node (lf 1826975) (lf 140754333909014) (lf 1826975) (lf 1826975)) (node (lf 3350935) (lf 140748494782500) (lf 3350935) (lf 3350935))) (node (node (lf 15100797085) (lf 774711505353801756) (lf 15100797085) (lf 15100797085)) (node (lf 17248559295) (lf 8264961099116549947444) (lf 17248559295) (lf 17248559295)) (node (lf 7449927751) (lf 972885282054144068) (lf 7449927751) (lf 7449927751)) (node (lf 3293509) (lf 1153040265016705092) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1335443) (lf 819744752848519196) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 9371720695450234617886) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472097415308) (lf 698134917183275016) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17248919729) (lf 7969876220142187741192) (lf 17248919729) (lf 17248919729))) (node (node (lf 10537246859) (lf 878307491996762156) (lf 10537246859) (lf 10537246859)) (node (lf 12282405043) (lf 918833291304992820) (lf 12282405043) (lf 12282405043)) (node (lf 778267) (lf 1130522263255973902) (lf 778267) (lf 778267)) (node (lf 1024123) (lf 6493992585651732906004) (lf 1024123) (lf 1024123))) (node (node (lf 118208171532435) (lf 1008913531800387648) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056363) (lf 8265060173910305767468) (lf 2056363) (lf 2056363)) (node (lf 942181) (lf 1071946881670430756) (lf 942181) (lf 942181)) (node (lf 3211535) (lf 7969786164642314584102) (lf 3211535) (lf 3211535))) (node (node (lf 1351717) (lf 8264916049926136627228) (lf 1351717) (lf 1351717)) (node (lf 11953940561512599404548) (lf 9298077846437966217268) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 197919140266056) (lf 118757658394694) (lf 197919140266056) (lf 197919140266056)) (node (lf 3490135) (lf 1044953867785797712) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074084997) (lf 1134996726765027356) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 9297969747952281223198) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1990867) (lf 85221278613512) (lf 1990867) (lf 1990867)) (node (lf 2007283) (lf 6125057699778824273932) (lf 2007283) (lf 2007283))) (node (node (lf 1215997190170861574) (lf 918829986595848227) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 134702859460757) (lf 918844286421270600) (lf 134702859460757) (lf 134702859460757)) (node (lf 9224371956932425629850) (lf 137998642053140) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544902529118) (lf 747680006213517334) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5972860937) (lf 963882483530252364) (lf 5972860937) (lf 5972860937)) (node (lf 12953559197) (lf 9371756733043346669614) (lf 12953559197) (lf 12953559197)) (node (lf 1925283) (lf 1130531060959739942) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 882802288686039088) (lf 3227941) (lf 3227941))) (node (node (lf 8412490009117514285188) (lf 8264952078723155656732) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166964805) (lf 8265042165009354391606) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726091) (lf 129752774836304) (lf 15906726091) (lf 15906726091)) (lf 3309923))) (node (node (node (lf 2617434119) (lf 878307491057238046) (lf 2617434119) (lf 2617434119)) (node (lf 7010555477762724118670) (lf 7896107270340352737310) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1098997070428668052) (lf 698140415009931276) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 69826975031351) (lf 1044912086343794700) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11879440521) (lf 963869287243235380) (lf 11879440521) (lf 11879440521)) (node (lf 100617327796375) (lf 6715398563727063498796) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832738461) (lf 792718756635082774) (lf 14832738461) (lf 14832738461)) (node (lf 17249067201) (lf 792723699739787300) (lf 17249067201) (lf 17249067201))) (node (node (lf 10537312397) (lf 1144037459110920259) (lf 10537312397) (lf 10537312397)) (node (lf 4228243487) (lf 8265042160611307880494) (lf 4228243487) (lf 4228243487)) (node (lf 16443580645) (lf 1130522265537675312) (lf 16443580645) (lf 16443580645)) (node (lf 3277107) (lf 1153056756349190192) (lf 3277107) (lf 3277107))) (node (node (lf 100617059360903) (lf 7896107269240841109532) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852041) (lf 9298059838636526469184) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104127639757) (lf 1130534363923857512) (lf 139104127639757) (lf 139104127639757)) (lf 3277173)))) (node (node (node (node (lf 548883) (lf 3506559) (lf 548883) (lf 548883)) (node (lf 1044931881915941000) (lf 963862689837924382) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 44535388872717) (lf 9371954905720602493000) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 6124994647185017716744) (lf 17114718383) (lf 17114718383))) (node (node (lf 1006739467) (lf 112161461657676) (lf 1006739467) (lf 1006739467)) (node (lf 11879686313) (lf 1008900885806055468) (lf 11879686313) (lf 11879686313)) (node (lf 6510288983) (lf 1130534357749841932) (lf 6510288983) (lf 6510288983)) (node (lf 17249001689) (lf 1153012773601722382) (lf 17249001689) (lf 17249001689))) (node (node (lf 12147990677) (lf 1135007169977540662) (lf 12147990677) (lf 12147990677)) (node (lf 1548467) (lf 9371765739143089799212) (lf 1548467) (lf 1548467)) (node (lf 12986944728738600517712) (lf 1130500274499485732) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3547567) (lf 1107975676206120996) (lf 3547567) (lf 3547567))) (node (node (lf 1843357) (lf 918826693429919772) (lf 1843357) (lf 1843357)) (node (lf 565315) (lf 7527136372163099492404) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 1062957274601717828) (lf 6912794663) (lf 6912794663)) (node (lf 3227975) (lf 127550328799302) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 878307490923020316) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651620) (lf 7379481342685233922078) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14899822734) (lf 1130484879457419272) (lf 14899822734) (lf 14899822734)) (node (lf 140753462165680) (lf 972852292208869384) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 13758603405) (lf 918841537910636588) (lf 13758603405) (lf 13758603405)) (node (lf 16308953267) (lf 1144013272673927220) (lf 16308953267) (lf 16308953267)) (node (lf 1810635) (lf 1130538755930636302) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 8560027921910960783380) (lf 2056435) (lf 2056435))) (node (node (lf 118209782145159) (lf 1144019869408149568) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575925) (lf 9298122878036193493036) (lf 4362575925) (lf 4362575925)) (node (lf 843811) (lf 140748495478820) (lf 843811) (lf 843811)) (node (lf 3375389) (lf 7969876236634862157862) (lf 3375389) (lf 3375389))) (node (node (lf 10773348927599370608674) (lf 6715398554930970476572) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125907571875973) (lf 9371909858729212428340) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257833) (lf 129752774836294) (lf 15638257833) (lf 15638257833)) (node (lf 3490139) (lf 140753058463824) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221601413) (lf 1144000075715338268) (lf 13221601413) (lf 13221601413)) (node (lf 26941189349391) (lf 7527091324072197799966) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564352197) (lf 1044920334828765192) (lf 14564352197) (lf 14564352197)) (node (lf 2072821) (lf 738667310071709708) (lf 2072821) (lf 2072821))) (node (node (lf 1171591) (lf 1135002774548742190) (lf 1171591) (lf 1171591)) (node (lf 1098981675319574676) (lf 1144024267790205000) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510321693) (lf 1130531059751780372) (lf 6510321693) (lf 6510321693)) (node (lf 115457101795695841518534718) (lf 9076861016248450646038) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 237595) (lf 1135019264605519939) (lf 237595) (lf 237595)) (node (lf 16980091061) (lf 7896026214343152943150) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 1130534359494672422) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 1153029268558086192) (lf 3162407) (lf 3162407))) (node (node (lf 30239724199943) (lf 7527091322972686172188) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874311) (lf 8265060179407863906358) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 138005084799056) (lf 1941613) (lf 1941613)) (lf 3228009))) (node (node (node (lf 9597689991) (lf 963857187447791646) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715618958) (lf 7896125284738862252062) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65426915254343) (lf 1130494775330652172) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880247) (lf 140746884251660) (lf 16577880247) (lf 16577880247))) (node (node (lf 1450121) (lf 1008913530995081268) (lf 1450121) (lf 1450121)) (node (lf 1107989974220161174) (lf 8264925065921484406828) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8523620447) (lf 85222218137622) (lf 8523620447) (lf 8523620447)) (node (lf 17249050849) (lf 882795691616272420) (lf 17249050849) (lf 17249050849))) (node (node (lf 1302559) (lf 756691609286066204) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 9298077843139431333934) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 1130533260654116912) (lf 15906676933) (lf 15906676933)) (node (lf 3506491) (lf 1062957271447289924) (lf 3506491) (lf 3506491))) (node (node (lf 8486285992611741450374) (lf 7896125283639350624284) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119310502109321) (lf 9298077853035035983936) (lf 119310502109321) (lf 119310502109321)) (node (lf 16980484301) (lf 1130538761970434152) (lf 16980484301) (lf 16980484301)) (lf 3228023)))) (node (node (node (node (lf 1335429) (lf 878288799225069596) (lf 1335429) (lf 1335429)) (node (lf 11611234443) (lf 6641602572536254922782) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 9371909871923351961676) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718383) (lf 747672309632122888) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 123156577386563) (lf 1155085) (lf 1155085)) (node (lf 12953460905) (lf 819750800967778350) (lf 12953460905) (lf 12953460905)) (node (lf 1777879) (lf 1130538755796418572) (lf 1777879) (lf 1777879)) (node (lf 16443580633) (lf 972855590743752718) (lf 16443580633) (lf 16443580633))) (node (node (lf 2080563219) (lf 918839882200645667) (lf 2080563219) (lf 2080563219)) (node (lf 1564851) (lf 8265006130714777223212) (lf 1564851) (lf 1564851)) (node (lf 1585320401323098192) (lf 137999715713060) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3211529) (lf 1153040262869221412) (lf 3211529) (lf 3211529))) (node (node (lf 303139) (lf 1144006674798854172) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 9371810779537410097204) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 1098986071620747332) (lf 16577847527) (lf 16577847527)) (node (lf 3391821) (lf 1044953867785797702) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409392645) (lf 918823944650850332) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 9297942726354516951070) (lf 97318390243469) (lf 97318390243469)) (node (lf 130856783528078) (lf 747682759421771784) (lf 130856783528078) (lf 130856783528078)) (node (lf 7852679219) (lf 1044909887320621064) (lf 7852679219) (lf 7852679219))) (node (node (lf 7527046286980775231620) (lf 1135001675037114412) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3557187605) (lf 963870387090407478) (lf 3557187605) (lf 3557187605)) (node (lf 1827019) (lf 1130493676355878932) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675216444) (lf 6125057705276382412822) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 963870385950048390) (lf 963880277192015907) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074925) (lf 9372080991117006307372) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 882796796832153638) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 140748629000230) (lf 3522845) (lf 3522845))) (node (node (lf 99517413531813) (lf 7895990175650529263644) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687883271) (lf 7379562420672666271798) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638241449) (lf 138005084799046) (lf 15638241449) (lf 15638241449)) (node (lf 3408225) (lf 9076861052532334362712) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1105927) (lf 878297595452440606) (lf 1105927) (lf 1105927)) (node (lf 34637904994319) (lf 9371765731446508404766) (lf 34637904994319) (lf 34637904994319)) (node (lf 14564237461) (lf 1071941932593037320) (lf 14564237461) (lf 14564237461)) (node (lf 2007221) (lf 1153011673955860492) (lf 2007221) (lf 2007221))) (node (node (lf 96217938911371) (lf 864790095440904244) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 1144026466813460556) (lf 1499191) (lf 1499191)) (node (lf 1843421) (lf 1098963531162615828) (lf 1843421) (lf 1843421)) (node (lf 9445881521099197104318) (lf 747687703466000420) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1269907) (lf 1144026468625399884) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 7379562416274619760686) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 140754334040102) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 140749300088880) (lf 3309863) (lf 3309863))) (node (node (lf 10847144912193109418018) (lf 9371765730346996776988) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259986953) (lf 9298122883533751631926) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792429613) (lf 1130531064315183192) (lf 68726792429613) (lf 68726792429613)) (lf 3195245))) (node (node (node (lf 11208351879) (lf 1135014319085289502) (lf 11208351879) (lf 11208351879)) (node (lf 1369129474381430828) (lf 8265105202209998159902) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 65426780905495) (lf 1130511268005314572) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781975) (lf 6051198666989325418510) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 1144013272338382900) (lf 10134659219) (lf 10134659219)) (node (lf 4362526773) (lf 7379508371979579588652) (lf 4362526773) (lf 4362526773)) (node (lf 8523603999) (lf 1130531059885998102) (lf 8523603999) (lf 8523603999)) (node (lf 3162371) (lf 9076680879959936892964) (lf 3162371) (lf 3162371))) (node (node (lf 10551960982613777399822) (lf 6715326497336932417564) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 9371909855430677545006) (lf 12819292319) (lf 12819292319)) (node (lf 15369543845) (lf 1130538758212337712) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 1044942872669454404) (lf 3408193) (lf 3408193))) (node (node (lf 128104447402149) (lf 8265105201110486532124) (lf 128104447402149) (lf 128104447402149)) (node (lf 118760746287240) (lf 9371909865326282195008) (lf 118760746287240) (lf 118760746287240)) (node (lf 9298226494919463764140) (lf 1108015261108060268) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 783715955829489692) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 7527046288075924013086) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970472097464516) (lf 9298167937122211463254) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17248936169) (lf 792708306576998408) (lf 17248936169) (lf 17248936169))) (node (node (lf 42334217805837) (lf 139649252048963) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421747) (lf 1144009974139043886) (lf 3691421747) (lf 3691421747)) (node (lf 1843417) (lf 1130511268139532302) (lf 1843417) (lf 1843417)) (node (lf 140753999134936) (lf 140747018469390) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 5838921751) (lf 963875884313002048) (lf 5838921751) (lf 5838921751)) (node (lf 1466539) (lf 8265042159511796252716) (lf 1466539) (lf 1466539)) (node (lf 17248821469) (lf 1044925281758674980) (lf 17248821469) (lf 17248821469)) (node (lf 3195149) (lf 9076843009546522525732) (lf 3195149) (lf 3195149))) (node (node (lf 1351843) (lf 7084324429206577840156) (lf 1351843) (lf 1351843)) (node (lf 11953940561512800755778) (lf 9298059832039456702516) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1908841) (lf 140750642700356) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 1108013059601662022) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630683653) (lf 963856087936163868) (lf 4630683653) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 7379508364282998194206) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 184724396580936) (lf 882790748243132424) (lf 184724396580936) (lf 184724396580936)) (node (lf 9224480056519836713138) (lf 9076861008551869251592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9961448981879698046982) (lf 1144021519279570988) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 7852171285) (lf 900825489865244736) (lf 7852171285) (lf 7852171285)) (node (lf 2056403) (lf 1130511268542185492) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131196) (lf 738672807629848598) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5972877333) (lf 1135017065582231619) (lf 5972877333) (lf 5972877333)) (node (lf 8389107757) (lf 7527082325669036064814) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 91269867634726) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 1153040263003439142) (lf 3490079) (lf 3490079))) (node (node (lf 99517413499013) (lf 6715425576528734748700) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 9298023804341949300790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638012073) (lf 118757658394704) (lf 15638012073) (lf 15638012073)) (node (lf 3539297) (lf 1153052362329145452) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4764803079) (lf 878300893987373086) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221927) (lf 8265006123018195828766) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443285653) (lf 140747891343368) (lf 16443285653) (lf 16443285653)) (node (lf 2023543) (lf 7969876222341210996748) (lf 2023543) (lf 2023543))) (node (node (lf 11745353871) (lf 918833290969448500) (lf 11745353871) (lf 11745353871)) (node (lf 7986405399) (lf 1135030262674980960) (lf 7986405399) (lf 7986405399)) (node (lf 1810637) (lf 738675561106538518) (lf 1810637) (lf 1810637)) (node (lf 141304359002305) (lf 8781397866791225835556) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10478020865789331144716) (lf 1144031961552699459) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523358271) (lf 9298023799943902789678) (lf 8523358271) (lf 8523358271)) (node (lf 7852564549) (lf 138000521019440) (lf 7852564549) (lf 7852564549)) (node (lf 3178801) (lf 8781623053369664536624) (lf 3178801) (lf 3178801))) (node (node (lf 100617059377319) (lf 8265006121918684200988) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745221) (lf 9372080996614564446262) (lf 57730333745221) (lf 57730333745221)) (node (lf 13429788191944845393964) (lf 140754334449752) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3342703))) (node (node (node (lf 1188989884648439812) (lf 94569275613228) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11879702701) (lf 9371954882630858309662) (lf 11879702701) (lf 11879702701)) (node (lf 135804250415255) (lf 137998105182220) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310323415) (lf 738668408912248846) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1946329107) (lf 864791188510081078) (lf 1946329107) (lf 1946329107)) (node (lf 516157) (lf 9297969755648862617644) (lf 516157) (lf 516157)) (node (lf 1827031) (lf 1130537656955863062) (lf 1827031) (lf 1827031)) (node (lf 3260675) (lf 1044925280483328036) (lf 3260675) (lf 3260675))) (node (node (lf 14966579351) (lf 7895918118056491204636) (lf 14966579351) (lf 14966579351)) (node (lf 17114325151) (lf 7084369478396991160372) (lf 17114325151) (lf 17114325151)) (node (lf 7986815079) (lf 138001863196740) (lf 7986815079) (lf 7986815079)) (node (lf 3178821) (lf 140750642348100) (lf 3178821) (lf 3178821))) (node (node (lf 128104984289445) (lf 9371954881531346681884) (lf 128104984289445) (lf 128104984289445)) (node (lf 1044953874296242312) (lf 7896125307828606435400) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1648378493627318318) (lf 140754334629998) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3391869))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 548869) (lf 548869)) (node (lf 8560081976655523119240) (lf 819747501761806366) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1679437) (lf 9298122893429356281928) (lf 1679437) (lf 1679437)) (node (lf 1958119) (lf 5534689829625983565832) (lf 1958119) (lf 1958119))) (node (node (lf 110512261111941) (lf 107215269986368) (lf 110512261111941) (lf 110512261111941)) (node (lf 1450159) (lf 900814494748966956) (lf 1450159) (lf 1450159)) (node (lf 1108007568553951382) (lf 1062934733606715404) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577896681) (lf 9002749776382260445198) (lf 16577896681) (lf 16577896681))) (node (node (lf 12147925139) (lf 1008906378532118582) (lf 12147925139) (lf 12147925139)) (node (lf 417835) (lf 7896026213243641315372) (lf 417835) (lf 417835)) (node (lf 17114587295) (lf 747687708499165220) (lf 17114587295) (lf 17114587295)) (node (lf 3416479) (lf 972867685371740196) (lf 3416479) (lf 3416479))) (node (node (lf 1581215) (lf 783718704608559132) (lf 1581215) (lf 1581215)) (node (lf 17248559293) (lf 9297978767246163886132) (lf 17248559293) (lf 17248559293)) (node (lf 7449927719) (lf 1130522266879852612) (lf 7449927719) (lf 7449927719)) (node (lf 3342661) (lf 1153049061109858372) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 819740898585133084) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 6641611579735509680158) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040681615) (lf 1130480481410842632) (lf 16040681615) (lf 16040681615)) (node (lf 140753462198504) (lf 8560172030501967134728) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 11610988683) (lf 900827139401121836) (lf 11610988683) (lf 11610988683)) (node (lf 12148170899) (lf 963869287578779700) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825608356753915930) (lf 1044920335231418382) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040507) (lf 738671707447132180) (lf 1040507) (lf 1040507))) (node (node (lf 100615985488007) (lf 1135012670153392192) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056347) (lf 9298077842039919706156) (lf 2056347) (lf 2056347)) (node (lf 827459) (lf 1098968479434702884) (lf 827459) (lf 827459)) (node (lf 3244303) (lf 1153018272770555942) (lf 3244303) (lf 3244303))) (node (node (lf 29140078338053) (lf 9297933718055750565916) (lf 29140078338053) (lf 29140078338053)) (node (lf 13758963909) (lf 9371864822732938641460) (lf 13758963909) (lf 13758963909)) (node (lf 197919140249672) (lf 138003205521478) (lf 197919140249672) (lf 197919140249672)) (node (lf 3539287) (lf 1098997064119550032) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13221568645) (lf 1134992876326379548) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 9371756724247253647390) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16309215443) (lf 137997836746760) (lf 16309215443) (lf 16309215443)) (node (lf 16443662517) (lf 6493992581253686394892) (lf 16443662517) (lf 16443662517))) (node (node (lf 10671480971) (lf 1008901984982138926) (lf 10671480971) (lf 10671480971)) (node (lf 134702322458773) (lf 963880282695057480) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 972862741596012564) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529086) (lf 1153018271696814102) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 729109) (lf 1008918473160097859) (lf 729109) (lf 729109)) (node (lf 16980123837) (lf 7084369475098456277038) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 1062940781927301158) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 882802289357127728) (lf 3260709) (lf 3260709))) (node (node (lf 8412526037914533249156) (lf 9297969746852769595420) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259987013) (lf 9298059833138968330294) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 138004547862608) (lf 15906726059) (lf 15906726059)) (lf 3342691))) (node (node (node (lf 4764917767) (lf 900806791725080606) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715651750) (lf 8265042151815214858270) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098999269451923604) (lf 738675560435449868) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13798700558169410289718) (lf 140746884169740) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1450127) (lf 963869282075697204) (lf 1450127) (lf 1450127)) (node (lf 135801968320663) (lf 7084333445201925619756) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353181) (lf 1130511268676403222) (lf 16980353181) (lf 16980353181)) (node (lf 2105597) (lf 7969786163542802956324) (lf 2105597) (lf 2105597))) (node (node (lf 12684861589) (lf 1144052854756982908) (lf 12684861589) (lf 12684861589)) (node (lf 8523341871) (lf 9298059828740921819182) (lf 8523341871) (lf 8523341871)) (node (lf 15638241477) (lf 1044931880975925296) (lf 15638241477) (lf 15638241477)) (node (lf 3326259) (lf 107757508804676) (lf 3326259) (lf 3326259))) (node (node (lf 127005875364007) (lf 8265042150715703230492) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 9371846814931498893376) (lf 57729796874249) (lf 57729796874249)) (node (lf 16980484325) (lf 1099005862830047336) (lf 16980484325) (lf 16980484325)) (lf 3309941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1008898686111711262) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 9372081006510169096264) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958063) (lf 675614715594063880) (lf 1958063) (lf 1958063))) (node (node (lf 9597722763) (lf 112163273637964) (lf 9597722763) (lf 9597722763)) (node (lf 12953460909) (lf 1135001675372658732) (lf 12953460909) (lf 12953460909)) (node (lf 6510288969) (lf 1098963530625744908) (lf 6510288969) (lf 6510288969)) (node (lf 16577798361) (lf 1153018271159943182) (lf 16577798361) (lf 16577798361))) (node (node (lf 12147925125) (lf 1144014371850010678) (lf 12147925125) (lf 12147925125)) (node (lf 1548459) (lf 7379562415175108132908) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348696) (lf 882795697320525860) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3358983) (lf 140748494864420) (lf 3358983) (lf 3358983))) (node (node (lf 15101075613) (lf 963862689703706652) (lf 15101075613) (lf 15101075613)) (node (lf 581699) (lf 7896071253637961613364) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 1130533261996294212) (lf 16040927463) (lf 16040927463)) (node (lf 3293511) (lf 134148203872326) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 900805692213190684) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 7527055295275178770462) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15973564558) (lf 1130485978969063432) (lf 15973564558) (lf 15973564558)) (node (lf 140753327947952) (lf 1044909887320539144) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 13758734477) (lf 1008900885470511148) (lf 13758734477) (lf 13758734477)) (node (lf 16308920467) (lf 864791195288076342) (lf 16308920467) (lf 16308920467)) (node (lf 2056413) (lf 140754333843470) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 1153011674492731412) (lf 2056427) (lf 2056427))) (node (node (lf 819742003734659206) (lf 1144019866924638272) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575917) (lf 9371909854331165917228) (lf 4362575917) (lf 4362575917)) (node (lf 942147) (lf 140754334023716) (lf 942147) (lf 942147)) (node (lf 3391773) (lf 1153029267886997542) (lf 3391773) (lf 3391773))) (node (node (lf 10773348923200854310916) (lf 7084333436405832597532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369609413) (lf 9298167918430513791028) (lf 15369609413) (lf 15369609413)) (node (lf 15638257865) (lf 138004547862598) (lf 15638257865) (lf 15638257865)) (node (lf 3539291) (lf 1108015258624950352) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074183301) (lf 1144021518205829148) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060971) (lf 7896026205547059920926) (lf 61026184060971) (lf 61026184060971)) (node (lf 14161584277) (lf 1130531058946473992) (lf 14161584277) (lf 14161584277)) (node (lf 16980549813) (lf 7969732107153134878732) (lf 16980549813) (lf 16980549813))) (node (node (lf 11745353871) (lf 1144009971319988270) (lf 11745353871) (lf 11745353871)) (node (lf 1098977826827436180) (lf 963882481718313036) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8389369933) (lf 1062934734143586324) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106334) (lf 6494001601647080685604) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 253979) (lf 1135019269370642508) (lf 253979) (lf 253979)) (node (lf 12684992669) (lf 8264961095818015064110) (lf 12684992669) (lf 12684992669)) (node (lf 7315726437) (lf 1130537658029604902) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 96762392526896) (lf 3211559) (lf 3211559))) (node (node (lf 56628540203047) (lf 7896026204447548293148) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453641) (lf 9298077847537477845046) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792478797) (lf 138005219033168) (lf 68726792478797) (lf 68726792478797)) (lf 3309929))) (node (node (node (lf 10134560903) (lf 1008893184392585246) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 8265060166213724373022) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 792718755963994124) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783975) (lf 1153040261258608652) (lf 17114783975) (lf 17114783975))) (node (node (lf 96766553849992) (lf 1135006073083625524) (lf 96766553849992) (lf 96766553849992)) (node (lf 1107986125593821334) (lf 9297942734051098345516) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338079) (lf 137998776270870) (lf 6510338079) (lf 6510338079)) (node (lf 17249050817) (lf 882795692287361060) (lf 17249050817) (lf 17249050817))) (node (node (lf 10551816850382935736334) (lf 6346391615862070296604) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575583) (lf 9371864819434403758126) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 1130534360165761072) (lf 15906676901) (lf 15906676901)) (node (lf 3522875) (lf 1071964470836248644) (lf 3522875) (lf 3522875))) (node (node (lf 8486322021408760414342) (lf 8265060165114212745244) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595131529) (lf 9371864829330008408128) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484269) (lf 140754334580840) (lf 16980484269) (lf 16980484269)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 92369916755996) (lf 1597573) (lf 1597573)) (node (lf 15772000427) (lf 6715389548831227346974) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871749) (lf 9298167931624653324364) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960233) (lf 1153012773199069192) (lf 16040960233) (lf 16040960233))) (node (node (lf 24740957888523) (lf 123158389915744) (lf 24740957888523) (lf 24740957888523)) (node (lf 1450153) (lf 900815594260594734) (lf 1450153) (lf 1450153)) (node (lf 15101272279) (lf 738675560569667598) (lf 15101272279) (lf 15101272279)) (node (lf 17248887001) (lf 1044913185855422478) (lf 17248887001) (lf 17248887001))) (node (node (lf 2080563207) (lf 918839882200670272) (lf 2080563207) (lf 2080563207)) (node (lf 1564843) (lf 9298023798844391161900) (lf 1564843) (lf 1564843)) (node (lf 15101321433) (lf 1130522264732368932) (lf 15101321433) (lf 15101321433)) (node (lf 3227913) (lf 8707908128071660404772) (lf 3227913) (lf 3227913))) (node (node (lf 319523) (lf 6420241642551826022428) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 7527172400960118521908) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 1130537660042870852) (lf 16040911015) (lf 16040911015)) (node (lf 3457357) (lf 140751984590918) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483134469) (lf 918820090991370268) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 9371729702649489375262) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 1130494775062216712) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986896947) (lf 140746615816200) (lf 7986896947) (lf 7986896947))) (node (node (lf 1171471) (lf 1144008871808172067) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 1008906383364194358) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056415) (lf 747682760227078164) (lf 2056415) (lf 2056415)) (node (lf 14020088513050138345532) (lf 6493992586751244533782) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 963870386419851398) (lf 963880277192015939) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094074909) (lf 6715425586424339398702) (lf 4094074909) (lf 4094074909)) (node (lf 1876163) (lf 1130511269750145062) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 972868784883367974) (lf 3359007) (lf 3359007))) (node (node (lf 99517145063557) (lf 8264925057125391384604) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736550504451858498) (lf 7527136373262611120182) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638241449) (lf 138005219033158) (lf 15638241449) (lf 15638241449)) (node (lf 3440993) (lf 1153052360986968152) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1006706695) (lf 810734797835231262) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060943) (lf 7379562407478526738462) (lf 61026184060943) (lf 61026184060943)) (node (lf 16443449493) (lf 1130534357481406472) (lf 16443449493) (lf 16443449493)) (node (lf 16980549861) (lf 1153012773467504652) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671480971) (lf 900818892459933748) (lf 10671480971) (lf 10671480971)) (node (lf 7986405427) (lf 1008923975550238806) (lf 7986405427) (lf 7986405427)) (node (lf 15101305037) (lf 1130537656821645332) (lf 15101305037) (lf 15101305037)) (node (lf 9408965512754617893054) (lf 7969741127546529169444) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269899) (lf 1008923970718318659) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 7527136368864564609070) (lf 4362592311) (lf 4362592311)) (node (lf 7852630117) (lf 882802294390292528) (lf 7852630117) (lf 7852630117)) (node (lf 3326247) (lf 972874282441506864) (lf 3326247) (lf 3326247))) (node (node (lf 10847144907794593103878) (lf 7379562406379015110684) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852101) (lf 9371909859828724056118) (lf 48933703852101) (lf 48933703852101)) (node (lf 59930162339885) (lf 1130533263338471512) (lf 59930162339885) (lf 59930162339885)) (lf 3244397))) (node (node (node (lf 11208417415) (lf 1144001175226966046) (lf 11208417415) (lf 11208417415)) (node (lf 167129056133164) (lf 9298122870339612098590) (lf 167129056133164) (lf 167129056133164)) (node (lf 103366625961301253300994070) (lf 85221546967052) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577781943) (lf 6051207674188580175886) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 1144013269854871604) (lf 14161191059) (lf 14161191059)) (node (lf 450613) (lf 7527082324569524437036) (lf 450613) (lf 450613)) (node (lf 15101321431) (lf 1062934734277804054) (lf 15101321431) (lf 15101321431)) (node (lf 3187075) (lf 1153029267752779812) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572064459407374) (lf 7084261378811794538524) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325175) (lf 9298167915131978907694) (lf 17114325175) (lf 17114325175)) (node (lf 9003074085041038983332) (lf 140749300785200) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506497) (lf 1062957271447371844) (lf 3506497) (lf 3506497))) (node (node (lf 97318121824393) (lf 9298122869240100470812) (lf 97318121824393) (lf 97318121824393)) (node (lf 127556839309448) (lf 9298167925027583557696) (lf 127556839309448) (lf 127556839309448)) (node (lf 1957999) (lf 1130538762238869612) (lf 1957999) (lf 1957999)) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 810733698323603484) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 7895981169550786134046) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 9371954913417183887446) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17248936113) (lf 8560081958509419560968) (lf 17248936113) (lf 17248936113))) (node (node (lf 9887652997285959254020) (lf 139651064332414) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3557187603) (lf 819754099502661684) (lf 3557187603) (lf 3557187603)) (node (lf 1777865) (lf 85221681184782) (lf 1777865) (lf 1777865)) (node (lf 135256306680024) (lf 9076861011850404134926) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 47832447049751) (lf 963875879145463872) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466523) (lf 9298059827641410191404) (lf 1466523) (lf 1466523)) (node (lf 17248821465) (lf 1130531060825522212) (lf 17248821465) (lf 17248821465)) (node (lf 3244301) (lf 1153049058962374692) (lf 3244301) (lf 3244301))) (node (node (lf 1368227) (lf 7379472334386467536924) (lf 1368227) (lf 1368227)) (node (lf 11953832472922519257092) (lf 9371846808334429126708) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 197919140266084) (lf 140754334285892) (lf 197919140266084) (lf 197919140266084)) (node (lf 3293523) (lf 140753058463814) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4630814725) (lf 1008895937198424092) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 7527082316872943042590) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7718232147) (lf 1130511267736879112) (lf 7718232147) (lf 7718232147)) (node (lf 2007157) (lf 6051171644292049518604) (lf 2007157) (lf 2007157))) (node (node (lf 1215988393071165446) (lf 810743593928343587) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 64324987297813) (lf 1008911880922333248) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728667) (lf 85222083837972) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345000124) (lf 7969732112650693017622) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 188425) (lf 1135017070347386952) (lf 188425) (lf 188425)) (node (lf 8389107741) (lf 7896017207143898185774) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 137999850012710) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 1153049059096592422) (lf 3522847) (lf 3522847))) (node (node (lf 125906229502117) (lf 7084360458003596869660) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 9371810780636921724982) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638012073) (lf 138003205521488) (lf 15638012073) (lf 15638012073)) (node (lf 3162467) (lf 9076897092324469669996) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1543626759) (lf 819741998096760862) (lf 1543626759) (lf 1543626759)) (node (lf 131403384971431) (lf 9298023791147809767454) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269854691524) (lf 140754333794312) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 69826975260759) (lf 1153029266142167052) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 9597722761) (lf 918833285130903604) (lf 9597722761) (lf 9597722761)) (node (lf 65424633258023) (lf 1144037461929738336) (lf 65424633258023) (lf 65424633258023)) (node (lf 2072797) (lf 1130493676490096662) (lf 2072797) (lf 2072797)) (node (lf 2105599) (lf 1153012775078117412) (lf 2105599) (lf 2105599))) (node (node (lf 10478164980977407000588) (lf 1144031966183538774) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228309039) (lf 9371810776238875213870) (lf 4228309039) (lf 4228309039)) (node (lf 7852564517) (lf 96767425773616) (lf 7852564517) (lf 7852564517)) (node (lf 3211569) (lf 1153040263674527792) (lf 3211569) (lf 3211569))) (node (node (lf 127005338443943) (lf 9298023790048298139676) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166948361) (lf 7527172407557188288576) (lf 48933166948361) (lf 48933166948361)) (node (lf 16980484331) (lf 1062977065811017832) (lf 16980484331) (lf 16980484331)) (lf 3482023))) (node (node (node (lf 11342520455) (lf 95668787241006) (lf 11342520455) (lf 11342520455)) (node (lf 106114751783081) (lf 9372080983420424912926) (lf 106114751783081) (lf 106114751783081)) (node (lf 135804653068439) (lf 972862741059141644) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204310323383) (lf 738668409583337486) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1946329093) (lf 900819985864613942) (lf 1946329093) (lf 1946329093)) (node (lf 499739) (lf 9371756731943835041836) (lf 499739) (lf 499739)) (node (lf 17114587351) (lf 1107970730551590934) (lf 17114587351) (lf 17114587351)) (node (lf 3293443) (lf 1062939679261245476) (lf 3293443) (lf 3293443))) (node (node (lf 8191210140077751713934) (lf 8264852999531353325596) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9371810785588483047582) (lf 7379517383576880857140) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047274567) (lf 107762542051396) (lf 7047274567) (lf 7047274567)) (node (lf 3195205) (lf 8560262135479863541828) (lf 3195205) (lf 3195205))) (node (node (lf 128104447385737) (lf 9372080982320913285148) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679563) (lf 8265060189303468556360) (lf 1679563) (lf 1679563)) (node (lf 17114718443) (lf 1130538762775740532) (lf 17114718443) (lf 17114718443)) (lf 3416479))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 1044928033423917192) (lf 900812295054622750) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928551710733) (lf 9371909869724328706120) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911023) (lf 7969660047360073564168) (lf 16040911023) (lf 16040911023))) (node (node (lf 13490266249) (lf 109962438402120) (lf 13490266249) (lf 13490266249)) (node (lf 106114751766697) (lf 918828893258481708) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777753) (lf 1130533258238197772) (lf 1777753) (lf 1777753)) (node (lf 16577896665) (lf 9076536752677232869390) (lf 16577896665) (lf 16577896665))) (node (node (lf 99516339626117) (lf 1008913531129298998) (lf 99516339626117) (lf 99516339626117)) (node (lf 94905178124558540946620442) (lf 8264961094718503436332) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843297) (lf 1130494776941264932) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 1044925280483409956) (lf 3449251) (lf 3449251))) (node (node (lf 1843359) (lf 810740302372831260) (lf 1843359) (lf 1843359)) (node (lf 17248559281) (lf 9371765743541136310324) (lf 17248559281) (lf 17248559281)) (node (lf 7986798663) (lf 1044942876092203076) (lf 7986798663) (lf 7986798663)) (node (lf 3162439) (lf 9076861041537218084932) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 864780749122306076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 6715398556030482104350) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845455) (lf 698136016694919176) (lf 16040845455) (lf 16040845455)) (node (lf 130857723297968) (lf 1153029265873731592) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 11610988677) (lf 918828887084204067) (lf 11610988677) (lf 11610988677)) (node (lf 16308936883) (lf 1008905283852566580) (lf 16308936883) (lf 16308936883)) (node (lf 1827037) (lf 1130531059349127182) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 738671708118220820) (lf 2072827) (lf 2072827))) (node (node (lf 118208171532423) (lf 1135012667535679552) (lf 118208171532423) (lf 118208171532423)) (node (lf 9224227824150015983770) (lf 9371864818334892130348) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 827427) (lf 1130537657895387172) (lf 827427) (lf 827427)) (node (lf 3326231) (lf 882796791127900198) (lf 3326231) (lf 3326231))) (node (node (lf 55528894341157) (lf 9371720694350722990108) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369576645) (lf 8265105214304626065460) (lf 15369576645) (lf 15369576645)) (node (lf 1908967) (lf 127553751547974) (lf 1908967) (lf 1908967)) (node (lf 3359067) (lf 1108004263508508752) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000375941) (lf 1135014318951071772) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 7084369466302363254814) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 972862740790706184) (lf 14430134419) (lf 14430134419)) (node (lf 16980549875) (lf 7231862344203410636812) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171595) (lf 1008901980485607470) (lf 1171595) (lf 1171595)) (node (lf 846776247694688404) (lf 1008916278968844360) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510321741) (lf 1130522263658627092) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902398014) (lf 140747555340310) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 729097) (lf 1008918479804039244) (lf 729097) (lf 729097)) (node (lf 12685058221) (lf 7379517380278345973806) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 1130533259983028262) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 7969876242132420296752) (lf 3309861) (lf 3309861))) (node (node (lf 8412526040113556504708) (lf 9371756723147742019612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 9371846809433940754486) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 138004682096720) (lf 16040943787) (lf 16040943787)) (lf 3178857))) (node (node (node (lf 4765048839) (lf 900827138461597726) (lf 4765048839) (lf 4765048839)) (node (lf 8781442908838841073806) (lf 9298059819944828796958) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098999269854576788) (lf 1130493675819008012) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 17114783987) (lf 972854491232206860) (lf 17114783987) (lf 17114783987))) (node (node (lf 1155209) (lf 1008905283517022260) (lf 1155209) (lf 1155209)) (node (lf 855784546461073558) (lf 7527055302971760164908) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826911) (lf 85222218055702) (lf 1826911) (lf 1826911)) (node (lf 17249050849) (lf 8560081973902582349860) (lf 17249050849) (lf 17249050849))) (node (node (lf 121506572181645) (lf 1144052852273938499) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341855) (lf 9371846805035894243374) (lf 8523341855) (lf 8523341855)) (node (lf 15638241445) (lf 1130531061630828592) (lf 15638241445) (lf 15638241445)) (node (lf 3359035) (lf 972885277557702724) (lf 3359035) (lf 3359035))) (node (node (lf 127005875298439) (lf 9298059818845317169180) (lf 127005875298439) (lf 127005875298439)) (node (lf 57730333745161) (lf 7896125303430559924288) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676941) (lf 1130537662458789992) (lf 15906676941) (lf 15906676941)) (lf 3162487)))) (node (node (node (node (lf 1106053) (lf 734173611149213724) (lf 1106053) (lf 1106053)) (node (lf 3154485291) (lf 1134999475678314526) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 8265105227498765598796) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718443) (lf 7969669054559328321544) (lf 17114718443) (lf 17114718443))) (node (node (lf 11476770955) (lf 117659019796566) (lf 11476770955) (lf 11476770955)) (node (lf 1450157) (lf 1144008874627416108) (lf 1450157) (lf 1450157)) (node (lf 15101272279) (lf 1130537656284774412) (lf 15101272279) (lf 15101272279)) (node (lf 17248985321) (lf 882783596988366862) (lf 17248985321) (lf 17248985321))) (node (node (lf 810733704834072708) (lf 900825483422752832) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548443) (lf 7527136367765052981292) (lf 1548443) (lf 1548443)) (node (lf 1585320401457348688) (lf 1130511269615927332) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3383707) (lf 8560262117887677497380) (lf 3383707) (lf 3383707))) (node (node (lf 1843393) (lf 1008898685977493532) (lf 1843393) (lf 1843393)) (node (lf 614467) (lf 8265006135112823734324) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 1071964473856475204) (lf 16577798375) (lf 16577798375)) (node (lf 3342663) (lf 135247849717830) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 900805692213452828) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238057828838834188) (lf 7895990176750040891422) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130856783528078) (lf 738675560167014408) (lf 130856783528078) (lf 130856783528078)) (node (lf 1990771) (lf 140746615734280) (lf 1990771) (lf 1990771))) (node (node (lf 95118293049477) (lf 1008900880973979692) (lf 95118293049477) (lf 95118293049477)) (node (lf 8929043885775664726162) (lf 900819992307105846) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810587) (lf 698140415546802196) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 1153040261795479572) (lf 2072701) (lf 2072701))) (node (node (lf 963857191810515078) (lf 1144021520621748288) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575901) (lf 9298167914032467279916) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 792724804284579878) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 972868784883286054) (lf 3473693) (lf 3473693))) (node (node (lf 10773348927598900822020) (lf 7379481341585722294300) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15369543813) (lf 9371954894725486215220) (lf 15369543813) (lf 15369543813)) (node (lf 15638257833) (lf 130852286480454) (lf 15638257833) (lf 15638257833)) (node (lf 3318163) (lf 140753326932048) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 92369916772382) (lf 13221666949) (lf 13221666949)) (node (lf 26941189316623) (lf 8264961087021922041886) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443400341) (lf 1062934733338279944) (lf 16443400341) (lf 16443400341)) (node (lf 2007269) (lf 8560027917512914272268) (lf 2007269) (lf 2007269))) (node (node (lf 1302671) (lf 1144021519413788718) (lf 1302671) (lf 1302671)) (node (lf 9002857884217955877012) (lf 1008918477992099916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241755165) (lf 1130533258775068692) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099734106302) (lf 7231871364596804927524) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1286299) (lf 1144026466477916236) (lf 1286299) (lf 1286299)) (node (lf 16980091053) (lf 9297978763947629002798) (lf 16980091053) (lf 16980091053)) (node (lf 7852597349) (lf 1107976778201088038) (lf 7852597349) (lf 7852597349)) (node (lf 3227943) (lf 972874282441424944) (lf 3227943) (lf 3227943))) (node (node (lf 56628003266567) (lf 8264961085922410414108) (lf 56628003266567) (lf 56628003266567)) (node (lf 57730333745223) (lf 9371864823832450269238) (lf 57730333745223) (lf 57730333745223)) (node (lf 68726792478765) (lf 17181139024) (lf 68726792478765) (lf 68726792478765)) (lf 3342697))) (node (node (node (lf 11208302727) (lf 1134996726899245086) (lf 11208302727) (lf 11208302727)) (node (lf 1450033) (lf 9298077834343338311710) (lf 1450033) (lf 1450033)) (node (lf 65426915254295) (lf 1130500272888872972) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783959) (lf 9076861010750892507148) (lf 17114783959) (lf 17114783959))) (node (node (lf 1204243) (lf 1135006070465912884) (lf 1204243) (lf 1204243)) (node (lf 1107989974220062870) (lf 9371729710346070769708) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8523604055) (lf 972862741730230294) (lf 8523604055) (lf 8523604055)) (node (lf 2105569) (lf 7969876235535350530084) (lf 2105569) (lf 2105569))) (node (node (lf 10551960965571011592206) (lf 6420178592157042720796) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114341567) (lf 8265105211006091182126) (lf 17114341567) (lf 17114341567)) (node (lf 16443547845) (lf 1098975076504469552) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 140750642266180) (lf 3350935) (lf 3350935))) (node (node (lf 8486322024707295297670) (lf 9298077833243826683932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906121) (lf 8265105220901695832128) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906480301) (lf 1130534364192292972) (lf 15906480301) (lf 15906480301)) (lf 3277175)))) (node (node (node (node (lf 1138823) (lf 774708756574732316) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 7084324430306089467934) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629957) (lf 9371954907919625748556) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248936173) (lf 7231916385199915925512) (lf 17248936173) (lf 17248936173))) (node (node (lf 42333143932939) (lf 138549740724348) (lf 42333143932939) (lf 42333143932939)) (node (lf 1581233) (lf 963865989043896366) (lf 1581233) (lf 1581233)) (node (lf 14564384969) (lf 1130493675953225742) (lf 14564384969) (lf 14564384969)) (node (lf 1153056760913527000) (lf 140747018387470) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 3691241495) (lf 918841539252813888) (lf 3691241495) (lf 3691241495)) (node (lf 1564827) (lf 9371810775139363586092) (lf 1564827) (lf 1564827)) (node (lf 17248821471) (lf 1044925280483049499) (lf 17248821471) (lf 17248821471)) (node (lf 3293449) (lf 8781695104366632828964) (lf 3293449) (lf 3293449))) (node (node (lf 352291) (lf 6641602571436743295004) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 7896107282434980642868) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 1130538759554515012) (lf 16577781927) (lf 16577781927)) (node (lf 3178833) (lf 1062977062656868422) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630618117) (lf 918841536836894748) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884133) (lf 6715425577628246376478) (lf 130304812884133) (lf 130304812884133)) (node (lf 184723389907016) (lf 792718755695558664) (lf 184723389907016) (lf 184723389907016)) (node (lf 16577896691) (lf 8560262102494514708488) (lf 16577896691) (lf 16577896691))) (node (node (lf 25840603750411) (lf 1144008874291871788) (lf 25840603750411) (lf 25840603750411)) (node (lf 3557072917) (lf 1135007172930797622) (lf 3557072917) (lf 3557072917)) (node (lf 1826971) (lf 792718756500865044) (lf 1826971) (lf 1826971)) (node (lf 114852565098911132447113276) (lf 7231862349700968775702) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7896026205551422750854) (lf 963880284506996808) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107765) (lf 7084360467899201519662) (lf 8389107765) (lf 8389107765)) (node (lf 1876131) (lf 91269867552806) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 140748629082150) (lf 3408159) (lf 3408159))) (node (node (lf 125906229469349) (lf 9297942725255005323292) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027664485213765386246) (lf 7896071254737473241142) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1908937) (lf 17181139014) (lf 1908937) (lf 1908937)) (node (lf 3490145) (lf 9076861061328427384936) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1543577607) (lf 810737553727979550) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 7527136360068471586846) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832672917) (lf 1130537656016338952) (lf 14832672917) (lf 14832672917)) (node (lf 16980549813) (lf 1153018271025725452) (lf 16980549813) (lf 16980549813))) (node (node (lf 96217938911367) (lf 900827139937992756) (lf 96217938911367) (lf 96217938911367)) (node (lf 3691307031) (lf 1135024765116842070) (lf 3691307031) (lf 3691307031)) (node (lf 16980386013) (lf 1130538756333289492) (lf 16980386013) (lf 16980386013)) (node (lf 17249067261) (lf 8560036937906308562980) (lf 17249067261) (lf 17249067261))) (node (node (lf 1286173) (lf 1135024764781297750) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 7896071250339426730030) (lf 4362592303) (lf 4362592303)) (node (lf 7315693637) (lf 1130511270421233712) (lf 7315693637) (lf 7315693637)) (node (lf 3457325) (lf 1044931877553176624) (lf 3457325) (lf 3457325))) (node (node (lf 10847144912192639614982) (lf 7527136358968959959068) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874309) (lf 9298167919530025418806) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792233005) (lf 1130537661385048152) (lf 68726792233005) (lf 68726792233005)) (lf 3309933))) (node (node (node (lf 747680011046158471) (lf 1144021518340046878) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 167130062790700) (lf 9371909846634584522782) (lf 167130062790700) (lf 167130062790700)) (node (lf 103367511432038939215151126) (lf 137998105100300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 6125057700878335901710) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 1144021519816441908) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532535) (lf 7896017206044386557996) (lf 532535) (lf 532535)) (node (lf 1843423) (lf 1130533258909286422) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 90165322760228) (lf 3195139) (lf 3195139))) (node (node (lf 10671546511) (lf 7379409283991684235292) (lf 10671546511) (lf 10671546511)) (node (lf 12819226783) (lf 9371954891426951331886) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 140754334122032) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 1098986069003206724) (lf 3522881) (lf 3522881))) (node (node (lf 128104984289447) (lf 9371909845535072895004) (lf 128104984289447) (lf 128104984289447)) (node (lf 1044953874296242312) (lf 9371954901322555981888) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 69826438324271) (lf 140754334613612) (lf 69826438324271) (lf 69826438324271)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 810737553593761820) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 8264916051025648255006) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062970472097464460) (lf 9372081014206750490710) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17248919785) (lf 882780298453483528) (lf 17248919785) (lf 17248919785))) (node (node (lf 9887797112474035109892) (lf 810742495423397932) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7717953587) (lf 864790095776448564) (lf 7717953587) (lf 7717953587)) (node (lf 778333) (lf 137998239318030) (lf 778333) (lf 778333)) (node (lf 140753999036632) (lf 7969669061156398088212) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 84023517546408279781031942) (lf 1008911880586788928) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2056371) (lf 9371846803936382615596) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942040) (lf 1062939682415673380) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293453) (lf 9076861023945032040484) (lf 3293453) (lf 3293453))) (node (node (lf 1400995) (lf 7527046286976412385308) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 7896125296833490157620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621353597059760200) (lf 10402529350) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3408215) (lf 1108015258624950342) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9463472261) (lf 1008892084880957468) (lf 9463472261) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 7896017198347805163550) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12470512451469747699730) (lf 85221278531592) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1675403390463279156) (lf 6051198665889813790732) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1215997189164187654) (lf 864786790463569966) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 99517816152213) (lf 1135012670488936512) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056395) (lf 137998641971220) (lf 2056395) (lf 2056395)) (node (lf 9445872513899808129212) (lf 8560027923010472411158) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 729111) (lf 1144024269602144328) (lf 729111) (lf 729111)) (node (lf 12953559221) (lf 8264952088618760306734) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 1130522264866586662) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 9076861025044543668262) (lf 3178789) (lf 3178789))) (node (node (lf 6641602578041397330052) (lf 7527082315773431414812) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 7527172402059630149686) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 127553751547984) (lf 7449976939) (lf 7449976939)) (node (lf 3195235) (lf 1153056760375722092) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2617368583) (lf 864780749256523806) (lf 2617368583) (lf 2617368583)) (node (lf 131404458746023) (lf 9371810767442782191646) (lf 131404458746023) (lf 131404458746023)) (node (lf 990910679371776148) (lf 698139315498287116) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 65428660084791) (lf 76971183226892) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1171597) (lf 918841538447507508) (lf 1171597) (lf 1171597)) (node (lf 65424633258007) (lf 1144052855092527228) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810589) (lf 747682760361295894) (lf 1810589) (lf 1810589)) (node (lf 17249067233) (lf 7231916400593078714404) (lf 17249067233) (lf 17249067233))) (node (node (lf 10478164998020038606868) (lf 1135030259721961539) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309023) (lf 7527172397661583638574) (lf 4228309023) (lf 4228309023)) (node (lf 6778560549) (lf 138000521101360) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 9076861030542101807152) (lf 3244337) (lf 3244337))) (node (node (lf 100616656707719) (lf 9371810766343270563868) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 7896107289032050409536) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726093) (lf 1130533264412213352) (lf 15906726093) (lf 15906726093)) (lf 3178869))) (node (node (node (lf 13490004103) (lf 98967322124340) (lf 13490004103) (lf 13490004103)) (node (lf 11879702697) (lf 783720904437121068) (lf 11879702697) (lf 11879702697)) (node (lf 1108007568621101266) (lf 1130522263121756172) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204310192311) (lf 7969732108252646506510) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3557007381) (lf 900827140072210486) (lf 3557007381) (lf 3557007381)) (node (lf 516147) (lf 7084369473998944649260) (lf 516147) (lf 516147)) (node (lf 14967038111) (lf 1130538756467507222) (lf 14967038111) (lf 14967038111)) (node (lf 3318163) (lf 1098968476817080356) (lf 3318163) (lf 3318163))) (node (node (lf 1302685) (lf 9297870667660967264284) (lf 1302685) (lf 1302685)) (node (lf 1581121) (lf 7527091336166825705524) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 138001863278660) (lf 7047274535) (lf 7047274535)) (node (lf 3227973) (lf 9002983993249698086980) (lf 3227973) (lf 3227973))) (node (node (lf 128104984289417) (lf 774711505488019486) (lf 128104984289417) (lf 128104984289417)) (node (lf 15772262603) (lf 9298077857433082495048) (lf 15772262603) (lf 15772262603)) (node (lf 1958123) (lf 140754334679156) (lf 1958123) (lf 1958123)) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p29253 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18486ec08b22450e8677b83a121ba3b4c1d08f0521d2444e0339112a1bb3c140fc808900821bfe0a28ea687430e3434686931e163c2431883a1011207e4769806721ba420a1d0c029008a01047768ea70ab60aec1d086ff0c7d443675d910d07de44a609f8f04a24f03ac7715125868208ea886cef71d76019409f81391e0a3a9c34680411e1602240fc910d1da5448e88f90daa2430ee488fc0bf21671c943c546f78b16019c0ca838d049e022c0ea90b30e9a1d540b587f70ede1bdc3c783bb08d242540978ea701de00cc006511d9da603ac0708ee31cfa093c5578a95212e0dc418d8262a237038473e475b8eb61d2a88cc2db0cc9149e2938521222f0b5c0eb5115897211fa885c3930096442a881c45308aa440c7765113a1b6434c841511187fa10ba841c1952105443e2df85d8a21b0e3417090b921ca434e869878ca21710641d8510989f6130a86ed0dd0ea9441e1c583a0a20b160c1dc51038ab63c22880c05b077143fe3338548a1fb016c86d50fb8a4241a287ad0f51e0d43e63b787f08f7f1fdc3df852e8f0706740f646ff8dfe1e0a87bc6650fcf1f7c3fa87e6a1eb4304879c6951e1943c6784868f1e1943be0ca80592107162484150ed88d20b4c09950eb871600c41d050e9a1b23c2a839c72d0e6d1df6839877ca1cf00c486250e5832a162c0eb50e388a60e8477650e1806200b475384531dd9437e12781d4a1bb1dbc3c7907ea1b70e342c3846b077543663448f0ca05b096c81647cf8f9e1d5286bc11b077542ee3fb90baa1ab04f475d50d38f5e1d4a868d0910ef5433e86485a0a19b1684865c3b9219341843e350c784a20752862c38b0ab60e82861c7190ede1e3c1dc50c1828e3c120b2c16521410ede1c683b6a17f110424150bd8c6e15bc2a450bb8efa0e82168c2e105a11f3e3b787cf0b3942e62c38473077505ee0bd9094a16f1ebc38b42ef80da0222176c2ed06260bba82bc19320ad0b460ca82d0a16b065416c81d720da168a859c195049e075405d90b18e9e1c963f68724a15f003c09742d18afe018c0eb410d836a0434166c2d106160b32856c14d0d4a13ac1b386c71f9605c2855c4fb08fd42a628086090d9940061bc9000a14f429c5c8833b15e1429e198832b065a2bea09ac4ad094e0dd43684131826a0064098502f8ce240ba0dfc19b009206fa852c35909da4112851c3fd08554286079810ea13f1ffc3abc7dd0ead42762be85a0a1371e1c83f50998ae6071a226c44d0985425e1b882e6a12b03cc09750938ede1f3a848c7f50f0e0ee20d6c193006a089c0d6508f82160b2a846c19d03df165c0f7476d860e1de43b6508b888618ea844c789210f1fdc3f05085833e084c013506980b641a2841c2d903ad420600d8548a0ff162c1dcc38d077141f61c68067077541ee3a287e38fb21f8a83cc19d0b2a152283bc7770e2141d627b842a8e8301ec3a090738fee1c4a838c7cb0ebf1fb43af506f8b3e0754836c7770f8d1d6e3fa875aa0d741843cb5069871a0ee403d87870fea1c42833c3e507963102832c21104c51fee15b8cd48e0b1fec38287b30a191ac619886b0873f0e2c1cf5063871a0ed2830c7f50f0d417e16c8aaea0bb064c0d646b18d461ac282dc38b0aa20f5c1cf50598e3a1d0a82bc2b70aa600e40d750558aa20f6c2d050538cae1af2828c50506f61b4a822d0450a19413e26d83a50839413635484fd0cfe1b42825c14d06be045c0b8502386ae408a323c6550c8e1522824c33b0bae1ad2823c50f208b0e043db87b90ee9410e35384dd0c961b02820c36f0da540fe23b903d8e0e1ce235fc4e10d7d40ee35386bd0d7e18dc2b485488df3003437c86f6a0731aa433386d1096218ea81bc50f0d921fce40287b08e531fcc394503586f21b52819c5790b4540c62a981aca05f0dd4367502d833a16440fb81eaa02b00240009014a0570aac193502989b6107a813c6530d39409615182e8a0470cc41c050218fea1f1a809c14f2025407e07981328dab1aa436a501d8726066c02880268fcb136c26146ff8dfe1f9280dc7490f9140662b980510761405e3d787828e931fdc3a047038e061d22048c155012140562a885a11fe60e82809c4c3062205a2808c4d5200f0ff420e4735a00e1cd2387c7350e1e1ec4287500f8b2e07b2806c19d03dd402e079812ca013036c1345007900e1ec2802c1090206009a801c4db08bd400635485010c261b4a7ffc77f0e3b1fb438e47d58fda1f527fec6a70d7d3fee3fb877c9ff31cb43d947a39fa21eca3d0c7b90f451c1e38387a084fb09f41c44ff78f061ebc3a346cf8d521b3a7fac5a11fe71df43fb87c896a70d6c1b28b529fe30844132444f889e130a7f7c70910013fb604985cb1fcd3fae40287f89fd3067c0d083269fcf08441204fd78d463f5a7f2c7730e5b1ff43964fe383660d1c11d4fe1872a0e5c2614fdf81f218f42304fdd854608441a383269fb7052c268815e9fb33f443b94fd789a21aca3dec73f0eef1fd43a5470b8e161dda37ac6f50f7a14ba3acc8070eb13f5607980269fa711042304fd18ffa1fea7e7c7711f9b201c39a4fcb90161cee3dc873a900b201c4024fc9812609027e3c34704791cc640288070ee11c2638487309f8b052c265832f02bd144e0a684ed06b205c2288c513093e14427e1c5c90642130a7e0c4010851) (ReplayFast.packedGroup 6 0xf2c78750319fae162c1278fc38f1e1d540ea425b84b63c1e2ca81ea9dc73b8c77c83c11ddd3b8e1ea83c91dd51fd625387f4900f0b4c09847fd9d560f2c75247f787c20f2477d47f5895610aa3f7c3931e0d1fb62bf90b48fbb15fc83747d98a9a167a3e2c57f22891f0e1f491288f831ab47e147b9879e43ca37bc2d90ded149e03185268f6f0e4c85e47af871a42e23d6c0671dc51eae0c990308f531a8c82447798d4e414a0afc14b02bd05b60a6816c82e705340b946b78d461ada0d5c193035506c60c981b08353064c0d441af832606ba0b0c14b02c1056e0a5815a82bb052c0ae439b87160e6a1cec38b07390e8e1c583a282eb05340ba4171829a05c20b7c14d02dd07660ca81d883a306540e843bb871a0eea0eac19503a9074e0ca81d28d8b1a9436246cb8d4a1b2a363c6a50d8d1b0e35286c28d671a8c35943bd871a0ef235ac6a30d691b2635286c88e7b1de439e47338ef21cca3b2c7b90ec91dbe3dc87b68e1b1dbc38647018ede1c0238cc76f0e3110fe3d7843e8dfb1ebc37e478d8f5e1e3238fc7af0e3d1e563ee87948ec71ff43b147618ffa1d823c9c7fd0f251da6403876880d3201c03446fb8fb21bea3d3c7d90fdd1e6e3f6879a8e371fdc38d42a18fea0a82379c7f50de514be3e2852e8f3b1f0c297476b8f8214ba252c7ad09491da63d384a48ecb1eac25247638f52129221fc79d087d0c1e3b583068ec31da418342a18ec20a82386c76505411bee3b182a080d31c34034400d8df60032379c6f300191bf637e800c8e031c04006504180c2441281ac06721c940861e890fca033066c84c500f8d56422a0d6c55903593f7635490a89faf019c83f46bf8d4e1afa786c6a9208103de0a980f68c771aac31d421b833e086a366c6a90d991b4635486d08da71aa436941eb833a07aa0f4c19d03d105a60a78168838f066c0e341c5833607120e0c19b0381070e0cd81c28b931ab42e446bd8d4e1af235dc6a70d751ae635386b8855f0684157417d82a205f2360c6a70d813c2e19e8fd687630e4c1d84f0980ea403a782c50120693bde1ba904c9ddb1aa48284ed38726406275dc06100ce39da38bc31b062a0ba20f6c7171dee07b4030911a876b15f41c690cf07690b0e220847e82cb0b0c0b24ea78c6218fa062c0c5004d09161ed905483af15fc0ca914303ad08fe11f830d04893846255842e8e971834313472181d6080a37fc08b017d0e862be90ed204242720f6c3a11e0a1bfc38b872103da1d2c75d806d1dee15f41d08f05079e03cc87687f50f8e44ca3a5c1ed1dee0e8478283cf0e4204ec3a58ea70a9e154470847878ad6442a3a5c1950afa0e3484e87c70fea1d2c3c390d703ad392e1b88fdc87431c5c8938721039207b477b87170b3609bc1018e4b078a3bb489e83a11d75392e0f691371c951c860f68ef70afa1c841e783c51e0a3bb489b84511e12114c75382bb1e1a1a2c78587e18c621f843fb8e7d8f921672390ced30e423a9c77b8e7d1e0a04fc75d80f322961e343d787cd229a07b273ecea7220607b4725d1491ded1c8676987171dee07b409c81451d763c1489b914f03de0b9423d8247026242740b581770f8e39f43fa80e70e4244347255137a26e07b28a7cf0b1e1a051478281ed1dee1a44784854f057643cc31887c90fee1f863f0863e8eab1dbc3aa50ed832a0e343a5878703ae43b41dd514d8afa44ca8a5c71700de07b41e7857d071a0eec86d84691e160b9409951498afa43328a3c3fd083d41be0ca825120dd44f602283eb05dd415601d913d20a945168419143a0da1682807c19d05ca403a8a0c4b9090944fe1fe8428a26741548798e11a2663bb222bc38d1c21113622b844ca27b1f2485dc38b0aa242ea89dc19503ad445e0ca857f222d44de2a79136a27315f486151379e1215442288eec83df01d40ce82e503dd44d62be83b8a267116c7844e1188da0eea38bce11028e1c5a863c195218d44c62bf90d4a1eb15442bc859e8e2f38440a08f051c223bdc753805b03da0f4c22991031dda1c5c84e50f38a9e4272865c57d21951c5e01887cd0f5e1c5c03d50f19fe64272849c7192126167a86cd0930e3140d63099034a06f136c2304f07809e0ec422b912e8def016437b47d389d640da0f6d0f51c2243cc78281ed00da04fc75d43a188a60e82218c7f70fa507b677b90f303da3c141e18eed1e0e0efc1e88e1108623b4c033858b21b23c2c23582d921061d543b787f10cca18c487850d9a1b23c1a897c3fd098510c602281f9011110b621684b3086143ce8798f06a25b156c31f512b82d604ba894c0450111448e3fa8720a23b08942ab840f221d443604580baa1f31d6c13a50e380820222870c5fb0fb71d543b787daa1bf05dc0974767900e1d9c183442389b6108a84dc5b50a9107b60f6909b1e0d43560ca90dea18313dc28f509ba13601b475d912900de01b41f7807d1da63aec16b911ca1373bdc708909b21811c9e3b78726a137014c86a80751da643841c681411d4e426c3fa877b2206438a874c52107713b8e16b90e48def162484186310cca43e43aa45ad8cee0bb2233c04108c50e8609c8ea683db43d47088f071dee44341d085bd0b5a0fbc78281ed1da6039c37b8e4a88c7118c25484668def03ac0708ee30dee39f20f6c19d03da07ac17282471e16039c72580e11cfa)) (q (ReplayFast.packedGroup 6 0x5640e8806f0fee39d4380808900820ef2380ce7b00ca07e4740857d0b461f243e38ffb20c20eec2368e7f01ce38f449987011cf11fde0f680bb02b207440378e8303f202240148045007e16440f582471d5601043fb869502723ab2755ceb91d6e3904030808b08163a9688280be9d07056405d90311d4a07b405d8159206241fc04080e7226604e402e8e831c9e3aac78e83b70f161e6c21b840b08a63bc278ec4731e3944ce09f8e831e1d3c7678d868b1e3944c62a785a0a0ff41fc77d4933806e24ca83fc08101ce392483f843721af1e6c3e585a2a0633ae403091309deb0e2418582e683a3074477a8e7b02b207b40738e3d21ae10142058ebb1cf111c60738e4083a33bd407580bb02b207448189103027e11c434a8edc83a33ae47688ee1049e017416b81d10e9e1c9405f808b21db039c7244ff39e02298c08b8bc09e03046c08c8a489deb056405d8ef51cea39dc74080630afe3c04562811b227616963bb85a49e033bd473b81591d023c040f6439b9fe60e6a85ad13b21a60eea780c57f010239ec7eb878b20c21e6c3e384371f86167c20291331cf13bd60ac80bb0e4203ac752910a9d5310dc2cf840522653a967528ea1158a04645034ea5958a046c5574ea18a061ff61b9817c8fef04e409f8ea882b302ec0ac8e7503da1fdc876870188a60ef609c8e7282b31fdc05d81ed077a01bc0ac81f90112438c02290b50d2a3bd409c8ea482b31fdc05d81ed0e0205621dec1ed0fee1ff405d86951d823b941e083bd1d9e114c09c8ea0877b1fdc3fe80eb07793b9634a8f029d7701142b283b08f5b183421643bd8d2a02ec760805d1e06162c3d687530f1a0ef477481191d751ff60f687fd226e07b405d815900ba039c0758ee51a2e3c0289bc57f0b163bea3feced107963b5a380c70108a604e43fe4ee59c9e0f2c7244d178116093c82447f783da1fdc68b8e7f079239ea3fbcee3008a01bc04481f90fed345e0f680bb01d63b9468b805d226e0f2476a858b0f5a3aec3a9878d02320ef289bc13f1df140c603090311d6544ce2a583b0a2633afc893c57d22370ee486485a2a2173acc02f8eb9206340c475a510385ae346a772cee507923b8285aceb907823ada75ec45f09721072744c1f500de096a2d2c7c70b47169429085a29a2f3af41e48eb89a27344468984c282b33afc1e58eb8817707b40368159002200a4022803f0082345c881812f02d642d405d80eb0e4639cc0a28e7f0d2a3a2286bce771fae435c3c5472380c2433c8858f090b2207ac12380c30e461c947fd878b077214842c38ef31ca24436205839ea21701847218ecf2172022c05e91058e461c947fd878b21d343a41cf40bba16a0564008806d025e05ac09991031a2e00fc022802903da39ec7248eeb0116102c07580bb0b2207ac123839d0ef6448c06040bb85a639ec7248ee101763b42881cd1702b201140f68ee30d2a07b47818ef587823bd287ec69308c902ee045805f049e02ea876ce7b078239e2872c77f21af1e6c21b4d17a16a01b40ac801102660b4c09781ed008a00fc380842d0a0603ac8518d170b2a18340f550cf80c23f5c3c58725017a030c045824f1c89345e68b8ac31a3642e285ec40b158542e6721840b1d9d42d60408158a1633fcc7e1506da0da3f0a380c7011df60f5c775403b9f86154401d90a98f9242667fd9106a0d7101421b505580be44c2828c57f03a93f0e2a8859e9e033b841e58ee69dff15f41dc906b08753aee02f824f03aa42c40614d1b9fae434c81a40bb817642c40e84d179cf639240458ed11dc2093c02f8f01017e03cc39281330e9e0b4c0e849338816416a416c6a10c6e1a7a3f0c2f717051c061e583c11de1056603680890b720562238cebb1cfe3b948188ed48897018481842539f863f5a0acc06d01d6080c0ce87e120aa01b40f6844b01d6039c21682030b2a3c643fa8eff02b20b940f781310c26140c34090a30d0e14cc82841599d060e340888ee71d02345c68d8f1b1c9e3aac0308587011600cc1dc878b0f1e1c9405f80bd0496094c0b5812f01de1c040cc893308e205c439b8761065205640b4882c9d0715f42d187c70f9641843cd83b9086e01842028e3d0816103473c906f1d05422e1dc90c921e53bfe77d8ea51c9200cc83f84370f321e6c7fd87cb20b63bac2288eff0a9e169283fc405081610347758efd20df15ac1d8506380661be282ac44b00da03ac101819d0fc2415421690630c1a07ba831d0631e1e051475550638afa168c3e390610772418c0308e7f08d63a1a82acef9028a3a92225c5b90895414e2da868d0d2618ec2a450518762119278cc4b1097210aa78ac37105d13c067708e7b1da23a947248195049e017c019808b017e1c8c392874f03a207541698529026603bc37c444b80da03ac101819d08961f86079817b08560e5420180268897414403681ed01d6039c3f083cb07823aac77884511e320b3415d83931c9e3b9c101842d0b2a07b4225860d0bfe07bc806869905c6185c31d8f15047e41e42068225075a2bd23f0d05103da03ac1018efb1d4a0f5c77584511dfe0aec2a7842d0c1a07bc780857b0fc1414603681ed0fee10b43fa8ee30b1a0e4c2b283b107fa428c25a8503026204bc07382a90046107c2e085490cd6190c845504d85a61a02824c0bf216207523fbc7f71df2) (ReplayFast.packedGroup 6 0x112c7af478b8f1610ec78f80431cde38fc0e283471ca138fe7d98f9f0f2e3edc1e7857d1c7e10ec78f80430ae615c47c38fbd006e43143bd9061017a0bbc7654e518f1603ac7f38fb31f3e1e5c7db83cf1c7e10ec78f80431ebe39cc79f8e511c8d39ce03780889ca3093c54a47979f3e3ecc3cb83c91f591e5e7238fad08763c7c0fe80430ace07143c58f9f033603ac0738061068e3d7c737824101160c6c10a8e771f7216343cb8f8707261524727c653201d1e2e71f8f9f08763c7c0218fb301c2039c74e8fad1cde01841e4878b1f6e07f4726c56703851e2e2be83b90f2e1e2c7c3879b20d63b4a71fcf9f1c7e021c03f83bf08763c7c02180eb1ebe37d46f983f108b23cfc2258e4781c23a7271fc3bf07da3edc71ec57d01c23a74030911a8f031d243e4859e887703847d680eb1ebe38f47658e9d0f023ecc21d8f9f0792112c79f8e4707da38fa723c06d008a02240fc8e3f89163edc2a983b4887710ec0308f9e887738fc21d8e471f6d10ee7d983e121ae10ea724c7cd0b45391e75d84db07fa039c20f4e458882442271fc3bf07da3e7c77f8fb69c7b04fc7d9478989b6451a3c0cf87007a157c7d980eb1ebe03840738e9d1f5a39bc1ea82210816022c7ff4725807a157c88382b70e471e1438181ae8dff1c042cf44598b22159c3c181eb038a392c0e144578ae60712227c31504810ede2b981c285c708cc0e1426189f6444212fc03d220d09762bf8e8284a7162c033825104a5096e2a890f11265076680383fd094e10a20bdc57d07960ee43c590610f361f1c754416584c2165480640c384c23c1a060d0b1126502fe1b982ea817b019422b40bb82d60642041c0bf010639d405d813f1cfd02ee05f80bb07d639e41f78e8103da0efc0604083817e39ec64b8c95017a01bc05d83bf03da3ae478480e71d0e38f42c3817b1cfe11ac0ec859107da07ac3c18e7905a60dc417180370106096c74281451ce6030c0b2844e84b718c486286650f4e1e020ecc0bf017a3ae40f680bb02f601bc1f88045085a39fc7848c97192a16540f5878304be09741718327028a1a740b28e7282f70efc1f783eb1d0239e4060c0e703b238f205fc0bd04b607e403780e70b2207ac12380bb07da0fbc1df81ed1c8a0184060817b017e3934045840b006e3a9205fc06f03f216440f5824701ce05ec37f8061011600dc05f8eab0e4a11b43c583b682f701843c4845921660eda060ce4500c207b405e825b03f201bc073859103d6091c05d83ed07de0efc784842d205a03047268f110116161c89040c180c205ec71f909502d603043918725006e1e2c86d8e509c7f391c0a28e3e9c8f018483f417b80c2391c86e8ef2818701bc0ce804101e605ec84a80eb02a205fc13490a1061a0c8c10b82c9004e0e540614e45817a096c05d83ed1dd601bc0738e4903da102c1df842d205a3b8487686151df91e26777846d1d6d096e3c4806103da02ec1df825b07d63914778879701ce393a751c36907111e5e01b840b0f2d1e6628687630f651e5e21b87990f2e3fec83090e89c8b0184893425b84b61e2403080bd00de02ec1df8e451e1e3b9c04380e71c9e022c73b8f170b2a07ac3c18247017e1c943c583b721b611b478d82e51d7d39de030904104aa447a722c789017601841df912684b702f403781f504b610b2721c59703d5390622d82c8900f0aac807478981760efc0f68efb0b461f2c781879b086e039c724840d1dfa1d5630b842c8dff04fc72044599d6e391c02e86fe889f097419340c388b2113a060c0c3000e030237cc4b7098210aa2fdc2550bf516962be8551219914ae281817c811f171c047821a83b324cc20590e4817b02f473b81ed017639ec1df852b1d020fb473c8fd70f161e6c21b840b03b114ae1df87f683b3039c71e40bd81760efc0f685a500c2076405e8ed507de0fac76b857d07721e2c3cd86f8817b07b407581d91d9a169403080bb077e02f4759846d076e1e2c3cd852b07da1be607390b9086d14ae05d83bf0b4a07640758ecd1dae1be404580e71c8502f61df806d01ce390c04580bd07da1be476b40bd9c86018476790b9006e02f41ce852b21a11be6030857d07721e2c83087250f8e02fc3ec82551db211c676d86171db907662d2806101760efc7eb878f0eaa162c37c824f03b21e2c39280c3022e169403080bb077e3f5c3c787550b161be4127878b0e4a02fc045880708e11be62d280eb01760efc7518eb51da20fb476f80e71fae1e240ca8061071a433c722808b006e044c37c4ed181760efc2d28fd70f1e1d543c587250b1601840758ed1049e030c0ec8807022e442a768c0eb01760efc2d28ee71d46442c1df8fd70f1e1d5403091169d473f5c3c4819500c20e3403680e7219e39140b5808b212a04bc75180ef20c5201e40380c28b4b169476850ed8aae022c01b82251fff02847ff839e8b4b07b405d80eb0b4a0fb47758ee1077e43b4127805f20fd16961df85a4a0ff022c20580bf22461e5c21b506d8a0e0642403c16b100e07622d2cee10b4a3bea82ac40920b540c63968fc4817b0e2c04580bc9e3b1da439540bd881602f43bd839c817b448c37980bd01de44aa75cc08701753ab6269845e9d0741b482a47f78e02168a2d2c5a520a91c063e390611fad0ef62e087b683a315440eb415987fa413a05dc1ed0176))) (q (q (ReplayFast.packedGroup 6 0x313c6ee83df224715f483451218726362c88fc2211156446e2058dc2a22f016c03d50a9895e13041c98421215212bc26083930842088c455911718e2102463c51178726445a854c535072642a411288ab222f103c2068d7ca15331c463a8c650aae070c0f881f31846320401883df0afa42a42cf510d8446319201dc15502a640746388043009a308c62f83df0075442e08c816ea21313743bcc34b0ef1441604d8160837316ec102819b004e06e42a451038bbe179c2a450f1872e1202874c56b0ad211727afc6e51ebd437e27f86770252120a86ec6e506a213947ff8ffd0c82430a3d6c0db0f59435e0cf819d04c543462658df4a19f048c0938026a19b13ac352814b09961d8a162c2c51fa9431e10b8268a18b0e4c1ca841aa18717942ee8548a17313a42758bf2a16b3fe428750b38b520fc2858c4b90966120a850c1730e6b1cd4286502d850240b284fc4fb228210ca849c44109f61244855848120ff196c08890aca0e313ac2768a5ea0d73dcc71983c71f15418e26f86e70c963ffa816c1db04cd401e065842c9fff0d4435e4ff589ca3d7a7eac571038d09ae33784fd0da1099e135831504cd3efe068860d050a09a27dec6dd0cde3f727dcc5eb08353ede39886c681ef111c07b4fb3868a3ff27d6c36709e61b227cfc56d038539e607c8e78838315b40e04f878ce21b427afc3511ff91ea626687a89e7f1b74305902e9e3f1b9c3bc4f1b8806031c0484f178dfa1e72788c5e90bc215223d0c35b0d8d11de3d084769d670d3c7594eff814e3bfa787c61306f209a277fc0a5004d3bce15182ca9dcf12cc20f4ed78cb604441764ecd9fb21ad2765c4610972107a759c4d71d6507a62ca81e89d8720143644eb38dd639ba758c33d09a2172c35a4e9d83660b22742c441090139e631e82ca9cdf17b47fe4e3b8bde02b4120422ba13e08aa709c36506ce28aa706c3670d8e382e7e581729beb03fc0af4df3863608f23f7c76510151ee633186c6856b0ad411747a18f42202a293c65b0d8d1136027906e8877044432d82ea80cb076c13140638ace070202bc05700c6019c0328e0a80c7015c70980631c19015e02b805900b63b0a213c55f1c7910962b38043038505ee01e8ecf1fee43120b3c5650fdd03d60388fd4813f027c0bd843b1c7637d46f98427084a03d4018802d1f0e113475840f581ea3e7c21d8e3b1f5a0f3473c807a81eb05ec04f8f9f087638ec7d683cd084a109c73c87b90a4e37d46f987130e223fec3a490611fae0ee479f8521033a01cc0fb81f31ebe3c7c71e802f1d9e41740d78e6f1f7a087415b808d1d62011c22d8f87073e101405981671fc2130c07a80269d07162c0ea47418e8238f273cc43b1dce38ea3dcc43b1c763b9c7cf8fb70afa10ec71d83d31cf200c47c3802d1d620ee47db878d0f9a114c3dc4e79887638ec7db83d30afa430c73c421b84360c9a0b2c07302c93a0601787411de1149e21d8e3b0a4e3a047cf45279f3e10ec71d85271d6200b40bd809f01863cfc728c58b20d1149e0bd8527013e030c79f8e5101e6162c21d8e3b00b2027c0bb90df201611a416990b49ca305ec04f80c31e7e440c7654527813e01c474240c380e6030a04fc5271d0610ec71d8e9d00aa3b347c3803100f61c4c38d8eb302ae058c737808b013e102c7d645279d0610ec71d8e9d00aa3b347c3803100f61c4c7fd8eb30a4e013476b45279d0610ec71d8e9d00aa3b347c3803100f61c4c7fd8eb30a4e097c78f9107058a156c7de45279d0610ec71d8e9d00aa3b347c3803100f61c443bb87131ff63acc7288f3f21423b2c29391069d9b3b347594ed18092070a755c771070139ce15b81a89ca310ec71d8e511e3e00bc74e80551da21c4c3a48ecf1f7a051c0a08e731f65097e2af825e9ca310ec71d8e511f6e37d46f981f31d0a11640268eaa9ddf01342b882c503893946728843b1c763a7402a8ef31dde3e1a779c43b1c763a7402a8e51087638ec7798efd80f6392685b8e489de710ec71d802d1d623b362298ecc9de3154c71e4eef8062154476dc07b21321c4a2e3c57d07a600bc2a98eda8437171c10d4e859d0a3b2a3c0c5530af21e0471e4eeb8056015403d4ee780b63e7a766cecd1f653b86015807a9dbf00ac2bc8edba12601ea728c43b1db638ea0bdce511f6e10ec71d817b1db70f947d64e79887601ec71d4723808e058c85082b10e46441a0bdcf9f1f7239447db8579087638ec02d9069005200c40168f871d623eb476c817b0a9e39e41fc47b988b63ecc3dc8fbc9db315e48664ed79e3e157c8834ed58b0a431a767c2b91d9d3b4621d8e3b00f63a0e7418f9e9d9f15740d74e519ca23b3621d81471c753afe2af910c9d73160c01590689ca339447d94eb787fe172275ac2a305d53ace758843b028238ea755c1411d613aa603d907703a93a962c19068873b3fec1ce4e878f1a0ee222cc07508b13a1621d813d1c753a0e21d8e3b1d030f347d64e7f8796167a73dcff5073d345e02f8d169c7b00d4110905c887738f421d8fb69cf311547de4e7587de010c0fe82ee9c8f018c16b913a9c7b3e7c7238e3c9ce71154758443b8876394634a8fbe9c8f0f2c7d64e3f807a0f140d7901b21391e5e13a90710b451e2e25384828897010c044443b88763c7c7d98f9f0f2e3edc1e780e70f1607c479f8e4701d6) (ReplayFast.packedGroup 6 0xfa458c8c3f0796312c2acc61b18b50fa62ac83e9189630fc2be8e7f203606b2543c225081a155c54383bf03452a1e58c83c1187d1f062c184c1095e011421087c1008a010465c82251b561c523e0c4af0982011421082251a451c560a7899f0082010c187831d058e30ca2c1c02918460114021804118e222a4632858319022a1c34984af097a117a2c1c7ab0e8e405c82a8c78834743941cf406380c631d403181b903460f3463c41a38052016c03d87131ff61d242c18c650ab2068a2c1c02902a6055480e8c710aae36ac1cf41a391524174632406383461f040d184c1095e107c03181b9061e0c841208d9f044a01e438a83e51b4d068e26084af083e018c112807903720c3c19082410346160c1e6871596320ea41fa458380b601e40a981551b7e171c1e981ed163240741fa41a380b610346d58dbf00a2171c0f64063844a06e4014830f06420904260814f095e0c7403181a30326156471e873f0b06107c38a838d00b61d041e383cd1afa372402782cf19820af44cb8af5012e03ec37947158b0600a438a85591c7a1d0c38e82250e82001c05087c1881a367a38ac7150d2a36da38ac4af097a368c1ee87151af1160e2ac8e3d0e861c7411280290b06028400387410d261f046cf83e31b451f061e683d11b75160e6d5804f081a114466081431b75018e11281b9061e0c8412084c102a612bc0aa858300c61f0480e804d036a10845438ae1081e445a570c14f133e2bd407f8cb90b7a1a4c58c83dd19892a1e25784bd08c91f0603c82008e2b013c23040638076018c30d8d2a80c706e41878321048213040a984af02aa4074026806308420894187831d0f81160e112803b03720c3c19082410982054c257831d02aa1c542c1901d009a018c21087c185962a1c347840f1b31160e06185828e2b06e40f987c10e2a1e6c0f68d11081a0f3421b4583992a022c11280290f821c4c38d80a1081e160a53fc40f21d91f5e3eb9017073d00ee19083170076034413445db8bb601440228c2e8bb730ec0218d0c8bb3050465e45839a1a013c0a08cb0807700ec69985d90b0630bc1878321048206e466885bf1152130425781510f821c4c38a84310ebe1e6c69d827704ea0d5c20f81ed081a10dc21c8a1b0bb60f8c264889f89da42823e0c029098212dc25784bd0f8201ec02d8d128f830504658804f1a1a0f1c68845d98ab2160c69981b9007633442df88a9035a1d0c3ea85d9081a310c2c181b9007633442df88a90ab206b43a187d50bb210346d581b9009e050466045839a660c3c1908241037200ec66888a9095e12dc26084bd0f8200a46328c230ab2417439f877714fe160c63480591da9160e2df8c650ab200a482e87490f921cfc0c98013002a363c6408591201a227c638838b0b061bd4317909a8b07160c63a489f98ca064c0098015061e0c74027856518be0b1c2a482b70c5e227c57086f50b0217e4648867915f9363e2bc859f07a631d253fc30f0642090453f910d18d134ce0dc803b19a222a46998c650ab201142df80291b1e4172699c4af098206e40228421061e0c84120803b19a216fc4548d330ab206b46c7c7430faa36ac2ec4d3b84aa09d2699c0451a1a348e2078081150d33466918559191206b43a390171a6601140278c5302823342699cc890052363c20783a2807706e41878321048213040a9814f095e055480e804d084200ec6c78c8919a2103c112899f150e06d4619c0ff15e92b9e2c881ea807712bc260815502a6407421081b9008600a41878321048216fc8548ae71846424463481eb0aee164401d8c8095cf0894699840f0aae447457387d704a2405c1cf910d18660f6469d510d83d616443134d33844a30ec53f8d3303d616446bc8d8700b60f4c2a68ede94ff094453f50a9809a010c0aa8153203a00a4854910d1876445e0a08cb8a21b103c2ab911d0fae438680b83a2a15316fc0218c23212231a40f98c810af200ea848c2510b0a016487081d49bbb016c6a2c07b21b23f0a454c8a9221a3212454c221044a347a0dcc30f0642090426084af037235a46368d45083e342411388a9081a35726a2cc6d1ad20c3c19082410982054c2578155033640746a28027084235542078557006e35646ee8931073e021c3c28c370e32445a6eec3c5078e35940fe8c369a8b054c0aa8ddc837335141878321048242a426084af083e054c0aa81b9044a22a46d5840d0726407469d8d9f004e07b42c580670a6e06b41d8873f077e42420dcc15302aa446c6328223115236ac1c980270a8e14dc29e854310f60ec404381b8a23731d463c815302aa066c80e802718e236ac1e0888d12623a1e04385bb07e937760e1819b0a6a009a454c15302aa22a445580269b5736ac206840918e136ae63c840f1af935161878321048242a40a981551a8a37740138e871b1636ac2c58c850336347c110887b006a14dc88d83b1077e41a40438c4ea2371304257841e9d0f0c3c19082410336347c6428221098212bc1cc8421223622a26eec30f064209048548c85098212bc1c984211b16377488f8d1e9bbb35146d5858b0726362c01b853503863a1c6ee81fd189e0f1c8344e879a8a36ac033858b0726362c1e285511d0e162c3e68e7f1b8542a62608153095e05540ce8027072614d421090a9190a362c6d580372242347c0e181f103e6)) (q (ReplayFast.packedGroup 6 0xa63928079007601540008029006200bc01687810afa12f420c8539197208e4162908b1b2512f60a78155016608e46868cb10f0e114c1fc405580aa448c6cf40558bb212f4389807b00b6015406f8c9c897b00ec260814f096e12bc25e81551ff61d2445487c120b61014059821d04721eac8918d12915301e401d84c1029e12dc25784bd02aa10643c380b307f2114410e82390f56344c692805b0afa153c03d90d91cfd17660248047009622a4389807b00b61762454d0bb0a711e06260814f096e12bc25e81551a2635e420c823901651c9604286f900e622a4638872518d234dc75c8d488e4b021437c8073115231c43c08c790e4a00ac0168c6d18ea322462f87150a9e116c6464c798afe0214029807b0e221ddc8288c7904a241a46ac4c79810a01c409e8cf88f0302140298d65190235046f0802b0f0122a604286f900e231e401588a898f3021437c80730076185c6db8c9118f239446a04c918afa0f4c8344c858aa20e7a1dec3bd1bc931c663883d318f30f346df4c719b4e0f946cf4c5b8092316a632c05100c5318e33f82f098b715b411c81c2989f03740718084988f01ac37c4c3781ce021211ac06b0855018e11a8f9e8077130425b842b0076037c642403b988e313c0318ca9012600ec0388c368077039401d4c4780c632a40498c4698a7095c2c29048989713cc0b94c4780d6038c01d4c4389a20cf435a4c3f87ca154c76f4c3b879a3ae261bc13d19e9309e04280630196309a619c25121f23b52611c66f08fd109e01e855f1846109a617c3c50afa3f0a611cff7073d2c66061842a95eb1b5c35e4ae18c1a0992042c085098212dc0d8c0e10855030603d87131ff643ec1cf4085810a00ec06081b1150f130425b8615085106c60a981551902312c6df8da700560f3402d8ae1150e088468c901d0362361a543cc81189636fc6d38ae1079a13040a9814f095e05545438d190336407420e83f513c22c644988027009a06ec66480ff17292a1e02d83cd00562a1a570c05b079a00ac0a981550816361c80e8d19150f43ec3a048a9827a318a3eec4f31c191e0603d90771da91c96015803118e1028682c80a087d3013416240c18182054c0aa83e9203a171e2e383df07ca35f22e3cc4307ae30ea1f4c0c1010a053c0a883e9184630bc62182211de20f843a18c470ebe09dc1bf81910a3a316a1f4c3e507a6367a060c3e90b8e0fa4060808507d21c942cd84c1096e12bc25e8d131d021e0402c80551b5e34dc64e820b018514e66bc85391a190306015859b0982054c2578155203a10741fa80c10f83448c6bc40c1805603046cf857d1bb903060cd8153029e055420580c112622b0c4f0857d004e06d40268b9501fe32f229fc53f0be5171e0a9815518ea171c2be805b203a31c40188d448e4b00ac89145c798ca31d429cc05b0b8d0fa61f48c530af214e461d8c230182310a38ac0670fb9160e0458e7687d30fa401d45399846021401d815302aa4074617878118a60fa630b8c5a837306e42ca85931a9d06e66fc85971a91050e3e485a2826f170483c4085810a06e40a18d65010a0fa429c819b033a342469785530afe16843e381371ab114e60a18d65010a0fa429c848702a60554013839307e20e4c6aa81431aca02141f48c6d098212bc6ae841d081624c229cc045008601046aa8d090e4a32da1fbc39307ed0fa61f08d5c857b15ec2d04085828635941f48085057a30dc1f28d5c857b01146aa83d71ab902160a18d6507d2160c0148c6d0982053c25782bd008a010c0208d551a1232dc6ae841d1266102c3c28703035e03fc4c5808513c10af60a18d6507d2160c0148d61186e14e415e807a8b0715442a98d5500a2342215ec7130e923fec01491071aaa014415e8d088a73016c6ac43e99ac2050c6b28c6d02a605546ae83e9004e066c0ce8d091a5e00d42a9857f0a72160c2cf87c90e920af60d7845308a232dc15e8d6e8b070f2c6ac45399aba31b46aa843787ae03021f4cd5d0286359463683931aaa24cc3bf879b08160f5c21b4143828600ea1cec64b0d790c8616c88d0826f067469780670b16054c0a8877720c202f41dd8ce308d204dc1699034863b14e42f941b9828e30da0d8c07b073a1c4a0a1c61f1ae900ee0dc803b036235540a18051009e31b46b48d09044e32dc187832104821304257831d083e357420684511ade0b3c15e8af48287013c65b8045028630da0d8c03b18da35a40dc81b1044e0fa46844143828635822acc57108c906c601d81b903620fa6021804d186e050465b41b1895e13041cc8421007631b46b4840f0aae06e4014830f064209040d88c371a12103c2ab81ad0e8e405c1cf83d91ab906c6684814f133e00a40208cb701fe06c4870874680c702d437c403b807606e40318c4f00860c3c190824107d2362c64288a9008233346e184af09821084205871480c700ec0dc83e91b1600a464285591a3e01340314559884e1d1c80b85591d7e370a2acc3d91b850fa6022804f189e018e0a08ccc807706e41f4803b097a12bc022804108bd00ee1f481b90076018c2ac85828bb7022c0504559988e0894187832104821304257841f188610342ed87c1073215641fd47c1875230ea2edcb19079230fa1f4c30f064209040dc803b00c6160c1128029098212bc3e0841f1886103454385db1876) (ReplayFast.packedGroup 6 0xb228a5c5a70d3d452622286690c8a38326f4cf111bd2152280cc36709e640647d65145878a38a28a1c2a305cd446e049911aa2833f348734c4f867a1344627513d90061ada89bc7f9100a1ee2899c61b085944be32982c8a25716ac2a4512789f610a2891c72d18d1377627d8ddca243165c03981eaa23f17d42164c278a02317c61386d2823b13c41b387b9023a406215fc2bf064d446e3848c68a22f1b1c6718808820f0d1c0dd8107058d4436151910b8ce20ba201fc03f0475441e32d86ca9f973f2c625510580de1e0a846c20b040601bc8464723807a1c8a7e5cfcb1f5943fe3388504a1f709ec847c21106ee423a87cc67702520baa6d3c4df1b4d43b630480d8a13713ec1ba867f2135439e279904aa1cb133420686b4a1c3124c2208cb8a1b3138c8a34e4b9e3212021bdc37b0dba3b6a0f2c2a31ffe392c35581e49d97136c76550d589b63f4a869c2f7156942ee83d863ea1530cc4359509b8c121b5284cc64d21231b94692508f8c1a4022840c65b19e941de2f6905d8dca31e280ec5f5203907961518e4b06e21ab40f250518ca60b2a824c5930d01410632d85f50d9540fe0d9828b047d04d636b8671026a1af2776c5ef047d1f0677685fd0f8137766ee84809db7182476d501f8a02444235fc5eb0d7d407605a9110a03733d480ccfcb02e110ee67a843b02e1405e0d082a49dcf129c77350018d5a08541934fff868e06f432882c89fef17d405a82609fe30b7412c4fcf8bea189a7afc6711ca13b7e32282ca9db7140436940d98dba40ba062c0d901893b667e781709d7f16e414581b304053aee26886b49d73134419e8eb902bd38ee06b8e3a9d733fbc7854ea18eae1cba74ec4df1fc13a0e67187369d0301d40f541018202041c013402586ea0a8c2db86dd1bea40bc3388de51dee17f4301850505d20bac01d9079004a04ba73fcfe5070136ae26d8daa9cf30e942114e778692423a739c6531a89394628086d09c7f0c6c18682c89c77034c0134bd197a204645274e0d854e18ea6fcc2c9059601340e148ad915a22c42a44df5854e191481c4df3899a13444f64de988021722152c2a5004d379632886989b0f136c1d28d8708b9368e33e8da29bc3136c20d4ddd897210a26e1c2651b8609a26e4c0491c99370e03987829b7f0a9c19342cf87260fc2121c243059d36ee1938fe9042a15226d7c395085136ae1d2841a9b4f042c0b44da38cf215226cfc6dd2001364e78580f90c7a118a058c0b10f11363e1b9832685c701241714d8b823a13c40b84d878972106a6c1c1b7041535f61458c6c9a130d2468441e58a9235bc0f282e89af306dc2a44d7585463512121c31b048535be33586750a9135a62ff86050a9102fe15180be9acb06cc1054d6189f610ba300c6010c0e15223e9c6a50fa5343626f8d0c8b8f162c2e34539879614e2629c05f18a535762af8e3e84b70f2c12d4d598afa39fa22cc1f308b109761eb825c8b4b0f142d24d098ca6342265cc4df197132a613d8ca89aab13c48854d4f866a37d26a4c28f1c7535161a38e9c9a8300e47394d3b806a3afa69bc05f21a910fe1c8843e85430664150470d83321c3237dc1990df5346619c8d1899eb13cc67a47b986c21ee263cc34b18f131a619e8c6898bf140462f4d3380ce3a0a697c4e51ebd34ae1ee90e69983140c66043b780a20eda692c4e51ffd10960fe84249a470fb475d4d1f80a2406268cc4cf2209344676987870475343662d856d038a042608481689a130a8c8474cf989e61fe44018fcd100a1c2c0b98fad04aa408a67ac3670d8d338e19e84d10e5a3f440af8e791e1533460ed90968f7313bc3dc415b8836108c25c809308ca03e40ad4ccd8cd619d48814cc989f20dd43684cc186ee036c0be4cbd89d6143265cc10b196f194c2304ca983ba181c7f84417851e16e420b4ca5822e144a64ec4e90996143263fc60b0dba3bb263ecc7f18fa130a64ac1291d41323626a851e894740fc0b842dd900a1b2436284a305ba1d9a644c4f1023205c2640c50d0fe71fcc363406586e20192282c50506f61b4263cc64d0d7531d63048eec98e30d1c6f982c898db0d1c0d98df31d3931a6268816098bf184433686cc989f058439988030d69311e247851e984f183c2a4470f8e1e05ca543c3790c161b3a454c66d21fd1f061bd85051dda1b4430190fe882f02a41a681b31fc6082c18d807d01020b1c0809084882b105420b84c28f5f15a409b425f9ff6097a3d5c06f03f21f0a3c0c4db088244ba392c4db07fa39122ecc06d203d171e05e90d31c8d14e60338ed8898300f484c44bd85ae075a1dec06b189d03060608da31b3e0f546bc40c18182360c1e48d7c81830f0c1e08dba80530ef401480c1184d0ef66238c36858b00f42af905c80770074840402980522a1c01d40c1898212dc06f842a8097037c042402980f200ec3928029077e1e1c2e380290e4a00ec1df87871b0e0f646df402980521c940258d87006200ec0a781551b4e016c1628d1904720124059840501810b160258d870abe06e602d80311db5012e01d8153029e05541c9804b08321e1c059821d0472346401782c51a8206740138da700a601cc03a807b194a33c438987110e92418482e90410f5e15746f08de903720ef2162c02f00f2016403d87130e9241742ae8de508a20fe202ac57f0b3d)))) (q (q (q (ReplayFast.packedGroup 6 0x496e28180cf22213d6e21680cf0de2141c92d4f3988b60b1a791cf391eb63c8a92ec0cf24b7037c6d381908807100c059525986720582024c01500264584024525786120baa442c889111a10d444252558f52266a914c3392451479e2f791e6a4a724dc47f893f023a219a928c4eb09da13a453b4e1b9e8a386c1e38f4c9c833904163524f88a20b2a926cfef0f51492e1ac8c88a49301d484a52478e5a31a4049834704820c6c6714fc999c631a418d8fc8a48b13ec2404f49868e48948b08f48a47736fc6b452239e1211fa7a4c347244a31c416581bd247538767a483c71ea115d632881bd0ae937a62a482151bd138669108e23244638da70bce1d1c2e0f1470c520da41a11928f9c4b9095611823f9d1f310151d2e3f9850e8377189c3a586050bfe06ea921cec30f61490627587a0a47f100c215523d86260c2416441e983d207ac1b981250a5548ee1538d68a47301643f6523789d60d6c8234885910a48c444e52258336489291ac4e50d8148ce24e83f8a4630d6c3e9522f896a12fc214522d8992131c568522b89f636ba914c33d1629369e1a48da69c9f0a9c7274d8f82a2363a913c691059548869108f7d078e3e4a912c19f0479488e1e28e2aa4430f4c1ef8f66a43f1ea451941cd8662073290ec56d0be5486e2b18567059148660888480a42f0d6c7ec51ef894e47ba640c4eb190114fe299853ea42b0d2480b82cb0592066c080521389c6106a908c1ef08fd483e0cd819d040d08060cd8200a41b3b4c166520b8b96189a904c3b10026152239acd8b12350c76298831c82df13b439a816ea40f132426584c713dd48161a382ca9b770d1c6dd5203819e0642100c19d040148063968d18a3ff3e247d183d31c61445688a8428934b0cbc1968331134947f6276873502e147ee1f8856b0be547e626484c714dd47de26490a8a3eb13242638bea854b3fa41528326a3e71dbc28751f189da143a79cc255049e3ce27adc2571eb502c62f780b0a3df12ac2144fd986623f6485451ed891a2d928f5c4ed06b21c3a8f4c363113d42862768359214146463219190a3cf0ff405690289fcb34647f29176a36b13748da51e586b60d6453d51c386c632220e0c345071106fe1db81c1037e108a75dc4dd0c8e1af22dac5b5238518e619e872d1fa231a475d80930c713fae7f586b4a3c715842b48698a30f07841044bd1a30e2f428f0c1db0e2e0192154c56d038d086e00f82a90435477e0d08023003604bc178410989ba1172057c4df069a02bc084518186c246028eec677025d476e1a28304a3b3095c79251d7829e1c928eac2a919a1474e2c285890d89474619886b4a39719a48e551cf8cd2111423f51cd8cd219cc78851cb8ce6440a8e4c47b0d01471e1af836717b1471610783330ec1470e298856d22d544ae0fc869ea0370dc40ed836709e6334480d82e88c2316cc895460f86ea1404308860f0da942fe33790be8c73172c11f46118a0215246d186110da90abe31c8447055d38462538e108893112431d50d786ee036c86b51af8bea1b0a8c0c4ef23013f6e7ed8f0b01f246ba1cec19b033a080a182c4dd073907261828299039147063788388a17f124c85f51bf86aa0d6c5ec4649915213843244fd584063f5410451bd89e230728ddc5f504d909f61b5827c8c9317c432486b8a37313842f59146a36f0c2c17551b58c961ae28d9c6d918e946b68d68064a3631b8436851af8c7a3f4a7afc3751ebd46b618d8cd09ca30dd433886e11ca146ae306902ca3531b7487f4f1781263c5a7eac0431fa9072617481c904b1469e31e8698a34b159c0e251a385564686321900ea33f172c211519da00612e4827519b875a15d28ccc4d11a9d3fb619e84d10e5a3f447f64d8b86be362a7f6cc691fda1ad28cbc72d02bd115e0288456a32b0a0c1b58388a32720043848d4ea323193c2a4513d89a20cf489e8c68a31f41cc68c518d8aa606ba8c5c2cb009a0b2235dd16d0d754626279836702e1312e1b38c4a8843136c21084b908c9434e8698abc9c9713ec725518381b6460a8c3c11b022e29ca8c2c5f5016a099a8c1c60d04cd400e1d29002a2a7169c8a94ed182163b42705cfad06ce13cc70541c3858e45cc0e151818cc61b2a8bfc4ef0d9145f6220849122a3136c1d2845c841b20148a886a506be05347e6880518960b7c05a8767041a09a28bdc1250242009a16fc36109e633d416f81709b7f1aac6df4049808e01241664af58696193457a4d258c9a1b5c69251798882119423084910f0d1cc63989177865a0e0287cc37321f145d63298e769da345cc76882c6887713cc1b38fcd100a10ea7c3c3751f0d45ce1638571059545c61b982e89b1f0a8c6c74d79821639dc16682a71af145be39d8306a2db0b242b68df8a083410434c516b8406082c037900c9d433a841164ff186ca1d647f851698126172c8144f178b961e220e6c35b0701072e0e681cb1e2d3f4e2498fd2a2cf19c417551658b6e1a828b1c5b91c993f667ec8380a2c319443228d68a2bf1c24405515d86de1b8c1c4515b8b7218b2114cea1045144f6399913ca2b30d8c1b28a7aa2ab0dbc8aa5157897612b422f51558dc63b6a8a9c5970d31128e27884a2837700ec806403f868e06ec01f514389e60d9c15182e92286406e32d8111203545462fa8faca29f0cf47ed514d8c7a) (ReplayFast.packedGroup 6 0xb463e790ee83f7103c1cf40578dee07ec02b82d103a21bdc02b82d11206148c2d149038f8e1ddc8778ce08a470f9409e8cec85a307ec7898c4d186a30b416887770f8e1d443d382d90afe3c4c2ce85230aa2153c3328c3d18ae11bc2288c4883a304f467940578dee07ec18f831905ce3c4c4818ed500ae39b47da81d118570f4c1ef8d7a83a33c4c6158c4080af015c6178d95189a30d461e82d703a1365609e8c2f8d561aa46798cff19d23394757868108d20eec8648c2e92073c4c4818c3519c304f467049039e26240c2c98c59027a33fa481c5771e26015c37b81fb0b32365416b8c2d19e633a41e990cb120543c68309134a0e7114c6654c2b9e26313461683c5027230f42298c2a9b2b15dc89d87770f8e07ec6ca85771e2636a483991311b721a0c6d9507398820f9c78f8da49b2b15dc89d87770f8e07ec78989031b2a04f47d0cc4d079631126cacf130b4604f46264903985a33cc1e991311a061a0c67d46f79e2608242d786f691ff36741e38c5c8def066c18f831905ce3c4c10485671f421ab435584b509763b542a4848520e61a4c34a85bd11fe43c48828db912060f1c6728d9508e61bda481cc2d05b211cc481510598b236d41e38d96a1e330d469c83c71a6941ce7da85bd11ff12d425d8485063e0c6417386a911fe24dc49f8d518cc6354416b8cfe9f6b3ed46248da5078e36127dacfb5187a0f446bd4fb587860f746204fa18d5a1aac25a86a90b1e1a042a4868d21e13e567ca83cb07ae35ea7cacda1078a35fa7aecf5d078a0f3c6c24f5d9b4a0f6c6bd4f3b9e760f3c1e58dbc9e7736941f08da09e3f1a2c6dc4f13897e12d40d84f039a7a019c6d04ed58d5a1aac0cd83930ae61522763c7d9226237c2757c57d0afe34e2736cda91b120f1c6264e398aa2153c6ca42c58b1634dc3de82c49c131bc48ca47e588d6161c33247db878210242ab83b900020e7a3adc5ef0c511d3e1ac84ed208d1d1e1a584d71e3d1c7e1b791b08c5f0ff43f245fb80da438a1d8c5b90761161601a82210bb6119c38f85210e8e38f2233cd370bb61c743a743b18d121a341d88467009e01142c28e39028a38222c2c14702823aba233c3b10d0a1a3434484670c5d1096736842483ab09542c281d50fb617ea317c62f1c4e38e41ea8e348c5f18bc1f183dd1ef518be7c183d91f510ec6344868d076218bc7ca86890d1a0ec431781470d1238ba317c62f07920f4471a462f9c720f347d443b18d1a1a241d88e6d0c5d09ce03382511daa1d6c1394e6da0e60f2483d47898156108a317c3b10d1a1a24212cf6f1f2a0f5483d43b18b620efc1d8878901ce479c34486851f4216c42c783b10726109478182b90aba399401a84db1d9e1d143f1863f0c5e022400d803b22060ffc20f4e439102220c179887e8f13039c1df85b10762136c3c48621228d1e26344868d0b1e16c41df83b11d8e39b41c98f5d1c863cec03387890c2a17bc7da8425186608847894789877e16c43c483b09c87067403791051c8619ac66686010c513b1e1df83c905de1a24763516184660eda891c05900f544760268462a0fb162c83e47d7881e00dc3eb911ca1a30f541e48f6ea0f73dec1e18f909d8f04fc76350739f060f047d45053a0f606ba73fce7f1f89405e80b86770ce2301a80bcbc10cde2f1a7dbc35b09de3edc0e64fb38e5a453a3f9c4eb0fe61e827adc4d308b93d2625c84ab08b93ade258851e9c3b0cfc91e83888e9713ac3a54e0d89b611720f5c06f03d537ce08b835f23f9090e1a381b30485360e3d9872d1fa231a46218093233d33e68a7907302e131c66a7907319112b0627583310a1e1ec43d988051fa21e84359865b0c7a1a72324c6e91f65178e2f586548a0b1b5c8da85050bc61922442c3450dda1afa360c6e923b5195637291b48be3178c75b44498be219543604403866a057a1fbc07315cd05d61b3817487430d9464042dd9c3a0f7c1e98f42855b03a46d34231865e48a20f4c4c91be505e619a90d082c70ab4224415580ce0e82082c36105b9023e2d7905280ef0d845a24049809212dc024907700920a3c201861b1aca0d1c30b92250bfe181430685070de2023c082801d019645846388191037a08c40a881e90a9236fc0bc8076820b012414786f10a0e023c0569207014a029c04986dd0806186c6b286170bea0554243810507ee2212082c28f068e489477f81051e91055636e83470c2e489430685f502aa227456090171ffe058c17b8ab88807012420184b78152369a201c049051e1bc4283808f02cb037c216408fa40603b2024cf5b0c2e41747ad861d0c360124104808f02ca3424067850703771bc40c84163854617fc8b08d6f1ad21124013408f9eb6186c024861d1b06023c1a480ed02c6082478c81bb19710e0e1ab8cf88377187430d86170d221a2c1658e0d054606ea047cf5b0c3a03b4024861b041606d46c1920f0a0e023c201415589d64834286835b06ca1ecc5ad91231359023e306808f0c2e0cfc1c1815501661fd485190c5096e48ea0aac02102aa48ea024c0491eb6186c91940498de2141c92e8048a41b13ac921850c80933d6c28386dd0de2187407680490bea1fd478c84030692058c0558ed1034248b444291612419100e0c885032146100c215511589f64452931c35b06ae0d545a85261891a2f8a92fc0ab1b4d)) (q (ReplayFast.packedGroup 6 0x15620e2c057073636242a6857d0472167c3e3877701f21aac35483f1038a14c41f78d970ae234d481a8497209915c61dc813919c90fbe02b839b1b1215342be82390b3e1f1c20c802d097e12d435386a90a4248bc58c8d34838b0e6c1fa804307e2015c6c4854d0afa08e42cf87c70b96106401683110d4e1aa418f81c507de365c91785211a6a3a24913862c8a4341843bb838d032a40d483e865f0cc61bd456f85cd15a50fbe02b839b1b1215346bf86ad0d56066c1f785490b2e164c69a85391b210fbe1cd83f100ae35fc2e58419005a22342068c7305c61a2c316439b847200b40cd85670b6e1ab435588890a9206e62c6922e80af015c07c915700ae03e425684bb08ca12d425f842903361aac01682390ae212744448d6880c741e49174057883208e401684ad09760e6c777845d00ae06e4205806283f7038c21541b980ae00b41cd8eef097612b422e8419047207ec01681b904720fbc62d8c830afa40542d143ef9bbe15f429041b9805a3bbc2c183ef0b4a06e462d855b1be10fbe11c802d096a0c64354831f09760fbc73a8acb21c61a34242806b05d62b140be8aaf1e02198c67f41b9847200b42d28c5b037231422c1c239005a07ee204806280af00b41cd8eef097612b422e84190472372c2ad80571b82159c37b8dc500c6103c63d82e31abe1c040dc8c4480c7127456140578736015c6e2857d005a3bbc6e5855b0472167c3e48ffb21d607ec2c18c4480af00b47778dcb0472018c622805721e51c061378063005a3bbc026823906460c443808dc11c9a039c12047019b8a372c2ad857d1d8e1f247fd81fb0b07039c63d41fb806e07ea031c02d009a316c0318c7b1abe160c6e386171ba1160e11c858301c2328237bc61f1ba11a261298dee8b4b08e46128c87006218547528c8a8b471694641439b998612b425d846522ae1a4c665857d073610dc630439b8aa208e40168c5b199e10241cd87d88b0f16dc1674521a02a169220dd0610d5a1aac44485490b2e3f5c69a42db8cb612d418c831f097633cc24282eb08e60b6c5594419805a12fc256841d18b6106a11cc2390b0e3ed429086950831161e2c3823908a6168c6208da107c636922d1c5a3188a0f2462445a3879a0f446de45878a4208e401684ad0976161c22b90fd1f69161e188831f20a114862908239189a1a246d44579985631041e28c3c8a4308e4225d067188a0f4c6d04239847201ac25a84bf0855068e0d18ed285a336a46c483c11b8108e61df802d089507ce0f982391b4a0f046de423987aa0f0c6d041f39af635fc1e48d84834700b425f84ad18ca458420f4143805a0c4422b831f05a101561ec8dc0805b050c016805503e63c4c6208da907ca36820a1c143005a36820a1c143005a08e40a381411b4a115465f41438286172c0d18239005a01540f98da91d8e1f247fd81470282369465f84531af600c482a4143847200b40a18147028236942298cbe828714840d18239028615b46c680571d8d050e29081a3047200b435686a71b6635ec8988031086e1f2463b8ffb20b610140a18dac8a4300b402a81f31b51068e016805503e636a402a802d047215dc76a81a31af615ec2bc85211b62185c6dc4521813e37c42d187c91ff634ac09e8dd5077233da0d1cd7b0a4200c420481a2847300b47898c40805b3c4c0168587187a08e462243b988f61f1211cc05503e63c4c0168c4d0aa20ee42be8d59086e1f243e38c251ff641843ed82390ada314211cc57d0d5a1a9c89a87db0002314464282390f9d161e02a86ad097e1aac25a83930ae641e421443b980aa07cc789802d1f410b46229924e805b01540f982d10d1201540f982d100b60ee42c3878f0e321bdc0168ccb0b5f114c2d7458787723b542bb9100877301540f982d100b6362401886f70e224184389805b0772161c3808dea8e27016c168805503e6362401886f70e2241843898ffb1ba634ac8108de71bd61a0c6f646f780aa07cc37b47cf880a17ca3e2c6ab0d52165c172868080af1f247fd805687d331141f08c48828708e42f9405580aa16e46a181430f8a37ac8778753216e01641f48d8900621bda1f4c5b900aa050c78982090f8a3b542cc828b0c3a1a641f485228f8b051c6e987018d1637b237bcda91e2601ec73683d1028241cc6e94689879a37022d7c1471ba5148e0a08cca883323fc6dc414380aa3c4c62685af1daa30f40a18c590d1231720a1cc41186a0b6468d8c410782311202acf1300aa050c61a8c3d1e2631042a8857f1e26019c1e287c518b210648988c570d06317220cc3c500ce432a0a1c14305a30f4c2d183d300b6432a0a1c0551af60f7c02b8ffb0285015e2a883df21d5015616886f70f9e1c0402b87f701e6148c20c80550a9e05560a38dd680ab0f4c02a87cd028e42dc0aa8eeb00e2328a380c45b0fed1066789859b04121c0476a86a70a9a153c6478df10466106418e470185a21bdc3e7852307a61c0402a47f7828e050466347cf85a21bdc1e9805b0f9e1fdc2288d4c8fef3b542bb908a8f9f1bdc16884511daa15dc22983d30f9e050466a47cf8e0244c237bc2d11e26166c1048c350dee1144188831f08a60b2c1458d1e8def3c4c62483cf0fed0b467898c411e26166c10482d10c4736b43118db88a47051c69f42d18a9a3b542bb8d3905a236d478f81471b49) (ReplayFast.packedGroup 6 0x37447f041b189b610720bbc177093a06c211ac2a319c506c611a84a7036108d61c9839704690e7e31e8eb8836305dc1ca839303610e6e3968fd118d2103c62142dd8b96491a0d8c1b107e509de1c98e8683470e5428181a28187251c26d80c284bb145c28d8fe083730cf43968fd121ca31a20bbc1b9127205dc268839704ba09dc28784e709d213ac49b8c23127d09de0bb83930f661cb47e88d93229d097612e833d07261cb47e88c691886024c87285cb084624c212ec73702ee0e4c1cb825d046b08d422e425da3de1fd430480b5019e24fc625886684a7102c2048c4e84873fbc62142398c1210a20dcc17707260e5c26981b9046b117c119c63d01f23ae20dcc393072e3d6a0bbc1770466134c0dc8737031e061c488924b10cd07ee35484f91fc106e61c983970e5a3f448a78f0b01f218f42324177890e05dc49881b909a207ea119c48702ee24c40dc84d1126e123c0fdc9390a1a1ecc3968fd1229e31a468c8f0b188603e404988a50c7a172c6a788d7048622220dcc39509ce07ec49b848f127213b40dc41fb89ce0e5427881b990ce068e067842a82ef05dc27380c309aa24e42768867019e428a0bbc4d10726030c26a89391b061432061c3950726431420e809f8b9602760498c4e80f3122c49b406387260f8c1e88f6480b303ac0738e6703da08847aa40578aba00f4829912c80a30b7470b4031844200d420681ad20b2176a016c40b084d001e00380571b7a00c476a84b506320c7c25d802d1b82163c2c8847f05d204fc0a28ced028e330c2ec8c44805b001c02b8dbd005a014477781451985014600380311daa15dc11c8dcb2262001c11c80311daa00b422b82b100ae36f46e5854f00a2371c188831f0596166c3e487c7210e418431f86311b9a165c6d08d3d1e0604fc0eb871520fa33b41698d5f08d217641fc81a280a316542c98da11e06018c6e6402b8ce611fa003c031005a014425f84b5000e01641f5802a80b300c476a80590b2648ba02cc0590b3600c4016902708ad018e31890db211218fa02cc007006201641f6802d00f2377c6328d6707d6374c6d48ed50ae60e4c11c86ad0d5602740318d42813b444c1298deb0b26378a02cc031000e00b402884bf096a00ae11a8088800f027c62080c3013e01e40168031076e087476a8573072608e435686ab00b2164483c8dad1b52356c6d88c5b18ee40cc3cb802b0f921f2c3e682550e361d7c85b8c9f04ee01ec09e837f028e001c6748db91b4a027428e81770287055c0c840598186027c0168031076e087476a81431b52356c69c858d00b230cc6d841438186027c03c80311daa15dc11c802d1b5a316c63b8d5b1a7200ac2ac80590fda09446da85931b61030e04f80790c45027e03c80311daa00b404f81a322c231946288c87018630ec6f740c38b1a48ca04fc6ad00620e4c355857300c601e40188ed5005a027c0dc80c31ad6359c62d858d18de30ec6b640c3847200c476a809f037201e42bb802d018616342c98ddf18b6050c83440c3818601e4018802d076e08e41298def1bc616dc2f78ed2837306e4626409f8472027c0fd8c39186a094c62a41fb80f200b411c805b0186392403d802b03f6316c3448d6a83f731bc1298c8a818701e40168d471a96316c61d8c6a813f166c03c80311daa00b411c85930186016c04f8d4718b6050c77e409f8062016c76a859300f2027c02d823903f6448a04fc59b047200b40a18c5b0fda027a0fdc2392271050e11c802b0285030e0188ed50b2608e461a8c5900ce1fb203cc0311daa15dc11c84bf096a01e41cd80c3189a153462084290b2a1bfc61a40c3805a00c41db85cb06460c440618241097e12d406e842a818700c476a81b90062068c25f84b5093a07ec1fc40798b9600c476a807900ae030c0d185a907f1050e6418c6b2472324a061c0311daa06e4018857307261aac0cd8d690c4d015e0a18031818601e4290841900ae08e40168d7b00620fd41198dad18b642f463b423380ae35ec0188521018601e41fa8419047200b42048ac28063030c02b8d7b006201e4290841904721ab4355819b0ace08cc6d6855708120e7c3bf87d504ba08748878db10b1a15244988db90d2a0fca12ec0571af614841198dad0812030c01882390aae0e7c3bd87770ace00b435686ab0336393400a85490b1e16446da90ef1a71030e02b80c3245e186c6dc423380ae187c6dc40c380ae3104075852100ae35ec6d482331b5a08e40168d5b018631dc21b8d3904ba037464f4437a45e00b40e240c38aa21f5c53f84371b62030c64f423380ae35ec2908419047200b462d823318ee087401b840b12661dfc7fd871d0f92176c64f8437018643d46d844379d5e10da2b8d0e308c9156602c8ea88a43015c6d042338d5a1a9c90e41c5897e12d458c4057847200b402b81c519763bbc1cd8d890afa38e41198c730b3e1f1c830841b01be326a20dc061226908ce02b82331aae36741f7c61d245d08ce049839b005a015c0e28cbb009a08e4119821d044a3e7c6c6423384de0c8c1888d9d046648bc5428617048108ce24e83f0838b015c0e28d8d245e185c6ce41c581f2015c6bf8419047200b435686ab0d4e1aa40cd85cb073636242be854d0b3e1f1c0e2888915922b0c2eb840d150a31cc119862707de106c83c8d970a4234d21f7c4ad0976))) (q (q (ReplayFast.packedGroup 6 0x140474e40c18182204a2b3c4c9098e24a40ff891682ef0e4c01b81771221156e186915c8ab31324263894c818303044394545872a08e628082388a37132c263883689b317b469744258bd634ba028c051084a21042a2892305f21b9488488ea884f0d3c737442589b2014488486e500a107fe27081fe80a322542ac8923084e23ac14a85b90ab624e402889610a361092028c3931aca014410488b104e223240ed82f7120d156e1c9808707e9109e2ac8426883b0e541c984df015610722acc545031221022a6c2a3081d151606086c112c1148607583888a37039c6d3451789c602ac0b444d991d60be40c4892288cf0d440b4445f867e10de3298ef2884b00cc420440f8c9a0d2c16543df85460dd48b343dd9ef6103c73543db86d20b9a1eac5b70c590efe7fc851087470d94906405f8142126402f439b86b632021cbc37522190b16088851282db134c0b641ff872a0e4c7dc416d82da13dc061861b0a3d07f6060884c83f7254c3d488ba82db0e4c1f8803702da063c488416d806e0e5427b80c3085617d405a816d029e13640c181fb10ce24fc1ac8fca82db00dc1ca84f7085620c419780b509ee00dc1c98397030e037c433901106b224c426781fd0e563f34925816d243224da0fec15f01f207fa02fc93d018220c202bc0c1125100f61b59064806f015c01b81fd007a15cc02f4057807a00dc1df801d002a0f0c1ea8057011107fe1c983971d5907f61c9842480bf0e4c02f8f6907c23d9202fc3cf07923dca02cc4f50a3d00f61c9803707b6016416281f9007a3cac0fe839b03fe0e8c2a68f82807b0e4c02c83db006e0b140fe839b03f20f0401e8f3500ce10941d8868f1f4e3e9402f908280b300dc1c98f6707b6016479781f907b901661c98f6707be3be41ed80371f120f5c7c981ff1e9e039c02c840b1cc10f7e1c98f6707b600dc0fe83dd9f260f5c7c443db806e0efc00e801501110e8e7aa83c11e8d0e6e1c98ee303d90b161628f71078a3e8a162c3cb07823df212ed0bb1d9d094e91083d107ce0f747b441f387860f3c71241098c9604220ddc33f22b900de01b81ba83ab140438f410987260e5c08441bb872606ec7118e2b078238c20ddc39303760f341ec8f6683770e4c7b883c71f1105de2db83f0818713dc6d740c182ee00cc050c0a1072a0e5c06083eb0a3a145428c83c11b6e36e426140c1872606ec06080c283770e4c0f940c38726097421240a1872a0e4c1cb8063084a146c28b81f30182130a031c3930a3a145428c8d9d1b323f8202fc7bd1d9d00ce1c985210066018c0bb805707aa00dc1f08f6903fe3d0c0fc8f27090e109430d861f1eda3dac2df805f01c23a3a02bc03707263d941ed8f8b03fa07b41c98f6507b63e2c24384250d1e0ec47c68f8f057218c402b406382ee00dc1c98487084a0f241e183cf1ee607e479480670d1e0ec47bb8f790c62420c16c87510f4e1f9201bc0630726159a019c52102ee06ec01983d904a60f041eb80c3006e156202fc05f03a900de1eb83c101ce03841ef80a103fa07c474a8e631f3a3cc40458c53006e3e6416282250c2e3e5a162c4670b121a2c7cd40a187820f5c1ef80e101ce0e6c01e855f058a07e405042c587820f5c1cd83df058a0e8a1efc0eb1ea61a547a843a39e661a54798439b9dca3bea162c3c10589028674a8e63011608840508e3c858b03ac07080e704061a5474b85851cc9030e0dd817700660f5c1e0825307b214841c98e2b1f2607f40fc81ff1dc63cbc7a7805981ce038473085851d2500ce0dd852102ee00cc0618f89078e0f147188fa303fa07e40ff81ed1e6a3d540708059058a3a62061c1770726030c073828920d60e6c1e386951c690e6e34a8f9085130f7c8a240c38a4205dc2a0853b0a6a151406182890e66200c62187a90b96103c4568e5f05160f1c1e2823f1c0607f473442898186148426885410a7614d42a2914f1a3203e445682891a9e117c475403382ee0e4c28887b30e5a3f441cd914f18d23c2c62180330126156c2e5842307461e1438181ad03da466446f81b31156089414a8f4d1c360f140fe8f5683770e4c0dd8f7b1eca3dc40bb843701ce160a21bc39303763dec7b28f7102ee10dc2c1ce2107a61a547b94437872606ec7bd80e10eaa0e4c0dd80eb1e8a038472c8f7b0a423dd411284370a221ecc3968fd11e1618f48a780f90726163221bc4370b0516361cb87f508c9160e2a0853b0a6a1514456903f11d506ee2c1839303763dba2c1c52102ee0e4c1e683cb0376389c7c280e703f207fc0708e5d1e5a3d2c748858b1a2d06ee0ab81a3037515ce07091328a9b019c1c9868f07623dfc7c0855d21061d343a48e3d01ce396a290c177077e007400a808902ee0e4c2a685210acf155c70f83c91c41155e1ea83c31c5114861c985571c62388471a8e29078a14822abc55707820f5c71585599c5e1a5471645578726389c7118e1f07961a54712454d82ee0e4c44a854d0f66018c28883d9079a0f947b78f670d2a3da2031c3dd00c515361c9872d1fa215346348c430126172c211888c8a9b05dc1c981b90736018c7bd8f6507a63dc4290c69520d5117e1a381b31fc60c6c16342438486453a21bc6f1084f0be44914419a49a3462204c4e70a1d0b767e882dd18850fce0cb81990ec10fb619f8e0887d7147428a85191b9e) (ReplayFast.packedGroup 6 0xec423f85971e120b942a481f90d4215a42b78ded1bee08f46ce82231aba2c041798b0c8763376c6dc8393072a1f14700846b22562b121cacddb027e340a1c9c015033a1ab435583cf078637b46ce85910aca15220ebc0eb1aee376c0eb87530f1a36e47eb83c91ba109de0038a93168e0ec484641d79b72162c69b80e11959019e0038d2d0aa61aac3548db900ce14e46fd859303ae12f416991c91a05068e18c831f0cb60ba482f410986360c3416340a38146043a042c0150ada04da03cc011215d01463728698806f0a8c21d403386b613ac26485a4803b40c43d940158066014401b81090066014401b81a3003a064426f8351002a10b406f816908aa424201bc1a3003a141c01b8573032100de0428487006e161c1c98078810b188c283801d0322021420e80b501a2037c2ac8da70a1a1ec47e6827710c60be442d4393802a48aa167c377201109f685090a504aa483213bcc4b02e60d8c467427386d23ad20fdce8d23b23d82042c01508590086054823a803b02141a086f1051a3a8c01980510a8a0dfc00a839507261d6c0c282770c46030c00e8429085a13ec05a9253086a43440108868803b007429d808506821bc41468ea303f6403410e837f002a3e447ac8fb104e63cda0ffc5b90c5507ee04283411d46005429d836b042209f46e141d98db63c320b6c3671911059637885b70d3d02860688266810b021400a839301420762061c5b70c55028600a8164810b00542a08535072a028421491ef085a068c28080b5010a030c2f9861f068a062435e8693006e2294498893f10ce20c48c78c4a8187005414b86f10c51021614b80848043143444f87b106ce3f3401040a1802a10b405a83950852140c28084e7224e161c243803300a2062428d850d0f621ecc7e6872d0042312c43488131a322142042c0150a8214d431586270dda17ca031c7050d69017e191869480af0f2c1f28e1e80670054061402190ee35544ae4015806601440c58015006601440ff805f02d9005600a80330dfd00560108057106e134400a894c80af008426684cf002a211a010c6090042018c431892f0066014441580850e023acc02b4085806601443958fcd189602d40424021804207ea042c39520e9018e019818700a100863048062802b00cc028816d0a2a146428e801d002a00843538eb31fc202cc18780850c323ff2031c03300a2061c0b685f50142018c24c893f126220c4433840b065e3eb48af816083fb1a3431641fb806601441f5816c82ef0d4437283048183052c183403383fa07ec01985f502ee156406082cf02fe48c43e9836710c50b3e0c480c18bea07ec0fe803302ee156416787d306ce0614060417782ee0b3c0bb80330a3607f40fd85f50fa60d9c1b281850e250b3e019851b03fa07ec27582cf0a1d05de0198189078a09dc1e3848702ed0f1e0fe81fb09d60b3c28543c583fa07ec2fa84eb06b61b24405876f0a22121c08442778a3606242b341fd834607ec01985f503fa09dc4988869006e3eb41b384871016483439d84c509f6176213bc1fd0c1a07ec27585f5098e10d44338e131f5a483440584870e7605cc0b880b50222392c03c41fd83f600cc2fa860d04ee21a442984c706ca07f4906427783f613ac01985f5072a3eb41b3880b0e7605cc05a842b09f607f490684c70bb107f6243858683f707ec2a2803312a6131c30681a3119e21dc1b185b7034621dc1ca839307e2121c44f91fd016a046421584fb12b907ee2a2893f0066254c21a81fb125e09dc376818903f909de13b8393078a039c30a83dc84ef0e4c2c6861b1ef63e441e38e3483f7151401989530e36186c30b8277127e1c7c01b84350b1a121c28880e70f663f440fd903f05f223da0fdc1fb0dca25a213bc54504ed1c7e00e8015127e10d4044858c8e37151401989530e3610d449f827784ee227238dc60d0e363d647c883931ef615140198953098e233c44e8277034624fc43b907b078a0f1c8508e35049e07e479b471b8e3e15140198953098e143c3d98fd10e5a186438d828b11391c7e2a284ed034621da38dc95303f622ec4b48d191fea2132167c5f50f6220141674715867e3a8a2c4c2231ca50efe1b087d283630efc0bc4033806610141ca83930362162490986171ef63e447d583c50afa15447e18e7b0f8e000487841b183fe00cc2a285f5072a0e4c0fe84eb0e2a132c3e9850f05f61ecc3968161012606c238ac54503fa13ac01985f5072a0e4c42384c90fa6143c17d87b31fa21ad42e58de080670e541c980331bc11c4605a8e0a8067068c01985ef0b9607fc2a285f5083a1c42389c60d10a51c4642688471032204c264833b0e073fac7d642cf8d920d6c1b2860d118100ce0d184cb0c2a185c0ff85450bea0e4c019896910e60d9c906848721a20b3c49e40338a0e00ca025c0e500951c0641588a31a32245a37fc18f00a11bde36081908d2b001c11e468f86ce48321e2c3931ef63e441e28faa82bb03e4049815c8af315e473644c5898a1a9c2ac4689a16a346232fc339044a05820fec1fd12d1188e27584ed10ed0f761ee8fae8bb332244a145a982823a7a2d2c3312089168e19f8388898b131428d814f1fc116361c9858d20d60f142cfc3d31c4116361c98f6505123e2a2c4c39507261854909458586fe06422c1c48b023247f22b9c14f0d52)) (q (ReplayFast.packedGroup 6 0x1f243a49057198e116c1648dd703463b3c55081ab005e00d46248c7d03ea1e1c6b182231ba901c602e802d011636140038d150aa601c46d2408b80ba0114016803b0116154c0478d7b0afa42743e487c70e92418482b80bd028e32ec6728c3d0bf607d46ab8ef101ce31ca047c17b0aa6023c6d9825f0f920af43418db4811f154c038c0712139022e00a819d000e12fc25a84ad0976343c68985510afa07b46ac825b048a1f1c6338cb320c2011c05e841b19ba325c04680f480bb3cec0164045805a01140f3802d0b36001c022820706220c7c02e82c91542023c15c808b1861023e0aa8c5680bb00b42cd8007008a081c01d8319063e1a0c1748aaf0de20bdc55d404581d6001c016859b04060c4418f81d100ba01b42fd82c7011201147ae8abb05f22a8202ec1d1000e00b42cd820300760c4418c831f05ce017455781a915761a0c16482f31541017601d81d10dde0c6418f82e7000e00b42cd820300760c4435386a91eba075c047857f03be196c34182c903ee16743e3877700ba074c0488aab15522a7c5538361099232041f08ac083a7001c16b8cdc80bb001c18f831105922a745418aad03a609c402e41df9eba166c0038311096a0c7c25d84830d3a116c16381df05b22a7455a8ab30912345415b8cc683bf37641f08dcc83a31bc401d41a98d522b2c18c831f05ce2abc25a84bb09063544562409183460f8404841a38572375a077c2b91b65022e0a38d14805b022c01640918572372a045c03b0c3648ba033c0150402184202ec0071a160ae46b8405b800e016c69382bb1965016e15c87fa80ab001c0338d0b18de089c6b54031800e34a415b8cd6805b00ec0038311063e0b4402a805b040600b401882c701ce332c0038d1d1ace0c8c25f8311096a12b435386a90976320c11d90130442350457d8afd132e1d140a2813909a21f8c6e98cf30a3a0ee457c8deb09d614343d98fd11e1615747534031805a0154003805b040601bc1ce8d67002a01040038d1d03260c8c25f80e101ce329c0488c831b8200c40458027006a08846ef80ef01e606a4679873f0e86017438e86f30bb60e2c202844d1b1100b602a8d6703f236240ef80071a3a039c641802d1b81016e02a80071a3a07446c4805b03462a8415c82b71bce332c02085fb19e6022403782771a85068e0e88d8900b601540038311063e0b241638041011201bc0d141d1800e0c4418f81f91c8207420fcc0071a3a0ae415b8de708b6332a02dc39903bd01560038d1d06220c7c626820b00b60b246f382b9154201540e8cd67000e34740478a81044608840fc405b800e3474626802f0416359c6d4839300b6068c1908d890abe05043a08ccb190607446f5872305b5074678481d08347350c0d186831bd50e4e6268da90af20f442288dd280ab01546c442d181d6313416881d08643116c6658691028a374a168cc4d05a216bc29142d1989a36a402d80071a3a36242bc855f0282332c168872319050b460038d1d1b8234ec3be8ee084ef36a422a8dd30786171a0fccc830f0e377a0fbc0070aa6153c69341e787d20f941f38dbc83bf3e5416841d79a7a0f8469f4067800e075c0338d2083af088c1108c86811f001c191831104761e1c02f407189821f22033c22518cd00ee0338c5d007637b46dc80071a5a154c0eb403b80ce317401d81471bb500ee01d868d1c0100ee00a80710076001c696806718ba00bc356831f09761a4c6ff8ecf0e7e1ddc8778d53033a1644047878280e336e400a8071033a019c0038d2d0d5a0c8c3558311063e077c6f685910a9207e42b185650ac2486c0fb8dff11fe37dc6bb823d0572088c57941df800e34b42a9806718ba075e1e9802f213a051c0a087c91bb633643a48ecf08aa37fa038c2d3000e34b40338c5d005e0c6418f8d5303be0ba201dc0071a5a019c62e802f00e20b4c0eb803b1aa6077e6dc90350e9a1d2476781471bfe376c3428395231a37b201dc071000e34b40338c5d005e1ab435581df03ce36e401d81f9192237b20fcc0071a5a019c188831f0ac6159490d8dff11fe0ae455041d786320c7c174807505d501c60338c5d00e201d40fc40719b72354c2c581d71c02001c696806718ba00bc35586a9028e376c3438dff1d9e1cfc3bb8d331c8e340c038847b195a1a0412b85931bf5075e6a98053000e34b40338c5d005e0b64841874d0ea61d243c68ecf1bfe36e40eb8d1a83f304f468141d798ba408447f84511bb5019e19184b506320c7c25d80eb1aee019c035806f00da32b41318d531b72340c173824f05ae09dc700848508e62d2a033c319095a0c7c25d81d700ce0e4c190868d0d260ba43d581f90ae10e4e0038d2d05721a4c6ff432180ce075c0038311095a0c7c25d869305920c8487187c308c90c8600a868d1c021ab418f84bb03f2023c1908d5280cf00540eb80071a5a03ac35583110d520c7c6f683931b720e541d886871aba0b246e88d9d0796019c02288d51aa6454c3168681239641ba1cac0071a5a0ae415b83951bfd0ec600a8ded03ae0e4c6dc80071a5a03ac188831f0d0e35741648dd11b3a0f2c02288d50c5a333483743939bda075c70086990af60e4c1cac45519b10e4e0038d2d0aa6415c3a48e7c83af075c6a98015033a376c0038d2d01d635dc188831907121ab419186ab096a12ec6dc8393072a) (ReplayFast.packedGroup 6 0x66c11382251dd104b60968201064504b61c4819f03420e140968326878700a47f4839506450eee268919318850c8e44b8343102a134419f887f030a063c42788911a9e13b43958fcd20960c8c44043b986da0d147f44133833a006c01181a1025e45c4099439f833a068478a439989ee0e62191c19d0036008c0d08369064606740d083da87331bbc28f42f1833a06841b981290cee0bc21c3c5bd0d3907b60f6818b030e063c377802300360e1c07f885709360ee409788e30232051476441ed8316063c0f68387903e0be441341ed8316063c0c380230026043c1cc839f05f2249442f84d1229e134c3958fcd03da1b7c75c892b0c7a0d9c7e98c71123507b624d83b9070e246c0f68c8906ce24aa1dcc4d300b10ed627c83b189a6126c28f439f8732234c42b88ed09a6453c3958fcd2496238c1cf8fd28733126c83180230026043c37384d70c963adc23043958b720e721c3c73511f10c5e3258fd285b313f485f42d785ea0bdc469412d833a004c00d802302a2053c1c9810f070e04b418b82d710ae045c66f8caf05b2051467e8cef0d1a12746738ceb19e20f2c46a42d78046006c0a88387025a06740cd8395056e336c16b8d04872b32d416b8cae862f008c00d8151070e04b4009814f0726043c18b819b1046234407f8cb1195e0be415c813f027a23e46698cc518521a442904387862e05440ce801b004606841c343938342066c897438785ce0c8e8ee82e8864319b4333805b0ca90c7e2ee831f0da6129c2598ffd061a172218fc309062a3ff425585c8811b19ec046431983b64092129c269011e098a0f9c2531c32155c0f98e1e85b7080c43d42d189f6428a15ec35704e23f92152c2190be109de2fa87d284bf175c111425b89161432018c0310da1007e00f801903ad09162458c9c84470cc4766838084431cb47e88fda840f03e47d941f99f9a144a0fbc4412155023627e86cc808f1cb47e8914f1fbe1aca00ac08d008e00520fac65722f241720f7c34b0c9a1aea018c5931ffa170401841ed8ce233220f3c3050caa0c2c18490390d9e180c02d40f58dde07fa00ac01501e9079600a850483bf005490441d7802a48520e9c0151b75074600a8de8838b005415241af802a3aea080c015020106b600a9190835700548bd41a9802a472a0d1c015239905ee00a860e82ab00546bc4137802a35a2079c015184d031600a80c481df00543e040e3802a079205ec0151b45028e00a88a881230054666408f802a04da045c0150f5d01c600a841680d700547884063802a1802030c0151add017e00a90ce80bb005486e405b802a430a02ac0152205014e00a9004809f005477f4045802a421201dc01520f100e600a86468063005481d402f802a1522013c015004d00b6142826680030004018802d01c2112a000c02d005e00042cd803b000e0c8c18c831f0d161a4417480390406098c378804f000e0c7c18882c9008a2a7417c8aac809f0c8c18c8263000e0c7c18882c9090e1a9c3548d071a62353464c82b90a3a2a7c5548aab15222a9c1ad825509924832022c00705b235cc6948dfd19560ae41278a90807312fc25a861d085d00c6017802d0b36001c0188721040d00c6000803b00721aa40178acb0d4e2b24000848706320c7c26484eb0a1a1ec440280310cb60ba455787b909262b12018c6a9005e2b2c2758001090e1a9c56484c90a1a1ec4402803106460c641d086c323762a52018c02d005e0004243859b0076001c35386a90062081c5648acb008a09bc0278ac700660e1c55d404f8002147401d40458d5200b4017859b000e00c41038acb0d4e2b24000848700760c8c18880df04762a1402a833b0b9600d401cc51d158d00d626484eb00c500c6016802f0002166c01d800706220c7c03580e30406438c1638aa10d22016a017c031005a166c0038f13041600ba018c3ef007500be0e2922e80030054017807100ba01140ce802d0b36001c35684bf0d5612d425684bb0002344c2be8031006a00e42cb85490f6e152c02d909d009e1f1c83080bd07763374029806103de0b940798c971c76402a01cc0070d3a116c0a28cb2806b01140178001097612fc00384b5095a344c018802d00e201742cd8311063e00d432d847f172e3ce434e4035802a01140178001097612fc00384b5095a344c018802d00ba067435686ab1a52165c2a4854b076900c6003846908d611b469487c519b9000600a802d008a01c402e819d000e1ab43558311096a1aa418f84bb0aa600042b7845b0a920b1c2bb85970b4211fc3e4874900622a845ce8b97035e078401c8b7d0cc6335a018c015005a154c022805d0d561ab40ce8071000215bc2a4845b0b2e00bc018803508d60ed201ac2b7197d000600a802d008a01c40ce859b0d5a1aac000856b0a92165c34e4001805a154c022802f00ba166c01a8dad1be215f484e82b90f921f1c3a490610d3a06bc05e800119ee0eec23487c4806b001c18f8311059200b42a98045005e01c402e803501de016c2be909d009e1f243e3874920c206b405e8015033a0ae46478cfb00ea03cc0518026806b001c18f8311059200b402e859b15421a7432d803515e60a2c02f40358d5201745ce803b04461bbc3788b99171213ac1ad87310f4100be038805d008a00b400384bf062212d4256831f097634542a98da5213a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19a43398433005e06b41d7c3af1e910f5e22084932155035e31585c10c590166377805881a7035c0698027035647521e1c5b905020ef6104804304050ed6329869a873f137432586e50caa17942ee86bd0d2e0c2c2d3900f005d0e76221862e8727110486f427b84f63f9a1bcc35124690d3e555899315ba2b64103c20702f10c8622b842283cf1b5c190864b03cd0c9e17c8aa283eb13740fa428987ae0a2218fc00708b100f6147803c862f134c1e142ff8db20c7a16dc4dd062d007e008801e858b1384224417589e605d215bc33d1fb5072e0ca81ca82b7136c0ad41c985fe072210dc6a51fe1054e0a9821a85570d2476841058d4a04120e8c13703a10a9614991c081df1b74077426b8df21c92132c2ab0c7507662208491248900c636d803103b1092635391d6840b1b5c18242018db21afa05ecf050c260a9405e41ed86de1b8413541dfa1260b6a099c4c9245a132c4c880ab0312369c55f82f9155104b60ce91de81bb0d3c215403d815a3bb2011c26504de008c1a092250bda0d04137819f033608ec054803d06820e4a01ec41704de067c0cd83410476024c91285cb189e207c19b80ad1066133435a87f91f9a0d0437881ed1d46061441e882307a6203a011c265033e066c137803d244a3f1c1a7834d058a09bc0cd823f012648941a68827069e249463487331006067c7e380ad1e1618f40f6891f104e150c29e8537033a004c01185470336220c19385b90926043c1028463010e077a01ec03d04ca03742e5819f033609bc2f68021017604a409688cb118a313c6218093100208ec384834706f204ca096c5ed04de066c0cf802107d20d5c2f680bb065e052c2e5819d03361a8c62187f910021c241da914f02660acc15b87670492093423840dd8b96099406e80930bda249462780a9104d03762e58265033e066c137823b069e0d341a38925104e0eec469403d81ba09940ce819f033609bc096834107b600f2096c19b033e008486b882710be08040968924840310a40c8412d833a066c31c88090e6e0f1c16b892a81bb0994137844b0336067c01090d706fe0674009801b004606841ce8201010e00041ee812d021e01941cf909701ba0ef4342812f08f6118c220823f08fa1054691444b85f20f7443f43db81be08ea010c34d004109961ed887a84c706740cf826504c617d4388442f989609547d6442b8bda4892214c74703d90ee60a886a70771107619784cf02bd04ce09988d2883713a419e84c9070239fc7ec9045208e1dcc07c863d090e12243968fd108c6221c63483a521ca222a193c19b0c721ecc19381570d5e0ed41624327848a246a178c4c90b050b1617c8132840f1cb43d98244826704a405d819d0342239c476820702661ec43d98fcd100a1cb47e88fc523ee03e431e82c511c613a4925885706e60bc488588f285e306740d087a10cb60ba2099c20705e204cc31e8eb9064e47da178c0130046043a099c20709960cbc09982f102c104ce103813305e31cac7e682c5048a238a162c2f10882124c7e9867710ae129c16284828267081c1978fc5064e04cc62143278ff23f3412288e305e2215c09c85128267132c12288e31fb60bc426d885702660c9a103c37f025904ce20691f0825304cc2478133017607b41c9830f06220d1c10388b3025213d420b8fe50f02252220bc26f07d30e5444b4207817607b41c9834706120ac4099819b0dde09ac20b88b7040e09bc1ca83e8882f02ec09981ed07260c241a386ef083207b427a819b04d6105c103826f072a32344454417991a105a094c35906b60d5443789650252242220bc94f083222da205c26f07010fa643f887b076b0d1c205413382660b9e36f83b4826707b41c9834705ce0fa44ab88b309de0bdc44b89090266196c1ad83950d8e09bc39843e985ce07b405d819b040e09bc1ca818705ee213c1f48880840f134490b81cd0c7a1dcc10382cc85cf07b41c98309033a006c01181a105ee0b9c486440b8342066c1f5c2c904660b1a1f4c4f306b61344197819d0342450c1f483090cb6445a1f4c19d0342066c17682e902220c240b882c70e6e03e48cb42e785ce061c0974133833a04cc17643db84de0e5205dc84307d620f405d884905ee208c1ed8487091620e4220867721550f6e1ed803281771b7405d880f21fe0fa205dc37f01750fae1f584d507df126c1cc43eb83da067c0cd8833099a061c40783eb10920fbc40d83830f52474440b85cb051e3f1a1f7c19d05ee208c1b8914287d706741cb83e985ee208a1eec347072507de33781f687b709bc1ca881487a713b482543c7989646147d643c5819e3252094c373033a06840948c62878713d46234385899214321bcc17910350c9e419817911b50c8e2648fd885b7000439242d786f206740cf8ae0844b1394233412d85ae234417c88f8805304b40148309072504b61ca887b072a00a41b78899072a00a41b5887d044a0e54014836d109e04b443f4225872a00a41b48880825b00a41a9812c83f717d40fd825504a23a2a096c29b029a1a948e2873721cd039e8a0872a805300a418891c08053067c0d080e7068a0c9c25780290b961922073c12d01ce08942dc85b7064508960ce819b05b5039e09680e704490c8e009801b011108960cf801b034230dc19340e7870a04b41e180e7033608942c48e57044b) (ReplayFast.packedGroup 6 0x444224426382fe00c40c4811b0232218442e82f91a12216209bc5d7082502f61a8820480631164274838d072211d438387b50a1a132405e8031026e07460bf8870826f11640bb80bd80620e341c884e908ea1c1c3da8385108a02f44258cbd098e178c41a40bd89d20e341c884750e0e1ed41c28845102214342638137106900c61c6839109d211d43d2873d029a07440b88d8b23120c0c18284c7099202f44258829106a21142808030817b05c41b180bd0312098a05ec189124e23ec45f891506a20b1405e4459878e20fc1e38451078e074422bc189124111460bf886c889705fc43044499022209428180cf0ff9111e08891b688870e441c786a509de1da2219c4d300b110be1ff80268857453c2688f1c827704ec8a7442982960534414818510210c161c8838d060909b627a826c88370004025c72504d6032c025440b84f611bc67a43ef8cee0f5a1f4c4d309361bac86041e786620e3c1c886a5029a1d9440086b306b61d8c39b852d0a4a322417c81e70fce18fa1e3c4d307dd0ee62798768875f256c57a88e483a313c40e8903d24950eae17b8824873f0be447a439585f221621a2c2a321f106861d281a10c7a361c7a485cb013a413a05dd2451bba392c22284470c360fc406e83ab01750c160d1879f08e90b863ca841285af18f435a85cb1b0d09ee0a68391071e129439e817084c746240b883591259095e33790aa83df454441a41e786b214b429488090e6e33d488c817083cb13e436f851e83a30e441c6811908e9016624a8058835f3f34402842e835b0a2c0d9908c83570d0415241a9a292194c0308d7c83470e3c1c887628343136c75c8f0b01f2200488d8ebc833f0d34054827a80630dbc1a284e10061067615192048337061c53441838b86009a069c54f0c7d004e00980d282f7004c1cf41558026079a018c013006102f600980bc802b004c00a413780260792099c01303a104b600981ae8203004c0804129802606b2079c013035503be00981a881d3004c0d140e5802605ea071c01302a903760098136818b004c07940bb80260312051c01301dd024600980e280d7004c051406380260242030c01300d5017e009806280bb004c030405b8026017a02ac01300b9014e009805a809f004c02a40398026014a017c013009d00a60098038804f004c01740238026009a00dc5cb1f9d004e05d83950026006c1bd88988037008c009801b1106060c4488133112e0d6c27583af060a102c0bf88148047006c4418013033e1a9c17c887f0696363c072401b833602ec0148341033e08f42e580130772225c12b8093189e060440a40138176004c00d888301ba00a200dc013109e02ec0d0837f00362264074802304e2087443e826306e2390c37281ee81d3213c00d889909e6004c0748359017606741c087711f9a201462583c70d9202d443e86e503f5006e00980e9109e0d6405d819d02520e043b88fcd08521b5c00d88911e4a220428982e11b163d8c337888e825302ec011827105ae21f2074c0bb033e066c196832f10f6008440a401b86ea04b2009c1290316225c42783e911060d6405d889102660ebc43d801304e221f416b889901d2098a009c84f112e0fa4441812911220d6409983af10f6106c2eb888b0b9613b419883810ee23f340b980b50176004c00d80ab01da39e4044441b86b20ebc43d80bb033a474411187f904e23f34402887d078e0b5c44c412987d2220c0948190881713441d7887b0832222c1988fd9083639fc822863d111e03e424390d487d3225c05d819f033600a412b8341012608f42e58189189e20521d7c3310176066c10e802304460e042e58773244a18e41a68814860b21ec44180bb04e2435c43e42578176067c0cd9125005104b677b867121fe04b210dc4d1044503ae05590d881d30dc4072c2f7110102ee14b828f052a0a14137887d10f6220c1ab832d1d5602ec0758295052e220c147887b050a21f40bf881501d20af48dc888a817703ac14a829711060a1443e835701ca09bc44b821b110205fc64a81290176223c20d889084370a54075825718ea2264142887d051e21ec107829711060cb4072826f223e086a12bc0eb0a060a5414b8883050a21f41ab828f10f60394137861d2222222c37288970bae133411140eb852a0a3c43d80e501d60c143b8877304ae3f4444c86d907d2225c3d4888a860b0a5414b8883051e21ec196828510fa0d5c2054257852a0a1443e828f10f6083c14b888306ae1a94196884f029a1d9c4028fcd033a0b7c1d7888081d70a54427829711060a1443e8357051e21ec072826f033a066c07580e922ee1dc47e68805060a10ac44c8c4b0172095c70a8edd1e6e39541138c3f1e82188479e442b909e3b6c1ba88811b163ef44474305885621ec2a1853703363c847388fad044e22647dd8edb07d20c2418285f2885717d43048fad113108ae19d87a90bae08aa20bc5f51d85060e0c1812887d3182480f43af900a3f3427983af02e10f76264822287b73f344029189075f3b5c67a426d8882123c241402b8882124c27d802a843318340eec0d10859036e306849306ee330406d8127024609b42dc8281072a460c13490c7004e077410c81ad0d3a06b424984fb0cd210cc1d7802e84db3304091812701b60ddc3068441092613ec911826d033e085c10c802707ae)) (q (ReplayFast.packedGroup 6 0x14866880909d61b1c32d84cb0d4a052c3cc848d00161d9440082bb0c7a3c2c16286c112750b1600586f107220e3c00a8005219a202427586c90bea16dc14b862a8577005400284cb07220e3c352814b09d61e6400584870de21a6a005c01509d600142658391071e43343d986a502961e64243880900160aec122891d0882437c47d836100f50aee00a84eb000a132c1c8838f0d4a052c3cc82490e6609ea029c6e50d361a7c31486410b4e014a005c2490e660e441c78015000a132c352814b09d61e64005827b828a3f12005c01509d600142658391071e4334352814b0f32121c39b880910c23eb40058c4b231233d42fa891d016a044432d811e84c7005427484eb12b500a626e80290d71092600280150996052c1c8838f0d4a13ac25241e782521a642d891a3004d0746002801509960e2c1c7896709ba195488485e3084e172c47a8951117205e404d82e10e5d060e8da8493028705ec2f285dd021b19cc3348026802b0f1c00a892103a2258c124895f000a13440c1894509b60cbc0a5810d0ee21dcc221822112a904361e381d112c60054490824912be0be447486530286073417b81e704de241445782a3112609c408688c719a2004c0328257842e03ca124c3c70306251400a892105f223a40fbc5eb20b9060e00283c70306257c20c88af03cf0f1c00a892105f223a417b8905054639cc4494183800a133c1e3838b071e07dc3978795030622bc04d81e70825060e1e38015124241dc0c141f7800a133c1e38d4f1a32119a0a1c3c7002a050c00241e78b96195200ac3c703a2258c3528005030a21b42798367002a255408c827b09a21b044af4015800a0f1c00a84d1099e257c4a286a70095005600283c7030a21b40e8896306ce13cc352814b07220e3c00a876504f61cac4058111022e353c48288e9210209ca0efc00502960e441c7842a802b0f1c0e88963002a079a0e8c3c703a2257c36089210dae137457a88e905e6077a0fad18b01e507be2fe82fe83a30dec1e3886d03a213c422441d1800a0f1c0e8892109a20e3c1c886a302961da4395914f06b21fe43b8833d21521ad41c0863d0576172c137865f11d222bc636889283a3001426886a302960f1c1c8838f03da25540c2886d09e21d8c39b83c703da25543708f5f03a1079e0c2886c83a3362c4824015829a0e441c786a5077100161e38005107e114400283c7107e005422b4137869a02a40b44015800a0f1c00a895f029a20fc0e881371b4e060a0efcf5f120907461e384f109e607444aa413781261a8c1e38005107e0e2c1c8838f015602a44a28385026d05f627f805b02f907467de896283070be44744015878e00140bb883e8013110416883fd20060054827400580120014243848b107611040c182571095060e00484eb0d4a0014245883b08821234417848707220e3c8558677104a0d8403d880905ea208432981ef098e1d8c17b8428823f42c46b0407b8d921b1c2fa865b22290026004800500f6047c4b38487091607dc4ac411f890e0d44102848b011a256a03dc009000a05dc03d408d86a2410c35384df029e11041eb802b1c8a43a4334818280f701ec4388181124e122c4ac90e105f223ba03dc07b0916256203dc487006311041eb907f248900260048005090e00c4245817f10ea07dc435403189921a8c0a684ed03461cdc018813f0a2500c62438189125a122c0fb891c80170e441c7814d0fde002a004c17f000a122c004400b86ce102a004c00910d6002c0c4891c801713ac26481e680130014246817f031200244309093121d002627584c903ce43841ca400580620234131846b000a062435284c90756112c2648391071e1a94275879905fa14343d98fd10d660c04640852d0a52149417c82f721ee18fa002c26308d60234018800512b20d44182886b001225040c48517123a042c17c88e480131a9426383aa800b00140c4808c800b098c23584eb0d4a023400289270012252c26382c505f221c447782f7068a242a004c14f03be0742002c26308d6023401882db08da092427586a507160e441c780050012131c28587b10f661da43c984110b960de422d84551b01001607c8005001307d417c88dc800b131c21a84eb0d4a0b14296800b00120014294850d07361ed417b87290cca1fc438c872700f6047c0a4446d84c611ac352808d08de11b448a446f8d4e475c046446d898e0eac225446b811a00c41e38955078e438447482f507de2412233c8e920ee22ba09bc769115e1e4409b42258e4a0ff435580011b56013c24883a5216507d608581f504490c160bf808c84c702340188177060a098a22cc95903da249a182c3051f7a2562182c3c7060a11267de895485b3044416c4305860a3ef40bf886a84c70f1c4b1808d02ee259c182826287570e441c7814d09da1e62131c17f10e904b637486d7125902361e3883f011a132442286a7098e20d4018804b107502361e3883f011a13ac3528391071e098c09681851051098e1e3883f011a13ac22483ab102104b61318810811b0f1c41f884b08b22044018883b060a211436c8edb0c120c2417f808d02590c16276830488b3061441483ab806220ec0678c950755112635282c4870b0f1c26484cd12890c160a6838f07221a8c26487630f660e12162c391071e098e0a68798806300c408c82630236) (ReplayFast.packedGroup 6 0x4a40538443092600ac0d4804900da0222053c0a703f608fa0b3c493005611046b08e11080204a422e91f302ce113431341fb9da6447205dc14323ea02ec5ad80cf192a2d141bd8b5d09d60efc28785f50f661cb47e884b31c220ada05dc143019e3ef405d817f23ea122425e84eb06ca1f4c28785f50f6638443968fd1056e07ea25ecb1713be10645f64489a3ea2fac5fc89dd162a13ac34441fb93360eac4eb40bb82fe0a3c7de80cf028647d42208493073e07ec213805b017613ac1b287d30a1e17d43d98e1109121cb47e8848d056e2752213ce9b1e6e093c7ac40bb892600ac27f805b0176452402484271d7e01b489441fb892632545dd8bf906ba1f4c0fd85f500b6498424444b5a23e48c2259c17f135912be68c8d4f15e112b60bf920687bb09c42eb83dc89570bdc4d544a786ae09c48bb44a5a4aa27720a1c49302861952209c4c90825126691e91490ca2009a24ad00d0c0a10b21cfc4fb242249120b2c2511e6d010e7e8839e80830a340b2403f80860104084803e873f3ac41cf448f9da6344411e44899e463a62242d04b178d120e5388df3179d120656f8ce3132501b60368e8488ff06cc71f8fe288fb13ec24b85b708f718ac31691cf0c0a01820fdc1fb0fa511ce120856d047511c626484c716d511be242868b09010abe157847e88db18ac314846b8b4e0182233c0dd227d118e32885b10d411186145915a8857196421541bd837a04ca22dc02b026511661ad835514a50ea614585b30c4d03562f6865481772f945c989df091a06c202dc4930b6e016c1d483f080b713ec05d805b01aa48fa22bcfcd100a1156625901d1f590136120823f009a0112228c4ed0e1d112e78c8484889306cc1458fc6857f12a43c54007800e0afa222d06b0512167c7b2407786b60d9403b444385ee0be45c3442b875a3832046c493011910a6222863a884f018409985b10ae900c6249803088270cc491b407b892e01ea208c4d914b9099e32d91af04cd1036302862a88170bdc17c8b8087d7078409943b9822e2f22195c32f065627020d3c1a5034e0c021d7c64d1ae90c0618083788757132428787a30f510e7e3968fc8873b16e434c439585ee2c121c9c555072318fc1c7c7e306090e36355902a87171aac1ce41cb8c6219943d38304800b00140e5400d800a00321c2c0050de50de6002879c868b00143df4323800a14ba182c0050ed50c0e00286f48603001437e42ff842603ca131c62d0b96018c1314037868200da17ec6450ca2037217dc2f915490b862dc902685bf17d41df42db8de20a342d142d9899627d216bc2d70d65077e36e81de857716dc5fd42738b7206b434f4263a34e1ada124c34703660a8c1f5401b899200d400d920c83bf3f74304866718be018409985b10c4907461b386a5029a3f3440282df0ecd068e6348f171885059637881650b6e18b4416862b0b260182096c2a32035036e268872b0ff2197c62140c58cb609ca01bc28d002b1bc4751400b86d200da002c1a3001603144ad8263000a0054265814b07220e3c24587990d46259c37281d0818b002c0d18005018a24b4197812d002a036c24988cd06ae092473f80f905b6077c4b34249818a002c0d1892d025a036c466802b04e222e444d81a9073d077e2208005018a002c496832f002a132c1c6838104460c8c3b9863d0e5a40dc0b089510832103445c828f1e99068e1bd812c82af1cac3d887f918d24394287412d800a055c062c0c500164554096418389220682096c18510e903160028015099613b4062812d03060eac28686a306061ec43d991fd1f9a1cb40888249124e04646a7904b12b223bc485867f04e5060e0c186a3034603144ac8fbd0259068e2458014830704b4062801509da0014265814b07220e3c25287650e7a20040d181830c7a3c2c0ef8d8b121619c4327864301c9077e002814b071e0e4400a84cb09da1d9440081a3030618f478584a50e7a04b4062895903be0b6428941df818a00140a5838f0722005426584ed0eca20040d181830c7a3c2c22c812c834700140a5801509da132c0d187b3071e0e442528733025a031407c81df1f8a091422c4183890e47cc11c812d818a0054276800b000a132c0a58391071e259c351833d03be12943b281a3075603e439988010f66121c0b08f0b0d6a143c04990e50c7a172c7658950818b04b40c180c4825b0924096415782ae0f1c0c8412d801604b2124c16b000a055c1e38584818b0924243801509da002c00284cb02960e441c786c1018a129439e8733057624b4925895a8577192c26e8005002a132c36b8205236a0c24194815f01f2118c230856b09621b4436985c100d50316002801509960c0c2c1864b00160e2c4ad86d7040a46d46cd830b061215ac81c80c484930054276800b000a132c28687b30e5a13741248179075d0926002801509960eac1818582823f121c08f400b802a00142658391071e1a940a584eb0f32123412487331a9e43343d98245090e0aec1b3836105c2001400a84cb04921ccc17d81610126057c07c800b09d60e441c790cd0f66143c352814b0f32121c3b288010d82467417e845f11de439446e42fd800a005426582490e660bec0b0836109d60e441c790cd0f66143c0a586a50eca200448590e512010b8649a8865072623f2162c65322f90aee1c8838f002a))) (q (q (ReplayFast.packedGroup 6 0x101403682bf06321ecc1eb851086330afc18c83d7830a0ea62468a2a873f061401b8a1086330a5c0c481850e5a25bc5198d190752284419f8042857f07b426384ed0a1e1ec43d98fcd1fa20afc5bc87a920962bbc01b8b50857f131c276850f0f661ec47e682970de20d9c3a591890cb604440b2839f090e0afc8f6816706310e7e37884931f510c660c490e7135505961b48ea3061610ea036c02b098e0594036425189da1234242416583da05941288185091a29a2128c6f1052e0d943e985f51eb218ac12882550b720c620b2c48709da0d8c28787b11f9a05c40888441248901b61f785110f6600ac0f68405098e1bc414b806d073e0cfc2d1818506260d4c0c4816514fa338c4c04165898e05921cfc18903da0f5c0c2839e87af0a5c37883d680db131c1b18451016a00ac14b806c897f0a5c1a0915c896b483401a85f50b9618a2259c185146912b66f989d288b30cf422c44ab8b2a3a02248ca810f522aa222cc33712e106c652181b112fd10c690f8a10884f26ac68c8ae2880b1b0401543d786ca059690685f502ca3d648038251201a3cda0b2c5f50c56401c7ac85ab15ce05921d4c96f036228921cfc9810362291215bc9d31a322c2a13bc36504ee0ada1a2ca231a32260215bcfb1056e3d6218ccf3707ee3a6a15bc25104aa18ac79b8e9b0b760fda0a1cb511be628d2015c31902860adc0158fbd075210141a291f909920e7a1a2c42707ae0d14246803114c10d162348cbd241a32043d987bb0b023f4438582f908b200cc85491d105ee155431885bf0cca1fa42188345221e09c4461445996d62e8c2538b2500e22b42202c3a9056e00ac7de8319092e0f5c17c8441197200c451e43d785ee0fbc5e743a982fe0c6628383190321007609c801c86330adc0158319084e050c1e281f105ee2f3c5e68bbf156212342dc84128633141c1bd819080131244004402b880a00aa160c5e90751001e160800684430d6422c41a986e20c620b3c33d0441016e17c89be8057016c21a82b703e2059c0a183d7005600c4515402b806200ac21a8a67049e286417c8a3b0352281a1ebc43508d20bdc80b83d689131814339911482cf07c402d82b706f6050c244835b06f612242638435019e32540b384ab02fe12b45b28419135d12b615e824f13cd12ae21a82f71601059e0678c9509d6054400084fb051e05fc0b385f5241a1b2440482f7028a1cb47e289c8891310d40678c9505ee2f1a22ec11103b1112e198832f13dd109e1ab835b16d9104e198803304de006a15bc14323ea07c415b841316aa295c5ee8363091a3ef45f683a1241a227c8fe865b0bea02d4088909e88270adc02d81f1086a29547de803117c9047e27688090e6e1ecc67a8fad2312312c286865b0bea044405a811e856f07c40a1841316aa2f74067848d192a2ed41bd835d17da47d45f580cf09d6143490687b30bea1cb47e88e11056e05fc4eb441380b607c40a1843506f62f945a9843517c6104c0bf89d4882710d41bd8be5000213ac06784ff02a210640dc8b0d10120a3c36485f502cd07c624b81f0880329746f98bba87e303fc67c43a789f6112a0f8c44109f616dc85591cf07e20e9c08680dd1f81023668c8b1680b7016c2348fbd03e2100404684710826109c276850f0f621ecc7e68fd120960be422e92310fe616048708b41117a2cec8e890a9039717342e881ca88bb11c4276850f05f21ec47e6904b0f663f445b68b5116862de415183ab21522bbc31e8d451535109e2388a2d146a28cc275850f07561ecc5088fd10152474417c85cb144a40fc500441388e2104c27683590a1e1ec43d98fcd0e5a3f440b882f9084e26dc4d889a909560eac85482a3132a18f46a28984882711c45168a35146625bc27583ab08260be42878a1104de289414587b2811b023402d906c880307c402d8a291f7a2d741b3907116aa131c28787b11f9a05c40888b5d06ce131c3a5865b0fa617d422880b5213d07c67de805b03e21324263814323f20e7e0188c1883e30e7c02d814303e213ac28787bb0e16129c01884eb0a1e0be43d98fd1246217d42008a431406284c8e885b9051e482a200d0e109d6143c3d98fd1246217d420089a5144227fc91b91d10b7209bc90544019fa20a3c145896b12fe16e490591d085170d1c3968fc505ee03e4021843714a107c60a1839f06ae3ef402d840109da47ac28780b50f621ecc3dd8fcd0e5a3f44385904b02e2129c17c8111084e11348708bb115562bf45c391d1051602a42d685cb01da07c411f444d93fa264c4d389d3138e42a40d982a3068e4532200d06d21c21002213c1391f890ebe4c989a7075e274a200c2f914890e7e7de805b073e131c52b803117d90e7e1cf83650e960f7632d83d6873f016c7de90710a1e1ec47e68a5f20960fbc5de424f86ae0f720fdcbbb0f522bfa05dc0ed01520642053c9751a9e28e2036c44109260e7c7aa8e99049e3cd202dc0bb019e325402d814308e20dec17b84b516a1016e05d806d06f6029c0bf80cf192a132425a83bf00b607ec13882bd1eb20a5456943bf85ee274a02dc1fb094e0af43ba876f00b614442468c0083f70bdc58540a786f601b405d80cf028605fc90384b51666306415e89fc80db02ec0678c95028613fc0a884ad1f7a0a3c25a84410056124c1cf842700b600040b385ff0c2e) (ReplayFast.packedGroup 6 0x91419e84bd0f661cb47e88d4f229e1acc5c980f90c7a0672118c185098e11f4122848b0f621ecc402872d1fa2353c68c83d5162a08c44508ae5006a1acc1d085cd0ba212b632e84718cc20e421eac185051e11c4275836507a911f6275818517e22d5c0ab8365082f20141eac6c9073f17d415fc0cf085901060a1804084ef297c5ae845117e5050e28386f6814f19540bd85e50bba0172020d251098e01040538277048a122c3d981430e5a3f442288d4f14fa0afc52f839f148909de9288bd5183e11f453b40a7898e0f5412287b30e5a3f440538d4f0b0611441a98b5d16860b6c13b43d597e600dc23d4041898e010412287b10f663f34402872d02da1ee46a78d19014e294451b8a15148e0e7e1a382db02770c4c67140a78e5a346409d8a5d142e0b74053413b852e1bc401b8715073d01061ea804114b22fc45db914102ad010626382970de212b4243848d0276143c0208a75149a28bc531815706ba105c06140418de20a5c259872d0372010468c8b2a8967202439b8fad209617d40618bc0808306e40208c0482771ecc3968d4f1a3212cc3d9872d0f623f34825918902762f4a256c297098e14343d9872d1a9e346425684b389662872256c4c70a1a1ec47e6904b095a2d2a259c34114ea010c51f44ad898e0b0a1eac4c70a0e12b4287850d090e06441b482970de2005401b85a306160f5440484b30cb633d43638365145d12ce34f82eb05d216e42d38e8087ab1cb40dc83d4895b1ec43d9872d1a9e34642568bf116222e3416ec28f05b912b614b86f1006e059450e41c186d20a5c37681c0890b12b44c04483830a2fca23ed04b1f9a055a23dcc1f08322cb2239c185162111c65ad82dd166d118e4dc898108a30d8c2c140db8ee2036c8bb427b85f21142064c217061a137c0b4827b019200e221fc35506b2292a1bcd1f51be62ed20fcc379087e433200ec4cb09da0d640fc850d003a47f222ecd4f1715116e1ad87b30f761cb43858fc507020bdc0a28bcd1606197c01a445185ee2dfa223c5b7204d1106374877888132dfc0bc89ca880b25e46a78a3c85ab0b543b041b5836a082a1eec2f714a50e360bb8a5c833f27fc0d4819e80ab0a1402a86e50c0e169c3154091850a0dc40a78090833f0be45094091869a08440cf809100420e340308ca91a19094e239825284f70dc4142802d218e078c01c41f984f61cac09f81f8811b02344ef43d781a246aa1eacd4f1a322bea1cfcd4f1a32284a0abc33d098e055a18ccd4f1a322bf215ac11706be0fc2015c21900550abe06e862883e3346404d8ea080f70cec2eb86a31a32026c395872f227a1d9c3ab82b480db0da433b91b7002900c63609206805701b40159155030a00c45b68a2d00f61b042384031805606148aa829700da00c453883630de207c415784c90d8230620f8c48d03e23002157ca71090647f41b48ea30cee111a018c02b030a0abc360803123f10abe015818500da0abc1ea81f1091a2982157c02b055e01b4161848d0d82424c5ff42af805601b414b86f109921abc0c2831907aa123453082af073d0f563788365030a0a5c90685f50c5616e450443198992047c3968fd10586121c246831903120f5218cc6f1052e310c18c85cb229218a423180dc87ab424c4f04319988605e42e583d517290b0e1b28251a3d2483405a911e80f71bc414b825100f62d22128c6f1052e059438a81890e562cec6a789b080f737cc08b848d20322d7c2fa80c280db01ec10e806d086a1014015829704a20b0c8aa8b670de20e7a161c25100560a5c03d821d00da10d420281850de20e7c5b28e1305850946015829700f608740368435080a131c18c9155030a1bc41cf8a69181a13b420c87a913d21fe440083431f9a1dbc00a82510a190c66015829700f608740368435080a131c1b281850de20b0c1cf8a670632480408f439f892e16dc1ea80d723f50c660c489e6858713ac3d487f9100a0f74363407b858601b421a802b052e01ec8aa8aef16ce1bc423e407b80560a5c161806d086a10140c286f1063201ec576847d16c90c66508847d145501ee015818506ce01ea161c06d086a1014015829703da1bc40c282c30632303423e8b3286330a5c0c481ed086a0c640f88b1e86331bc40f68435098e00dc23e89e9178e29a40dc8df30e6e0942161c02b080a01b421a8185052e131c161839f03120c621cfc1f116390c66378803708fa2f144f38a67022e047c80c872d0bea05e4236914917350b0e1b2802b00f70624275802b052e01b421a831905860abc4b68a190372202403d42af890e13ec378803708f616c422d91490cd2190c1578428858710d4263811f03720b0c0f8899c8587121c27d86f1006e11f44e48117215a196c161431989d61bc414b8435098e143490687b10f6617d47e681b9018626744bb803721ce272216fc48d18190afe53e87a9144509de5bc87a915dd01b6036840500560afc13b82df03da12ca16fc2bf052e131c275850f0f663f440c28a330f5216dc378839f0c560b7c51342778056101403682bf052e131c0f684970b6e1bc41ea82770b9606240c28a7d1302313c04d8c431446200423d876f08110afe14b84c709da143c3d887b3100a3f4415f81ed0de20f5406185cb031217d47d68b79188626e215fc4c709da143c3d88fcd06c611740b8406d8056)) (q (ReplayFast.packedGroup 6 0xafc5104055898e32f43d98fd106b647dc35a84130ba216e431f8879071d014e37d83048037010c016800d0056015400d835b09d6014c3b887731f9a20147e886c90bea426405481dd013102a6054824f05ee2f4a054cb05209605fc50e4053872a129c17b82191695006e029835b09d61dc440286c90bea1dcc396801b03ba041a00dc4c700a61dd43b78cbd090e1dc440292410cb605ec00d405386b613ac263839522ee09bc17b89cd1a321064395872d17a620143d992410d9232f432d85f5090e014a02ac02d001a00ac02a8d090059026604c8ae880ab021c02a409f9f8a03e42a640878dca442202ac01b013e021c246814500aa196c92088090e5a107430680d1205a263202ac1a900a9027e5748b71083226ca043c4c7073632f432d87b30e5a3f4408381a915ae1ea4544401b89d6131c00d87730eea1cb43b7850f010e34640dc8b2a810f268412789f4803726941ad84eb0702129c13789a116562a240ab85b9100a006c92084870cb60b82021c04320ee00b2022c2ff017d010e016800d0056010c02284c709160e6c331808d051e021c2638cbd0f663f4404f8071156d027e054828f23ee18f423f817f1409021e263848b197a1ecc396839b0cc601344e8815d156d01367e8833123ee1ad431e85cb18da491c4c44045898e010c2458cbd0f663f441ad920d0bea0e6c32d808d051e0114054804d00e2027a026c347066247dc35a863d0b963bcc00f8241009a0c5438b80751d69011615184c706b648342fa80451ffe027c75f80871a89027e15f8a0e808b0a3c1518cbd0f663f441cd865b068e0d6c19891f70d6a18f42e58d4523160b24923896b02a20dcc05f8413063e4092021c043008a0a3c25b82f717a62d2c55989cd0422112404f8fe2808b091c147835b05ee2f4c55981b30b724234209848705c1010e022828f098e040c02187b3197a12340604103812201c454b4045898e0a3c022848d018212dc02140c185460d1c1ad84eb10124904364865b0bea01540d982c105923afc043c64507d5015624384471589011665e87b3051e010c038835b15ae0cc40bf827d1415010e7e8872d05460d1c02181b305920b1c31e80f923ee3f144fa4043868e2b5c021898c805b0034015802d05f2011406a8177098e122c65e87bb0e161ecc39687b1100a0e6c331865b011a13ac02a84a71a3226ec4d48971130e033408140558dca2a042dc864b0d31011617c86e5008a121c2468b970b6e192c3504045898e32f43d987bb0e5a1c2c02284d915ee129c02a8b3c808b270468c80d515ed00b600684c7005600b42458cbd0f761c2c17c87b31fa20e6c331808d008a12440438afb14862e1425380131681021e2dc806586b6104a022c00d098e00ac016848b05f20e6c330865d011a0114032817f148501962638cbd0f663f4419880350d6617342e8863f0fbe0c0c0bf8854808b0a3c263848b197a0be43d9872d011a01144e2832f02c2024c55480651486033c21a80ed010e2e6a032c35b241a17d415f81b0808b131c2458cbd05f21ecc7e8835b0ede0e6c330865d0d4a0cc401a86b30b9a17441c881970332030440e402d822610d403282f917522e5c0228af7049e2cf4068860d005a0bec0ed840a808b137c054834d051e0112089c4eb098e1fcc28792310b021ecc7e882f911c22ea419882f70d6a072c3594065833a0be4032843509d627045d48b9702ae2014920865b05f6051475c863d022506761ad82fb05f216e42098ba880cb0cac27584c70fe6143c91887b30b021cb47e882f9138223845d4841d02c2310c78580fb080e17342e8863103f1004e14081db0786004c0328257235905763298040822b198c23b4113893a0e1a083cae91a3226ca081c27f03b6099c8f040af8d822dc204cc7a916e101265a5904b145d01060d9847f02ba0b32006c219008200ac0c4817f2172131c13b800d091602342868a290f660d941d08fd1241a198c2fa8a470092285c3d4838c809328a41b2828f015202641518107085a032c06380e103ae0124322846c8133104451c8337015e00d400d85cb0b72469411f400d8d4a131c52c8b57123205341b381031622083c0bb8bf10f52175c19d87f90ffe07443b38fcd100a06bc3ab918918961b1c364822d0226045405b85810c6a026433287a70019040e147819d01520d342468bdf09be01160578169020608c401c80451e3508c6065807f01d906761b3825116ad01de3d48a1480830864263802b008201dc0c289df13b226b42458365073e483203bc4c724a208c403b819d0916070428687b1100a121404687b912e508c64ef89d9011a25d20ced251098e01dc245850d0f621ecc4028fd108c6131c3dc808d12fe25cc3d4803712d902361b3858280ef1bc414b84c712f627dc4d982c3090e12344f185b70186035c30281290d410106015804100ee06140ce8bf3048a1ecc39680d50119067602081850dca131c0ce82450f661cb406a9109095d067602081852172131c5ab836501aa2c441188d190a1a1cac24388050a4e05ea03bc02b0082131c03b8483048a1ecc3968d4f030a2fe404682dd172501de0158041033a131c03b82450f621ecc402872d1fa21ee46a7818503f62eec16e8b7a80ef13ac0158041033a061403b8bf1082e055a118c7b30e5a3464239419d898e06141188bf317f2) (ReplayFast.packedGroup 6 0x29bc14580bf1435040646c8ba3006a1acc2df839281b7304c60880db01f70bdc5e440db85f22e7c329835b003a29ac0038b2101b62014920865b017e121c24682bb204d02fe1ad84eb208a32f401a87b30e5a197a018c00d0062040400680690f661cb405f86e522121b0408140bf820201a43d98fd10e5a1ec440287bb091602fc0068107056206144898bed13ae2fac3dc814b067a453c6348c431e162ed407d85550c7a0dcc11a8007061a2c3c10f85cf00a63efc5aa40538d4a0d941d0876d0cba19840294107820201a43d9872d017e00340c2810388ba275a080c0bf001a00ac066c18517cd02fe05f800d019a00c6265803113ad033608086e500d203043d887b31f9a1cb46a7910901990406903806901821ec43d98fcd100a1cb46a780cd0202295c5388a6f067e08d43dc8a4a820301a43d88fcd02da11445f683ed16d90336202816d174903064f8808d12f102fe0159251001a304c4f58be70056003453580bf0d82304205fc6f1052e02fc5cf8025067e168c5e483131d060f4a05fc36702f203fc3958cf902ca0ee2054d02f072e12ac1ef409f820205a204cc11b0232291a03bc4ed056901562ad8f0e808b16e414a862b0c5a035c2f2805d0d3219040458fd4805b0d2c3268c79054617942ee916d00ba0e72012c2970e29001e1a3815106e60a8c779918b059240047ff800700ba011200dc73b10164602006c02b001a006c012802d06f61b742638edb02aa367c7af835300ee1dc43b987751f9a3f443b780690132027c196824f04e2015453a874f0a1202a204fca1d194a2c1203bc4c7013e01a42c187b31fa202fc17b8076813f027c19882f707022c141388b4a817f28842538430813f2cac2538b7080d313a412d405594ea37cc5e94025803600341bd802480a3180c013404385f22ea2012c37f20d9006e006837b001a009400d8d2500a90096021801b005a003435484c7005641b41a4802509d2122c28687b31fa201441ba82a307be19c41cb807900ea425409781c30352054c06c4051898e01a2012ca5916222fc427687a907561fe421a8fcd17be412c0128bb6803701440bf801a80d310040fd87a91be6285a00dc00d02aa131c03484e9091614343d98fd1005a01440c4800d0c12367c06c801b05ea07ea034c02d00a20624006802b14b22c44034815517e101a627687a90ff23f3482590ed176d0146016800d005601540c291b300a10156283804303210146263805109d2122c28687b30e5a3f4425784a480a32764588841917e1010e8aa800c80830784812402d83be003200dca3908a22cda006c04100360034263802b005a0154274848b0a1a1ec47e6924b02fe0f72016c0411a1200ac006801b0082131c01684e9091614343d88fcd24960be40bf8a448083006c006802b0082010c1df8055048a1ecc39682f7056d010e015800d00360104263805109d2122c28687b10f661eec7e6872d1fa21c2c92583450086269c3d484a713fa26e4353806905460d2c6c78217132619340fa8cd080d30be44e3404380360034015804100a2131c274848b0a1a1ecc39683191f8a03e42a6800d065e131c274848b0a1a1ecc3968161012e3f1407e80fb0036346445a8d4f02961ec47e6924b068a3f441698b330d461ad42e685d1080e1e6421e804315de004c547404389d2122c28687b31fa247dc35187bb0e161dbc3d883572046050409c804280a327dc23d808700590106263805108860154274848b077e14343d9872d068e0cbc0b0809300d201041a9926304420844066827902a241746df825280830cbc28687b30e5a411417b826f0c9a010455c4069865e14343d9834700d20d549318bdb04f23fb2034c50d0f66411417b826f009a2f6a02ac2f717a901460288055098e13a424582a305a6087403483af0a1a1ecc396809e80d314343d98fd105620874226850d0f661cb41a38fc501f20b1c0d9848080ab0a8c3298d4515b101461698051098e00b4274848b0a1a1ecc396805504f21ec47e6924b211e26046a78a4480ab2d0c0bc89b880a3131c1ab802d09d2122c28687b10f661eec3b7872d1fa21c2c17c89c711e2052c1978fc502c20e0407d80fd028204e404b80d517621a8c8fb86b50b9a17442038799087a010e31f87df06060a841c283070766073c1258068805b0be45d5401b801a131c00d848b197a1ecc7e8839b0cc60234021802d00a2015405f87a9213205fc52840bf898e122c1cd8663011a05fc50a4055805a0034021801b1a120146263848b197a1ecc7e8872d0736198c330865d0cb6023405f80551a321ea44c489d10b7219340284055898e32f43dd870b0f661cb41ad920d0bea266450a8653065e3f141c080f904de015421382cf06360c341654055898e32f43d9872d13323f1407c87bb0e160d6c197838102961ec490682b10d4a09343b3829900aa103c58440bf898e122c65e87bb0e161ecc7e8872d0736196c05f84a71a321ea404389b70352264205fc0bf010e0a8c263848b197a1eec385835b241a17d43d9839b0cb6023415889a5070209bc13a875d210e03040d4819f13062a34167830d19c503064d284c7091632f43d98fd10736197457691f70d6a174431f40bf810e0d6c263848b241a17dc1cd86610cba02344d280be80ab0d6c263920d0bee015205fc4c706b648342fa82b100aa)))) (q (q (q (ReplayFast.packedGroup 6 0x2d0c1b38135168213240e1848d21262ce209ac6c1009306040058a25166e0d64019801d135210945a084c90b062cf40558049090e123459c83a522fa39e432790b30c86177c0134049801600cc0c08a25003a26a42128b4106b213242c18b3d05ee2cd484d819f1685002e0c081b901f607dc02481cb026a06240058167091606720b3c4c909da14346f987b102ce3f345a5816d16a1002e5bc89b700162dc43d88244826b012427680fb03ee43840e78135091a07240c18367028a04fc67c413581f607dc87081cf099213b428681670269073e2768b79136e002c26587b10a1a1234329917d16c904d6276850d1be61ec47e68805026a2d420e5d1550371012607d81f7067e28cc26481cb146a13ac02490e1145e02fc6848a2683970cfc1b782a5140106760ce89b2830726e40c18b6682cf1ecc3d8833f06d20a8c11a843b1371002e7e683d300162d3a024c96f09b60124034850d145e00241d4404989d61ec43d98fcd046a059c02480bf144d072616289ae83871a3c7fb889e83830a4c8ae41b98302003492f906c836f138422041b187fa36aa0d7c203077a0aa20d4c69922c648f2004c00903b1057e1b682da80a70d94352820f0672132c0a58c9d241a0e8401a87b10f661eec2fb86630ba61d9c39683f300a603c40af41a58bea496a0cfc4130b722a420cec487091612345b881a116c1065e30283fd0716037402783ad1bc10606084800c82f7127416b4177852a06dc8b54165819e0b42056c66b234500f605685ef064200f2016c4f30d4a0d8c10783331a321cac7e688050ece46246258299053e0a7408882eb0cb61b2c2fc85f704aa00b20abc67d0cf2013c0ab41298dba19c406c86990bfa180c094415d8dba182c315410f852e0a540874157884640a41d6842e80e701cc21641419c6647fc1e78e28821f050455e40d58b26009a043c00f021d011606a804480cf009c0339186808b021c02240a1850a18340504155852a456a014c5eb0db207bc10080290612180c367858f0c4900b6107833303e200b462585d5034a02e405b8300822713ec22b40458d82011408987e1171d044e17c8113008b07040aa804515790556022814082a709c454c414185f22a9a09ac4fb08a901163728044825f033c29540db8d4a20143ac876701b61b1208ac1192031044e17a8bb88213033c28190a2820f140c0a883fd019e3c64261410389e646f2080c2131e35026e589809b13b503960cb81990ecd03362fa8702818344dc3d440bd8dba3e1a03bc1311d89006e00d8d8a80eb16c42f4862c808f0cf4023405b81ba11b2026c1b31fc611fc1198108805b026c1148d18803f1334138835704bd0036019800d06960814016400d803e0034015804d00ea05fc02d848b00ee10fc17b8bcd05e2292a03ac075240e013400f800d00d21ec47e680bd06f600b205ec48b00ee030428982f7149501d6026801f001a00ac02d404d8066007c016800d00560dbc37081850312168c9038291159a01a43d88fcd14120f4c5584033803e0034015804d02fe0614019807504f62e2a03ac20713960bcc4eb404d809a00b405e8142809b01340bf9207009a007c006807500d21ecc396818502060bdc20440758056003400f804d17920bdc066404d809a007c015800d00ea122c0c4827b00ed030608d8119149501de1bc8a5680eb2f2417a8b9e809b007c006802b240e013424580690f661cb42028df3081101366088bc913d629ac03b8b9e803f007c0bf80c0803f013415180c1069200b4015867107be0e5c03a812f212a007c8b9864501c9036e32d81c8809b00b4060804d06a2192c09a404d805a003401580fb0066013426491f505f22e8a026c0690f623f3433886dd150e036c026403380662f9a07dd1550059030601691a9018241b206dd24b08a22d52060ce51005901561418054817f122c27583610cc602fc2508c8080b703ec5f3404d809a295a018c4cb011900b6006805b005a00c426481771831016e02d81770059016e006803109921284016805b02fe29ba05fc7b90236045202dc02b001a3044245811906ce128c3318bcd1a122e8c17c818917d500c6006802b0062016c60980690f623f349258a7102fe00b202dc031005a05fc02d800d005602fc245808d0736198c6848a4a817f0bdc6848bc880b700ac006817f00660234026c2f9147900ce17c8b9e806300340188bed005a0604378802d068600ac0068c1314e211448ca8b6c806300b4006802b006202340bf818914ad00c60c48be6805b0034018802d0996481c043805a805b00c4006802b006601344f589f109160e6c33189cb05f21b944df907700590136015800d006200cc026848b00d21ecc3968fc51a9e0bdc07c80bf174a15345e740bf8736196c04383270c961b941ce404d85f2021c5cf4033889601344f589f1018227bc2458069073600d401987b30f76198c2e5826f1fa21c2c17c89cb0d66262c4df863d002631b44d884a7133d0136225801d01b601a43d987bb0e5a1c2c6a782f7009a29c45d28bcf02262c9c2538b6d00262b4a026c44b00d21eec38582f70f661cb46a78fd1091613a41ad839b208a483432e866104de040408380bf179a013422d40bf9fa20d6c9068101022602fc5928ad1094e004c5b540bf86b6483401a80bf0d6616fc45383928227194c0034107803a) (ReplayFast.packedGroup 6 0x3fc395811b1f9a04fc8c440998bc6003202fd0930835002602184cb00560034031805f01322ec460f833501fe046c00482de813300ac006804b00c62eac17c86c117e5010e021800d0052050c02589f4808700ac0a7800d015610940c48029013208940214099844a46e45f840658016018c10389b880771b74338803a80c70674006405f8996114202ac487091a06845cb403b86ea036405483971bea17f42dc8de5007501260a681ba807b0c2c92b403380c607f2018d16b035e16d40e3800f201900a6006848b00be060408380310052132401980ab031200f451c81191be6160c228816f16f60d4c00580b5050a182c0648268807b003401984e30156017c0c0848b09d200a4264850d0f663f443d88fcd0062041c17b924b2152474451b863d0b960dd43c48ee7083e0eb425c83ff02ae099402886d48067017c0c0848b09d200a4264850d0f663f440188107001a1b740e7800b08a225c46218049140500a6018802900be0604083800d148600cc4e281891722492c7e687710dba073c01e800b094e2bea019c119020e122c265801d08a205bc5c8800b016a0152018c05f0302041c24584e90062132428687b11f9a01940c48033147205b45c9406580be060424584e90062132428687b31fa21cb43d88fcd020e0034234803300ca2e4c4e38a45052e1bc419e8c691e16310c6aa803d012618f42e580b515fa056c07682270131019602f8181091613a4264850d0f663f443968107001a02fc0468a3912e2116451b82970de231a47858c43006e18f42e58a1302b6197c1138d1f1dd100ce24584e9099214343d88fcd020e492c52280650b72280a018c05f020e00340188189006610945c840338062017c0c08107001a10945218bb10232492c80c8fcd0bea1dc40588afb094e10b4068800a8063017c0c08107014600cc52189c500622ec2051c05f0302041c0518a39172600c44de40a380be0604083800d0146007405ec5e31485028e2f189c48133347c041405f89160034274846905620524264833700be028c055818902fe14343d98fd10d6a1acc2e587891dce1b7401e80bd1a3e04c417c809905723b02051c05f02920cdc264848b09d2081c28687b10f663f347e886b50b96028c0df86e31ebe05544c4904b12d506fe83680a382920cdc264848b09d214343d98fd10d6618f435a85cb00be0ac400686dd014605542d881bf2335017e0a483370992122c00684e90a1a1ecc7e886b50b9603ac0a483370992122c274850d0f663f44359863d0d6a172c10382b108d2141c0c081ed052e1bc4316862902aa16c41a785f5091613a428687b1100a02fc04686c3074625cc32d896f100e017a0f6c20703de070e103808d05f225d20a4c00d033a0522014c0290019052600681c3031210940f6800d038605240bf8425031202ac05f82f9177629741b88119203217d40648fbe829300340e18425031207b40f8800d038610940c480ab091613a435282f916b629741b2814d0232160c0b684a10e6e1ce47e680b102b21ca438387b1162a2f8c23a8511238a0f34159814883e305fc0e1c207001a0be40f88033052e1bc44fe80bf13a2061400a897f0616046485690190cb617d48d081c283e3178c4ee41ef85f2277a0f6c2f917f100f62f78461007907762d8862c83b316e409441bf807a06fa081c4ed020504060058b3e80570ac401540a5814a04020ebc35704f907562ae825c823713b408d850c839f1b74142860b150e199c0e141bb853645bc6c541b987061ad207dc0fb135901ee107814b00f502be0578b56836f08841c04107801a497c08382b107da00aa0dac493204d041e836800d0562041c015411ba32e1eca083c4db02a2140c1c58107023612ec000849d085506a61e68f92826b02040da411b80be496a085d21b1bf101a629985310d01014e2d48e0e805700ac24581b900160604029806906d204d422f4069891604641b184510942128c32d84cb099200340db846903aa06ec08589d1017e27f2029c1b900a61bc40124053801a06e40c0800b005606dc245833f08d204c48aa81a90de206ec085806912e628540298a5280d31324034876f0f661a8c1ae80bf0236288c4c08d01041e0cec6718299060d042e32986f1067e369c0859175059a0c4c15382a507120b8c6e485310d021a620ddc33f05b60c546a441a994a202fc53e41679a12064209ac36308d2114408c84a10946196c75a9249204900ae0dc802b051a00340b380c58de2168a015c00b030206e401581cf03520d8c2768033026a0a5c19f915503761bc42d18313018a338c39b87b302e204fc28640c58de20314243848d0ca6459460240c5a3fa044460f8df3190203145e941bb801606e401581810066073c0d4915506c6053414b833f134227d44fb820f0d460cec00a89cd07a6045c39b82d5215906a64bd803314ea0a5c19f81bb24a229dc1b286f10ca60e241898ce32316202429381a8839f06240dc41cb81ba070a0e4c5b90d41070e314862b0b4e013a0e0c33f038100ae025802a83471824315419f891a05ec4f1419d87fa08e20c1c72d1fa2068a0b3c3150612352209ac4c905b1012e1128325009503ee36089b68093172c0aa4033910a03ea005c049001606045128033167a122c09a8b41099202346f98b431ca22cd2019c00b006601240c08a2503da)) (q (ReplayFast.packedGroup 6 0x8a437882f70055048e17a822c820b05040d4815903a638aa075c15b02f203ec20c80ea81fb0bdc17c823481e3025c05e83650145025e1ad835700c902560a3804a8023179c2334005830a00440678c95000a025417b8234812b061417c8010800b0dec0678005051e325487d80950b723afc6b2806f092902560678c95030a095a002c005019e32540c2801105ee095c11f85b9052a0ddc30690c7026a05f2002c17f008a061400880f7019e325412d82b1032e054c0b28199024e091c02289a5030a048c3b88773100a1d9c3968fd123a6001411c826b020a069408f4005832a453c6348c431e1603c407e85550c6600140dc870d0b9e0c8a002c195020a17dc18180050fa2025404b910e833306140678c95041e099a0b2c04504fd054e17b8226824f0614008817f019e32541238197024e01144d281230ee63f440b281e921521ad42aa815304d6047a0a9c63302461dcc39687710eb2066412d82b1229e03c40a985f90bee0c1417b86fa82a709641388152832f052c0a8c2f70471049e02289a501ee096c0c287670ee2048e253826681ef1a94351807280b701d402d401182fe011401584ff02a2055c15f8011033a10640cb81ee80230afc2ff80cf09fe0a3c0088127074e3c64237807502190046052828f019e0044017802301da02040b74011814a0a3c15f86050bea0114015815706f6028c0678c95045a0d84008812302fa0c4c184831501ee03e4121914f1d72172c395863d047a201436282f50cb6070c21481bc850301140158157021207bc20c819c84ff0bdc114427d97be2754278811919f109ee1a382a70c8a0b220e9c1a9079638da0d4c14102b20f841e48e2c82b30f941f181a8828305048ff83e707a23e2a03cc07905dd015e0ac84450512015a0acc44502b20f641e08e2c82b338941e68f688083075c17c819c800f0a8c1b98151068e001c8008fff0c8a017402081d2828f0be40f64145808a06c202cc05912da061c0ac4059828e05144cd815909a61bbc02c89a103ca269c925873b10160be467a89970cb60ed20a3c49b02b105160c7815880a7014c0a381451c0909e600687dd020d09de0f7819d0832055a13ac119001909ae12281590186007c0ab42698aca15ac3164267833a054e17b81b8801300240a9410f8012043a022c0090089026e004809a84cb00245e8425f8012479212ec009238d096e00491be84af0024869425380124562128c00915d5093e0048a30849b00245ba424b80123052122c00913f108fe0048b4c847300244e7423580122e0a119c009179508c60048bc2845b00245dc422980122f5a113c00917b108960048b2884430024601421f801229ca10bc00913e5084e0048c0e842300245f742078012306a102c009183908060048a6483fb00244be41fb801229b20fcc009149d07de0048a4083eb002452d41f180122fd20f7c00917d107b60048be083af002457c41cf80122e820e3c009174d070e0048b8e837f00245d641bb80122eba0dcc009160d06c60048b2e8343002450f419f80122c8a0cec0091625060e0048ad483030024553417b80122a620bcc009151505ce0048ab482df002455e415b80122b6a0acc0091345055e00489da829300244fd41438012279208fc00913d9046e00489c2820f002456e40fb8012263a075c009159d03660048ac6819b002421c40c980122da2061c009136902fe0048b6e817b00245ac40af801229e2055c0091811028e0048bf68133002453d408d8012305a039c009184101960048b7680c70024598405f8012302a02ac00917f9012e0048b98808700245b1403580122c6a015c0090056126c5fa402b80122fd4269800907322fd2014c6ab0d5a009a00ec309089d00360048a0c801701cc806400984320604004802b001a010c004802b006a015422c84c9001613ac006804b005225ec8cc81830e661ecc401850d02f6007202ac0090056003405e80350a0e16140068009006a012c02f805509961b044ba4055806a002c00486c100a9017e4bf820714e901560e18a58806b0024015800d006a010e014804b147d00d60058043066e0034075805f0b96122c01a404380120be40068189084a297200ec48d14c5002e00680090056018c522804b14ee081c4c0818905f2297a004c00900860074264800b0146019200ec0430012002c02a84cb003a081c0bc872d023e02ba02ac0090016015417c80fa80ab0034025800900160624014805480cb003402583670016160c4d9818900ab0be45ab40438012018c006804300ca012c5b9404380c6002c0c482f916b90026015800900860264264808d09da003402580a303061ecc02a850c8133010c004802b0992023400680990096270419b800d099202341b180ab13b20e0c0cf81d681570034264808d052e1bc405589e3091a12d2055c6f1052e06c406185cb01990266264808d0d5e00340a7818901d6017c05882250b96429c0dc8b8c80bf0cdc006814f031202ac075822502b2172c01a82f9091a2f7a021c00906c600ac0218029001a018c02f804b1755010e0158029001a018c021800d00c6053c0c4822517560be45f9405f801a0cf426484ed00c605e407f872b0e66046c7e68803090e12340b982d7016a00041358c068087012c4fb40098056010c0048029001a0264051805f1751028e265833502f2) (ReplayFast.packedGroup 6 0x83c10987671f6e18cc238408d832200be1b9808d0076029409780cf024a0484079802f007e03b2046c3730076029409780cf024a048401780ed0102065a02fc0c91fca094202cd1a90321012612691c3040d0046008815702a200440c8804900b2029401d8373019e04bc0928121005e03b404080fa809300440ab804902920d6c022821d011a1eb4061826b094e047c3b88805000a496c02f8216809300440c88049235208e2046c0110321012600882f702ad004600880c30f5a07f404e82390092046c08b836b008a091404a808d00b200ec2d186e10292083408e90190ff2085c2fa87a901a2098408f4049813a0bd411c40118022046c0228245012a023402c86a3013a08e4024818503f9012614d820f06ba053402491c5042e1cdc7de90e70291004601d80c506de05240c281fd012a01641078045048a023401d809d047204740e882170ff245243d4811f0de200440b240958002025404ed15502920a5c37880fb013a085c277821901860d942dc8185081a07f431580d702da17d439d880b220e079a04ec5b9052e0054188830f06161bc401b80a706d219dc27d815505d6478c34f80d708f217cc851841501c2011a043c0b9016e0954043822a809b0274026406981fa012a021c2a70c8a042a00ec69900d237e2000c6f107da00dc0af818f008609cc00683ed0de200dc0218273051a168c0c483131ffe00742f080010b6e0352000c3ed051a1bc42d1818906820c546a48043006e09cc00e818f02fa0d4c18984bf02be123c0738227047213cc07a80db000203e411d8cf91dde0994074869a81eb0a3437885a30bc2010c1898fff01e9039e1f6828d0de2168c0c48341062a010c01b8273003a17840c7817d06263ffc1a984bf02be039c07ac0e101ea0356350869f01aa18aa07ac6150859039e6a48117091e09cc06d80f9000208ec777869b01d2040c67c80fa8003316c13d846b000100760c7817d097e00dc146801d012605cc07d810701ce31a2075d149055d010e3788341051a168c0c7817d03120c4c25f815f006e0fb4329849300860b2c13280f901f6453c3958fcd00ca462400640db8596014c322813101d2452c030403b852a00ea04cc045005609340d882bd0489023619e833b00b1018e0318419011900ee087828f04de0a5c14280db01ea064414080fb008a00ec078815b134a0e043b9872d0ca61344111914f18d2172c07c8093059a0edc21080ea80cb081404c91c300c903d6156810e81b70a5c12b40d58c6e0352024c35f0091004627d801080430a3c01040d986ca036a016c14b0059021e0c981a68033006404340ab85f207da04fc2f9020100260048178812b08e417a811a80a702540294081810201f4011400183e60fec0004095827204fc09e8e0680bf17d48bf405782b20bdc11c81b9083208ca02ac3f9020a0002025c1230385011e1fa8057000100d61a4809e8027136c268833d0e5a3f440238161188612e48b44001806a00040f6801305ce2f92009c0350002004c0538be2802700d4000804b14aa0d9c0f686ef00260c5c5ef401388d2004c0a184d1000200d40f686ef04fa31c407c81991711012e0008035030e07b2021c2870366387201ac18f0de2017c39b8035004a061407a820121ce010a01ac6f10026050c025819b23321ccc40180350832015404a80f5021e004c0a1819b09a2012c19a80d90b72098a04ac2f5009500d601a803705ea03d202fc01302861cb404a804b01fe466420180ab099e017a04ac6f10026050c19f8025052e049c09d85a280bf221402a4043a2aa017a009c18b000206240f640078bc217f43144001802600043778007062e0632009c0a7002610cc0004013802600040c586ef0086301408c9019159217d414a81fe8087050c26884f300021bbc1ad84d30762126c258804710121cdc67a81710cb61a6c31e81391d71004e00081870dde0be451d849b0ca61a842dc8a068003000402f8007a1da0652000c1a506fe000417b809501ea03640038013006a010c02280ab003e042402a41a5808a02ac1ad820105ee03d40d2822101b20be4644804b1f9a04b43b88043094e00d403882490285069617b80f50cee0dfc04a80d90b7206d20cdc0450155063602f819b028606945ce8d0901ea063417b8be4834b06940cd8143031a017a0cdc19b181a017c3a38b9d0d82069617c8be48337017c0cd818f17c9066e0cd8c068333134c24d8199196d066e02f81a518861fe47e6924b0335069602f85cb0dde0554565419989523ada053c6af014e0fa409340a7814e01120cbc16f05f206020cac2f701e9029e24d80a682870f1c0a140f5846206545d9819709a603d424d81e5178d065e0c38230832b063c11840f5949208c41ad82f916fa2abc3a38bc5066206547f9918920323f342fa80f4832b08c417c8b7d0e8e2f141988aaf06b6065467a8fad0cb617d40cb811123123f3407ac771070209bc07a419584620be45be8747178a2024405872d0e76462409c914f0329065e1368230832b062c4e4417d806e049a0b2c1dd0395026e04d81ee82b309dc0f8414786620cec0ce4127808a08a409382f703e1049e0938045030a02ba093c12702820114114814705ea06fa0a3c04502b60114114835f052e070403984f321ce1cec40585b90ca641043154141808a09fc0154127808a))) (q (q (ReplayFast.packedGroup 6 0x90c00880390016342405b400b80360dfc015801f0136004c2dc81cd0ee63f443b88805001600d42e58223093e1e8431886c90b02133401482d30076046433287e90fd6421c3cd80d3019a3d5a01cc03100360dfc00f80350b9604e4121801105f200a4684808c8063006c1bf802b003e004c014809b006a172c17c802d011a0a8c01791890e6e3f443588c430c7a39dc008402f80060684138824e805b0dfc00f8003039a088c10d8771099a00447e69189016e497c0fd402b83b200a600d837f0055006e01a803b0052006c016800500a2199c727402d803600a409380350b7200ec0c481c1067e0fb437885a3002216d431580d7062617d417e86990596043407c914f0e5a202439b800304ca01948c481f92302087a00dc029024e00d42e585b9005a1bc40c48011067a134401c801b0d3218f435b87f910023f343849199005d006e01c803b0b721bc406b862b006a164c00d9049004e15a424981c8805f000c0dd823521ce07da00dc03b0cd200c400182650072049c0c480110b7200ec378862b0bea06ac1a9802f02060fc405382350036071a01cc03500764574028830b0cce4682016c029005716e400286dd012900a601a85cb008a00b4008802b015a026401a85cb0b72000c01d804504320da401b86f1054a06bc027862b06520214045808f04161a6413480e10ce219dc04187f51e32064c23280f9007202bc03981bf0052093201cc00309a2453c39587331f9a200c03286b7057207dc0b681c6805700ac0168003067e0642015c02d002200ec01a85cb008a0054015824301f210da016cd090312000c0fa80350b7200ec1f78211023202b426f8129014600b402080bd009602942f485e1026e019c03e8038809717dc2fc800303ea0d9c022802b03860cdc0a686a3006a16e401d819d009e083c0f787a90ff23f343b38175053e0a7404340418076076c04881ae806b055436e86f1000a0fbc0aa86dd0de216e401d86270bea00b40098005003e000c3068035043e13bc04d81550dba1bc400985b90076189c2fa86c9101a1c2c001824f000a011425380b7034201c402c403580063eb4405873b0322492c17c8035038d00b600181f5014604541084029828a00b4125400b8076485c358849f0b96002a009c005008a025c684805880173f3c364400584ae004c002807100d10016009814f000a16e4001803b008201a41a4821906fa002c31386050bfe0bf4071400b807604d40228617063a16d4014800b0be608242e2807d085a031c0e240418026497c03440058006010400280b10321001600181910082001492f804a800b010417b8004809b099403b4005803e051c002800303f2089c0dc84f3043208fc13884a701021dc4089826480830104022803b043216e40aa862b081a14fc06e817700d1012601d805a8083000c03480710321007e022801f037e0be4015401f808a00ac0a08d090091004e0018190800b0104001c003030a095c001812702fe061400280bf008a004c0aa86911afa042402b4013803e16e430b8012803f000c09381850b7202fc0bf80110076011431385cb009a496c02b40138076035c31680bf0ca6000c3d680450d3216d40d681090be5001600187ad01860314002805500fa038424a4005818a030c05f818506f6000c0b581270f5a00ec10181b30192001400980cf0a060bdc11f81b9003e428c04e40138006049c1168211033a1ee4060880903de05fc00940c982a6028a062c1850006095a061c185000616e412b40bf830a000c03440138026004205cc3f7085900c637885b90c5618b430686050061026e05c835906ae0d5404d8c7f1e7e07e205cc25f0006096a05bc06905f2000c0fb40a783760bd411340a189e60ad204ec1fb000608ca04dc24f000608fa03dc1890021018e11b84b71a19017e10a805d0e2d010612e825f03e900be0fc82f503ed000e8d48185014e00bc00181090f5a017c0bf801100c6027402c804080c706c4138824c80bf1eb40788109000600bc053805f0362092c7f2817f0021017e3d680f10212000c01780a701ee0f140bf801105f2018c02f821a809f013c0f081ae800700bc05380f705a607c40bf807b0f5a03c4084819d017a083c00884d10296051c04d81ef24b2175c395872f227a1d9c3ab8633045e15740ea863f00060a843ef407b8212029c0f88011005e06740f787ad01e201ec05e409983860eec0f8409785f206ea028c6dd0b72057431580d70b6a014204ac03b0345024e028846c811b040413881d680770f1c01d40819db206da004c00902dd00d601a84b7044900d601d821d006a02fc00f925f042500d6151837101a20f5c050860d218e078c70882ab00690166040819080930164040808d002206c40578073009213ec049824d094e0af43b88457049501260248093825a056a024c24d094e1dc47e680488103023402c80f700220cbc0a583730f5a02040d88073049a026413884a7041e092c3b8925b0bea0362040c7ad012e0dcc0978121019e140c0848081012a018a040c4d10076313c1118093001203b491f8080812b04243d680050562017c04a8008813b106413880c8812b0dcc09780cf0076140c2dc8135247e03ca02fc4d1065e052c1c08fd900be1dc42aa80e5012a067c11285cd095a3eda04ac32f0702052c3b880e509a23f642aa84190b9e) (ReplayFast.packedGroup 4 0x1ea008c00b00060034022815b0de2004200ac6f10016000c0228015002e0064129815b001a05cc13a8103002300940c4818107e2004200cc219001605ea00bc6f10076003c315800b0b620bd40c08001067e168c32983131bf100560058182801f006c00786f1001600ec00a8001067e168c18980170b62185402182ae802f002c17e801c802b0624008800b001e004c093400f80361bc410c800b00760da401281890022003c77a81110016000c022801501fe00340838367020633e40ad401580160602007c3690076005400f867503121bc401280371e0e07ac89082e5002e003c00c80ed00a600cc059401f861600f425582e880370864005803b00360da400a8677061600f4174812b1e0d006e378801f0c2a00a4077801b05fa1a62014c01f0b821bc401d8045003600042d185f3063a15b424c401f80361bc401d862d0b6203aa00dc1890022049c0058013800600340b9810701420602005c02907ae006c1bf802b003e004c014809b006a172c2dc803b008a002c33a81e105da0444018831d035e00b41ed87f91886497c008402d86fe004c017802c806300a400581e100360dfc015801f002600d42e580030bde3afc04f80ab0706474417c84cd039d002e0148035001602b4030400b8062006c1bf801f005200d42e582f90272)) (q (ReplayFast.packedGroup 3 0x241518fff014a008c00980dd05fa19ac0b140138b6e00241518fff068e000c01d86270bc201741768599212a3b7c0134011801e01fc10c800b1e0e0384216400f801a002401d803f05463ffc004800b000601e4044806f05da19d43358132801b002401d803f0016003404482ef00de16b2006d14900120a8c7ff8497091204ca004c00d00020024002800302cd0026006800b00020864004800300761b747de80a900990036000800b032d00068aa80150016000c01d800d0002044408b806d02e5000600586f10076003c315801100020cfc2d183130ca6042a008c00b020e000c006836709e60044022815b0026) (q (ReplayFast.packedGroup 2 0xc0ef8005016a1c5c32d8278802700ec0058009001a037c000800303220d341208063004100462d8861f0c3602e402f8240801f000400481df000a02b4024400d800e00240008003007602ea003c0010016065c00480010076003400286dd000e01d40358e4f01250036004803b007e0034007807f0022) (ReplayFast.packedGroup 1 0x3c70076002c10c8009001a037c000800303220d340ef8005001e0044065800700263c1c8f7804700aa114c0b440138026002c004800d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29253 : (runProg 6 (evenMask 217) (s29253,get4 s29253 0) p29253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h28 h56 h64 h72 h76 h80 h99 h103 h104 h106 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29253 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1036 u92 92),(R Z5194 u20 20),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5760,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2817 120),(R Z6712 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u72 Z179 72),(R Z4266 u20 20),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u120 Z1234 120),(R Z5314 u20 20),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R Z2237 u99 99),Z6078,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3051,Z7089,Z3051,Z3051⟩⟩,⟨⟨Z491,Z4479,Z491,Z491⟩,⟨(R u29 Z1475 29),Z5444,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6289 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3327,(R Z7537 u99 99),Z3327,Z3327⟩⟩,⟨⟨(R u80 Z806 80),Z5072,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5592,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2586 49),Z6541,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3637,Z7752,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4139,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1107,Z5220,Z1107,Z1107⟩,⟨Z1975,Z5868,Z1975,Z1975⟩,⟨(R u120 Z2879 120),(R Z6840 u104 104),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R Z270 u8 8),Z4325,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1278,(R Z5342 u20 20),Z1278,Z1278⟩,⟨(R u45 Z2298 45),(R Z6140 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z7202,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z550,Z4535,Z550,Z550⟩,⟨(R u93 Z1496 93),Z5475,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2490 49),Z6384,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3382,(R Z7563 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5096,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1736 u42 42),Z5620,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6572 u99 99) u104 104),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3719,(R (R Z7795 u64 64) u99 99),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4172,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1145,Z5242,Z1145,Z1145⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5996 u99 99),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u124 Z2973 124),Z6918,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4380,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1350,(R Z5372 u20 20),Z1350,Z1350⟩,⟨(R u109 Z2326 109),(R Z6202 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3209,(R Z7319 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4599,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1528 93),Z5519,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2516 113),Z6426,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3489,(R Z7626 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z931,Z5121,Z931,Z931⟩,⟨Z1819,Z5666,Z1819,Z1819⟩,⟨(R u113 Z2708 113),(R Z6608 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4211,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1193,Z5268,Z1193,Z1193⟩,⟨(R u106 Z2185 106),Z6036,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3016,(R Z7002 u99 99),Z3016,Z3016⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4445,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1380,Z5418,Z1380,Z1380⟩,⟨(R u109 Z2363 109),Z6244,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3297 124),(R Z7503 u99 99),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4704,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1566 29),Z5545,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2549 113),Z6466,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3553,(R Z7684 u64 64),Z3553,Z3553⟩⟩,⟨⟨Z971,Z5148,Z971,Z971⟩,⟨Z1835,Z5712,Z1835,Z1835⟩,⟨(R u120 Z2764 120),Z6658,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3882,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1040 u92 92),(R Z5199 u20 20),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1936,Z5781,Z1936,Z1936⟩,⟨(R u120 (R u103 Z2821 103) 120),(R Z6763 u64 64),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4276 u20 20),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u72 Z1239 72),(R Z5321 u20 20),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2247,Z6086,Z2247,Z2247⟩,⟨(R u124 Z3083 124),(R Z7094 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u106 Z503 106),Z4506,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1484 93),Z5452,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2440,Z6354,Z2440,Z2440⟩,⟨Z3337,(R Z7543 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5076 u20 20),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1654 u92 92),Z5598,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2590 49),Z6548,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3644,(R (R Z7769 u99 99) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z4147,Z35,Z35⟩,⟨Z1116,Z5224,Z1116,Z1116⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z5962,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨(R u120 (R Z2890 u104 104) 120),(R (R Z6848 u99 99) u104 104),(R u120 (R Z2890 u104 104) 120),(R u120 (R Z2890 u104 104) 120)⟩⟩,⟨⟨(R u72 Z287 72),Z4334,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1292 93),(R Z5350 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2314 109),Z6150,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7208,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z557,Z4548,Z557,Z557⟩,⟨Z1500,Z5494,Z1500,Z1500⟩,⟨(R u49 Z2497 49),Z6396,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3434,(R Z7589 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R Z904 u20 20),Z5102,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u106 Z1753 106),Z5641,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u120 Z2660 120),(R Z6580 u99 99),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3735,(R (R Z7802 u64 64) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4186,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1149,Z5248,Z1149,Z1149⟩,⟨(R u109 Z2128 109),Z6004,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2983 124),(R Z6950 u99 99),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u72 Z332 72),Z4404,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1355 u92 92),(R Z5380 u20 20),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2332 45),Z6210,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3235 u64 64),(R Z7382 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4614,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1532 93),Z5523,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2521 113),Z6434,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3496,Z7646,Z3496,Z3496⟩⟩,⟨⟨Z936,Z5128,Z936,Z936⟩,⟨Z1823,Z5674,Z1823,Z1823⟩,⟨Z2731,(R Z6618 u104 104),Z2731,Z2731⟩,Z3794⟩⟩,⟨⟨⟨Z113,Z4220,Z113,Z113⟩,⟨Z1198,Z5276,Z1198,Z1198⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨(R u124 Z3028 124),(R Z7010 u104 104),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4451,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R Z1408 u92 92),Z5425,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2383 45),(R Z6260 u99 99),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3303 124),(R Z7511 u64 64),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z722,Z4732,Z722,Z722⟩,⟨(R u93 Z1580 93),Z5554,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2553 113),Z6474,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3591,(R Z7735 u99 99),Z3591,Z3591⟩⟩,⟨⟨Z984,Z5156,Z984,Z984⟩,⟨Z1858,Z5720,Z1858,Z1858⟩,⟨(R u120 Z2773 120),Z6666,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4123,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),Z5208,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1945,Z5805,Z1945,Z1945⟩,⟨(R u103 Z2830 103),(R Z6798 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z244,(R Z4294 u20 20),Z244,Z244⟩,⟨(R u72 Z1244 72),(R Z5327 u20 20),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u106 Z2270 106),Z6094,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u124 Z3090 124),(R Z7136 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z512,Z4516,Z512,Z512⟩,⟨(R u93 Z1488 93),Z5458,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6366 u99 99),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3351,Z7550,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5086 u20 20),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5606,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),Z6556,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3671,(R (R (R Z7775 u64 64) u99 99) u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4152,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1127,Z5230,Z1127,Z1127⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z5976,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R u49 Z2895 49),(R Z6856 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z293,Z4352,Z293,Z293⟩,⟨Z1307,(R Z5354 u20 20),Z1307,Z1307⟩,⟨(R u109 Z2318 109),Z6178,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3180 u64 64),Z7285,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z561 u76 76),Z4556,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1504 29),Z5502,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),Z6404,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3456,(R Z7599 u99 99),Z3456,Z3456⟩⟩,⟨⟨Z908,Z5106,Z908,Z908⟩,⟨Z1761,Z5652,Z1761,Z1761⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6588 u99 99),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,⟨Z3758,(R (R Z7814 u64 64) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4196,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1155,Z5256,Z1155,Z1155⟩,⟨(R u106 Z2176 106),Z6012,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u124 Z2987 124),Z6957,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4422,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R Z1359 u92 92),(R Z5388 u20 20),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2339 45),Z6218,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3260,(R Z7492 u99 99),Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4619,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1536 93),Z5531,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2525 49),Z6444,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3503,(R Z7654 u99 99),Z3503,Z3503⟩⟩,⟨⟨(R Z957 u20 20),Z5136,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1827,Z5693,Z1827,Z1827⟩,⟨Z2751,(R (R Z6628 u64 64) u104 104),Z2751,Z2751⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4247,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1203,Z5284,Z1203,Z1203⟩,⟨Z2206,Z6062,Z2206,Z2206⟩,⟨(R u124 Z3032 124),(R Z7033 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4465,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1412,Z5432,Z1412,Z1412⟩,⟨(R u45 Z2395 45),Z6270,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 (R u120 Z3308 120) 124),Z7525,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R Z747 u16 16),Z5060,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),Z5575,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2557 113),Z6484,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3614,(R Z7741 u104 104),Z3614,Z3614⟩⟩,⟨⟨Z1018,Z5164,Z1018,Z1018⟩,⟨(R (R Z1865 u99 99) u104 104),Z5741,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2777,Z6680,Z2777,Z2777⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4132,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),Z5212,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1969,Z5816,Z1969,Z1969⟩,⟨(R u120 Z2870 120),(R Z6820 u99 99),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z266,(R Z4310 u20 20),Z266,Z266⟩,⟨Z1254,(R Z5335 u20 20),Z1254,Z1254⟩,⟨(R u106 Z2279 106),Z6120,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7145 u104 104),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u12 Z519 12),Z4529,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1492 93),Z5464,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2474 80),Z6378,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3359,Z7554,Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5090,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,Z5612,Z1712,Z1712⟩,⟨(R Z2626 u99 99),(R Z6566 u64 64),(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3690,(R Z7783 u99 99),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4166,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,Z5236,Z1140,Z1140⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z5984,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u113 Z2939 113),(R Z6868 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z317,Z4367,Z317,Z317⟩,⟨(R u28 Z1322 28),(R Z5362 u20 20),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 Z2322 109),Z6194,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3205,(R Z7311 u99 99),Z3205,Z3205⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4572,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u29 Z1508 29),Z5511,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2511 113),(R Z6416 u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3463,Z7614,Z3463,Z3463⟩⟩,⟨⟨Z925,Z5114,Z925,Z925⟩,⟨(R Z1788 u39 39),Z5658,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R Z6600 u64 64) u99 99),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,⟨Z3763,Z7844,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4203,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1170,Z5262,Z1170,Z1170⟩,⟨(R u106 Z2181 106),Z6024,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 Z2992 106),(R Z6993 u104 104),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u103 Z344 103),Z4433,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u28 Z1369 28),(R Z5407 u20 20),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2359 109),(R Z6232 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u120 Z3292 120),Z7496,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z688,Z4687,Z688,Z688⟩,⟨(R u29 Z1556 29),Z5537,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2529 49),(R Z6458 u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3536,(R (R Z7666 u64 64) u104 104),Z3536,Z3536⟩⟩,⟨⟨Z962,Z5142,Z962,Z962⟩,⟨Z1831,Z5701,Z1831,Z1831⟩,⟨(R Z2757 u56 56),Z6648,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3823⟩⟩,⟨⟨⟨Z141,(R Z4253 u20 20),Z141,Z141⟩,⟨(R u72 Z1230 72),Z5305,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2219,(R Z6070 u104 104),Z2219,Z2219⟩,⟨Z3038,Z7085,Z3038,Z3038⟩⟩,⟨⟨Z459,Z4470,Z459,Z459⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5438,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 Z2411 109),Z6278,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3320,(R Z7532 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u80 Z756 80),Z5064,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1594 93),Z5586,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2576 49),(R Z6534 u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3620,(R Z7746 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z1025,Z5185,Z1025,Z1025⟩,⟨(R (R Z1869 u99 99) u104 104),Z5752,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2805,Z6694,Z2805,Z2805⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1037 u92 92),(R Z5195 u20 20),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5774,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2818 120),(R Z6723 u104 104),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4270 u20 20),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u120 Z1236 120),(R Z5315 u20 20),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2238,Z6080,Z2238,Z2238⟩,⟨(R u124 Z3079 124),Z7090,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u106 Z492 106),Z4492,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1476 29),Z5445,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6292 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3328,(R (R Z7538 u64 64) u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u80 Z807 80),(R Z5073 u20 20),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1642 80),Z5593,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2587 49),Z6542,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3639,(R Z7753 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z5221,Z1108,Z1108⟩,⟨(R Z1976 u104 104),Z5954,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 Z2881 120),Z6841,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R u72 Z275 72),Z4328,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1281 93),(R Z5343 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2305 45),Z6144,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7203,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z551,Z4536,Z551,Z551⟩,⟨(R u93 Z1497 93),Z5476,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2492 49),Z6386,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3384,Z7571,Z3384,Z3384⟩⟩,⟨⟨Z883,Z5097,Z883,Z883⟩,⟨(R Z1737 u42 42),Z5623,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6574 u99 99),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3722,(R Z7797 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4182,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1146,Z5245,Z1146,Z1146⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5998 u104 104),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u124 (R u106 Z2975 106) 124),Z6946,(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4385,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1352,(R Z5373 u20 20),Z1352,Z1352⟩,⟨(R u109 Z2328 109),(R Z6204 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3232 u64 64),(R Z7323 u99 99),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4600,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1529 93),Z5520,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2517 113),Z6428,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3491,(R Z7643 u99 99),Z3491,Z3491⟩⟩,⟨⟨Z932,Z5122,Z932,Z932⟩,⟨Z1820,Z5667,Z1820,Z1820⟩,⟨(R u113 Z2713 113),(R Z6610 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4212,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1195,Z5271,Z1195,Z1195⟩,⟨(R u106 Z2186 106),Z6038,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3018,(R Z7003 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u72 Z385 72),Z4446,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1400,Z5419,Z1400,Z1400⟩,⟨(R u109 Z2364 109),Z6246,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u120 Z3299 120),(R Z7504 u104 104),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u80 Z708 80),Z4707,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1567 29),Z5546,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2550 113),Z6468,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3559,(R Z7687 u64 64),Z3559,Z3559⟩⟩,⟨⟨Z979,Z5151,Z979,Z979⟩,⟨Z1836,Z5715,Z1836,Z1836⟩,⟨Z2768,Z6660,Z2768,Z2768⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1041 u92 92),(R Z5202 u20 20),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1937,Z5782,Z1937,Z1937⟩,⟨(R u120 Z2822 120),Z6766,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4278 u20 20),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u120 Z1240 120),(R Z5322 u20 20),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u12 Z2249 12),Z6088,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 Z3084 124),(R Z7106 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u106 Z504 106),Z4507,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1485 93),Z5453,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2456 u64 64),Z6356,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3339,(R Z7544 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5079 u20 20),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5599,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),Z6550,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3645,(R (R Z7770 u99 99) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4148,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1117,Z5225,Z1117,Z1117⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z5964,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨(R u120 (R Z2891 u104 104) 120),(R Z6849 u99 99),(R u120 (R Z2891 u104 104) 120),(R u120 (R Z2891 u104 104) 120)⟩⟩,⟨⟨(R u72 Z288 72),Z4336,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1293 93),(R Z5351 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2315 109),Z6164,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7209,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z558,Z4550,Z558,Z558⟩,⟨(R u29 Z1501 29),Z5497,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2498 49),(R Z6398 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3451,Z7590,Z3451,Z3451⟩⟩,⟨⟨(R Z905 u20 20),Z5103,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1754,Z5642,Z1754,Z1754⟩,⟨(R u120 Z2661 120),(R Z6582 u99 99),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3739,(R (R Z7807 u64 64) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4187,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1151,Z5249,Z1151,Z1151⟩,⟨(R u106 Z2164 106),Z6006,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u124 (R u106 Z2984 106) 124),(R Z6951 u104 104),(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4414,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R Z1356 u92 92),(R Z5381 u20 20),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2333 45),Z6212,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3237,Z7390,Z3237,Z3237⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4615,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),Z5526,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2522,Z6436,Z2522,Z2522⟩,⟨Z3498,(R Z7651 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z953,Z5129,Z953,Z953⟩,⟨Z1824,Z5675,Z1824,Z1824⟩,⟨Z2734,(R Z6620 u104 104),Z2734,Z2734⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4231,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1199,Z5279,Z1199,Z1199⟩,⟨Z2197,Z6052,Z2197,Z2197⟩,⟨(R u124 Z3029 124),(R (R Z7015 u64 64) u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4452,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R Z1409 u92 92),Z5426,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2385 45),(R Z6262 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u120 Z3304 120),(R Z7522 u99 99),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z724,(R Z5057 u20 20),Z724,Z724⟩,⟨(R u93 Z1581 93),Z5557,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2554 113),Z6476,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3595,(R Z7736 u99 99),Z3595,Z3595⟩⟩,⟨⟨Z985,Z5159,Z985,Z985⟩,⟨Z1859,Z5723,Z1859,Z1859⟩,⟨(R u120 Z2774 120),Z6668,(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4124,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),Z5209,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1949,Z5806,Z1949,Z1949⟩,⟨(R u103 Z2833 103),(R Z6809 u99 99),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z247,(R Z4295 u20 20),Z247,Z247⟩,⟨(R u120 Z1245 120),(R Z5328 u20 20),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6096,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u124 Z3092 124),(R Z7138 u99 99),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u12 Z513 12),Z4517,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1489 93),Z5459,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6368 u99 99),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3352,(R Z7551 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5087 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5607,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2612 113),Z6558,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3672,(R Z7776 u99 99),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4154,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1133,Z5233,Z1133,Z1133⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5978,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u49 Z2902 49),(R Z6857 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z298,Z4362,Z298,Z298⟩,⟨(R u28 Z1310 28),(R Z5357 u20 20),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u109 Z2319 109),Z6180,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3181 u64 64),Z7307,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z562 u76 76),Z4565,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1505 29),Z5508,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),Z6410,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3458,(R (R Z7604 u64 64) u99 99),Z3458,Z3458⟩⟩,⟨⟨Z920,Z5109,Z920,Z920⟩,⟨Z1785,Z5653,Z1785,Z1785⟩,⟨(R u120 Z2667 120),(R Z6592 u99 99),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3759,Z7825,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z88,Z4200,Z88,Z88⟩,⟨Z1156,Z5257,Z1156,Z1156⟩,⟨(R u106 Z2177 106),Z6014,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u124 (R u106 Z2988 106) 124),(R Z6958 u64 64),(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨Z340,Z4426,Z340,Z340⟩,⟨Z1360,(R Z5389 u20 20),Z1360,Z1360⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6222,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3261,(R Z7493 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4620,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,Z5532,Z1553,Z1553⟩,⟨(R u49 Z2526 49),(R Z6448 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3505,(R (R Z7659 u64 64) u99 99),Z3505,Z3505⟩⟩,⟨⟨(R Z958 u20 20),Z5137,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1828,Z5696,Z1828,Z1828⟩,⟨Z2752,Z6632,Z2752,Z2752⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4248,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5298,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2209,Z6064,Z2209,Z2209⟩,⟨(R u124 Z3033 124),Z7039,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4466,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1414 28),Z5433,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u45 Z2398 45),Z6272,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3317,Z7529,Z3317,Z3317⟩⟩,⟨⟨(R Z748 u16 16),Z5061,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),Z5576,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2558 113),Z6488,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3615,(R Z7742 u104 104),Z3615,Z3615⟩⟩,⟨⟨Z1019,Z5178,Z1019,Z1019⟩,⟨(R (R Z1866 u99 99) u104 104),Z5742,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2785,Z6682,Z2785,Z2785⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4134,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1091,Z5213,Z1091,Z1091⟩,⟨(R Z1971 u104 104),Z5855,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 Z2871 120),(R Z6821 u104 104),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z267,(R Z4311 u20 20),Z267,Z267⟩,⟨(R u29 Z1255 29),(R Z5339 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u124 (R u106 Z2280 106) 124),Z6132,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨(R u124 (R Z3101 u92 92) 124),(R (R Z7151 u64 64) u104 104),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4530,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1493 93),Z5468,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2477 80),Z6379,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3373,Z7555,Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5091,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1733 u42 42),Z5615,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2628,(R Z6567 u64 64),Z2628,Z2628⟩,⟨Z3691,(R Z7785 u99 99),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4167,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1142,Z5237,Z1142,Z1142⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z5990,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z2942,Z6876,Z2942,Z2942⟩⟩,⟨⟨(R Z321 u8 8),Z4368,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u28 Z1323 28),(R Z5363 u20 20),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2323 109),Z6196,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3206,(R Z7312 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u12 Z569 12),Z4583,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1509 29),Z5512,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2513 113),(R Z6418 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3465,(R Z7617 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z926,Z5115,Z926,Z926⟩,⟨Z1789,Z5661,Z1789,Z1789⟩,⟨(R u120 Z2673 120),(R Z6602 u104 104),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3764,(R Z7845 u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4204,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1181,Z5263,Z1181,Z1181⟩,⟨(R u106 Z2182 106),(R Z6026 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2999,Z6994,Z2999,Z2999⟩⟩,⟨⟨(R u103 Z346 103),Z4434,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u28 Z1370 28),(R Z5410 u20 20),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6238,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3294,Z7497,Z3294,Z3294⟩⟩,⟨⟨(R Z692 u16 16),Z4691,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1557 29),Z5540,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2530 49),(R Z6460 u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3545,Z7669,Z3545,Z3545⟩⟩,⟨⟨Z967,Z5143,Z967,Z967⟩,⟨Z1832,Z5707,Z1832,Z1832⟩,⟨(R Z2758 u56 56),(R Z6652 u64 64),(R Z2758 u56 56),(R Z2758 u56 56)⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4254 u20 20),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u120 Z1231 120),Z5306,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2225,(R Z6072 u104 104),Z2225,Z2225⟩,⟨Z3042,(R Z7086 u99 99),Z3042,Z3042⟩⟩,⟨⟨(R u12 Z460 12),Z4471,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1468 29),Z5441,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6284,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3323,(R Z7533 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u80 Z757 80),Z5067,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1595 93),Z5587,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2577 49),(R Z6536 u99 99),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3632,(R (R Z7747 u64 64) u104 104),Z3632,Z3632⟩⟩,⟨⟨Z1028,Z5186,Z1028,Z1028⟩,⟨(R Z1870 u104 104),Z5755,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6700 u64 64),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1038,(R Z5196 u20 20),Z1038,Z1038⟩,⟨Z1924,Z5777,Z1924,Z1924⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6748,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z183,(R Z4272 u20 20),Z183,Z183⟩,⟨(R u120 (R u72 Z1237 72) 120),(R Z5317 u20 20),(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨(R Z2241 u99 99),Z6082,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u124 Z3080 124),Z7092,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u106 Z495 106),Z4495,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1477 29),Z5448,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2424 109),Z6350,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3331,(R Z7539 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5074 u20 20),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u80 Z1648 80),Z5596,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2588 49),Z6544,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3641,(R Z7758 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4143,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1111,Z5222,Z1111,Z1111⟩,⟨(R u103 Z2019 103),Z5956,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 (R Z2887 u104 104) 120),Z6842,(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R u72 Z276 72),Z4332,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1286 93),(R Z5346 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2312 45),Z6146,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7206 u99 99),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z555,Z4546,Z555,Z555⟩,⟨(R u93 Z1498 93),Z5479,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2493 49),Z6390,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3385,(R Z7577 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z900,Z5100,Z900,Z900⟩,⟨(R u106 Z1749 106),Z5624,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6576 u99 99),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3724,(R Z7800 u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4183,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1147,Z5246,Z1147,Z1147⟩,⟨(R u109 Z2121 109),(R Z6000 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2976 124),Z6947,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u72 Z328 72),Z4402,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1353,(R Z5376 u20 20),Z1353,Z1353⟩,⟨Z2329,Z6206,Z2329,Z2329⟩,⟨(R Z3233 u64 64),(R Z7342 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4603,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u93 Z1530 93),Z5521,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2518 113),Z6430,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3493,(R Z7644 u104 104),Z3493,Z3493⟩⟩,⟨⟨Z933,Z5125,Z933,Z933⟩,⟨Z1821,Z5670,Z1821,Z1821⟩,⟨(R u113 Z2714 113),(R Z6612 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4215,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1196,Z5272,Z1196,Z1196⟩,⟨(R u106 Z2187 106),Z6046,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3023 u60 60),(R (R Z7008 u64 64) u99 99),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z4447,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1406,Z5420,Z1406,Z1406⟩,⟨(R u109 Z2365 109),Z6256,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 (R u120 Z3301 120) 124),Z7505,(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨(R u80 Z709 80),Z4730,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1568 29),Z5549,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2551 113),Z6470,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3561,(R (R Z7733 u99 99) u104 104),Z3561,Z3561⟩⟩,⟨⟨Z980,Z5152,Z980,Z980⟩,⟨Z1837,Z5716,Z1837,Z1837⟩,⟨(R u120 Z2771 120),Z6662,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1042,(R Z5203 u20 20),Z1042,Z1042⟩,⟨Z1940,Z5788,Z1940,Z1940⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6770 u99 99),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4280 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u120 Z1242 120),(R Z5325 u20 20),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u12 Z2260 12),Z6090,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u124 Z3086 124),(R Z7117 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u106 Z505 106),Z4510,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1486 93),Z5454,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6362,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3340,(R (R Z7545 u64 64) u104 104),Z3340,Z3340⟩⟩,⟨⟨(R u80 Z819 80),(R Z5082 u20 20),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5602,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),Z6552,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3649,(R (R Z7773 u99 99) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4149,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1119,Z5226,Z1119,Z1119⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z5968,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨(R u120 (R Z2892 u104 104) 120),(R Z6850 u99 99),(R u120 (R Z2892 u104 104) 120),(R u120 (R Z2892 u104 104) 120)⟩⟩,⟨⟨(R u72 Z289 72),Z4350,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1299 93),(R Z5352 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2316 109),(R Z6168 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7214 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z559 u76 76),Z4551,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1502 29),Z5498,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2502 49),(R Z6400 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3452,(R Z7596 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R Z906 u20 20),Z5104,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u106 Z1755 106),Z5645,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u124 Z2662 124),(R Z6584 u99 99),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3741,(R Z7810 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4188,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1152,Z5252,Z1152,Z1152⟩,⟨(R u106 Z2171 106),Z6008,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u124 Z2985 124),Z6952,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u72 Z334 72),Z4419,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1357 u92 92),(R Z5384 u20 20),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2337 45),Z6214,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3258,Z7489,Z3258,Z3258⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4616,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),Z5527,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2523 49),Z6440,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3500,(R (R Z7652 u99 99) u104 104),Z3500,Z3500⟩⟩,⟨⟨Z954,Z5132,Z954,Z954⟩,⟨Z1825,Z5678,Z1825,Z1825⟩,⟨Z2742,(R Z6624 u104 104),Z2742,Z2742⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4235,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1200,Z5280,Z1200,Z1200⟩,⟨Z2198,Z6054,Z2198,Z2198⟩,⟨(R u124 Z3030 124),(R Z7021 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z4462,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R Z1410 u92 92),Z5429,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2386 45),(R Z6264 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u120 Z3305 120),(R Z7523 u104 104),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R Z745 u16 16),Z5058,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1582 93),Z5558,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2555 113),Z6480,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3596,(R Z7737 u99 99),Z3596,Z3596⟩⟩,⟨⟨Z986,Z5160,Z986,Z986⟩,⟨Z1860,Z5724,Z1860,Z1860⟩,⟨(R u120 Z2775 120),(R Z6672 u64 64),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4126 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),Z5210,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1956,Z5809,Z1956,Z1956⟩,⟨(R u120 Z2867 120),(R Z6817 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z255,(R Z4296 u20 20),Z255,Z255⟩,⟨(R u120 (R u72 Z1246 72) 120),(R Z5330 u20 20),(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨(R u124 Z2274 124),Z6114,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3095 124),(R Z7139 u99 99),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u12 Z517 12),Z4519,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1490 93),Z5462,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2468 80),Z6376,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3353,Z7552,Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5088,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5608,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),Z6560,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3675,(R (R Z7781 u64 64) u99 99),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4155,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1134,Z5234,Z1134,Z1134⟩,⟨Z2041,Z5980,Z2041,Z2041⟩,⟨(R u49 Z2908 49),(R (R Z6862 u64 64) u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z300,Z4365,Z300,Z300⟩,⟨Z1316,(R Z5358 u20 20),Z1316,Z1316⟩,⟨(R u109 Z2320 109),Z6182,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3182 u64 64),Z7308,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z563 u76 76),Z4567,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1506 29),Z5509,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2509 113),Z6412,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3460,(R Z7605 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z923,Z5110,Z923,Z923⟩,⟨(R Z1786 u39 39),Z5654,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u124 Z2669 124),(R Z6596 u99 99),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3760,(R Z7829 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4201,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1158,Z5258,Z1158,Z1158⟩,⟨(R u106 Z2178 106),Z6016,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u106 Z2989 106),(R Z6970 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u103 Z341 103),Z4430,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u28 Z1364 28),(R Z5403 u20 20),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u109 Z2357 109),Z6224,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3263,Z7494,Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4675,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),Z5533,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2527 49),Z6454,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3506,(R Z7660 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R Z959 u20 20),Z5138,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1829,Z5697,Z1829,Z1829⟩,⟨Z2753,Z6636,Z2753,Z2753⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4251,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5301,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2211,(R Z6066 u99 99),Z2211,Z2211⟩,⟨(R u124 Z3034 124),Z7054,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4467,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5434,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u109 Z2409 109),Z6274,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3318,(R Z7530 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z750,Z5062,Z750,Z750⟩,⟨(R u93 Z1592 93),Z5579,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2574,(R Z6490 u64 64),Z2574,Z2574⟩,⟨Z3618,(R Z7743 u104 104),Z3618,Z3618⟩⟩,⟨⟨Z1021,Z5181,Z1021,Z1021⟩,⟨(R (R Z1867 u99 99) u104 104),Z5745,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2787,Z6684,Z2787,Z2787⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4137,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,Z5216,Z1095,Z1095⟩,⟨(R Z1972 u104 104),Z5856,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 Z2875 120),Z6823,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4312 u20 20),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u29 Z1260 29),(R Z5340 u20 20),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z6134 u99 99),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7165,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z531,Z4531,Z531,Z531⟩,⟨(R u93 Z1494 93),Z5471,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2480 80),Z6380,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3375,(R Z7556 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5092,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1734 u42 42),Z5616,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6568 u64 64),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3704,(R (R Z7786 u64 64) u99 99),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4170,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1143,Z5238,Z1143,Z1143⟩,⟨(R u45 Z2095 45),Z5992,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2946,Z6887,Z2946,Z2946⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4369,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1327,(R Z5368 u20 20),Z1327,Z1327⟩,⟨(R u109 Z2324 109),(R Z6198 u99 99),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3207,Z7313,Z3207,Z3207⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4584,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1510 29),Z5515,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2514 113),(R Z6420 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3467,(R Z7622 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z927,Z5116,Z927,Z927⟩,⟨(R Z1791 u39 39),Z5662,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u124 Z2674 124),(R Z6604 u104 104),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3765,Z7846,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4207,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1187,Z5266,Z1187,Z1187⟩,⟨(R u106 Z2183 106),(R Z6028 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3011,(R Z7000 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u72 Z380 72),Z4435,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1375,(R Z5411 u20 20),Z1375,Z1375⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6240,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7500 u64 64),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4692,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1564 29),Z5541,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2531 49),(R Z6462 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3546,(R Z7672 u64 64),Z3546,Z3546⟩⟩,⟨⟨Z969,Z5146,Z969,Z969⟩,⟨Z1833,Z5708,Z1833,Z1833⟩,⟨(R u120 Z2762 120),Z6654,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4258 u20 20),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1232,Z5312,Z1232,Z1232⟩,⟨Z2234,Z6074,Z2234,Z2234⟩,⟨Z3043,(R Z7087 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u12 Z470 12),Z4475,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1471 29),Z5442,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2420 109),Z6286,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3325,(R Z7534 u99 99),Z3325,Z3325⟩⟩,⟨⟨Z776,Z5068,Z776,Z776⟩,⟨Z1604,Z5588,Z1604,Z1604⟩,⟨(R u49 Z2578 49),(R Z6538 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3633,Z7748,Z3633,Z3633⟩⟩,⟨⟨Z1031,Z5192,Z1031,Z1031⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5756,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2815 120),Z6704,(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1039 u92 92),(R Z5198 u20 20),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1934,Z5778,Z1934,Z1934⟩,⟨(R u120 Z2820 120),Z6757,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u72 Z186 72),(R Z4274 u20 20),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1238,(R Z5318 u20 20),Z1238,Z1238⟩,⟨Z2242,Z6084,Z2242,Z2242⟩,⟨(R u124 Z3081 124),Z7093,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z502,Z4496,Z502,Z502⟩,⟨(R u29 Z1483 29),Z5449,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2435,Z6352,Z2435,Z2435⟩,⟨Z3333,(R Z7540 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5075 u20 20),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u80 Z1652 80),Z5597,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2589 49),Z6546,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3642,Z7761,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4146,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z5223,Z1114,Z1114⟩,⟨(R u103 Z2023 103),Z5958,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u120 (R Z2889 u104 104) 120),(R Z6847 u64 64),(R u120 (R Z2889 u104 104) 120),(R u120 (R Z2889 u104 104) 120)⟩⟩,⟨⟨(R u72 Z285 72),Z4333,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1287 93),(R Z5347 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2313 109),Z6148,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7207 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z556,Z4547,Z556,Z556⟩,⟨(R u93 Z1499 93),Z5480,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2494 49),Z6392,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3430,(R Z7588 u99 99),Z3430,Z3430⟩⟩,⟨⟨Z901,Z5101,Z901,Z901⟩,⟨(R u106 Z1752 106),Z5638,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6578 u99 99),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,⟨Z3733,(R Z7801 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4184,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,Z5247,Z1148,Z1148⟩,⟨(R u109 Z2122 109),Z6002,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u106 Z2978 106),Z6949,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4403,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R Z1354 u92 92),(R Z5377 u20 20),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2331 45),Z6208,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3234 u64 64),(R (R Z7376 u64 64) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4604,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u93 Z1531 93),Z5522,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),Z6432,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3495,Z7645,Z3495,Z3495⟩⟩,⟨⟨Z934,Z5126,Z934,Z934⟩,⟨Z1822,Z5671,Z1822,Z1822⟩,⟨(R u113 Z2720 113),(R Z6616 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4216,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1197,Z5275,Z1197,Z1197⟩,⟨(R u106 Z2188 106),Z6048,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u124 Z3026 124),(R Z7009 u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4450,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1407 u92 92),Z5422,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2382,(R Z6258 u99 99),Z2382,Z2382⟩,⟨(R u124 Z3302 124),Z7506,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z715,Z4731,Z715,Z715⟩,⟨(R u29 Z1569 29),Z5550,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2552 113),Z6472,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3589,(R Z7734 u99 99),Z3589,Z3589⟩⟩,⟨⟨Z982,Z5155,Z982,Z982⟩,⟨Z1838,Z5719,Z1838,Z1838⟩,⟨(R u120 Z2772 120),Z6664,(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4122,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),(R Z5206 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,Z5802,Z1943,Z1943⟩,⟨(R u103 Z2827 103),Z6772,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4290 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u120 (R u72 Z1243 72) 120),(R Z5326 u20 20),(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,⟨(R u106 Z2269 106),Z6092,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u124 Z3089 124),(R Z7128 u99 99),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4515,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1487 93),Z5455,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6364,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3341,Z7546,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5083 u20 20),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5603,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),Z6554,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3651,(R (R Z7774 u99 99) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4151,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1120,Z5229,Z1120,Z1120⟩,⟨(R (R u103 Z2027 103) u104 104),Z5974,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2893,(R (R Z6855 u64 64) u99 99),Z2893,Z2893⟩⟩,⟨⟨Z290,Z4351,Z290,Z290⟩,⟨Z1304,(R Z5353 u20 20),Z1304,Z1304⟩,⟨(R u109 Z2317 109),Z6170,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,(R Z7277 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z560 u76 76),Z4552,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1503 29),Z5501,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2505 49),Z6402,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3455,(R Z7598 u99 99),Z3455,Z3455⟩⟩,⟨⟨(R Z907 u20 20),Z5105,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u106 Z1758 106),Z5646,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u124 Z2663 124),(R Z6586 u99 99),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3756,(R (R Z7811 u64 64) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4190 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1154,Z5253,Z1154,Z1154⟩,⟨(R u106 Z2172 106),Z6010,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u124 (R u106 Z2986 106) 124),Z6953,(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4420,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1358,(R Z5385 u20 20),Z1358,Z1358⟩,⟨(R u45 Z2338 45),Z6216,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3259,Z7491,Z3259,Z3259⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4618,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1535 93),Z5530,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2524 49),Z6442,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3501,(R Z7653 u99 99),Z3501,Z3501⟩⟩,⟨⟨Z955,Z5133,Z955,Z955⟩,⟨Z1826,Z5679,Z1826,Z1826⟩,⟨Z2743,(R (R Z6626 u64 64) u104 104),Z2743,Z2743⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4246,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,Z5283,Z1201,Z1201⟩,⟨Z2199,Z6056,Z2199,Z2199⟩,⟨(R u124 Z3031 124),Z7029,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z406,Z4463,Z406,Z406⟩,⟨(R Z1411 u92 92),Z5430,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2394 45),Z6266,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7524,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R Z746 u16 16),Z5059,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1583 93),Z5572,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2556 113),Z6482,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3613,(R (R Z7740 u64 64) u99 99),Z3613,Z3613⟩⟩,⟨⟨Z988,Z5163,Z988,Z988⟩,⟨Z1864,Z5738,Z1864,Z1864⟩,⟨(R u120 Z2776 120),Z6676,(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4130,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),Z5211,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1967,Z5810,Z1967,Z1967⟩,⟨(R u120 Z2868 120),Z6819,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z256,(R Z4306 u20 20),Z256,Z256⟩,⟨(R u120 (R u72 Z1247 72) 120),(R Z5334 u20 20),(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨(R u124 Z2276 124),Z6116,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3099 124),(R (R Z7144 u64 64) u99 99),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u12 Z518 12),Z4520,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1491 93),Z5463,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2471 80),Z6377,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3357,Z7553,Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5089,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5611,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2616 113),Z6564,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3689,(R Z7782 u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4156,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1139,Z5235,Z1139,Z1139⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z5982,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u113 Z2921 113),Z6863,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z314,Z4366,Z314,Z314⟩,⟨(R u28 Z1321 28),(R Z5361 u20 20),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 Z2321 109),Z6186,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3183,Z7310,Z3183,Z3183⟩⟩,⟨⟨Z564,Z4568,Z564,Z564⟩,⟨(R u29 Z1507 29),Z5510,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2510 113),(R Z6414 u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3462,(R (R Z7611 u64 64) u104 104),Z3462,Z3462⟩⟩,⟨⟨Z924,Z5113,Z924,Z924⟩,⟨(R Z1787 u39 39),Z5657,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u124 (R u120 Z2671 120) 124),(R (R Z6598 u64 64) u99 99),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩,⟨Z3762,Z7835,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4202,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,Z5259,Z1167,Z1167⟩,⟨(R u106 Z2180 106),Z6020,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z2991 106),(R Z6981 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z343,Z4432,Z343,Z343⟩,⟨(R u28 Z1368 28),(R Z5406 u20 20),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2358 109),Z6228,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3291 124),Z7495,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z671,Z4686,Z671,Z671⟩,⟨(R u29 Z1555 29),Z5536,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2528 49),Z6456,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3531,(R Z7661 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R Z960 u20 20),Z5139,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1830,Z5700,Z1830,Z1830⟩,⟨Z2754,Z6644,Z2754,Z2754⟩,Z3816⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4252,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z5302,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2212,(R Z6068 u99 99),Z2212,Z2212⟩,⟨(R u124 Z3035 124),Z7082,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z455,Z4468,Z455,Z455⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5437,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6276,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3319,(R (R Z7531 u99 99) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z755 80),Z5063,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1593 93),Z5580,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2575,(R Z6492 u64 64),Z2575,Z2575⟩,⟨Z3619,(R Z7745 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z1022,Z5182,Z1022,Z1022⟩,⟨(R Z1868 u99 99),Z5746,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2802,(R Z6688 u64 64),Z2802,Z2802⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4138,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,Z5217,Z1105,Z1105⟩,⟨(R Z1974 u104 104),Z5862,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 Z2877 120),(R Z6839 u99 99),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z269 u8 8),Z4319,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1261 29),(R Z5341 u20 20),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2297 45),(R Z6136 u99 99),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R Z3103 u92 92) 124),Z7181,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z538,Z4534,Z538,Z538⟩,⟨(R u93 Z1495 93),Z5472,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2482 u104 104),Z6382,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3378,Z7559,Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5093,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,Z5619,Z1735,Z1735⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z6570 u99 99) u104 104),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3718,(R Z7789 u99 99),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4171,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1144,Z5241,Z1144,Z1144⟩,⟨(R Z2107 u42 42),(R Z5994 u99 99),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2970 u42 42) u60 60),Z6903,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4379,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1341,(R Z5371 u20 20),Z1341,Z1341⟩,⟨(R u109 Z2325 109),(R Z6200 u99 99),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3208,Z7314,Z3208,Z3208⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4588,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 Z1527 93),Z5516,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),Z6424,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3488,Z7625,Z3488,Z3488⟩⟩,⟨⟨Z930,Z5118,Z930,Z930⟩,⟨Z1818,Z5663,Z1818,Z1818⟩,⟨(R u49 Z2682 49),(R Z6606 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3767,(R Z7848 u64 64),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4210,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1192,Z5267,Z1192,Z1192⟩,⟨(R u106 Z2184 106),Z6034,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3015,(R (R Z7001 u99 99) u104 104),Z3015,Z3015⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4436,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1376,(R Z5417 u20 20),Z1376,Z1376⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6242,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R u124 Z3296 124),Z7502,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4703,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1565 29),Z5542,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2532 49),(R Z6464 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3547,Z7680,Z3547,Z3547⟩⟩,⟨⟨Z970,Z5147,Z970,Z970⟩,⟨Z1834,Z5711,Z1834,Z1834⟩,⟨(R u120 Z2763 120),Z6656,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3842⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4262 u20 20),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u72 Z1233 72),(R Z5313 u20 20),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R Z2236 u99 99),Z6076,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3044,Z7088,Z3044,Z3044⟩⟩,⟨⟨(R u12 Z471 12),Z4476,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1473 29),Z5443,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2421 109),Z6288,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3326,(R Z7536 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5071,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1606,Z5589,Z1606,Z1606⟩,⟨(R u49 Z2579 49),(R Z6540 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3635,Z7751,Z3635,Z3635⟩⟩,⟨⟨Z1034,(R Z5193 u20 20),Z1034,Z1034⟩,⟨(R u109 Z1905 109),Z5759,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z6708 u64 64),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29253 ok29253)
