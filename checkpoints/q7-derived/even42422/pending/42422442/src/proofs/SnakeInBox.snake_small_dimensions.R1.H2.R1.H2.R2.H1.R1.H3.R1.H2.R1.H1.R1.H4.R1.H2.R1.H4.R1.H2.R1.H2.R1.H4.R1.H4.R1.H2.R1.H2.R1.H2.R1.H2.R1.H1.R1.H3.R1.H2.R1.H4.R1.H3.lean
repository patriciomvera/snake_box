import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s42266 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1693418338862694456) (lf 7969885227341442498568) (lf 90119)) (node (lf 1946361873) (lf 1008889885857701912) (lf 1153051260267364422) (lf 1946361873)) (node (lf 499763) (lf 9371648634557661675544) (lf 499763) (lf 499763)) (node (lf 119311441666201) (lf 900825484228100160) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 4899151881) (lf 3293453) (lf 7969669061156398088212) (lf 4899151881)) (node (lf 11611234443) (lf 1008913530592428078) (lf 11611234443) (lf 11611234443)) (node (lf 1153027620231151792) (lf 6420241642551826022428) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 106994141370981130044981282) (lf 1071941932593037320) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 26939175854089) (lf 3162439) (lf 7969786163542802956324) (lf 26939175854089)) (node (lf 26941189365777) (lf 1144026463994478659) (lf 26941189365777) (lf 26941189365777)) (node (lf 13490495625) (lf 9371954881531346681884) (lf 13490495625) (lf 13490495625)) (node (lf 131957033566408) (lf 747687706351681572) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 963853893275631750) (lf 3539321) (lf 7969876242132420296752) (lf 963853893275631750)) (node (lf 134702322458773) (lf 7084333429808762830864) (lf 134702322458773) (lf 134702322458773)) (node (lf 16175079569) (lf 8855301942174068244526) (lf 16175079569) (lf 16175079569)) (node (lf 16175194345) (lf 140751984877656) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 1597587) (lf 2089087) (lf 6789041407241773760524) (lf 1597587)) (node (lf 99517413499013) (lf 864776894858919964) (lf 9076870068527682142312) (lf 99517413499013)) (node (lf 855787295240175770) (lf 7527055291976643887128) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827037) (lf 9371909865326282195008) (lf 1827037) (lf 1827037))) (node (node (lf 9597722763) (lf 3440927) (lf 1153029266679037972) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 864791194952532022) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 97926681115943860034904130) (lf 783712102706954268) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876069) (lf 1062934733606715404) (lf 1876069) (lf 1876069))) (node (node (lf 1543675923) (lf 3490125) (lf 7969885242734605287460) (lf 1543675923)) (node (lf 7583703057) (lf 1080987063388209187) (lf 7583703057) (lf 7583703057)) (node (lf 1663115) (lf 8264952087519248678956) (lf 1663115) (lf 1663115)) (node (lf 132507057873069) (lf 828753601303609382) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5972893717) (lf 702640711203520528) (lf 9003083061446384140336) (lf 5972893717)) (node (lf 93696104730989123407757334) (lf 9371756716550672252944) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726246480931749908) (lf 8264961099116549947444) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896691) (lf 6051171642093026263048) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11074117765) (lf 1148553160883421374) (lf 8560262104693537964044) (lf 11074117765)) (node (lf 1035927981531652258) (lf 1144021518205829148) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1548461) (lf 819738700702728216) (lf 1548461) (lf 1548461)) (node (lf 6241820701) (lf 9372026963314640552008) (lf 6241820701) (lf 6241820701))) (node (node (lf 86321394720901) (lf 3457327) (lf 6789194535126662774806) (lf 86321394720901)) (node (lf 8707709976289488486564) (lf 105564055699520) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15503794375) (lf 7527091322972686172188) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 1062934733740933134) (lf 15369543845) (lf 15369543845))) (node (node (lf 46731190509573) (lf 3473755) (lf 6789194543922755797030) (lf 46731190509573)) (node (lf 1466419) (lf 7379382255796850196496) (lf 1466419) (lf 1466419)) (node (lf 15906480269) (lf 8265042159511796252716) (lf 15906480269) (lf 15906480269)) (node (lf 69826572574767) (lf 1062946279485440048) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 119309428007049) (lf 918823943845543952) (lf 1153049060304551992) (lf 119309428007049)) (node (lf 9076653869361651925158) (lf 7527172381168909221904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 8265060178308352278580) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 6493992579054663139336) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4765048839) (lf 3227907) (lf 8781442890692871716878) (lf 4765048839)) (node (lf 7046832165) (lf 1008900885470511148) (lf 7046832165) (lf 7046832165)) (node (lf 12819292335) (lf 9371846792941266337816) (lf 12819292335) (lf 12819292335)) (node (lf 17114603743) (lf 9371954913417183887446) (lf 17114603743) (lf 17114603743))) (node (node (lf 3154239499) (lf 3473723) (lf 8781695096670051434518) (lf 3154239499)) (node (lf 97318524510375) (lf 963880282359513160) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729259970569) (lf 8265042150715703230492) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 1107970730417373204) (lf 16577781959) (lf 16577781959))) (node (node (lf 810731505810817156) (lf 3342701) (lf 8781623047872106397734) (lf 810731505810817156)) (node (lf 93089501971846011145191444) (lf 8264843985735028801552) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1679505) (lf 9371954890327439704108) (lf 1679505) (lf 1679505)) (node (lf 140203773452463) (lf 1044942876092203076) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 990895282651873420) (lf 1144021517400522768) (lf 9076770969544670511172) (lf 990895282651873420)) (node (lf 4362543157) (lf 8855401004873196158992) (lf 4362543157) (lf 4362543157)) (node (lf 5973401685) (lf 9371810780636921724982) (lf 5973401685) (lf 5973401685)) (node (lf 1144050111280365750) (lf 6789194527430081380360) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 1138821) (lf 1040507) (lf 8560262102494514708488) (lf 1138821)) (node (lf 6510092313) (lf 1143997876692082712) (lf 9076843038133824847960) (lf 6510092313)) (node (lf 417835) (lf 7084324427007554584600) (lf 417835) (lf 417835)) (node (lf 123159866687640) (lf 9371846814931498893376) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 110511187370119) (lf 3178773) (lf 8560027921910960783380) (lf 110511187370119)) (node (lf 8633859947400709554314) (lf 878301994975412276) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 565315) (lf 7379472334386467536924) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 698136016963354636) (lf 1876163) (lf 1876163))) (node (node (lf 3288473613) (lf 3293511) (lf 9002803831672416895012) (lf 3288473613)) (node (lf 7583703087) (lf 123156241842260) (lf 7583703087) (lf 7583703087)) (node (lf 15638143177) (lf 7379481350381815316524) (lf 15638143177) (lf 15638143177)) (node (lf 15906726091) (lf 882795697320525860) (lf 15906726091) (lf 15906726091))) (node (node (lf 963870385950048390) (lf 3359103) (lf 8560181059691454447664) (lf 963870385950048390)) (node (lf 9002839869819446395028) (lf 7895990169053459496976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7718215763) (lf 8265042160611307880494) (lf 7718215763) (lf 7718215763)) (node (lf 141303419347177) (lf 1108013062084804712) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1409359877) (lf 14093884496544365527102) (lf 8559955859918876213260) (lf 1409359877)) (node (lf 810742502000967812) (lf 918841536836894748) (lf 9076870070726705397868) (lf 810742502000967812)) (node (lf 4362575901) (lf 8855220865286147522584) (lf 4362575901) (lf 4362575901)) (node (lf 1827027) (lf 918844280784126024) (lf 1827027) (lf 1827027))) (node (node (lf 1155085) (lf 3309861) (lf 1153040261795479572) (lf 1155085)) (node (lf 97318390292621) (lf 1008906383028650038) (lf 97318390292621) (lf 97318390292621)) (node (lf 97926681115943859833552900) (lf 9371729701549977747484) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 140747891376140) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013723795) (lf 3473749) (lf 8707836070477622345764) (lf 12013723795)) (node (lf 132503030849709) (lf 1144037461594194016) (lf 132503030849709) (lf 132503030849709)) (node (lf 12249124504285601153092) (lf 7896026213243641315372) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132507057823917) (lf 1044926383417786406) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5972893705) (lf 783715955024183312) (lf 1153056756349190192) (lf 5972893705)) (node (lf 105015777091735) (lf 819734302656217104) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 864790090139303988) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880243) (lf 7969633025762309292040) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221798021) (lf 141304358904033) (lf 1153056753933271052) (lf 13221798021)) (node (lf 3288653861) (lf 819749701120606252) (lf 3288653861) (lf 3288653861)) (node (lf 4362592303) (lf 9371765728147973521432) (lf 4362592303) (lf 4362592303)) (node (lf 15101304989) (lf 1144026463994544204) (lf 15101304989) (lf 15101304989))) (node (node (lf 112711552868493) (lf 3473717) (lf 1153018271696814102) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 963875879145463872) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15503909063) (lf 8855256896282189807644) (lf 15503909063) (lf 15503909063)) (node (lf 7047274535) (lf 698140415546802196) (lf 7047274535) (lf 7047274535))) (node (node (lf 83418980840614172431630340) (lf 3408225) (lf 1153018272770555942) (lf 83418980840614172431630340)) (node (lf 12282405043) (lf 8264825971336519286800) (lf 12282405043) (lf 12282405043)) (node (lf 1958091) (lf 7896125292435443646508) (lf 1958091) (lf 1958091)) (node (lf 140203907735787) (lf 1107982273611743280) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 972878684850667656) (lf 79170474893328) (lf 9076870042139403075640) (lf 972878684850667656)) (node (lf 9076653868811560468630) (lf 8855337954478412857360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 1080962874132299828) (lf 135804116164759) (lf 135804116164759)) (node (lf 8523800663) (lf 8707601867903835865096) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 8560117990604973473806) (lf 13355786375)) (node (lf 3825606665) (lf 1080958476085649452) (lf 3825606665) (lf 3825606665)) (node (lf 1581121) (lf 8855355973274968883224) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 698136016694919176) (lf 1843297) (lf 1843297))) (node (node (lf 9731956875) (lf 3375425) (lf 1153056754604359702) (lf 9731956875)) (node (lf 105015240155279) (lf 1008916280780783688) (lf 105015240155279) (lf 105015240155279)) (node (lf 12101532535098123517960) (lf 7896125283639350624284) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7584161895) (lf 828747553654112278) (lf 7584161895) (lf 7584161895))) (node (node (lf 3691192343) (lf 3408241) (lf 9076843010646034153510) (lf 3691192343)) (node (lf 93091568025198314593222676) (lf 6641602564839673528336) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1974497) (lf 7379508373079091216430) (lf 1974497) (lf 1974497)) (node (lf 1974385) (lf 1098986071620747332) (lf 1974385) (lf 1974385))) (node (node (lf 4228046863) (lf 774708756306296856) (lf 9003056050843736145988) (lf 4228046863)) (node (lf 532537) (lf 9372026932528314974224) (lf 532537) (lf 532537)) (node (lf 5973401673) (lf 8265042165009354391606) (lf 5973401673) (lf 5973401673)) (node (lf 7986913385) (lf 8560081958509419560968) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 1138823) (lf 17248985277) (lf 8707908112678497615880) (lf 1138823)) (node (lf 417827) (lf 878297595318222876) (lf 1153052360986968152) (lf 417827)) (node (lf 1548459) (lf 7895981166252251250712) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 8855355995265201438784) (lf 778333) (lf 778333))) (node (node (lf 110511187435657) (lf 3277079) (lf 8560081965106489327636) (lf 110511187435657)) (node (lf 26941055082509) (lf 963869282075697204) (lf 26941055082509) (lf 26941055082509)) (node (lf 1614019) (lf 8264916049926136627228) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 738667312957390860) (lf 1892547) (lf 1892547))) (node (node (lf 97316511015049) (lf 3424585) (lf 8560118002699601379364) (lf 97316511015049)) (node (lf 4362477613) (lf 131948912214083) (lf 4362477613) (lf 4362477613)) (node (lf 8560262138234951729288) (lf 8264925065921484406828) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941613) (lf 1062939682415673380) (lf 1941613) (lf 1941613))) (node (node (lf 48929945346069) (lf 3473791) (lf 8781623053369664536624) (lf 48929945346069)) (node (lf 31339772698647) (lf 6715425569931664982032) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610181) (lf 8265060175009817395246) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419347121) (lf 1099008061853302892) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 4630618117) (lf 141304358953151) (lf 6789149493632830849036) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 1008895937198424092) (lf 1153056760509939822) (lf 8412526040113556504708)) (node (lf 12953559221) (lf 7527082313574408159256) (lf 12953559221) (lf 12953559221)) (node (lf 1728667) (lf 963880277192114248) (lf 1728667) (lf 1728667))) (node (node (lf 42334217805837) (lf 3457321) (lf 9076861015148939018260) (lf 42334217805837)) (node (lf 103915728511141) (lf 1080971125167358006) (lf 103915728511141) (lf 103915728511141)) (node (lf 1026930679425286276) (lf 7527082315773431414812) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443580645) (lf 747682759824424974) (lf 16443580645) (lf 16443580645))) (node (node (lf 1220629) (lf 3408215) (lf 8781695104366632828964) (lf 1220629)) (node (lf 132504104607917) (lf 1144046255204073539) (lf 132504104607917) (lf 132504104607917)) (node (lf 100344827939107644646129676) (lf 7527136367765052981292) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676941) (lf 140748629696550) (lf 15906676941) (lf 15906676941))) (node (node (lf 101715094462613) (lf 819744752043212816) (lf 8560181064089500958776) (lf 101715094462613)) (node (lf 135802102669463) (lf 9371765723749927010320) (lf 135802102669463) (lf 135802102669463)) (node (lf 103366625961301253300994070) (lf 9371810779537410097204) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852679253) (lf 5534689829625983565832) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1543577607) (lf 17248952513) (lf 8560027918612425900046) (lf 1543577607)) (node (lf 3825606695) (lf 900814494413422636) (lf 3825606695) (lf 3825606695)) (node (lf 516151) (lf 7896071238244798824472) (lf 516151) (lf 516151)) (node (lf 6510338135) (lf 9371954907919625748556) (lf 6510338135) (lf 6510338135))) (node (node (lf 6346382602072256233604) (lf 3408183) (lf 8560172038198548529174) (lf 6346382602072256233604)) (node (lf 61026184060943) (lf 1008913531800387648) (lf 61026184060943) (lf 61026184060943)) (node (lf 48933166964805) (lf 864776895999770652) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798663) (lf 828747553519894548) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516339626131) (lf 3514795) (lf 8781478932684030279718) (lf 99516339626131)) (node (lf 16308953267) (lf 6420169578360718196752) (lf 16308953267) (lf 16308953267)) (node (lf 1958111) (lf 963864884029325356) (lf 1958111) (lf 1958111)) (node (lf 16175194343) (lf 972878684984377400) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269899) (lf 1008885487811190800) (lf 7969885260326791331908) (lf 1269899)) (node (lf 31339772813337) (lf 8265060158517142978576) (lf 31339772813337) (lf 31339772813337)) (node (lf 8191327264458147414166) (lf 8855446060660679245876) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310421719) (lf 6494001586253917896712) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 8560262105793049591822) (lf 11208417415)) (node (lf 10920940896786848202788) (lf 810743601377476654) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 141300197744825) (lf 1080947480969510936) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490649) (lf 747682759421771784) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 11745222795) (lf 3522881) (lf 8560036937906308562980) (lf 11745222795)) (node (lf 8781505959783715651750) (lf 112155823800387) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564270279) (lf 963856087936303132) (lf 14564270279) (lf 14564270279)) (node (lf 7584161865) (lf 972862741730230294) (lf 7584161865) (lf 7584161865))) (node (node (lf 84023517546404981246148614) (lf 3506545) (lf 7305739412282139934768) (lf 84023517546404981246148614)) (node (lf 134702322573477) (lf 7527046280379342618640) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174915785) (lf 9371756733043346669614) (lf 16174915785) (lf 16174915785)) (node (lf 62129722695729) (lf 972886381565771846) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 532509) (lf 864780748853870616) (lf 1153056757691367492) (lf 532509)) (node (lf 101717107974297) (lf 6715317487938654404632) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973385289) (lf 8265060179407863906358) (lf 5973385289) (lf 5973385289)) (node (lf 7986815033) (lf 7305739390291907379208) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1204363) (lf 140753864851644) (lf 9003074032256896827400) (lf 1204363)) (node (lf 1466531) (lf 819740898585133084) (lf 8781713156148537688168) (lf 1466531)) (node (lf 1564827) (lf 6641611576436974796824) (lf 1564827) (lf 1564827)) (node (lf 778315) (lf 1080969471202066496) (lf 778315) (lf 778315))) (node (node (lf 900803497552822404) (lf 3473693) (lf 8707691946493453205524) (lf 900803497552822404)) (node (lf 59926403915789) (lf 1080962877555081268) (lf 59926403915789) (lf 59926403915789)) (node (lf 1613893) (lf 6715398554930970476572) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 882790748511567884) (lf 1925283) (lf 1925283))) (node (node (lf 9731940489) (lf 3375437) (lf 9076626836764408348708) (lf 9731940489)) (node (lf 62126769446957) (lf 1008923977362178134) (lf 62126769446957) (lf 62126769446957)) (node (lf 1679563) (lf 7379508371979579588652) (lf 1679563) (lf 1679563)) (node (lf 62129722662957) (lf 140748495478820) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 31337759301641) (lf 734170311808974864) (lf 9003056039848619868208) (lf 31337759301641)) (node (lf 93694038668630720082395158) (lf 810727103401459728) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632900) (lf 9371954891426951331886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175145137) (lf 140753998405750) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 10000343173) (lf 1153061708850118878) (lf 9076626823570268815372) (lf 10000343173)) (node (lf 6912663591) (lf 1080949679992627228) (lf 6912663591) (lf 6912663591)) (node (lf 12685058221) (lf 9371756720948718764056) (lf 12685058221) (lf 12685058221)) (node (lf 6510321749) (lf 8855401035659521736776) (lf 6510321749) (lf 6510321749))) (node (node (lf 86321394720907) (lf 3457325) (lf 9076536757075279380502) (lf 86321394720907)) (node (lf 130304007577741) (lf 900825483422752832) (lf 130304007577741) (lf 130304007577741)) (node (lf 12027736542807803314182) (lf 8855247889082935050268) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676933) (lf 882783600545136654) (lf 15906676933) (lf 15906676933))) (node (node (lf 29139004497941) (lf 3277145) (lf 9076861023945032040484) (lf 29139004497941)) (node (lf 1080961229026328720) (lf 6420151563962208682000) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 130305886871693) (lf 8855301941074556616748) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 882802294390292528) (lf 1957999) (lf 1957999))) (node (node (lf 119309428007063) (lf 878307490117713936) (lf 8707908139066776682552) (lf 119309428007063)) (node (lf 105015642742935) (lf 7896071233846752313360) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 8855337974269622157364) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852433461) (lf 7969669054559328321544) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2617368583) (lf 3162371) (lf 6789194530728616263694) (lf 2617368583)) (node (lf 7046897703) (lf 918828887084392492) (lf 7046897703) (lf 7046897703)) (node (lf 1040447) (lf 7527172385566955733016) (lf 1040447) (lf 1040447)) (node (lf 778327) (lf 1080987063388209236) (lf 778327) (lf 778327))) (node (node (lf 7527046286980775231620) (lf 3522871) (lf 8707836062781040951318) (lf 7527046286980775231620)) (node (lf 91277957943850287122169894) (lf 1144019866924638272) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933166964745) (lf 9371810766343270563868) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 1044920335634071572) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516339626117) (lf 3342691) (lf 8560172046994641551398) (lf 99516339626117)) (node (lf 64324987412517) (lf 7379400270195359711248) (lf 64324987412517) (lf 64324987412517)) (node (lf 1071978770662473870) (lf 8265105209906579554348) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718443) (lf 1071957876786708536) (lf 17114718443) (lf 17114718443))) (node (node (lf 121506572181645) (lf 1080943082922860560) (lf 1153030369411907652) (lf 121506572181645)) (node (lf 3825655833) (lf 1008885487811330064) (lf 3825655833) (lf 3825655833)) (node (lf 9076798001593970114710) (lf 7527136373262611120182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310323383) (lf 8707610875103090622472) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1122313) (lf 3326217) (lf 9003056021156922195982) (lf 1122313)) (node (lf 3020251147) (lf 95668451049518) (lf 3020251147) (lf 3020251147)) (node (lf 141300197695665) (lf 9371909843336049639448) (lf 141300197695665) (lf 141300197695665)) (node (lf 17248821469) (lf 891797947497889800) (lf 17248821469) (lf 17248821469))) (node (node (lf 9346855575561) (lf 3227973) (lf 1153012775078117412) (lf 9346855575561)) (node (lf 8781505959233624260750) (lf 1008918473160097859) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119310502125705) (lf 8265105201110486532124) (lf 119310502125705) (lf 119310502125705)) (node (lf 131957033582820) (lf 1107970730551590934) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 118207768879239) (lf 3408249) (lf 8781478938181588418608) (lf 118207768879239)) (node (lf 101716973625493) (lf 8855211853688846254096) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174915729) (lf 7379562416274619760686) (lf 16174915729) (lf 16174915729)) (node (lf 1657386792527921200) (lf 1044953871208480856) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 794649) (lf 918817891968114712) (lf 8707908146763358076998) (lf 794649)) (node (lf 864792845495992472) (lf 702645110390882328) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973286937) (lf 8855401025763917086774) (lf 5973286937) (lf 5973286937)) (node (lf 7852466233) (lf 7969876220142187741192) (lf 7852466233) (lf 7852466233)))))) (node (node (node (node (node (lf 155659) (lf 13872483031964266987576) (lf 8560181037701221892104) (lf 155659)) (node (lf 4362313745) (lf 1008913529116033048) (lf 1153056757825585222) (lf 4362313745)) (node (lf 499755) (lf 6420241640352802766872) (lf 499755) (lf 499755)) (node (lf 123709622395033) (lf 7896107289032050409536) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 79791760533807327459983364) (lf 3162383) (lf 8707538824106122330132) (lf 79791760533807327459983364)) (node (lf 15772000427) (lf 1080971124630487086) (lf 15772000427) (lf 15772000427)) (node (lf 1153027620231119024) (lf 6641602571436743295004) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892581) (lf 1098963530357309448) (lf 1892581) (lf 1892581))) (node (node (lf 3288473615) (lf 3211591) (lf 8560081973902582349860) (lf 3288473615)) (node (lf 62125695688749) (lf 117653516222499) (lf 62125695688749) (lf 62125695688749)) (node (lf 128107668906181) (lf 9372026939125384740892) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 792723704772952100) (lf 7449976939) (lf 7449976939))) (node (node (lf 963870386017198226) (lf 3187075) (lf 8560172052492199690288) (lf 963870386017198226)) (node (lf 6936804533563976614036) (lf 7379481334988652527632) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1080987069563076752) (lf 9371810776238875213870) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 132507192074417) (lf 1062977065811017832) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 7158066364012550996100) (lf 14093884496544902529118) (lf 8707502790911056789516) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 878307490923020316) (lf 1153052362060709992) (lf 125906229502117)) (node (lf 1548349) (lf 783709903683698712) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 8855446067257749012544) (lf 1810643) (lf 1810643))) (node (node (lf 11476770955) (lf 3490079) (lf 1153030366190682132) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 900819991971561526) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 97926090784102505085681668) (lf 7895990175650529263644) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258181) (lf 1071941932861472780) (lf 7047258181) (lf 7047258181))) (node (node (lf 10134659219) (lf 3375445) (lf 8560181053094384680996) (lf 10134659219)) (node (lf 62126769446929) (lf 1080987066810892384) (lf 62126769446929) (lf 62126769446929)) (node (lf 1679437) (lf 9371756731943835041836) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 882796796832153638) (lf 15906726093) (lf 15906726093))) (node (node (lf 48929945329673) (lf 878287698908119056) (lf 9076870037741356564528) (lf 48929945329673)) (node (lf 101717107957927) (lf 7084369458605781860368) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400518164) (lf 8855256909476329340980) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662547) (lf 6124958618387998687240) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13221601413) (lf 17249067249) (lf 8707908114877520871436) (lf 13221601413)) (node (lf 1035923583015338118) (lf 783720904101576748) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1548445) (lf 7896026202248525037592) (lf 1548445) (lf 1548445)) (node (lf 6241755165) (lf 963882476215369804) (lf 6241755165) (lf 6241755165))) (node (node (lf 95117487743109) (lf 3375413) (lf 7969786155846221561878) (lf 95117487743109)) (node (lf 8707655931444491223180) (lf 105558753960000) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490512007) (lf 819740899725983772) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 1071941932995690510) (lf 1892455) (lf 1892455))) (node (node (lf 46732801187861) (lf 3490139) (lf 7969786164642314584102) (lf 46732801187861)) (node (lf 3691421747) (lf 7526956208386795044880) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 8855337969871575646252) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324271) (lf 1071953478740197424) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 828746454143238280) (lf 918813493921603600) (lf 9003074058645175894072) (lf 828746454143238280)) (node (lf 9076653869361651925142) (lf 900799095949033488) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 8855355988668131672116) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800691) (lf 6789140484234552836104) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 9597689991) (lf 3260675) (lf 9002803819577788989454) (lf 9597689991)) (node (lf 3825508361) (lf 1008900880973979692) (lf 3825508361) (lf 3825508361)) (node (lf 17114325175) (lf 918817892505059352) (lf 17114325175) (lf 17114325175)) (node (lf 1827031) (lf 9372026971011221946454) (lf 1827031) (lf 1827031))) (node (node (lf 3154239495) (lf 3506491) (lf 9076843001849941131286) (lf 3154239495)) (node (lf 105015240155303) (lf 963880277192015939) (lf 105015240155303) (lf 105015240155303)) (node (lf 57730333745161) (lf 8855337961075482624028) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 738675561106538518) (lf 16577781927) (lf 16577781927))) (node (node (lf 810733704834072708) (lf 3162479) (lf 1153040263003439142) (lf 810733704834072708)) (node (lf 93091568025198314593337380) (lf 8855139796094808195088) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1843401) (lf 9372026947921477763116) (lf 1843401) (lf 1843401)) (node (lf 16040911023) (lf 1044942873944719428) (lf 16040911023) (lf 16040911023))) (node (node (lf 8117414155484147122316) (lf 734172511369134104) (lf 1153040265016705092) (lf 8117414155484147122316)) (node (lf 3825639449) (lf 9371909838938003128336) (lf 3825639449) (lf 3825639449)) (node (lf 48934106603545) (lf 7527172402059630149686) (lf 48934106603545) (lf 48934106603545)) (node (lf 1144050111280234678) (lf 7231916385199915925512) (lf 1144050111280234678) (lf 1144050111280234678))))) (node (node (node (node (lf 1204357) (lf 1007731) (lf 8707836055084459556872) (lf 1204357)) (node (lf 303139) (lf 878296495806578716) (lf 1153049062452035672) (lf 303139)) (node (lf 11585104751533025017898) (lf 7379472332187444281368) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 119311374549144) (lf 918839882737614912) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 84122371432581) (lf 3195157) (lf 9002749779680795328532) (lf 84122371432581)) (node (lf 1417261) (lf 864790095440904244) (lf 1417261) (lf 1417261)) (node (lf 581699) (lf 7527046286976412385308) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 698139315498287116) (lf 1876131) (lf 1876131))) (node (node (lf 3288473609) (lf 3342663) (lf 9076590807967389319204) (lf 3288473609)) (node (lf 35737416622097) (lf 123151745450051) (lf 35737416622097) (lf 35737416622097)) (node (lf 14564270217) (lf 7527055302971760164908) (lf 14564270217) (lf 14564270217)) (node (lf 15906726059) (lf 891802896575283236) (lf 15906726059) (lf 15906726059))) (node (node (lf 1253401) (lf 3383707) (lf 1153030368069730352) (lf 1253401)) (node (lf 9002857884217955877012) (lf 8264925050528321617936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 8855337970971087274030) (lf 16309215443) (lf 16309215443)) (node (lf 16175177961) (lf 140753058881640) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 2483101701) (lf 115457101795695841518534718) (lf 6125057699778824273932) (lf 2483101701)) (node (lf 1026919682631049378) (lf 85767544659996) (lf 9076897092324469669996) (lf 1026919682631049378)) (node (lf 4094074925) (lf 9371729699350954491928) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 8265060189303468556360) (lf 1827019) (lf 1827019))) (node (node (lf 24740957921293) (lf 3326245) (lf 8707908119275567382548) (lf 24740957921293)) (node (lf 130304007577771) (lf 1008906378532118582) (lf 130304007577771) (lf 130304007577771)) (node (lf 1026932878649893058) (lf 6715425576528734748700) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852564517) (lf 698139315632504846) (lf 7852564517) (lf 7852564517))) (node (node (lf 14161207443) (lf 3490133) (lf 9076770951952484466724) (lf 14161207443)) (node (lf 106114751783057) (lf 1144037459110920259) (lf 106114751783057) (lf 106114751783057)) (node (lf 12249052438445024641036) (lf 8264961094718503436332) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175177933) (lf 1062940781927301158) (lf 16175177933) (lf 16175177933))) (node (node (lf 48932092846089) (lf 878297594512916496) (lf 7305793459875714990136) (lf 48932092846089)) (node (lf 135802505339063) (lf 7896026197850478526480) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426915254295) (lf 7896071253637961613364) (lf 65426915254295) (lf 65426915254295)) (node (lf 16309182643) (lf 8559928836122088685576) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 7231862348606289805445) (lf 141304358904001) (lf 9076473702282449567758) (lf 7231862348606289805445)) (node (lf 3825524773) (lf 878301994438541356) (lf 3825524773) (lf 3825524773)) (node (lf 532543) (lf 7379562404179991855128) (lf 532543) (lf 532543)) (node (lf 1810637) (lf 8265105227498765598796) (lf 1810637) (lf 1810637))) (node (node (lf 95118293049477) (lf 3506485) (lf 8560117995003019984918) (lf 95118293049477)) (node (lf 1433647) (lf 963877535526600768) (lf 1433647) (lf 1433647)) (node (lf 14430036103) (lf 9371765730346996776988) (lf 14430036103) (lf 14430036103)) (node (lf 7986864231) (lf 738675560972320788) (lf 7986864231) (lf 7986864231))) (node (node (lf 83418980840616371656237060) (lf 3440993) (lf 7969822193439333613606) (lf 83418980840616371656237060)) (node (lf 12148170899) (lf 8855121781696298680336) (lf 12148170899) (lf 12148170899)) (node (lf 1827015) (lf 8265060173910305767468) (lf 1827015) (lf 1827015)) (node (lf 16175194347) (lf 140749300785200) (lf 16175194347) (lf 16175194347))) (node (node (lf 972878684850651272) (lf 107212048072720) (lf 9076897063737167347768) (lf 972878684850651272)) (node (lf 1515577) (lf 9371846788543219826704) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 1144013269855010868) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800631) (lf 9002749773083725561864) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 10134610055) (lf 3449251) (lf 7969876223440722624526) (lf 10134610055)) (node (lf 7046897713) (lf 1080971124496269356) (lf 7046897713) (lf 7046897713)) (node (lf 4362543153) (lf 9371864807339775852568) (lf 4362543153) (lf 4362543153)) (node (lf 6510321753) (lf 698139315229851656) (lf 6510321753) (lf 6510321753))) (node (node (lf 96216999387271) (lf 3408193) (lf 6494001601647080685604) (lf 96216999387271)) (node (lf 96218744414351) (lf 1080973872671359048) (lf 96218744414351) (lf 96218744414351)) (node (lf 13490512069) (lf 8265060165114212745244) (lf 13490512069) (lf 13490512069)) (node (lf 7584161893) (lf 882790749182656534) (lf 7584161893) (lf 7584161893))) (node (node (lf 5838675991) (lf 3441009) (lf 1153049059096592422) (lf 5838675991)) (node (lf 101716973740197) (lf 6715389541134645952528) (lf 101716973740197) (lf 101716973740197)) (node (lf 1843345) (lf 810743596075876398) (lf 1843345) (lf 1843345)) (node (lf 62129856946281) (lf 1107993270875504708) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1288081174635397134) (lf 783715955561054232) (lf 1153049061109858372) (lf 1288081174635397134)) (node (lf 4362543129) (lf 6346382606463792283672) (lf 4362543129) (lf 4362543129)) (node (lf 5973401625) (lf 8855337975369133785142) (lf 5973401625) (lf 5973401625)) (node (lf 7986913369) (lf 8707655911099364409352) (lf 7986913369) (lf 7986913369))))) (node (node (node (node (lf 1204359) (lf 17248919773) (lf 8781695088973470040072) (lf 1204359)) (node (lf 1351843) (lf 810737553593761820) (lf 9076897081329353392216) (lf 1351843)) (node (lf 1548443) (lf 8264916047727113371672) (lf 1548443) (lf 1548443)) (node (lf 761939) (lf 9371864829330008408128) (lf 761939) (lf 761939))) (node (node (lf 684626317392527492) (lf 3424537) (lf 8707655917696434176020) (lf 684626317392527492)) (node (lf 59926672416805) (lf 1008905283517022260) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630403) (lf 8855211860285916020764) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 747682759690207244) (lf 1892515) (lf 1892515))) (node (node (lf 9731956873) (lf 3457353) (lf 8707691955289546227748) (lf 9731956873)) (node (lf 3288702993) (lf 139648916504660) (lf 3288702993) (lf 3288702993)) (node (lf 1663051) (lf 8855220876281263800364) (lf 1663051) (lf 1663051)) (node (lf 62129722712141) (lf 1071946881670430756) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1677910025) (lf 3506559) (lf 9076770958549554233392) (lf 1677910025)) (node (lf 65424767508519) (lf 7084360451406527102992) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972254741) (lf 1008901980485746734) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175177905) (lf 1108015261108060268) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 4630683653) (lf 141304358887647) (lf 6789194529629104635916) (lf 4630683653)) (node (lf 1368103) (lf 1008892084880957468) (lf 1153056760912593012) (lf 1368103)) (node (lf 12953559213) (lf 7896017195049270280216) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 1008916274136907848) (lf 1663131) (lf 1663131))) (node (node (lf 80999653353768227677749252) (lf 3375405) (lf 1153051256911921172) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 1144014371850010678) (lf 97318390243469) (lf 97318390243469)) (node (lf 1026932878448541828) (lf 810733700471226396) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241477) (lf 792718756098211854) (lf 15638241477) (lf 15638241477))) (node (node (lf 29138736029715) (lf 3424599) (lf 9003056033251550101540) (lf 29138736029715)) (node (lf 132503030833297) (lf 1144046259834699888) (lf 132503030833297) (lf 132503030833297)) (node (lf 12249124504285601103884) (lf 864785692092792876) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15906676909) (lf 140748629434406) (lf 15906676909) (lf 15906676909))) (node (node (lf 119307280507029) (lf 819734301515366416) (lf 1153030368606601272) (lf 119307280507029)) (node (lf 100617327796375) (lf 7379562399781945344016) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 7527172400960118521908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852679221) (lf 7969660047360073564168) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 2617319431) (lf 17248821441) (lf 9076536752677232869390) (lf 2617319431)) (node (lf 3288653833) (lf 900827139401121836) (lf 3288653833) (lf 3288653833)) (node (lf 8523341879) (lf 8265006119719660945432) (lf 8523341879) (lf 8523341879)) (node (lf 8523620447) (lf 1008923970718318676) (lf 8523620447) (lf 8523620447))) (node (node (lf 7526974222789667537028) (lf 3424567) (lf 1153029266813255702) (lf 7526974222789667537028)) (node (lf 61026049810447) (lf 1080969474624847936) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729259987013) (lf 7896071240443822080028) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 882790749048438804) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321931657349) (lf 3162467) (lf 9076626837863919976486) (lf 86321931657349)) (node (lf 8929043885775664726162) (lf 6641530507245635469328) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1958031) (lf 1008900880974118956) (lf 1958031) (lf 1958031)) (node (lf 17114734831) (lf 1044936279022436408) (lf 17114734831) (lf 17114734831))) (node (node (lf 1286173) (lf 1008913528579162128) (lf 8560181070686570725444) (lf 1286173)) (node (lf 3825655861) (lf 8855355968876922372112) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571222) (lf 9371954894725486215220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310421687) (lf 6789149491433807593480) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13355901063) (lf 3178761) (lf 9076770939857856561166) (lf 13355901063)) (node (lf 10920940896786848202760) (lf 819750800632234030) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 141300197744817) (lf 1143997876692221976) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821471) (lf 792718755695558664) (lf 17248821471) (lf 17248821471))) (node (node (lf 11745222791) (lf 3547567) (lf 8707610890496253411364) (lf 11745222791)) (node (lf 8781442908838841073806) (lf 112163272949836) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15638012103) (lf 1008892084881096732) (lf 15638012103) (lf 15638012103)) (node (lf 860233) (lf 1044920335768289302) (lf 860233) (lf 860233))) (node (node (lf 100615582834835) (lf 3506547) (lf 7969822198936891752496) (lf 100615582834835)) (node (lf 134702322573461) (lf 774698306382430224) (lf 134702322573461) (lf 134702322573461)) (node (lf 13758963857) (lf 7379517380278345973806) (lf 13758963857) (lf 13758963857)) (node (lf 13577312605488510992432) (lf 1044943975603830854) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 794653) (lf 864774695835664408) (lf 8560262136579375169606) (lf 794653)) (node (lf 106115288719513) (lf 7084252369413516525592) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973385241) (lf 1008906378532257846) (lf 5973385241) (lf 5973385241)) (node (lf 7986683961) (lf 8560117987306438590472) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 1335435) (lf 140753864720572) (lf 9076861008551869251592) (lf 1335435)) (node (lf 1351717) (lf 878301993364799516) (lf 9003074085033454960744) (lf 1351717)) (node (lf 1466539) (lf 6715398552731947221016) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 1144019866924777536) (lf 680011) (lf 680011))) (node (node (lf 900803498022609030) (lf 3490077) (lf 9076626827968315326484) (lf 900803498022609030)) (node (lf 90671650296583557193433100) (lf 1080962874132160564) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 46734412161093) (lf 7084333436405832597532) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 891797947766325260) (lf 1990851) (lf 1990851))) (node (node (lf 11879456909) (lf 3391821) (lf 1153022670682914852) (lf 11879456909)) (node (lf 62125695672337) (lf 1080981565829988419) (lf 62125695672337) (lf 62125695672337)) (node (lf 15772262603) (lf 7527082324569524437036) (lf 15772262603) (lf 15772262603)) (node (lf 62129722466349) (lf 140748495216676) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 48929945346057) (lf 684626312694005776) (lf 9076843016143592292400) (lf 48929945346057)) (node (lf 93696104730989123407855654) (lf 7896017190651223769104) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762089264516544363790356) (lf 7084369478396991160372) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248952497) (lf 5460866824533992112136) (lf 17248952497) (lf 17248952497)))) (node (node (node (lf 11074084997) (lf 1153061708850118846) (lf 7969876222341210996748) (lf 11074084997)) (node (lf 100617059360903) (lf 1080971123422527516) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685058205) (lf 7084369463003828371480) (lf 12685058205) (lf 12685058205)) (node (lf 6510321741) (lf 9371909869724328706120) (lf 6510321741) (lf 6510321741))) (node (node (lf 95117487743115) (lf 3506477) (lf 6494001593950499291158) (lf 95117487743115)) (node (lf 103915460010125) (lf 900827140743299136) (lf 103915460010125) (lf 103915460010125)) (node (lf 98531217821732469624815622) (lf 9371756723147742019612) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 891797947900542990) (lf 15906676901) (lf 15906676901))) (node (node (lf 46731190542357) (lf 3359067) (lf 1153051257985663012) (lf 46731190542357)) (node (lf 8855301943827497320592) (lf 6641512492847125954576) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14832738501) (lf 7527172396562072010796) (lf 14832738501) (lf 14832738501)) (node (lf 69826572574827) (lf 891809493645049904) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 101715094446217) (lf 900809545336029200) (lf 8781695115361749106744) (lf 101715094446217)) (node (lf 135802505322663) (lf 8265006115321614434320) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610110881991) (lf 9371846808334429126708) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443662517) (lf 8707538817509052563464) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4764852231) (lf 3187075) (lf 7231916388498450808846) (lf 4764852231)) (node (lf 7046750217) (lf 918841537910636588) (lf 7046750217) (lf 7046750217)) (node (lf 12953575607) (lf 900803493995544600) (lf 12953575607) (lf 12953575607)) (node (lf 1040479) (lf 1144037459110920276) (lf 1040479) (lf 1040479))) (node (node (lf 7527046286980976582788) (lf 3359035) (lf 9076770944255903072278) (lf 7527046286980976582788)) (node (lf 91277957880799342247591950) (lf 1144021520621748288) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729259986953) (lf 7527172387765978988572) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 1062934734143586324) (lf 15638257831) (lf 15638257831))) (node (node (lf 6641530511650192507012) (lf 3359083) (lf 7969885243834116915238) (lf 6641530511650192507012)) (node (lf 31339638464533) (lf 7526974222785304559632) (lf 31339638464533) (lf 31339638464533)) (node (lf 1679561) (lf 8855401020266358947884) (lf 1679561) (lf 1679561)) (node (lf 140203773485231) (lf 891820488761327684) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 846763051944411276) (lf 1080971122617221136) (lf 8560262135479863541828) (lf 846763051944411276)) (node (lf 466999) (lf 1080943082922999824) (lf 466999) (lf 466999)) (node (lf 1777753) (lf 864791189650931766) (lf 1777753) (lf 1777753)) (node (lf 140204310192311) (lf 9002758780282980319240) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1677860873) (lf 3178765) (lf 9076861011850404134926) (lf 1677860873)) (node (lf 7181017131) (lf 107214061338670) (lf 7181017131) (lf 7181017131)) (node (lf 869299194305118384) (lf 8855446045267516456984) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17248821465) (lf 972862740790706184) (lf 17248821465) (lf 17248821465))) (node (node (lf 1140973581) (lf 3260741) (lf 6789194542823244169252) (lf 1140973581)) (node (lf 1450033) (lf 1008918479804039244) (lf 1450033) (lf 1450033)) (node (lf 128106595147913) (lf 8855401011470265925660) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 140747891458070) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118209782161559) (lf 3424633) (lf 9076626843361478115376) (lf 118209782161559)) (node (lf 134702591025317) (lf 9371720687753653223440) (lf 134702591025317) (lf 134702591025317)) (node (lf 16175079625) (lf 7527136368864564609070) (lf 16175079625) (lf 16175079625)) (node (lf 132507192107241) (lf 1062968269717995608) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 532497) (lf 83568521404440) (lf 8781695123058330501190) (lf 532497)) (node (lf 101717040857240) (lf 7895909108658213191704) (lf 101717040857240) (lf 101717040857240)) (node (lf 103971162662587912732344344) (lf 8855446061760190873654) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7047159865) (lf 8560172030501967134728) (lf 7047159865) (lf 7047159865)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1693418338057388088) (lf 8707754990291166740488) (lf 77978150488493595035746308)) (node (lf 6510092317) (lf 1080947480969371672) (lf 8707908156658962727000) (lf 6510092317)) (node (lf 516147) (lf 6641602569237720039448) (lf 516147) (lf 516147)) (node (lf 123159866687688) (lf 8265042170506912530496) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 84122371432583) (lf 3211535) (lf 1153003977911222292) (lf 84122371432583)) (node (lf 11745452171) (lf 1144009973803499566) (lf 11745452171) (lf 11745452171)) (node (lf 1153027620096901296) (lf 6715389547731715719196) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925349) (lf 1107970729612066824) (lf 1925349) (lf 1925349))) (node (node (lf 1140957193) (lf 3227975) (lf 8707655926492527198244) (lf 1140957193)) (node (lf 4362477615) (lf 117653516222531) (lf 4362477615) (lf 4362477615)) (node (lf 119310502109321) (lf 6641611587432091074604) (lf 119310502109321) (lf 119310502109321)) (node (lf 109412288176133265261412394) (lf 792723702625468452) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7896026202252887867526) (lf 3219847) (lf 1153029268558086192) (lf 7896026202252887867526)) (node (lf 9002857885867424759972) (lf 7527055287578597376016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 7527172397661583638574) (lf 1728595) (lf 1728595)) (node (lf 17248952559) (lf 1071984265065775208) (lf 17248952559) (lf 17248952559)))) (node (node (node (lf 1089541) (lf 14093884496544902529086) (lf 6051198665889813790732) (lf 1089541)) (node (lf 125905692565637) (lf 900805692213452828) (lf 1153055660595642472) (lf 125905692565637)) (node (lf 4362575925) (lf 7895990173451506008088) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 9371954901322555981888) (lf 1810635) (lf 1810635))) (node (node (lf 13624254603) (lf 3195173) (lf 8560262109091584475156) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 100066497560630) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 97926681079912863791333380) (lf 8264925057125391384604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1098963530625744908) (lf 7315693637) (lf 7315693637))) (node (node (lf 12013707411) (lf 3391829) (lf 1153030367264423972) (lf 12013707411)) (node (lf 106114751783085) (lf 1080987063388209219) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928551710789) (lf 7379517379178834346028) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726061) (lf 891803996086911014) (lf 15906726061) (lf 15906726061))) (node (node (lf 48932092846101) (lf 774708755769425936) (lf 1153052358302613552) (lf 48932092846101)) (node (lf 135802102669491) (lf 7379517363785671557136) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 7379562419573154644020) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 6493893499862860808200) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074183301) (lf 17249067233) (lf 8781695091172493295628) (lf 11074183301)) (node (lf 1035927981061849222) (lf 878297596391964716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1564735) (lf 8264961083723387158552) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 1008918473160163404) (lf 15101305037) (lf 15101305037))) (node (node (lf 95118293082253) (lf 3391797) (lf 8560081966206000955414) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 107215269298240) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 127008023060679) (lf 7896026204447548293148) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 1098963530759962638) (lf 7449944167) (lf 7449944167))) (node (node (lf 83417800140907063963435012) (lf 3318163) (lf 8560081975002093977638) (lf 83417800140907063963435012)) (node (lf 7717953587) (lf 684626313834856464) (lf 7717953587) (lf 7717953587)) (node (lf 8707854107422429315212) (lf 9371846803936382615596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438291503) (lf 1098975076504469552) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 972861642219094152) (lf 918841536031588368) (lf 9076861034940148318264) (lf 972861642219094152)) (node (lf 9076626847213796245654) (lf 7896107262643771342864) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 9371864822732938641460) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896951) (lf 7969732104954111623176) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 10134560903) (lf 3293443) (lf 9076590795872761413646) (lf 10134560903)) (node (lf 7046897701) (lf 1008913530458210348) (lf 7046897701) (lf 7046897701)) (node (lf 17114325167) (lf 7896125281440327368728) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 9372026976508780085344) (lf 17114587351) (lf 17114587351))) (node (node (lf 9961448974183116652550) (lf 3522875) (lf 1153049058022850582) (lf 9961448974183116652550)) (node (lf 97318524477583) (lf 963880284506996808) (lf 97318524477583) (lf 97318524477583)) (node (lf 12101532535098123534404) (lf 9371846795140289593372) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15503777959) (lf 747682760361295894) (lf 15503777959) (lf 15503777959))) (node (node (lf 810733705035423876) (lf 3285391) (lf 8707908129171172032550) (lf 810733705035423876)) (node (lf 93091568025198314593337364) (lf 9371648630159615164432) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1974473) (lf 6715425586424339398702) (lf 1974473) (lf 1974473)) (node (lf 17114718383) (lf 1062957274601717828) (lf 17114718383) (lf 17114718383))) (node (node (lf 188431) (lf 702645109250031640) (lf 8707908145663846449220) (lf 188431)) (node (lf 466997) (lf 8855446040869469945872) (lf 466997) (lf 466997)) (node (lf 53332287348809) (lf 900819986669961270) (lf 53332287348809) (lf 53332287348809)) (node (lf 1112522164304265398) (lf 7305703361494888349704) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1335429) (lf 1007723) (lf 9076770936559321677832) (lf 1335429)) (node (lf 319523) (lf 783715955829489692) (lf 9003074076237361938520) (lf 319523)) (node (lf 1564861) (lf 7527046284777389129752) (lf 1564861) (lf 1564861)) (node (lf 1008925627905540248) (lf 7896125303430559924288) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 110510650499205) (lf 3277077) (lf 8560036929110215540756) (lf 110510650499205)) (node (lf 26941055131685) (lf 864790088998453300) (lf 26941055131685) (lf 26941055131685)) (node (lf 614467) (lf 774704903452196892) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 698140415009931276) (lf 1925351) (lf 1925351))) (node (node (lf 79724190736521) (lf 3375433) (lf 1153018272636338212) (lf 79724190736521)) (node (lf 62126769446959) (lf 123158389325908) (lf 62126769446959) (lf 62126769446959)) (node (lf 15638012041) (lf 783720898799976492) (lf 15638012041) (lf 15638012041)) (node (lf 16040943787) (lf 972867689868099620) (lf 16040943787) (lf 16040943787))) (node (node (lf 1677910037) (lf 3408255) (lf 8560262124484747264048) (lf 1677910037)) (node (lf 9002857885867424645268) (lf 8855220860888101011472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 9371846805035894243374) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 140753058619496) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 4630585349) (lf 141304358953199) (lf 6493992581253686394892) (lf 4630585349)) (node (lf 1026915284114751620) (lf 963856087935901724) (lf 1153055660864077932) (lf 1026915284114751620)) (node (lf 4094074909) (lf 7084360455804573614104) (lf 4094074909) (lf 4094074909)) (node (lf 1826971) (lf 8855355999663247949896) (lf 1826971) (lf 1826971))) (node (node (lf 42333143965709) (lf 3375401) (lf 1153049057888632852) (lf 42333143965709)) (node (lf 95119232770189) (lf 1008913531129298998) (lf 95119232770189) (lf 95119232770189)) (node (lf 918844288368394372) (lf 7084360458003596869660) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6778560549) (lf 698140415144149006) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161436819) (lf 3539285) (lf 1153040262869221412) (lf 14161436819)) (node (lf 132504104607919) (lf 1144037463741677664) (lf 132504104607919) (lf 132504104607919)) (node (lf 12249124496039062568972) (lf 8855256905078282829868) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177901) (lf 1071947981182058534) (lf 16175177901) (lf 16175177901))) (node (node (lf 84628054252196339615170568) (lf 810737552788455440) (lf 8560172056890246201400) (lf 84628054252196339615170568)) (node (lf 101717107859607) (lf 8264961079325340647440) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 8265006135112823734324) (lf 65426780905495) (lf 65426780905495)) (node (lf 1108019665060905138) (lf 8707502788712033533960) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1105927) (lf 141304358772929) (lf 6493992582353198022670) (lf 1105927)) (node (lf 2617548809) (lf 864785697394393132) (lf 2617548809) (lf 2617548809)) (node (lf 8523358271) (lf 7527136356769936703512) (lf 8523358271) (lf 8523358271)) (node (lf 14832738461) (lf 9371909871923351961676) (lf 14832738461) (lf 14832738461))) (node (node (lf 112710479093893) (lf 3522869) (lf 9076626829067826954262) (lf 112710479093893)) (node (lf 26941189316623) (lf 1008911880586788928) (lf 26941189316623) (lf 26941189316623)) (node (lf 8486466154191170060422) (lf 7379562406379015110684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 747682760227078164) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321931657363) (lf 3473761) (lf 8560118003799113007142) (lf 86321931657363)) (node (lf 16308936883) (lf 9371630615761105649680) (lf 16308936883) (lf 16308936883)) (node (lf 1958087) (lf 8855355984270085161004) (lf 1958087) (lf 1958087)) (node (lf 132507192090799) (lf 882806692436803640) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1286299) (lf 963877532305375248) (lf 1153055657374416952) (lf 1286299)) (node (lf 35737953558581) (lf 918813494458548240) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 8265105214304626065460) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 9076536749378697986056) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 1153029266276384782) (lf 11208351879)) (node (lf 7046832137) (lf 1144008874291871788) (lf 7046832137) (lf 7046832137)) (node (lf 11806208975238779568176) (lf 963853888913047576) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457348696) (lf 698140414741495816) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9731956871) (lf 3440961) (lf 6789149506826970382372) (lf 9731956871)) (node (lf 131403384938639) (lf 1080973874818842696) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595147973) (lf 8855355975473992138780) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161865) (lf 882787998591647766) (lf 7584161865) (lf 7584161865))) (node (node (lf 47832447000599) (lf 3457393) (lf 9076861025044543668262) (lf 47832447000599)) (node (lf 101716973740181) (lf 7084324422609508073488) (lf 101716973740181) (lf 101716973740181)) (node (lf 1974417) (lf 7896017207143898185774) (lf 1974417) (lf 1974417)) (node (lf 62129856946225) (lf 140750642962500) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 237593) (lf 819744752580083736) (lf 9076861041537218084932) (lf 237593)) (node (lf 466969) (lf 6420169582758764707864) (lf 466969) (lf 466969)) (node (lf 53332287332425) (lf 9371846809433940754486) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986913337) (lf 1153018270757289992) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 1335431) (lf 17248919741) (lf 9003056017858387312648) (lf 1335431)) (node (lf 1368227) (lf 810733699330375708) (lf 1153055659521900632) (lf 1368227)) (node (lf 1564851) (lf 8855211858086892765208) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 963875879145603136) (lf 761931) (lf 761931))) (node (node (lf 7379382255801213173892) (lf 3391773) (lf 9002803822876323872788) (lf 7379382255801213173892)) (node (lf 59926672416781) (lf 1008905279020490804) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663171) (lf 9371720694350722990108) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 792718755963994124) (lf 1990891) (lf 1990891))) (node (node (lf 11879456911) (lf 3539273) (lf 8781478931584518651940) (lf 11879456911)) (node (lf 7583703085) (lf 139646433132611) (lf 7583703085) (lf 7583703085)) (node (lf 7181279307) (lf 6715425585324827770924) (lf 7181279307) (lf 7181279307)) (node (lf 62129722712109) (lf 1098968479434702884) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 3825410071) (lf 3539327) (lf 1153040263674527792) (lf 3825410071)) (node (lf 65424767508503) (lf 7379508356586416799760) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610133) (lf 8265105211006091182126) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248952553) (lf 1099009161364930670) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 4630814725) (lf 141304358887615) (lf 7969786150348663422988) (lf 4630814725)) (node (lf 3691372583) (lf 1008913529384468508) (lf 3691372583) (lf 3691372583)) (node (lf 12953559197) (lf 8264952076524132401176) (lf 12953559197) (lf 12953559197)) (node (lf 999920077649821850) (lf 1080973869248577608) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 81000833945388945089052676) (lf 3391789) (lf 6493992586751244533782) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 1144014369366499382) (lf 130304007577765) (lf 130304007577765)) (node (lf 1630279) (lf 7896017197248293535772) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 828747553117241358) (lf 15638241445) (lf 15638241445))) (node (node (lf 29139004465171) (lf 3490135) (lf 9076843009546522525732) (lf 29139004465171)) (node (lf 132504104607889) (lf 5756068777307456864272) (lf 132504104607889) (lf 132504104607889)) (node (lf 13758980293) (lf 7896071249239915102252) (lf 13758980293) (lf 13758980293)) (node (lf 15906480301) (lf 828759098861748272) (lf 15906480301) (lf 15906480301))) (node (node (lf 101715094462601) (lf 864780748316999696) (lf 8560262128882793775160) (lf 101715094462601)) (node (lf 135801968418983) (lf 7527136352371890192400) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748167) (lf 900818887158333492) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564565) (lf 8707529810309797806088) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 4764803079) (lf 141303419248833) (lf 6494001589552452780046) (lf 4764803079)) (node (lf 7046832167) (lf 918828887084204067) (lf 7046832167) (lf 7046832167)) (node (lf 516143) (lf 8855301930079440338968) (lf 516143) (lf 516143)) (node (lf 794719) (lf 1080981565829988436) (lf 794719) (lf 794719))) (node (node (lf 7527046280383705464964) (lf 3473719) (lf 1153030366324899862) (lf 7527046280383705464964)) (node (lf 61026049777679) (lf 1080969471201927232) (lf 61026049777679) (lf 61026049777679)) (node (lf 40136939708425) (lf 8265006121918684200988) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 891797948303196180) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339658901) (lf 3195235) (lf 1153022670817132582) (lf 99516339658901)) (node (lf 1482805) (lf 6715317483540607893520) (lf 1482805) (lf 1482805)) (node (lf 16040681615) (lf 1080958476085788716) (lf 16040681615) (lf 16040681615)) (node (lf 140203907735727) (lf 1044936276874952760) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1946329101) (lf 1080943082922598416) (lf 8707755023276515573828) (lf 1946329101)) (node (lf 4362543159) (lf 9371864802941729341456) (lf 4362543159) (lf 4362543159)) (node (lf 9076770979996205891734) (lf 9372026952319524274228) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805995245751) (lf 7969741112153366380552) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13356032135) (lf 3211529) (lf 1153040261392826382) (lf 13356032135)) (node (lf 1400875) (lf 864786796906020910) (lf 1400875) (lf 1400875)) (node (lf 106115557171377) (lf 8265105198911463276568) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101305049) (lf 828747552714588168) (lf 15101305049) (lf 15101305049))) (node (node (lf 783705509597364358) (lf 3178821) (lf 9002758795676143108132) (lf 783705509597364358)) (node (lf 8781505959783715651726) (lf 963882476215304259) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13490512009) (lf 1080949679992766492) (lf 13490512009) (lf 13490512009)) (node (lf 132506789404873) (lf 1062934734277804054) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 118207768879251) (lf 3252619) (lf 8560118009296671146032) (lf 118207768879251)) (node (lf 103916265447589) (lf 7895981161854204739600) (lf 103916265447589) (lf 103916265447589)) (node (lf 16175079629) (lf 7896026214343152943150) (lf 16175079629) (lf 16175079629)) (node (lf 1657386792662171696) (lf 1062958374113345606) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 204817) (lf 878307490654584856) (lf 8707836089169320017990) (lf 204817)) (node (lf 106115288703129) (lf 7379400274593406222360) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510288969) (lf 1080963973643927606) (lf 6510288969) (lf 6510288969)) (node (lf 7852597337) (lf 8707691939896383438856) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 1597579) (lf 140753327849660) (lf 1153051256106614792) (lf 1597579)) (node (lf 3557138469) (lf 864776894657355804) (lf 9076861061328427384936) (lf 3557138469)) (node (lf 1466523) (lf 7084333434206809341976) (lf 1466523) (lf 1466523)) (node (lf 1007699) (lf 8265105220901695832128) (lf 1007699) (lf 1007699))) (node (node (lf 900803498022609028) (lf 3522845) (lf 7969876226739257507860) (lf 900803498022609028)) (node (lf 90673421238059478307651620) (lf 1144013272338382900) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 55531042086981) (lf 7379481341585722294300) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990819) (lf 972862741059141644) (lf 1990819) (lf 1990819))) (node (node (lf 11879456905) (lf 3440973) (lf 7969876235535350530084) (lf 11879456905)) (node (lf 4362477585) (lf 1144031961552699427) (lf 4362477585) (lf 4362477585)) (node (lf 13758980235) (lf 810742496564248620) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 792724804284579878) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1677893641) (lf 878285499884830736) (lf 1153049059767681072) (lf 1677893641)) (node (lf 93696104730989123407855638) (lf 8264952072126085890064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 7379517383576880857140) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990771) (lf 8559919828922833928200) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13221568645) (lf 1153061708849987774) (lf 8560172032700990390284) (lf 13221568645)) (node (lf 127005875364007) (lf 1144003926019784732) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548469) (lf 7379517368183718068248) (lf 1548469) (lf 1548469)) (node (lf 6510321693) (lf 8855446071655795523656) (lf 6510321693) (lf 6510321693))) (node (node (lf 95118293049483) (lf 3359023) (lf 8560036930209727168534) (lf 95118293049483)) (node (lf 130303739076749) (lf 918839882200670272) (lf 130303739076749) (lf 130303739076749)) (node (lf 12027736550504384708614) (lf 7084369465202851627036) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547845) (lf 972862741193359374) (lf 16443547845) (lf 16443547845))) (node (node (lf 46732801155093) (lf 3391835) (lf 1153052357497307172) (lf 46732801155093)) (node (lf 1080969475564880016) (lf 6715299469142098378768) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15906480325) (lf 900814489111822380) (lf 15906480325) (lf 15906480325)) (node (lf 62129856929839) (lf 972874286937866288) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 119307280490633) (lf 900799095143686160) (lf 9003056044246666379320) (lf 119307280490633)) (node (lf 135801968320663) (lf 8855301925681393827856) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881943) (lf 918833285667848244) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443547829) (lf 1153003977105915912) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2617434119) (lf 3195139) (lf 7969786151448175050766) (lf 2617434119)) (node (lf 3825606693) (lf 94568939421740) (lf 3825606693) (lf 3825606693)) (node (lf 12953575599) (lf 8265042148516679974936) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 1144046255204073556) (lf 15101321431) (lf 15101321431))) (node (node (lf 1171471) (lf 3391803) (lf 1153040261929697302) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 918844280247222339) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57730333745221) (lf 900805693018800156) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 1071941933398343700) (lf 16577847527) (lf 16577847527))) (node (node (lf 702645114753925252) (lf 3178861) (lf 1153030367398641702) (lf 702645114753925252)) (node (lf 64325255864341) (lf 702640712344371216) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843405) (lf 9371909854331165917228) (lf 1843405) (lf 1843405)) (node (lf 16040943791) (lf 891820486613844036) (lf 16040943791) (lf 16040943791))) (node (node (lf 990878240020267148) (lf 1144003925214478352) (lf 8707836088069808390212) (lf 990878240020267148)) (node (lf 3825655833) (lf 1143993478645710864) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348821) (lf 8265006136212335362102) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805189939383) (lf 9076545756577952743432) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 40133852274697) (lf 3195149) (lf 9003083042754686468110) (lf 40133852274697)) (node (lf 7181033515) (lf 1008901984982138926) (lf 7181033515) (lf 7181033515)) (node (lf 9445602264933595545776) (lf 9371954879332323426328) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214564942040) (lf 1044920334828765192) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 26939175854093) (lf 3293509) (lf 7231916400593078714404) (lf 26939175854093)) (node (lf 3288719405) (lf 1080976068271767619) (lf 3288719405) (lf 3288719405)) (node (lf 14564270277) (lf 9371909845535072895004) (lf 14564270277) (lf 14564270277)) (node (lf 128108541542600) (lf 140747555692566) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118209782145171) (lf 3449251) (lf 1153022671488221232) (lf 118209782145171)) (node (lf 134702591025301) (lf 6641611572038928285712) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101141137) (lf 864786791604420654) (lf 15101141137) (lf 15101141137)) (node (lf 16175194349) (lf 1071975468972752984) (lf 16175194349) (lf 16175194349))) (node (node (lf 794641) (lf 963853888912908312) (lf 1153049061244076102) (lf 794641)) (node (lf 105565532897432) (lf 8264843990133075312664) (lf 105565532897432) (lf 105565532897432)) (node (lf 123709622509769) (lf 9371954895824997842998) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693418338862825560) (lf 8707745983091911983112) (lf 1693418338862825560) (lf 1693418338862825560)))))) (node (node (node (node (node (lf 1106053) (lf 1693417238545760312) (lf 1153030365385375752) (lf 1106053)) (node (lf 4362280977) (lf 1144003925751349272) (lf 9003056061838852423768) (lf 4362280977)) (node (lf 516139) (lf 6715389545532692463640) (lf 516139) (lf 516139)) (node (lf 1008925627905540248) (lf 8855337980866691924032) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 110510650499207) (lf 3244303) (lf 6493992585651732906004) (lf 110510650499207)) (node (lf 15772016811) (lf 819754099167117364) (lf 15772016811) (lf 15772016811)) (node (lf 1597507) (lf 7084324429206577840156) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 140747891343368) (lf 1990885) (lf 1990885))) (node (node (lf 26939175837705) (lf 3260743) (lf 8781442902787499622436) (lf 26939175837705)) (node (lf 3288719377) (lf 117660831105108) (lf 3288719377) (lf 3288719377)) (node (lf 128106595131529) (lf 7084333445201925619756) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 828752501791981604) (lf 16040960235) (lf 16040960235))) (node (node (lf 963870386017198214) (lf 3416479) (lf 7969885249331675054128) (lf 963870386017198214)) (node (lf 9002857885867424759956) (lf 783705505637187600) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 900815588623450158) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363505) (lf 1099005862830047336) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 872488965) (lf 14093884496544902398014) (lf 6789068428839538032652) (lf 872488965)) (node (lf 125906229436549) (lf 918820090991370268) (lf 1153056760107286632) (lf 125906229436549)) (node (lf 4362575917) (lf 8264925054926368129048) (lf 4362575917) (lf 4362575917)) (node (lf 1810587) (lf 9372026958916594040896) (lf 1810587) (lf 1810587))) (node (node (lf 7453250302387237781643) (lf 3227941) (lf 8707836061681529323540) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 963870386754863158) (lf 97318390292645) (lf 97318390292645)) (node (lf 97926681115941660810297348) (lf 8855220867485170778140) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1107970729880502284) (lf 7315693605) (lf 7315693605))) (node (node (lf 14161191059) (lf 3424597) (lf 8560262117887677497380) (lf 14161191059)) (node (lf 97318524526737) (lf 1080987068958376032) (lf 97318524526737) (lf 97318524526737)) (node (lf 59928551661581) (lf 819749695819005996) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177957) (lf 972868789379727398) (lf 16175177957) (lf 16175177957))) (node (node (lf 3825410057) (lf 878296495001272336) (lf 1153055656837546032) (lf 3825410057)) (node (lf 105015777091751) (lf 7527091316375616405520) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254343) (lf 7527136372163099492404) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 6789041405042750504968) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13221666949) (lf 17249067201) (lf 9076861010750892507148) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 810742501865848876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362592311) (lf 8855256894083166552088) (lf 4362592311) (lf 4362592311)) (node (lf 1843421) (lf 1080976068271833164) (lf 1843421) (lf 1843421))) (node (node (lf 112710479126669) (lf 3424565) (lf 9076590800270807924758) (lf 112710479126669)) (node (lf 8707709974640019669132) (lf 963875884313002048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 118210990497927) (lf 8264961085922410414108) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 140747891392526) (lf 7047274567) (lf 7047274567))) (node (node (lf 83418980732527781374738436) (lf 3375457) (lf 9076590809066900946982) (lf 83418980732527781374738436)) (node (lf 7717969971) (lf 7895891089861657165840) (lf 7717969971) (lf 7717969971)) (node (lf 1663175) (lf 918828887621337132) (lf 1663175) (lf 1663175)) (node (lf 13503521126143666995246) (lf 1107982275759226928) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 972878684850667668) (lf 89619862028304) (lf 1153051259327840312) (lf 972878684850667668)) (node (lf 9076653869361651826838) (lf 8265042144118633463824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 1008905279020630068) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 8560027915313891016712) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 11208302727) (lf 3326211) (lf 1153018271159943182) (lf 11208302727)) (node (lf 7046733833) (lf 1080958479508570156) (lf 7046733833) (lf 7046733833)) (node (lf 1144019871287656622) (lf 8265060162915189489688) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 2089183) (lf 698134917183275016) (lf 2089183) (lf 2089183))) (node (node (lf 96216999387275) (lf 3350935) (lf 9076861016248450646038) (lf 96216999387275)) (node (lf 131403519221927) (lf 1008916274136809539) (lf 131403519221927) (lf 131403519221927)) (node (lf 12101460469257547055112) (lf 918820091528314908) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1908841) (lf 792718756635082774) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 3375473) (lf 9003056034351061729318) (lf 1237015)) (node (lf 93091568025196665124454420) (lf 6420241635954756255760) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1646737) (lf 7084360467899201519662) (lf 1646737) (lf 1646737)) (node (lf 9372026984762366017710) (lf 1071964473856475204) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 778255) (lf 878287699444989976) (lf 8781695121958818873412) (lf 778255)) (node (lf 3825639449) (lf 9371954874934276915216) (lf 3825639449) (lf 3825639449)) (node (lf 6510288983) (lf 7896107283534492270646) (lf 6510288983) (lf 6510288983)) (node (lf 1144050110474928310) (lf 7969786148149640167432) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 1597573) (lf 17248985325) (lf 1153040260990173192) (lf 1597573)) (node (lf 352291) (lf 783712101566103580) (lf 9076861052532334362712) (lf 352291)) (node (lf 1548467) (lf 774702704428941336) (lf 1548467) (lf 1548467)) (node (lf 123159866572952) (lf 8265060184905422045248) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 110511187370117) (lf 3162391) (lf 9002758786880050085908) (lf 110511187370117)) (node (lf 59926403964965) (lf 878307492533633076) (lf 59926403964965) (lf 59926403964965)) (node (lf 680003) (lf 7895981168451274506268) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 738675560435449868) (lf 1990887) (lf 1990887))) (node (node (lf 9731956877) (lf 3408201) (lf 7969822192339821985828) (lf 9731956877)) (node (lf 62125695688721) (lf 131952334995540) (lf 62125695688721) (lf 62125695688721)) (node (lf 128107668906121) (lf 7895990184446622285868) (lf 128107668906121) (lf 128107668906121)) (node (lf 1071986469458493610) (lf 1044925283906158628) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 13745439023113) (lf 3441023) (lf 8707836077074692112432) (lf 13745439023113)) (node (lf 1499191) (lf 9371729694952907980816) (lf 1499191) (lf 1499191)) (node (lf 1089988771729391762) (lf 918829987132964910) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248952557) (lf 1071986464089030764) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 1409392645) (lf 141304358953183) (lf 6789140486433576091660) (lf 1409392645)) (node (lf 1026919682161262724) (lf 963856087936163868) (lf 1153056760375722092) (lf 1026919682161262724)) (node (lf 4094009373) (lf 7379508360984463310872) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 9371864833728054919240) (lf 1728715) (lf 1728715))) (node (node (lf 42334217707533) (lf 3424553) (lf 9003074038853966594068) (lf 42334217707533)) (node (lf 130303739125901) (lf 1080963977066709046) (lf 130303739125901) (lf 130303739125901)) (node (lf 8412634141899923931268) (lf 7379508363183486566428) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 738675560569667598) (lf 15906709733) (lf 15906709733))) (node (node (lf 7748434236364146507923) (lf 3359063) (lf 8707908128071660404772) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 1144046257687216240) (lf 106114751766673) (lf 106114751766673)) (node (lf 12249124504285601153036) (lf 7379562415175108132908) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057627309) (lf 1098969578946330662) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 84122774184073) (lf 878300893047848976) (lf 1153029269094957112) (lf 84122774184073)) (node (lf 135802102669479) (lf 8855256889685120040976) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 8855301945472603127860) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 8781289765007005958152) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1006706695) (lf 17248952545) (lf 6789140487533087719438) (lf 1006706695)) (node (lf 7046750245) (lf 864785690951942188) (lf 7046750245) (lf 7046750245)) (node (lf 4228309039) (lf 864774696976515096) (lf 4228309039) (lf 4228309039)) (node (lf 1810589) (lf 8855446073854818779212) (lf 1810589) (lf 1810589))) (node (node (lf 112711552966797) (lf 3359031) (lf 7969876227838769135638) (lf 112711552966797)) (node (lf 61026184060967) (lf 1008911876090257472) (lf 61026184060967) (lf 61026184060967)) (node (lf 1646665) (lf 7527136358968959959068) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 792718756500865044) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516071190675) (lf 3490145) (lf 8707691956389057855526) (lf 99516071190675)) (node (lf 12282388627) (lf 6346382602065745772560) (lf 12282388627) (lf 12282388627)) (node (lf 1630351) (lf 9371864818334892130348) (lf 1630351) (lf 1630351)) (node (lf 140203907735783) (lf 891813891691561016) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269907) (lf 1008895936393117712) (lf 1153056756886061112) (lf 1269907)) (node (lf 3825655861) (lf 7896125277042280857616) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 8855401024664405458996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975031351) (lf 1153011673687425032) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 1153030365788028942) (lf 13355835527)) (node (lf 7046897673) (lf 1144021519279570988) (lf 7046897673) (lf 7046897673)) (node (lf 106115691389105) (lf 1008889885857841176) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321433) (lf 738675560167014408) (lf 15101321433) (lf 15101321433))) (node (node (lf 11745239183) (lf 3473729) (lf 7969741127546529169444) (lf 11745239183)) (node (lf 7010555477762724118670) (lf 1144024264971190339) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 110514274869385) (lf 9371864809538799108124) (lf 110514274869385) (lf 110514274869385)) (node (lf 925801) (lf 891797948437413910) (lf 925801) (lf 925801))) (node (node (lf 5838921751) (lf 3482023) (lf 1153056755678101542) (lf 5838921751)) (node (lf 134702591025331) (lf 7379472327789397770256) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101173961) (lf 8264952088618760306734) (lf 15101173961) (lf 15101173961)) (node (lf 62129856913457) (lf 140750642700356) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 237585) (lf 864774695634100248) (lf 1153051260133146692) (lf 237585)) (node (lf 106115288719541) (lf 6641530511643681980440) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288981) (lf 7896125297933001785398) (lf 6510288981) (lf 6510288981)) (node (lf 7986815065) (lf 7231952413996934955016) (lf 7986815065) (lf 7986815065))))) (node (node (node (node (lf 1597575) (lf 140753864851676) (lf 1153049057083326472) (lf 1597575)) (node (lf 1400995) (lf 819744752848519196) (lf 1153056759033544792) (lf 1400995)) (node (lf 1564843) (lf 9371720692151699734552) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 1008911876090396736) (lf 778323) (lf 778323))) (node (node (lf 900799099506311300) (lf 3440925) (lf 1153018271562596372) (lf 900799099506311300)) (node (lf 59927477723173) (lf 1008913530995081268) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728707) (lf 6641611578635998052380) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 828747552983023628) (lf 1925315) (lf 1925315))) (node (node (lf 97316510998665) (lf 3244363) (lf 9002839860469435924516) (lf 97316510998665)) (node (lf 35737416605713) (lf 1008923970718318659) (lf 35737416605713) (lf 35737416605713)) (node (lf 12175328511995280900106) (lf 7084360466799689891884) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 62129722662989) (lf 1107975678689460260) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5972893719) (lf 684626310546522128) (lf 8707908134668730171440) (lf 5972893719)) (node (lf 65424633159703) (lf 7527082309176361648144) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 8855446057362144362542) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419314353) (lf 1108016360619688046) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 9463472261) (lf 140204310388927) (lf 8560117989505461846028) (lf 9463472261)) (node (lf 6912598055) (lf 1080953531236483100) (lf 6912598055) (lf 6912598055)) (node (lf 1581245) (lf 8855247886883911794712) (lf 1581245) (lf 1581245)) (node (lf 1810525) (lf 1144024264971288648) (lf 1810525) (lf 1810525))) (node (node (lf 81000834017446539126980612) (lf 3440941) (lf 6789140491931134230550) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 900825489529700416) (lf 103915728511117) (lf 103915728511117)) (node (lf 12027664485213765386246) (lf 8264952078723155656732) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443613413) (lf 882790748645785614) (lf 16443613413) (lf 16443613413))) (node (node (lf 46731190509587) (lf 3178841) (lf 1153049058962374692) (lf 46731190509587)) (node (lf 1080969475564880044) (lf 6346364587667236257808) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 13758980237) (lf 8265006130714777223212) (lf 13758980237) (lf 13758980237)) (node (lf 8855504637150434525356) (lf 828759096714264624) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 119307280507017) (lf 864770297789153296) (lf 8707836081472738623544) (lf 119307280507017)) (node (lf 135801968418967) (lf 864770298930003984) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415315) (lf 8265042163909842763828) (lf 135804250415315) (lf 135804250415315)) (node (lf 7852564533) (lf 1153002877594271752) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1543626759) (lf 1157564758318907584) (lf 8560036925811680657422) (lf 1543626759)) (node (lf 3825524745) (lf 918828892922937388) (lf 3825524745) (lf 3825524745)) (node (lf 8523341871) (lf 9371810764144247308312) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 1144031961552699476) (lf 8523604055) (lf 8523604055))) (node (node (lf 7527046286980976582794) (lf 3506487) (lf 8560262110191096102934) (lf 7527046286980976582794)) (node (lf 91276186993368266130636814) (lf 1144019869408149568) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57730333745223) (lf 8855301932278463594524) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 972862741596012564) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516071190661) (lf 3309923) (lf 7969876236634862157862) (lf 99516071190661)) (node (lf 31339638579237) (lf 7084252365015470014480) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040648847) (lf 1144008871808499756) (lf 16040648847) (lf 16040648847)) (node (lf 16175194287) (lf 1062950677531951160) (lf 16175194287) (lf 16175194287))) (node (node (lf 10478164998020038557708) (lf 1080953530431176720) (lf 9002902928456405270596) (lf 10478164998020038557708)) (node (lf 4362543159) (lf 963849490866536464) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061472918) (lf 7379562420672666271798) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310323415) (lf 8560036922513145774088) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 7305658333200028598407) (lf 3227913) (lf 8707908115977032499214) (lf 7305658333200028598407)) (node (lf 3154485291) (lf 864786790463569966) (lf 3154485291) (lf 3154485291)) (node (lf 141300197728433) (lf 8855401009271242670104) (lf 141300197728433) (lf 141300197728433)) (node (lf 141302345474265) (lf 882790748243132424) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1187857) (lf 3195205) (lf 9076545771971115532324) (lf 1187857)) (node (lf 8781505959783715618958) (lf 1008918477656555596) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107668906183) (lf 1144000075715477532) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110461640) (lf 1071941933532561430) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 100615582834823) (lf 3375481) (lf 8707691961886615994416) (lf 100615582834823)) (node (lf 103916265447573) (lf 8264916043329066860560) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101173905) (lf 8264961095818015064110) (lf 15101173905) (lf 15101173905)) (node (lf 1657386792662138928) (lf 140750776918086) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 532505) (lf 900827138058944536) (lf 1153040265150922822) (lf 532505)) (node (lf 105565532897460) (lf 7526974227183351070744) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288921) (lf 8265105215404137693238) (lf 6510288921) (lf 6510288921)) (node (lf 7852597305) (lf 7305793433487435923464) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1335443) (lf 134156258083004) (lf 1153056753664835592) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 864780749122306076) (lf 1153051262549065832) (lf 88255274414894044026257412)) (node (lf 1400987) (lf 7379481339386699038744) (lf 1400987) (lf 1400987)) (node (lf 12765696389844770111562) (lf 8855401031261475225664) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 1006739467) (lf 3408159) (lf 8560172037099036901396) (lf 1006739467)) (node (lf 90673421184014633310388236) (lf 1144021519816441908) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 46734412128261) (lf 7527055294175667142684) (lf 46734412128261) (lf 46734412128261)) (node (lf 8929278100447367282850) (lf 1044920335097200652) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 792713258540826760) (lf 3457357) (lf 8560172045895129923620) (lf 792713258540826760)) (node (lf 7583834161) (lf 1144031961552699459) (lf 7583834161) (lf 7583834161)) (node (lf 1925323) (lf 7896017206044386557996) (lf 1925323) (lf 1925323)) (node (lf 16175177963) (lf 792724802137096230) (lf 16175177963) (lf 16175177963))) (node (node (lf 3825410069) (lf 734172510832263184) (lf 9076861030542101807152) (lf 3825410069)) (node (lf 93696104703966975552176150) (lf 8855247882485865283600) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974708232082422267924) (lf 7527091336166825705524) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 111830139851395719213236274) (lf 8707493781512778776584) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 10000375941) (lf 1153061708313116862) (lf 1153030365653811212) (lf 10000375941)) (node (lf 819750800901554310) (lf 1144000075715338268) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12684992669) (lf 7527091320773662916632) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 9371954905720602493000) (lf 6241820749) (lf 6241820749))) (node (node (lf 112710479093899) (lf 3408175) (lf 9076545764274534137878) (lf 112710479093899)) (node (lf 6936768500368374268044) (lf 918841539252813888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430052551) (lf 7379517370382741323804) (lf 14430052551) (lf 14430052551)) (node (lf 16443547813) (lf 1044920335231418382) (lf 16443547813) (lf 16443547813))) (node (node (lf 29139004465157) (lf 3440987) (lf 1153056755543883812) (lf 29139004465157)) (node (lf 1080969475564863632) (lf 7084234350616960499728) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 13758931085) (lf 7896107278036934131756) (lf 13758931085) (lf 13758931085)) (node (lf 62129856897071) (lf 1044931880975925296) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 119309428007061) (lf 900827137522073616) (lf 9076843020541638803512) (lf 119309428007061)) (node (lf 7010591510958326464662) (lf 9371810759746200797200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 7896125296833490157620) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706416615604) (lf 6125057697579801018376) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 4764917767) (lf 3219847) (lf 8560081961807954444302) (lf 4764917767)) (node (lf 3288637449) (lf 963864884028997667) (lf 3288637449) (lf 3288637449)) (node (lf 17114341567) (lf 8855337958876459368472) (lf 17114341567) (lf 17114341567)) (node (lf 1843423) (lf 8855446079352376918102) (lf 1843423) (lf 1843423))) (node (node (lf 3154255887) (lf 3440955) (lf 8707908120375079010326) (lf 3154255887)) (node (lf 91277957943850287122137102) (lf 109956800512067) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933166948361) (lf 7896107269240841109532) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 1098963531162615828) (lf 16040911015) (lf 16040911015))) (node (node (lf 810733705035423890) (lf 3309933) (lf 8560262118987189125158) (lf 810733705035423890)) (node (lf 64324987297813) (lf 7895909104260166680592) (lf 64324987297813) (lf 64324987297813)) (node (lf 1974477) (lf 8855446056262632734764) (lf 1974477) (lf 1974477)) (node (lf 17114718439) (lf 972885282054144068) (lf 17114718439) (lf 17114718439))) (node (node (lf 990895282651873428) (lf 1143993478645571600) (lf 9002983993249698086980) (lf 990895282651873428)) (node (lf 4362543157) (lf 8265105194513416765456) (lf 4362543157) (lf 4362543157)) (node (lf 48934106603593) (lf 8855301946572114755638) (lf 48934106603593) (lf 48934106603593)) (node (lf 1144050111280365782) (lf 1153012773199069192) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 4899086345) (lf 3244301) (lf 1153056754067488782) (lf 4899086345)) (node (lf 11745468587) (lf 1008901980485607470) (lf 11745468587) (lf 11745468587)) (node (lf 1153027620231151800) (lf 9372026936926361485336) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843811) (lf 1062934733338279944) (lf 843811) (lf 843811))) (node (node (lf 1140973577) (lf 3342661) (lf 7305703376888051138596) (lf 1140973577)) (node (lf 35737416622125) (lf 1080976073842098252) (lf 35737416622125) (lf 35737416622125)) (node (lf 15638012101) (lf 8855446047466539712540) (lf 15638012101) (lf 15638012101)) (node (lf 131957033582792) (lf 747687708499165220) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 819738705199775878) (lf 3506553) (lf 7305793455477668479024) (lf 819738705199775878)) (node (lf 134702859460757) (lf 6715398548333900709904) (lf 134702859460757) (lf 134702859460757)) (node (lf 16174882961) (lf 8265006131814288850990) (lf 16174882961) (lf 16174882961)) (node (lf 141303419363561) (lf 1098997066737025112) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 794689) (lf 1008895936929988632) (lf 9076861042636729712710) (lf 794689)) (node (lf 105565532881048) (lf 8855139800492854706200) (lf 105565532881048) (lf 105565532881048)) (node (lf 123709622509721) (lf 7527172407557188288576) (lf 123709622509721) (lf 123709622509721)) (node (lf 1693418338862825528) (lf 1153029265873731592) (lf 1693418338862825528) (lf 1693418338862825528)))))))
set_option maxRecDepth 524288 in
private def p42266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a443498022a74b150c25745c58b8a18d29d1c6cd0e8d4e8636684b8a73f01549c0539d8f4a10829cdc78d0df10eee1da83bb084125564c289550d014c269848082a7330df43df531192064c429cbc6af0df14e563838736a7270ebc122538389224e0a9c8c7890df14e3e35986fca71b0a1c2105309a61223da9c5c02d26054e0e0239382a7131b6c3cb86f8a70f1b6c9635385842a09129c1c50309614e0624586d10b4e12ea9bfc1c10135254e003801712a54df615b82a908414dee003801326f30df40b053778fc61f9436e86148b7b1a543b345b98b7a16e431a530389121aa42c884a68baf124c27793028bab175431485d6a6eb1e8435e869ea6e7164c253536f8912017c26985ad26da4dbc0b853058d7a4c129b8c49112a54dbe4488906a6db1b442d684baa6d706dc0328098878f1b8403484cc878b0f1420a83c6a6d300dc086933ca6cf1ac437e488792ea221a9b2c69b0d1e4d8e2e084cc92cb002c003817e91232594448438d8a1e026a1c4c38d081e0e229b0c663097e173a94ac07525294d7e333875310714a8623292a0a6bb13fc35986f6830f1884231883c8307061c0098182a6b7084c0208228a6b3048c0ad5357803202fc92753558a1619f245cc96f11714d4e383876687570eac1d28420a6a307d40fd8c54a69f07d40fd89f0a69b11841df534b824606029a4c683268f1a143b3534583ea07f4613524785ba202492353398bde2fe245ad33911694d0e0918160a683028407a533f8cc618d299ec0a101a91f9e3d087be8fc71f8c34787e6a67707d46095339930e263299bc1f503fa31ea123c6e3048d4b5696a820103de2ffa299c45d0a654ca60fe9328a66b2654472c40b11e62392999c39d2663263c469c97d11a54cbe3e687c91891484e3e59212a65b1b7441687e0a657124435e84b2a65307d40f78bfca64f07f40fa81fb18a54c9616082c90502034a0f0c1cd03c14c8e41a845d0ecd4c860fd81f503de2fca98fc0a101a54b3e0e881cd01a54b3696692cea63b085c1408022a6372cd40f98b48a6333a0c3f58e7aa62f117423d531583aa33e2989c0150d3d4c4636984b9891612e2255c49109554c3e1a48420a61b085436f869ea61704ac2dc858e914b2294984c98510e92406480898310e526264c4898b12454c1e13f82ee924f25f4493530589221414981c03d09614c065de81f116c54bfe3d58634a5fb1a7c3d38634a5f733fc0f78be4a5f31b5437c497b889211b2435c86b12f54bde37792f5861208d48a244a589121292979c98312014bc60f68ca4a5df07cc0fc8beca5db33340fb8bf4a5d7019404a52e983e22cfa973cf0f04923ca2764cec91cda06347354ec9833a064c76452e58daa1bda88ec26122394b8e0ea8bf8a5c306842c98c6e81b71e8c31a40d781ae002406d52df8cca1f6c41e52db88be1984426883d0dba10dc323881d0e0e059230ac66125b514ce13f832505e914b629686150a654b7631c85ed0cd94b6e42692d988be20fa96bd29111414b560fa8bfe890b192c40e4165903620743d086b70d3d057e0af800b02c9120e109803b0d7e0dec117409d890a1034241409b813a001c04d52d380ca026a42fc04709592176002885f10b914de052853701a94b4691f8946a4e30c94938489392fa224a967d18d22ea1fcc8cd52cda59a45cc3f89192a59b1fec3f7917aa597119442052c98d6612aa963c215258d4aae24992aaa58f0eb412252c588c620ea961c79909e61bfa960c2150db6090a95fc6b10df14af61d887e4a5770d4421052b9892613cc36c84cca56f0d241e052b58922084c02480229117261444549639306258a959c5470a97152c2e386349d873b0c31a52b18d82012425748fd928a23f2957c79906794ab63d087e4a557170427884cc91570494210486990d222aa053c1d1014d0b8e17182e1084124e64b28938a553153c2a682f4a54f1b8c12252a5842a091a951c12302fd226e324889aa51b073494652a18cce1d9441f529f842a1b94123529d886a120294dc8f910ff25d443f5299886e1202945c1cd2515233647d888d92ca2232438c87111994a5e4c288f6a52b1b94122492f931624ba949c987116924d64a88934a52321ac499528f926a254446b5283839a4a0a946c64d251710d40f052898c961512943c43324d148e63269238a50b231c4be8896a507193c22181e0a50308d416f527f8dde0874881527d92da1dd293dc9891316230a93cc27f05e149de36b86f68e031a0c3f046ff8dfe1a0c38052758eee25b64c4898b12cd21b6436896ca4e707bc5e55271886611ea937c3f5247949b620d82f8a4d7085c10c8420a4d309fc1625255a4aa2f2418b8d42a4cf110439a881ea4cb1bbc3bb4895930e2252931c8eb118b261c4625261892a125c31a525f8bc2161c2ce525d8b0e16ca92dc36b24ad49661a4925784fe10e4210525586320c8c5b75253887605540ef525183f62f22927c1e103ba10ec0b0524d86860e724a9c6bd096123c643888f090b7216c4a98680a48f491c414524b82ee0722924c2dd248f2644460c96f118149164b388bd931622f2921c123004549064c988a392a2228a91fc98b131148f6218847aa47726244c588e8a4730734067889b887e0782437c86f113548de34a86850886193c0ef881f02aa1efa0efc1cd03bd48d6387841f0c69) (q (ReplayFast.packedGroup 6 0x45b416482e50d0608fc116822f06920ac4153842108b6159419e546b8a1a51a20a5c14b11f551a608880630136025c012803b007200dc89c90b1208e1ab4a34946b238a51b6132824b243a4eac8b6546b83824b4c90790e70b26051c46684a6a8d3018c0888097007644e404d9469243a4eac8b6824b238a0704907946189a25182a34c26509ba47140e0920e829722340ea814aa6d300f42838096894700cc2c984a3094e148c3569369056644e2a33c2e501e9517e05080370222018ca2f809322720acc9ad80d501a251960aa843b28c719340ef545f80c60444127945ea8c3153c8ff545fa2da0b949a0545da41e093c12c945ba272471424194598fea48aaa2bc86328ab23441ce52db8dca03bc12142ed85da4b6a9f3c05f27cd514e1f9847aa8a31084a27c2af289b1c2ca2053b580b64e8416893b4a8970d241c154498dc6090aa23c2870d3d5116889880f222d1fc63f890faa8871c34a20c0a3051150fe3fd90faa87b1fd4884529b8d4a027c0188295016e4a6c252543b8daa1abc3bdc77b0df150e635892f8a86f1e0c97c543585960ce2a19c6d7272d50c623184208f0f11e43c3833ca85f11e419f542d88ba11faa15c5f70bce2d1aa14c6a9094d509e36b86fca84b07cc0ff8b591766508e21a81dea84300cc981541f806e025aa0ec77f0ded506e36b93caa8332ebc0b78be0a6eb4dd488890ed04aa43eaa0bc06726d950563cb86fea82701a44be540b8d664ee228ec51d014d501e7858634800b224400253f183ca42da9eec1b501314ec635c84aea75b02e4011539b90aa02729bcc64903b94dd69ba825904d643aa9bad10304a243c29b6c2e725b71b7c12147f18fe2442a0a2c145249f2234002498b98a607c45fe498783de33824c2c6af0ded260e37284cc92fb1b64266497583224ec24b9c1cd249d25be36e93f0828f06840a3495b8922504a4acc0372815255e0df937892a31b549ee494f8eda4eb24a2c6af2735250e24893749283122c9b6493fa5b6185210fc20b043d128624484a08947122425144a9891212a225dc48b0975209640488249057202441548279012209a411c809104512f624584bc9053202441448f389ba501a46cc8f311b12276479889c91c72544471492b92a2253a490c9511255239e4a8892090cf239c433487991ce21e2432c94510c924264a2890891032514440491f92de247a489c96f122522c64b788b0922325f448848c792fa231a457c97d115d23864c388e090c7261c431491b930e246a382c98b0e09245e4c58916919f262c467451792ea145a43ec98510f921664c188588f3f25cc3cf470592b61c12340c9590d0124f64ab86808c3f24fc30f493b9282187a48bc93b0c3d238e4a1861e91c324f430f4517922e145a205c8e30815237e46f840a91bb2384205486391ba102a002c86300092186430800490b32164002486590ca0012433c86700094e8602d93a0a6f706fc9bd536580e64d921c6c1c107194e7e26c939ea617125c985485f8922217a938c45d24e14b2624892c8a58f01c496352ab80e64aaa44dc1cd113504be0e7812e8513085c1444243842a090a120c2150481076e0e681da83bb07340ee41e3839a078a118c213046108be109822e8457084c115422d842608b211fc215047d12b624884ac8967124425944cd892613321a9c21906a5163e24b858e8453084c11444af892212ba953c071254d4f8633393e08b9b1b842e6538780e24e1a9d5c06d27554b7e23192dea53f01d494f52b189224ac2933c64b24cd504e29f84aea823106c20b83c0a81f2d943e58b54a81b008c3488242a817045c04952d3836a4b4aa04c37308410b26033821505ca090a161c2c308220b222ebc6bd0bad4dce26e9372a80f00cc9b943c789f2124c2df83c6a74b1ae49d2525988c24962a02c0672725500e1d18420816b075405a53eb8dba4faa953c215077a4a9aa00c85d12054ffe31785d8a7fb198c2e953fb859603929fcc3ad00e24a8a9fbc215075e1b8c1204245842a091412183a305c54d5e3269356a72708549c953f5929224964c38924a6e712243519372a7cf122c9f353f3824e18d29f8c5bd0fbd4fbe2cb84a78912129a9f6c43d08414fae41687de848f01c410a83bd048d4f8e10a93e2a7d303c401153e78b5212ea94ac215075e4a529f2c5af1267187c499897d127d4f8e1d69294a7271b8c9c953e18eca4b2a9ebc121032205c22e5c1bb27ad17162e585c4a6c701cc9b145cd892601cc2e684cc8007000c07253df899e4d9a9eec7830df54f6e28c8634a7b30394441c98311054eb614a86a50a4e4eb29ebc03901314e0e35993828963124402184b0a7ab03bc04d53d3899e1bf246dc98b11b6102a9e8c45f109612029e7c1210322164c0198148a79b1a3437c53cb8f421f7a9e4c44303bd4f1e9da93a0a7874f0c04153c58d5e1c1c3bd8736a78721e4473890b096f122c25b53c1842a4a529dfc1af01314ef601c8092a7771dfc97c4147806204842c981d5028d4ee624884b0a76f12e49dac0e5110e24129d9c6b126231b5c37c474d8df21a7c143874d05e923de47b898500c24c429c7c507271d4ec601985930242129c0b888f5111f260c44753af876206129d2c49100864e921bbc37706da10829d6c7030e394d8e36c849309ee4d8a9d5c2e525814ea62c685d2a74f) (ReplayFast.packedGroup 6 0x222e027888a8063001480d8031227209348b6825f233e099c90e8263238a4eac83d938728bd00c6002901b19be4714018916d04b6094c4804cdf800a406c134826f1203467c90e82b326b100c6002901b1f2600c48cf826d243a1ad436d86f90aca1bf2018c031056608b49ad86830d0a0dac12282e30022090414483a70841222e9d082bb9202020a018c3750575001600290e70062337c8e281c10a16026c089888a800b00c42858031000a467c9b5803b26e644e2961c1b725d5337e002919f19be097489c4cdf99be00148cf8f9328b209448b64cdfa43a0014135919e92b7249c30f45078d7e08ba018cf93241e256c89c803b006201a4283921d19be45b49e092c30dca090c92c9302a587141c90e895b227200ec90792e3045d337e283945d2439141e018895b22721ad427d86d90df90bae0ba812e80634b0c01891ff12b644e4175920f0a0e13448f685612561141e7c9895b227251648b6803b0d6a08bc01882eb000a467ca30907b00c6043404c945b208e141c21c803123fe256c89c920f06f206d485881db21ce17540ea85a919bd51867c9895b227251648b6803b006200148cf81e504a2439c8e293dd80ca4f72a2cc03b00ce23da9acc6b50459141e4ad91390076483c11686b50d7e516490e4031a3fe256c89c803b05d6483c26780910a0e044c08c850d20f6411c90e809f00624c0e11692e38d7e5162018c6c723da411c018895b227200ec17580f7241e0a2c971822f0d7e48ac98188f511f24bcc43f93e70166439c0e981d526b242c2971d04723da256c89c920f000a10e4a30848306f248ac85881db0b2e4b8aa30d19f04d64712a2dc25123894b8e0d092e28a0f141c961d2c32439256e1758113000a467c445937321cd0bae4ad82eaa843164c253540180ca024a4adc065000a467c7c99373227200eca0091c504d609444ad537384c2092412e921d22da4e1c8e242bb857608a2961d2c3241d0bae873888b26e6411c01b90e7241e00148cf8063012e024c26782eb22da0174a2d91ff0b521b4c25d8903252e09448e281bb216209249619139243a120c283922b284247b2a2dc005233e13ec12a921c85d7018c9b99047006e025ca2d806305da48a49b99047006e025c26780a121ce483c0028f9300be16a436684bb12064a5c961921d0a0e23dc36d91ed2272090c3568035094a0bac29180d5263e10fc160541d8daa50729b9d20f28be41ec9b98063015200148cf8097007a00ec8f6913905860a44a30810916dd516e27a91fea6e7483c286921d258700148cf826b04c2516a4add21d22da23de36d86b50d434e14121822f24b208b2251c6c1045d0516219847b00b3105c162400580b245b40338005023a128c8f68145241e1374268921d028f4b0c8ff4145828e41ec00284cf00b245b4033811d012e00dc823809f007644e410584a323da122404d818b004a23dc858937f036e4714873835b03aa015c0908144800b051c83d811d000a483c285895a800b01648b68067023a128c8f688f7216251ac823802f028e41eca0b9229000a47fc9d08903252e164c9b984a7243a1a8436d946f8a1a1e6437d546b828e41ec02c916d282e48a400291ff2742240c94b806711ee42c401b8117012e14342858501243a483c47991eca8d31b04116400580b245b4033814720f64f040029047006e045c04b84f909f6483c90e87fb238a0eb4a2f400580b245b49e0838f00ce23dc858814720f6027c017811d09ea260c04b809b0b4a00f401d818b02f647b489c90e70912082c02b8121000a05c202cc11d00b1223601e84ac80b3016490e850d11194b4e159822c911b2234032809725a600ec8e2824b2271223644690e680b30164a2e49758242027c0178974a80301940da809292eb122ca0093e680b3142c02c88f7216251a408b946b238a07044ba921d28de0634873936b0076093c89c546fa162411c0ea8bf5049e076c89c843f087651b601d8228a8d725d412c921ca8d3051c83d895b813606dca2f405980b2256c89c4059899e01640a3907b00764daca2fc1e521cd256e267811d00b24dfc12591c480b30474267920f00b2487426b84dd23fe47b4034803d012d0166907811d099e051c83d8059041a23dc858879912b647b4268859323fe01a436c80970df600ec01b86b12272411c915835f013e00cc87392d3071203ec5cc403380661224090924f279d256e3cc811d099e051c83d8059041a23dc858803d0d664da44ad86fb00d2019482386c323fe439c04f802f091604842d48867121612f24bad415245d23de01c888d21ce01940d7811d012522360a3888b83ca41ea0a3c0630222051c8f684a3807a140404b41478222018ca3484cf28da47144ba916d11ee024c0dd81c1036a42c490790e70946240c44588fb111a051c823945f243a13ec8ff86d327cd222ea3691c500c6044447b8093037642c40e0920f11e651ac90e44a3a8da4714031811111ee024c0da90e70382483c0dd90b128d2133c94b888b0946051c82348f792ea45b4a3484cf004a00ec01c913921621ab4127921d0a1e13ec90791ff0b2623dc2534975a8da4714a3484cf0222018c9d582c905ca4874372823f0d4647fc1c783ad21ce25d4049800901e925d602f848903760704858920f0b5225d2a36d4690222018c7c9946d227200eca35921d04b2))) (q (ReplayFast.packedGroup 6 0x52d6429881ca96749f441454af83ea07b45ac81f9178e062c97681f71766197ca5754b190a61202a57d4a1179619240ef889b007e214c33e8481013a116c5d28169103a206c39989572732048c3d090e98f9643a2a56c1fb03ee2d02976c433087e4bb40f881ed189552ae0f981f11c0952a61a1823511ba230416c549990121f3c1a19498a94f10dca4b54a581b61efaa51c0a90585528622f884d0901527e3e59230a93b2004a4dc86b131d526699a882aa92f0caca4ac45d0901524e22e82f4a9231924a11548f8f9e209aa46c45329171f2c41354898686236aa43c42b0c7e02c4a42c14303ad45468a894838db60902a40c935132551fe35f822aa8fb21ac403547ba0e2079486b5479818a078291ec45b07de48f2a3bc045045151d635a822aa8e7192494554718c920782a35c45b07e611faa30c46128060be2a2fc03b0459504e27d9412a8bb048c0d9803f02c1076601f8163039a076431a524380d6490a9f6c7bf06924fb2a2dc9230b4150de0928352a55f4abc21054298cc220f29f7c59728510bb603682eca7b3236c4618364a43b1a543df516d91b622cc150501b8052137ca104783808208b2018c47308410016002901b0f0645b4018825b243944e694785b28063001480d878322da00c41269138a33f1e049ae44f789ee1bfa018c0310d6a4f64a1b919ea7b3001480d878304a645b2917c04521611e0e9ec921d245e001480d8783233e00c49f7825f227151663d28352a7df1ad497c53d9800a406c3c1826d233d4dce360804909654b8e22d926ea45f1e0c8cf803125c648743bf922ea5c70014136901aa38b0d4c343822e8f0f0a24210478380621b7c002901b1f260b9c12182410022001c3c38783243a09bc13391c522720e9c1d1945908420a9c957c70d05111e1e01882e70dbe0904002901b25c61a143b3866708c620f4957921d0d6a44e413191c50f0e4dc62b386fea55f00c417386df0486001c120800520363e4c1378267238a44e41d1847928b24abc19b52e380620b9c36f8243000e0904002901b1f264dc490e826f04ce471489c83a707464b8a9b8d2f900614dae34a86850f7d0ade17282b6a6c713f49dc52b9808a0e04283522986f608ba907c6c100924ee28ffc5470b7716ec2da863489631acc27f84b0a1cf011c9b850b18d6a41ee1bc822ea08f1ac437b490189fe1bea28dc51b0e1d23de36c86fa8d9f0d241e142b7822a0ce20ccc4cf0dfd051e28186fc806348a4002901b1f2600c40038147243a23dc0cc9047008244e4126825f04c645b48cf91c50db6091423a82b702361e6419f43a98db61ad437e4199828e48740128007000a406c0cc919f04a609a412f810722da471489c86db270e011435a938521ce42c41c78051031e04840418873111e05c42d292b923fe16a490785090df906660a3921d004a001c002901b033245b41269139008a42c483d819922da0ea48ff86cf000a406c029879923da483c0d18900a3db142437f507b800a041480d43a9800a406c1d480f920f50ea68f680052036014c1d48082a4571b6427b86fca3db001480d818f0346439c9b1920e875321cc44183a920f7153c83d43a9800a406c029809f05aa03920ccc00520364eac960907b0596013c04f80f9278e47fc0cc808327b221ca0ccc00520360ea4002901b270e4d8c8e281ab241d051e01280070012001480d825b04de09b4133916d238a467c89c8049008a01048f690b1208e13840a391ff00aa066487383ad047e0b2c172907b013e03e49e34199800a406c0c78cdf20f60b9408a80f4828f1a8c002901b09c2099c89c826d233e09bc8e2825b22da3e4c9b593e30dca41ec8738245009e03e40c782b106ea020c11588750d7e4a5c9f7922a806348a4002901b1f2600c48238199028e44e447b921d04b609bc13684db22da47148cf945b23fd23de0a391390d6a133c002901b11ee467c129916d25d71b6c37e48f7899e0ba63cc86fe828f001480d8267049a097c90e916d233e1b6c0a38005203613548f6879926b90666002901b05d24bac90e819922720934131916d238a4e1c1d4c19321cd0666002901b1f261ad4117822d0872066487388f722da095c12991c5233e0a9c1d448f780e223da1d4c19921ce062c7c9836b084211bc1d483fc8333001480d8199031e47141bc90b0a5d7001480d82e900f6062c0138f9304b609bc136826722da47148cf913925d6004c03a807100da47fc873907b031e027c9d090b112060de443e822902b60a2c0e980b2a5d751641228683045e08b41b582a705c610841d3823e85d3001480d80271f264bac8ff82e920f6013c07c808310e6220c9b9921d04b609bc136826722da47148cf913928b701d4372824528b30ac41ba8228a6e7001480d80f9013e013c9b99139049a45b403a93fb25814dce36c800520363e4c35a84f30df61e648cf825322da01d447b42e9a6d60ba490e536b80de001480d825b04da45b48cf82e526071b9412152eb800a406c7c98cdf20f60ba490e825b04de09b4133916d238a467c89c806d05ca08fc12183a3074e1a0c971c22f045a0dd4957c2a708410ba6002901b1f264b8c8cf8115275645b412682572272471435a822f045a0ac4153836b08420ba423792aea5c7001480d8f9304a6097c8b6913900da23da66fc02701f2222a480c2bb0971) (q (ReplayFast.packedGroup 6 0x14dca52555581524a0aaa9c7b92aa3109caa288eb08da101c20282a12a9f0d94aa6c8c7116d551694988c52a89552e204828d06c55526098859aaa8f161c2f085b2aa8b0a842048364aa871adc9ca54f788da23a491f94f6aa8321c44c040e98a4203a2a9fc30d22f91ca611d934c8e431ca4390869eaa7b195ca7b553b889a209aa9cc3df12f554de428809ca8a7116ca29553592ee2012a99c27f01de0bbaa98c3bf078205ec4b7552f871e08d41ed914d2a1a46eaa8ec60f0ba5545ea4085b2aa1f1bbca835505925625faa7cc6ef0ef152f691f92ed8ca6523271dc33127a126ee9768e3b1376312ca5e950f087e19240ef81551b4a04c455b8abb2a3248e46ff8e010c7e53e4a8b95151c12116432d951d2a0a380ca96c5872a55541670394cb0f821bbc1f29504aa5717843e4859d1312209aa8bc43f0c92077c09892391bfe380431f85db0bfe545c70189230b0e54742ce55178bfe380c32c8abb156e48fc49795171bae5404704845929ed540632384410cc22114231881d107a20fc3929500aa531104a7c55218dde1dca928c0c324a1544e13f832701de1d9423282f4aa170f7c18f846caa070fa423654d98e8220a2928c0bb004503a607480a6937726ec71d81fb03e2542c5ac49bf8d724ee24ddc1fb29b253d4a569521087e19245e187b9137626fca89844b084a0f7ca5694f92a064942a93c3652a4b21c449654d983f607fc0f894d8aa47196ca465521887e53d432481df02aa2e52a8fc39d2662209aa8ec1df1c0205543dc8da4aa371bbc40255198c92544aa8bc5db0bfe380c700865902de1f3492e55158cc2211433e54bd888252f4a5555139136077c01f80bd029a008aa88c1bf0cf952f670281fd297a2ecaa87d4ab199a07bc2b58bb29143234c45054f98c8e53e2a86c6df0481542e2b594aaaa13196ca83c7cb2a0b209ca4d87feaa070c7c377846d11da21ac40387ff0bc21f04a658bc4a9eb10fca7a55018dba0592a7fc59d124324844bf54fd849a4512a7dc0eb05dd227644e892ca9f3213ca6354f78f92209aa7ac64928f152aea558ccd03fe3382a6cd4d92505419e55d81ff15d138ee2198e3b065e419ca79c45f108e120266ec5ef19b949d60629274a9a70c24a6954f18732079416b527583b60b1415f81532991419e71d927520cd535615f94c98d7608ba833c32f20ce38fc0f994e719c9419e219864710a62074a74872d1b1a390437f86ef0612467271dd27520ce10cca64864710a6207440d946b29d21cb4a6a85ff29de2f2c9398ded1b1a390471d87e319ca0c3c0b787cd03be4a040d990c6a9df185422f8661107a1b7495654db8dde0c843bc54c9930e5324a6bc45f0866211c9408480a99338fc0fe8bca930f261c0fe81f316b1261e4c38bc6a5034a0c32782b9103949d6a648769250253cc21994db25025324938927508f6116ca7894ef0ed2535a93ac65b08b20bec19794f524ea2e0aa7ac65b08b207f46c492758dde1d0493a8828a9b753243b4928129b653ce07b81ef03fa3384a76d2390b05536e83383f3250210cca78906707ea0f2ca64928129b553a621983252929536e32d8459086653b41a186ef0f96537441394ef131e0c9413f845d11a621ac1cd87ff04661ee417780ef17855326940865b08b2419c21994c929d251aca6d8481013a11741e583f529e253b4a6e94ef9b1207cca7754ed9b6e07cca7654f1974a52f4a7154ef970652f464e54ed995e52f45ca54eb918e0da2a74d067250253244288bc91c7a07cc67194e7818a4a0aa72c7b91001538e6f481f3197d538611a839aa9b333840628bc6a99310cc0fe8e3d0662214432d845928d6120404e8de908ba0f2c1fa8d8929ba36da940c65b08b2419c21994c910a651ac94094d903de338c65f8331273612041e583f508ba32bc64e94dd86861f2c11a839b11a6263ca4654db86620cbc5e454d98866191c40e872d0ad62f22a6ac647297d4a06219906710a651aca64865b08b253640f78cbf0f96209c4c888c129aa027493882fb193a1d0494054d5886651ac0f78cbf0ed20f2c1fa8caf0dfe0d0c377832129aa46741928c9ca9b310cc833885328d6196c22c843329b2263c43594db0796191c40d87af0ad65372a6fc65d0bfe19f2a6ecba5297e1f2c2ed8800a9b71da404e832f0dfe2e9437783db2381536641488270e821f2c6b994971749535e37f86ef06120f6c8ba54d58cb611643a08309046a20a44c7899111a623041cc81e505bd532642994c8a9a71bbc8cc54d18dde1ffaa67c06d00454a0606f9280a99b1d04a5954cb8bfe132c0bc85d4a993419ca50d4a10c9210cc0ef94c5813a06fca5f54a18c9210cca509472a97f197c33e54b787ca1ee437791bca0cf10cc9769067065e2d040f781fd17ea3174a5b9472a9430ae4a5a5067a5da10cc8338c5d03fa07cca5f8b40a0cf4bb4a62906717ea07bc2b58b40a0cf10cc62f9473018a214c5a094a118c2120422e8c1f0e82037c18790670aa64692a62d2ed298a2d040fe856918b9531621992ed298a215432394c78e5a2072a62c43318ba07cca5fd4bd17e952be495866ca5db062c0f681f925da52fca5754c381920b12a5fc56b297d5306429809ca97f3384a5ec64f28f152ee43594b98dde201aa57c18b25da07e40f681f703ea2d645e38bb3113652bca5bc2b90c92) (ReplayFast.packedGroup 6 0x8fa62dc56b18b5542618182770e3602c415052238dde488aa5cc30304ee1d0486fc23505b141de86f81e520ed38de3a08de29c5305ec1e14de388b2196c4144d858cc219f262dc43718b535a637783152339316e62d8d412b4655a469e8d3b0c7e17bcab0894d129621b44358d692b56342437783090eee1d046ce8d449ad30f2c1fa8d190f7252e262dcc5b0e221c6c6b483cb07e638a4a7184511b0a19540f98cdb0dde192c242881f108e1ebca8395a09b0b1144715864b090a1bbc40f88470f5e542471f4d6998b61c6c6b485611c5535a6ad58c5b0e361c4432a8d69039a55a46c2845504ee193c9418d9d246e077c05c8e2f0512055440487411b6620a4215958d131a218c6f1834108b610826b4c1f30ac2336a62dcd691c6e56acabb8c5b0caa56d4ad484552b3156d632a95ab2ad2361422a83031b3a53347174c5b98b63382abbd5ab03a607cc21795a92aee367471f557784ee0c0c22a865b0e8220a44c6899125262304abb5575aaea0b6271bcd6907ea38a46c395b503e638ac3b486ff1c6d38a61f983f5079655a47148e2b1b66378c3dc85ef08561bbc10e834306c656e6aa08806ab6b1da437f8cdb1c6e361aad8c8c706c538de10e83150dde56c423c91971c6e49faad8d21f226e38de398822a9ad335a471b95b107ea0fcc6c394e308561144ada8ce10dde0c5410e877912ce25a491f92932ac60a74ad08277108e525cad455b583e638caad8d5ab2b5256c40f9842f016256d4aad55b1ab5656a422a95b119c138de31f95bb1b0e1ee471b8ce12ac2252494988c52b7a56acadc95a8ab7b10ac1e5957e9c6f1ee4a4381431c6e225aaddc3f52abe56a418182772b72338421780b1054256d6459923f08aa3674ada8e3eab731154ad8c6552b33566cad08d9d88be211c23f4d87995e07cc6db4d699b0e193c94181df015204c40aa8db51b6e18fcab08947129248fc48d89250a5e186caae87af1036211c6dd959908b2558c6b48d9d2adf0fccad555618caa55ba6c3cd87250538de46395b29b0f02a40608d87026255826c3c42b2b62361c22a83032ab622dc45d9293118e24ac4b495b71c66195431d866d2b361dd42f38e370e7238c4423866525b156de3dc95b2ab6b196ca6c55b3885608741f28368ab630d543b4832b0dfe08a493f4d879b12361c32a863b0bde1ee433689492b5f246c492852f0c365572ad6c3152b11029e29080a6ab571174195847aab5336240f98c9cab4f05540ed55a58d7608b2ad1cd4103e63222ad0cce503e638faaccc4551b6e36ec32a959aaabf1174aaf545790a6206c90ec81d18171adc90e873697eb192421a88532b1d2d065fa89bb28ae2d040fa81f9181651cc21a864903be0734acc95a110a6150440e55a1807e1da499e80d5014a214c40d881d297e1adc33787370c161c1cacfc5bb0ab156665fa89bb28ae2d040fa81f90ad6302a2dec68f0b79302e605864f1a822f1cab48e2b0e36196c22c8435039a078405c9599292e566c6c455998152350432d84592b3e0fb4ad0840906821004acc8de90f96209c4c69293062a0a82accc45b2b3248f2ad0d5a11bd2116c91e83492b33566421055a18cb611643e581692a3d567e32d8459101236dc1f3959f1bd21f2c0b483432a3d567e6a08db7085602a422d959f05f60cacacc8d8908420d0413b916cab3f36dc6a087690dfe4d6c93fc31524fd56663b4832b08f21bfc14486ef0e1646e2ac6c8090f960d0c99a8826aa8708ec1fd4c5baad238aa605c435039a302c324947303be00fc2b58bcb08be2134330867d107a14dc31a85b718b3049c617c7a70b1d302e5e395690ed238fc21a864f108e206c40e95432b192d06acc8c5d03fa302c5a04c1f8bde316a605d56918b2302c38d84352506307c630845f108e046c2404c1f8caa302c22c83151816566c60f845d065611ec1e580a90ed252cc39c80ef05ea0bdc13a82332b3e30f4617923d0dfe4d6c3779102ab3f558c3e5959d931a263c94988d3054210041cd559b86065332accc435039a1da4324947303be00fc429881b103a1adc2a087370ad61c1c38494bf267a197c2ac85bb0c15560e3d49436985f48f410e8c2e97eb2fd42b59582ab2f10c423f55959002526c413524182de20ac92081eaa8af26eca2b95950ad2317aacac9bb28ae07d42b585691791564e10e8368a8af564c5fa8e3d18ba35040fa8bc7086a0cd49e88e3f08b22024428864f1036525c04e848103be36241e5837d08b609dc6db8de908561f2c0b4834328ad564e33481fd03f22fd45a08c0b18be10d419a93d118c2202422c88510c9e206ca4b809d0902077c60f837d08b609dc6178c3d0856558c1a19334ab23236c459829cab1f1c4440e558d9c7e562e33392d8ab1310ac1a183cf043a0d84aa682a4ab0f1aec115558584ee53c25fad58517ea07cc62e558583da07e46705583ab0607d40f68b58ab072fd40f78b40a9e308d446ec45111be237446988c129e1560629786190cd955fe18a821d053a55f62048362aaf71d04412557986860f4c1b1557790da0b6414e9575849e1dcaab9c8bb10de075aab8c6392adf17bc336556da22255ae11586bf0d76207aab4c0c72519559e22e832d09015596152954d06d1558e329948aaac3193c0ef555f865649baaaec5ef0b39556e13b830305415566221881caaaf)))) (q (q (ReplayFast.packedGroup 6 0x196c22c8bb31a5e073431a8585178a19ec427952b1c0e380c38d831b29661ce42ac85c72b692f1632481cd0c6a4f240a684430cfa206c2ff80db0b1d2f066d98649039a198422192832792211440e881b02a61adcaab4ba590922b963aa8dec91cb1dbc4728c5a95c31f6c71448e591ca07ec6d98649137615ac5ca8b6f17960f842ae856924aa2f0422192832792211440d80a9026229463d7955091cb196c0fd844b296a538c47285e10f925392472cae113762d0422581fb0cb652d4a7187b90c922b94413898d132a23144728a5114a62dbc69f9283279202e40608119029a008c576c17903912396a5a842507c223c423688090c920c6417f954b2b1a23941a08ba50cba19f4576884f24a92bb6324858125064f245768aeb1bd6362c05c80c1029a05ec3948022974b2e945e24ae595c22d040fd87c10f962b942b58bc4974b160471c4ae595ca15ac5d24ae582f6071c0e483c502a6019c2b5809695c3538c4dd844b03f6196ca5a85db0bfe53943e087c90f96379c69f81fb0bfe2f141f08db30c922d044dd8ae115ca4a0c9e48153029a06cc05c83c5004601b4114821d27e34fc482754e5904e526ca1254e383f615ac5e154b59b6615ac5ca542587c25392939c3e919b548ee3e495469bdb119441f4db38c92494a5a0c76f1682191c9298c5a96831dbc4dd8b409b1b031c9414cdb8cb2112ca7b4b418ad236340f88ded1b662d046448ce30aee1c6c66d4db38e2207ec225864708864f2440f855d02621ebc6d9923b0ad649526d9cd191b721c6c6d9523b8796109423688eb118a56cc2b58b6e97832f2438d8bc09bdb36340fd8647079615ac5a09255172a2dbc94193c901522f0c09895529bd302a4ac44d878886361c9414d8d9b4a191c62d844303be054c0df8e010ad2381c22192830aba37fc32395151c12196c22c87b903be04c405481cd1a5e10ac1e5856b17660c6c99e80d50e36028ca59959b2a8a1ce46bc898d28c2209c3e58dd69b0f15042424c5b8ad62d02496c7b90bc2161c2ce8871925a21c4ad94b5988da48ec4134b41968233340fd8b58968307bc0f88bb28edf10dc3b7498788be2134acc476f93762d043b78c5b0ad6261a692c8cf1185316e62d876f1a4a49cc6714d25968226ec3b78569130d342632394b498b726ec5a0876f130e19240ef8c5b1a1206fc23c94be9a132d044dd876f130e19240ef8c5b07e60f2c0aa81312a2215a46a18e351c8236e46f5880908b2196c21587b92b661f2c1a188c3118e237c91f88cf04ea09dc415839b1b161ce4119845d05e1316ea60864903be0554098947301520bec2b48d431c6a36e421587b9043a56cc46488b92b1e52d24c3cd2518b60bec4c384351b1a38f47198335065a2f1c6c48d0904ee193c0ef813102aa361c6db4d8d85f607f46c68335086a193c941885103be02a4a3595c1026205545d287112b7d363621a82fb179238d41958d8b04ee193c94181df015204c40aa8db91b0f10ac10e87b92b66553414d4987930e0cd471e81f319c535ce371824098b710dca79843728a6349462d8e3d1bd639040f9845107b61f2c67195630c9e263c71a81df10d617bc0aa88010f7236e262dc43728a6214404e956709020fd42228d731b0e5684ad494e30856196c62d4d7390a202741fa84372ace514c327928303be206cae080a926b604c40df81bb0e221c9c3df87a11bd235cc6c68dbb1bca37b26f4cdb71b1237a46f2c2fd2b1135cea128d731bca17bc17e9194a84b1f2c89f901f04be46a2692cd431a82568c0fe843516de34f419a85ef27a2514c6a28d2508b20f6cab187cb131e21ac40087af0c9e214440d527383de2f2262dc2772b191dbe5a089bb18b61dbc4c3843524e607f4327928303be05546db8d4126b65092ae4c45d0671563e38882a4a84b08743b486ff07ca1bbcae49136a4e7261c21a8769178e2dbc3279283284a05545ca92732b1e4d6c37f95cb843a0f9437795c9a4fe11e488854ef86821082939c987178e193ca128155172a04c494180a917862e0c45b88c72b6d2e0e21583151705342605480af251a38aa3b7cb410ede339642684370c8e206ca8a95c50bfe53ba3b7c9bb1682316c3b7927319ca10d4324947303be05543b48d088edf2d04ae2876eab8f00e404b55c5886e214ca35476f93762d0462d87690ede2e940f78cbf086a1924a3981df02aa3422ae1c2770e8256f606f955b05ba22f44594d0990a6570cae04b83843a0a923b7c64710a610dc40d87af2b7a1d0432d845913762d0462d8d090f96209c4c6898f2526231443595c50cbe19f42ed85ff0aba1ff4ae387e301ae1dbcacc9049170611740558c9cab8f10dc3b4855d28ad571642995c1086e1da4a3981df02aa570e2a09456ab7b26ec5a08c5b2b79570621b881cab7b342418a8bf59bc62644436926497072e0cade8b59086a1924a3981df01522fd409881552b7f56245ca55bd88ba10bc21b864710a6207440d847f2b321c443d783cb2afe2e52addc65d2a1f17fc920c8530c8e19f2684cb6f03de322421a864903be34f40aa8d192a22351422c865b10a651aca878d2508ba342406f87412482537c69f52418cb611643e79240ab6b025c0e4550fa8d611fc69283cb0f72543aa88c649086a077c22f884d0cc2544423f4c5b968226ec62d559988620fd423f557780da) (q (ReplayFast.packedGroup 6 0x3d7c2e985ab191e35240568b748953107c20c89a7052600eca7986270c6600f42a280390eda1c0c17882cb004a104c162862d0c6212a4747894f12ba258c3a386cd2552501a254c76d08261074130825d0952149c74f8e8b0a1a1b6c9b386c39d4a0e2c2cb835f1a3912a63528703039a322c38e895d12be25844b188fd10d21d1c254821f0d861b2c0a193851da20ebc7704a578c6607343138ea31d020a5401e80390a8a3d9c76e852714ad4eee20f8419255239e27b6cf6d009200f47374f6d9cee00ec7844ea9875a2592505c54f1eb5269e4d38a0b1d523db2960cf0909aa3c2a7b6ce6f296a09b412186db1e1d3aa650589a7296a097c13082430db639f2529c1d5169d282e4d38a0b1d1e09841248e9f25823a4a522c1d11ed9282e3138633052600f42a28413083e0b144d38a5329e600f43b68a0b148a3c22505c03d04c2092450585271ec24b047914a0b8eda282a529cf1304c209245294a6b839a295a4d3c2930826107c1628633039e073431381d1256a01142a289a71ece3a8c76e8527052a295e0ea8c8a94a73cb49608f84934f189c31981d1039e4ad42a282930076104c20f82c5134e399c1298e9304861b6c1368e9e934f1db414a89a7148b149c505cd0b1a9a0c1c2b68b70934f39dc1298f2304861b6c1368f608ee316fc1e142938826107c16294e30ee2104c20f82c5039e10640e893bb052653cc52b8a4505ea0bc410a80232a22269c751876d14d6294c74f87951d51269e0e68a0b015a149c4d3954b0b0207cc5325511a9e607345058ea11e2202b44d381131d87097c73f4a45a9e6073c0e88a452a223b0c7c782cf1e56503610a940c9d87291452b85272a5618cc0e7862d03a23b0c10a802309261562a95c1cf03a203d42b685672a96008c3458a67095e54aaaa5c49114d654ae3b68f66aa2329140e781d11d423a8c3b682cf05a23a4c744821501ea008c2b68a6aa9e75444a798ea085274eec3b88413083e0b1431981cf0832189c0e885450922008c10a82f112023b0c522951105263a82a88c291052a3c42761cec305a20b347964ec38c6618b431386311d620b3c761490183a224029ddc7710826107c1628633039e106431381d11e823a547a18f032a220a642a28491004608541788f1d148a0b5475989018ac203d23b8c413083e0b1431981cf0c4e07443b88f411d2a4eec78195110a8a124401182151e3a1a4c345824f1e7e1e0448055119e060a640e781d114ae149c79c8491004608543458f1d095e1404a7bc24d1ce54eee209841f058a538a149ce931d123a3c166829314891dc6209841f058a4eec2a984190ee20bbc3b881cf03a253dc14a8a450612538c973951100461e0453355118f0229aaa71c1cf03a2538aa7bce930492095474793591d3d538e11682130d12008a52bc1cf03a2295c52d8022a96b52d4124825f1ce152d677f82531cdd4b9e973826104aa3bfa9ddc413083e0b143b881cf03a23caca5a802304264eeaa5ac413083e0b143b88f2b296a4eee1248f109edb044c07a4771839e074410a80230d121dc47b6822d1e213db634486df04c23e0c3c0825f0df6143473f47718c4e18cc248854529c60a4c52d87711eda098474f4f6d8c4e18cc24885450526296c3b8868927763aa23b8c6890922149c3b88f6127763db23b8c29309221dc453587851ed9538e344849129ee0a5452d8527045a3c22529c413083e0b147508e9514a6538aa7bc22d1d1d538e74a82551d2529160e781d1148a290c0114a53839e074410a802309223a64a718a5329e70a4c74754e3842a073c0e8826d1cce00ec01194b58d1208b2529c4931d36134c2b28a52a95b0dec11554aba50600fc6ff53ff8702379a9e4c28505e94ee6393871f0d3d4e563dd87bd0d3d419e34786830f7d38e635e90e7277203340f142a58c5e18ac2e9429f854a100c14f4e2b8cc64ffc2ac49bb83fa23960f98b568edf1df49ca42f793760bdca56876f11c936de221881a9a5f16dc31a49bb8ede0bdc62581f5176623964dd856b11c926ee0fc81ff1895239670281f718b90bde3b789bb11ca52ac17b81ff1b6e34ba714c64f2ab136de6a0844b1a7e36dc1f087af084e37fc09883112b662314475846c9bff193c9e44ded87c25542697c2f703fe07ec5e394ab1a5e4a0c6a08e3d063202a40638e2b0e36193c9e49253026236dc7198d7987c2554a5e0c42705fe2f02697c64f0886232e40d878f103d0bdea558e0503fa2ecc17b8d8d1bfd0bdea558d2f1af2381432a82f70e22193c22193c924a6207c0988da50f5e38042f78ded119656ca6f6c63b295d37ae1a1956324f60d9a6f3c6bf046135e62158da51a7f193c92942f79c0a34bc17b81fd0ada2eca17bce0503fa2ecc55b906729564a0c05c80c10c9e4f240a680231c0202a40e68e071a7e144c0768de71af2556c45d892b05ed379e7008de71c12199c9f087650c6a1e9c6c5858e9bcf195422c82f7128e48fc6f188270e72362c3e48e029b17198c26585589a7f381431d852f1236252417bc63b2ac10bce17b841705e5316e21d95a6978309dc1504b4183ca16ca472cb410ede26ec62d88e50ad62f025e5c65908b2161c31f87b92a552f1646295b2978319245e0866f0ce652fa5e0d2830c924f240a9855d01aa00447008dff0c7e4cf429b8db31b4a1ee40988bc11c12) (ReplayFast.packedGroup 6 0x3d1c773838f00a2051c79e85d30b564f5c4488907273e3cec276897c8003107c20982c5052604cc7a08e9500023ce4024803d1e0639cc0258267049a3cfc78e80b58d66140c975404b807a39cc0238ecf1e7a068c0248f0305320734316863104ce098c1268f3f1e6a3c749c993870db63d1c2e98ee7270a16ac6478c111aa2050c1f88d1e800304cc74a8f4105260094209841f058a18cc0e6862709321a94293854500960a64781803b008a39cc76780011e7a137c0d1901b0b2623fc67388790156020c5e6805500a6013c79d8f1d25b63aca000c0451d9e00ec7398025039a02d410584a511f223fc43f887904561afc7a285971b7a339c05581390001082e27094751e7d02d601d8e73044e02d427084d51e7e48ac79d40b5808a3b3c01d8e73004a129447c88ff10fe21e410581050003020c00080b484170114767803b033a39ca025c6270c6612642a281331d2a3d0429382930826107c162804b00760114739820b052a3cd413782571e7e3c7436d93df1a761424767894f1e790a561058ecf06f621a468d420b9d9e257c7a2404b8c4e18cc24c854502663a547a0852705260094209841f058a082c739804b09520a54353c37d103d12a67398f0304c63cd214ac5270d4a0a540c581bf03623cf477384df00a2041498484a4852b07340af420b839a322c01c81d51d9d04ce1498413083e0b143198627052a3a8425485451eca1a9c73f803b29e63c4436181330a1a09847c141339eea00ec0998ec1039a044c1058b6f191202b469d420b9e2213442698f7b1f060e3412e8f5682673dd401d8f110d5a082c01c8edb091200940e6809f01fa016c0ea8b4f0166022c43d888117d621644548133043d1b0e2a6829505261a9c73f803b1e22107c31684190c62092412e82611e563d5c7c186db27c6090ca0284fb28260bd42e981c127a91a9e14a8413083e0b14149800d001e1a9c1368f828d4f097c78886b50c66107c20c825304d23cac7ab86db04861c7434f870f05da1d32254c049007a3b0c78842958526104c20f82c50c66189c25487470d8623f4353803d0a8a229c04682951eda14341308f60852b0a542938b71060e0c8468587571a99229e313803d007218cc2a286c3052a229c2938a6b1dae269c2a68ed4914f00f47b682611ec21e0437f46a78826107c162829309521d1c36186a70a4e3db473b896112c51a9e3a384a90526104c20f82c50d8623f44ae854d1cf239ec14a8025134e3db473b80471cd61a9c453887f016e154c73440b7813e03f405b49a78c66189c24c84d10a8a34ea4aec29309521d1c209841f058a1b0c3198627134e1264293854512b9269e7b68e7709fe258e1308e7c92bb0a4c25487470826107c16286c3052a154c73480fd023e2dc247ec7470826107c162829309521b0c14a86330c4e23f424c85270a8a07346458413083207cc0f88d4b1a6219ec24048fd8826107c162829309521d1c47e86c3052a073473b80471cd604240ea895d169d1a9e353821b052a087ca5a826106be1b7c73e93671d0525762a9811e91fb1b0c14a81cd007a00e447e8f6d1da604240ea8b4f01162fac124825d04c206347918f4d1ec24e1c77548fd8c4e18cc01e854500720a542938a6b0a4e189c31985450a16153469d8ed509a6258c76c46c39cce00f401d803929e63a3c1308e9f11fa1b0a4a7c5931a8d23f636a850d0f02411a361ce8b1d1e3a64209841d0d851d1e3a384a9129e09b474f86d51d3e0a4c006800f0826107c162841904a6097c1348e931d1e23f412186b512b9253e12982ed1d251d1e25482930e8e269c4a7826d0aa63afa4a7c26d129e3d840248a0b84be3c3a4a7c10709aa253a4d3c54d04da3dca3a3c25f0e8d258e3c091ec92c31b548cf4869839a322c0a18d468e8f1d1c03c94b5052a0a4c209841f058a18cc0e7862703a24ad402286b50a8a09a443494ad04a63c8c7668f2f0a4e257e2cb8d4690d3094c790474784d212a436a8107052600340078413083e0b1420c82ed048621a435a874712bb1a543a6494f8a4e4a6a434cf0727263c5c3c091ed28723c343f58f148e8f0bb436a800f039e074495a86b5261a1c7475a8f4d0a4e4f4c94d471d883a18c49c9886889530a4c006800f0826107c16286330c5a1064313841d0c6248d44d382f10952097c136826911fa1c747898f850e8e3d6247ec41d0c623a3c74f8e970e8f1ad436d939312c11c763138633052618b43189235083e10644d382f10952097c13682690e3a151417a8025001a003c20982c5020e1d1c47e8527141523f614a80ef16e11d1e3a38f610d4a253c29384d512be23f425247478d9a122c14a87030db61d1c7838f4d0d6a1a944a785270d3e257452a879d10b51d1e36d841d0c624e1c9c987470d6a258634f8869a95a1eb23a3c62d096a18c42ec8f091dc63c5c29385ad1a911c76006800f083a18c40248f0f0e8e3c1a254c41f0832269c17886270c5a18cc318923505260034007841d09521c7424c8f6d04c2097473e8e750e8f1b6c35993930d3e1eb427f93668e3b12a47338413083e0b1414989a714ae1db438182cb1cee253c4ae896327464eea254c41f0832269c17a80ef052600eca7986270c6600f42a28413083e0b1420c89a705e2295c0e6862d0c6212a47b68e9904c209747b08f4d280a4e1c1c68f6b1dd6))) (q (ReplayFast.packedGroup 6 0xafc025810903aa0bdc0468a52914f4b9c4538e8a94a7012c0008413039a10645298b4f0f1e0c442408b568efb3a8c083804b039e07340e880230d121df40498a7b063a3b0c57fc1ef144529ee04981cd13461a240f88ec313711df607e804b03a2073c011826b0d12124c75181070002107c2098419022629ec285877d0afe15f404882bf045e2bfc76e8edf08f607b42764edf89060de476f81d51d3a07cc9704edf9dae1fd476f4edd9d323d340ea83791da529ee12a826b028e026417b8e8b045e3b742698f2314f63d3276ecf2514f63d3a745c2611d16134c7854ec3828e104c20c926f28a608bc9c292e694f70fc49c2477d8d2e1a242bf85730e6d03f6083877d191603f23becea300960a46109821525cd03f67518e9f020e012c00082910efa154c75f80fd14f62bfe20f81cf039a10640e886bb007608bc0a3802314760c2418f8a1114460bbc91e938494f74b9c78786df04ba07947a992c71de5294e083804b083e073c20981cd03a22d8c4d1831500462d3c01d82be81fb154c75f80fd0efa073c209841903a2075476c80390046124c7b98a5313b6024c18f81bb08f626e2529c0391ec2073c0e6815d012206f417b8a4589a23de2148cea3020e012c0008a7b0522107c20c82f514890a467518e9f020e012c0e781cd03a2044c1488023012e156c2b2856314a6268c0f989d294a70c8451d80ad15fd0a4608381131d463a7c025841f082600ec01c82bf1e1e3b641488109039a294a522c1070c6618b452293030ab129ee7c28f61083e073c20c81d11e520bc416792e704a21aec01d822f1ea6008c24183791f0e3b642cb8a7a9d4b075476c4ea3820e0004319841f0c5a1064357878b0a1a1bec36a86db0db20bc452285589d173d841308f089a9300eca714c8b839e0744248803d0045322650181ed1469240628786fc85db084c01d80228333509c2e94107809624040cc8e7d020e107c17684190a9e0bd412993031e51041e48081991cfa012c74f82ed083e073c20c81d11ee6322c1788c891f0a3dcc3668e7d020e009c7b084d51a9138c60e781cd008a0de40df815a9a93015425c826912163d4c43c8083031606740c98ed927f23bca69dc2691ea5322e48081991cfa0bb47c28e9f0096322c7b084d512123afc38e82f69917012c0e781d119134ad45054b7189fa12aa0ccc19905da18cc3168b710db215625b8c19905da00043c586af14ae13cc37d4b6f9e9e13547a6419980021e2c0cc841f00021e2c35782ed08320bdc38e850305e129ae69b81f3190d295e319862d0ab1269e4d38a5516da0c0c5de4a5585fe0c345bc49a796ce2e3418c8b8092bf4fbc9c58ed692bb1abc9e687368e3b07442b380f48a071b6c37c42ed80021df4176871d0d5e1dbc36a85028e3b0004176890100961c7473e46d189aa1b423bdc04527fd1c76383825304be09a47948f0f1ea6085436f86bb29c61c74007869e85db0004480804b083e104c15f877b12be3a7c3be86bb12ba0bb24b1c51105ed1b462a68f7285db0bb436f82531e510bb62a68f7300aa041c4d38f890da2094c79482ed04863afc1658962934f094c1348f2927263d4a4b1c09f276d25864e685dd1395257e36a80010efa104c20f82bf0d761be23bdc9010002104c20f82bf1cfa1b5435d877a92bb07440e792b5099e15344ae92e51cf92576267895d09aa4b947b9495d899e4b947b0494f9cf2134c73b48918d722242480c04b04da240247cc6b911f1250627e889092033a1c025800104aa39c4480826b1ce924069c989009213027c07e93b492033a143f4880f1d05016e02d93b691fb098473748f98a7a1dba454c80f1d0d21fe1c0816290f71c1c98644ed839a279c0f889f48577073c0e6815c80970aec0258f3f00021fd443d42bb80963cfc74a8f3d09da22a479d82bb1ce600f479c84d310fd0aee012826704de136c12d80551e063cd478e804527263b3c7a388f9031606e477381050576250247cc055004a04147548ee71282063c15d48a980963cfc45488f91ce522a6276804b1e7e00ec781824f115123e612d88a99e3a229e3728243083e106495448918a7a12aa440c1cf0b82060243dc87b1e89014e02a805300a23cec78e93e31dcd1d3613782671e6a41ec78144ed9e7a012c79f800110d23ce40e881cf0e9a008c2498f3b09a621fc739887b1e8a09bc12d8f351e3a4e4c276474d80961d3479f487f8a160bda43dc80f1e9521a635c84fd095f14f4257474d842608543a3cf03049e3c72276c7e91e8d012e02581470d860002254c1f115990a563c586fa828f073c0e893a6809700043578e95083e104c20c802500963ce414a8e7309523cf426f878b09da1b0c34686d50db61b6436b87371e3a0bc479d8f47057e014c0a3939f008a242c76788790346020a361c78b272d13b63c586af09da140e2ad86fa89db107c20c86d50db61b647a18f1d05e23cec029814712023acc04f82d5278d04ce09986f889530a4c00042958096000414a8f3d0a1e12963c586fe852b3ce401c8ecf0b26176c357862d0c621e2c28686fb0db21b5c79d8f470b9e13442d38e3085271e2c8f642278d5e1e2c28486f6809700043578049007a011c7818e7300963b3a105c9090979051e0e880f701f203d475941338f123d2a025c62d0c62098c1268f351e3a4e4c9c386db270a) (q (ReplayFast.packedGroup 6 0x3cac7a093ab01fe3b0243ac0b500f200b41ad85db0a223dd47b284cf0826189c43a8873252e4bcc9c5939f27ce3e447c986cd28363e3c416881c8e3b02d403c802d06b6176c28880011e2209341318f2b270e3d5a360c55b01ad00b60008f11016a13cc7b8400186b63d9405a84cf005a001c0128041007601140008e7f1db61b047ba84f109e63dec7c181a311e621fc47f887904b6020c795804f26060b9476046c1805a00ec73f835b1eca02d402a871d1ef614247c186c71a0a1b044394d05816a1c747bd85091f0621fc016803b1cfe01540228edb004a133c0418e8104de062c0c78f571d523bd243fc02d007639fc003804100023a8407b80f9274e3b0238ec02d007639fc02a80451db601047508025016a133c0d1871d020a020a38ec02d000e010400080b5007612d41ad85db0a221e6435a8e7f10e64bcc9cf93111f2500b605a871d1f0614247bd802d0c4e1ad4209822f06f63d5c3f98f930dae1be43ca881c805b02d438e8f830a1a39fc2798f7500aa0d6c7b2802d0a123dec35a84cf039a07447c8938b11ea23fc9798879273e3e4c36b887f1db6068c04180f70df21e642b880d3020d21fe05a85091ef63e4491787f91ead1c7605a871d1cfe142c7bd8d05016a1c7473f850b1ef6120c4a9471d8dce1c747ba8493233e3a0238ec35b1eca00b403c86e7016a133c25a85111d0209b41378f411eae38c476d887f1f1e36d47c893ef11ea4bcc9d08ec100da0b9438e4db58d7e48a243fc35b1eca4db436f82e700e209049fb8ef5071e0014090818f26dd1b0697992e486b702d427f85011f0639fc1ad8ea12552046c1368f4086b702d42758f750a0239fc02a84ff1f061b1c27e8f7b099e073c316863103a20d6c78892b500921b0443f8edb1d0209bc03680711eae3b0477a85d1245216a44ba8f910b2a2c0a43fc35b1e22012405a84fd1ef613fc7c181cf039a1fd443f8f909a0b1fd47c849538ff63d5a1adc0b50a0239fc27f8f70816b0d6c0038db51eca0bdc05a8ec100de018c7ba8e7f09b6502c7c140b5816a3cac17b8db51eca0d6c003841f0826106420e80dd03ca3bd403280731cfe3dd426d84d91f063dec258938312a63b6c7c88f8b1e220b1c1c5835f25363d0417782cd29e634127c5c4b1083e104ca34929b058902d617b8db51eca0d6c03a80671eea39fc26d84d91f0602d47bd4db585ee36d473f84e109aa137c7c18f751ef63e2c1ad8017000e467c795824d1e2136d61ad806300ca3b040f28ef486b7104c0e6841d1b6a3e0c8588ea100024b6c9cb8f6527464e9c76082f709c2137473f8f7b007200ec9bf8edb1e223d5c1c181d501f60d6c5a953a783a203d41728f2b04b6093c73f803b1e214e8e96d90b1000236d47c181d1274603d41728f2b04b6025c73f53a3a72e3d9496d90b11d4236d47c1841f039e104c0e882f709a613847ba8e7f0926153401182ed058e3b0410a8f2b083e073420c8f8f05f20b544d48a0d0156290a9cbcdb51f0607440e792b51e2212449cb8023042a093c795539783a2073c95a8f111b6a3e0c01e82671cfd4b6e85880011b6a3e0c0e781d1023a39fc17b84e11eca4ad41338f1096e31af45b850b19b6a3e0c20f81cf082607340e892db0232046c73f82f709c23d9495a80430a7e42c296dcdb51f064aa47b292db006e39fc975c4e105ed4b6e6da8f8325b63dd424981cf03a2467c0118f2b0426093c78852db9b6a3e0c96d82f6a553010c95452db89b6134c73f8f65006e4aa629f92ce9b6b4b6c6da922b1cfd36d696d8db51e56094c1268f411e22010415994e29b6b4b6c2588f65083e104c20c841d0db6090c97584932552467c3cc811b008200fc37d8f111db61ac47c8838b06be165c6da807f17314bae96d84b11eca493c7ba52e589aa12e296dc2e900014a6e3cc91eca49f135417b522b8232507a8cfc1cf03a2085403a8022a1630b0406c4f8b8d6a48aa7b8c2671f050bb60e781d105d93a06795825b1f0526ee0e68e81039a26ea7b3cf3f09b63cea79cc7930f161e3c2b282f70ada012c0038f4b059e3ce47c54f4b81fa01a404d81c1095d3ce627084e304da3ce44348f3c9e8f13842718f5e9e8b3ca416a8f849e8707b44f84f1580ea4c0a761c8b911dd3a6678982671f093a060f881ff16c139e673c8f1d04da3ca273cc25304b63cfa6bac2691e410b3e02580071d3239a40368e790826107c16782c51d8639ca167ce7900963a64734806f00da01ac3578e711ce6107c20c943b1d020bc41678d750dae3b7e3c586f89cf3012c74c8e6900da39c473982551cf935d67368e711cf218b420c841d0c623a141e485d90b5a0e5c6ba4149a49e0522761d35929693a8e4a78e7c9d3303747338e73020e012c003841f039a106408f8e8900e239c417782cd16a252d412a825103aa39f473a90b11cd53a260f28e6c820f012c0838e95020a03ec73980631d65041e08581090206399c0318e888097000408380fd00953a2e0f68998942307cc5084a7b839a268c0f889b894a7294c59b49bb93762eea529c1ed169d291674c8e9f09a63a6a453c4dd05ed1df617b84af8efa12bc26984dd1ee11df67ad8f6109ae3d7a257ca451ee50a46344868b004503f635c803d0a0212ba025cea300960a44083877d007200ec07e8ea3009609847478ecb114e104c20f81070076) (ReplayFast.packedGroup 6 0xb942ac40b39b6a3c1c033821519163d3401a94171eb2074412180f50672051c75a828b057200e49d08e971da2240c04f80fb03aa21f4059408d80ce104cad5808d028e090a47fc6af0f1a1b6c28686fa8d9306046da80870826106407e8f530f1a1b2475a8063021a23fc19f847f0a1a505247fc063021a074407a878d039a0ae4938897511fe26ec99048ff9d2e018c086897500723b440ea81cd11fe3ba40c68b351377023c37f49758a1a025a47fc063021a4da47a688ff03aa3b4401c8951835e024a47fc063021a07345ab81f7166a153c28681b71e9e0bdc2688f508d93021c0c08db501fa3d4c790841f039e073420c81d101ba1b24032811d11fe0ae474b80fb12a20be47ac82d513562d444d481d5004600e476849518d5e14344a848ff8f1a107c20c833928760be2364c08703ca3ba227cc2b901a1060604381810d92018c27c8ee903ca3ad227cc6c90302019c03184f903ca3ac41288eb290eb3d4c7a784d31e991df635d82bd04591b26025803712ea073c0e8877d004608543a386c88efb012c20c8087082611ec0cc811914f50bb617684ed83e207fc51a42ed944607cc5684199839a0bb20c0c419010e104c23d81cf03a20194025803712ea21d43648215254e322c011849303021df40cc4181892601940e7862d0c62060404c84ed0b9e17f443f477d836e02443be487f83f207dc568487580ca012c3a3c50d24551c7636d894489f33b94128824b1dce36d477141119e1e092c79440fd81fa099412c8efe81fb3c1c1278f20810f18b43188087038206d427c80fd042a4e4c64585d302221c744c1877c8e3b08540e781cd03a20244047814700464e141f98a7b05db07bc0fd8a228333150496741118d5e1b6c76f40fd810e06d40e0862d0c6203f408886af09f60664a09411189f203f424982ed010e07040dd841f08321b2438e811110ea047427a922b0a9e0bdc2a684dd05f23e147948ed91d3e3afc16a859301f62e1a277c1ef1461044627c8087036a00f4277809705ee044437984a59de60a460f28ebe81fb13e404381c101fa04342528747011e0a4447f81d101ea06d431686310ba206ec20f81cd0832154c2ad85650ac60bc406987371b6a0c944dd81fd25f61c7443f86ef1de63b6474f85a926291c7638e8f0c90eb21d47914747812e0bdc01e84ae894b13e407e810d0a1a1292086c10d0222012a252c097006e39fc02540fd81fa143425240fd89f2021c0da80fd011e1d1c1ad897500951d1e3a389599dc6079475747478e8e25640f28ee492b3093c0f28ef281fb021c0e082f701fa12ba27cc08701120bdc043808900c601a427c80851e951b2e26b82f689f318b431986ca810f18cc316808709f23524031806700d201947728ee704aa25626a4c4f9009600dc08c809292eb0af46a444f9810e073c6da84f91dc601940c0817f076218b4318811d013613d428585ce89f325d43c984f892eb021c319862d00c6019c03480651dca093c4accef30d9750ec2ac44f9810e18b431889750d96256427c83b11d42173c2858e9a9d43021c4ba86cb12b213e41d888810c624d8474d44f98c5a18c4779824f1dca4e4c2ec85d309f23a6a4acc1cf0c5a18c40bf8ef3049e3b949c993c10bb11b2e4ac81cf03023bcc746824f1dca0854a0b939319163bdc77c8eeb0d963aa47778ea109a608fc16582e500b63ab2754c4f513053a8610a8c8b1dd6505c77784d305ee3a8416482431d5a0b2c02dc09f01f6016a750c6330c5a07440a3823d011a03d42ac4975839e106420e86af262225d40c086f91d421b6c1e44ea187fa11e477d4db580760d6a4bac6ff0c5a18c427d850f0b9d021e0438007006e012c01c81cd0c5a189c08e809b1b6a142c9aa897508f234169908d049d37047404d4e818f1a1abc39b4e7f8f1a1bfa47bc78d0d5e23da6dac039011a254c28589749a0b4ba459a4975832e063476b4953839a4ca498d4291839e074414848ff839e074434b8699004521fe43f8f248e8f3afc1278eb08e3b3de41278f268d934b9c3a38f3e810f03f43648119023a012c043806700d223fc35d822f06f21c7247fc4a525ce0bdc79f8f1d10ea134c43f471d8d92046408e804b00d2019c043811301fa0f2c35d822f0e3a183c33d81e51d8d1c7620c841f05de012c0268167039a18b431885d1016a083438e8ed71e7a3af474e82cd03aa06345f6471d86aa1c7475d8f5b1daa3a6c04f80328e3b00b4769819189a20bda016c5a9039a06440168edd17f51b2607e81670c5a18c404d8093099e142c28684f5009a018c03385d1057602d438e86bb06b608b415e86c91ec23b647b9802d1ef11b2610686c904aa3acc74a8f3d1e7625d4767471d8c6218b40b385d10e3a21d443f802d1e1a093c7bc487f9ee6093c78548759e12093c7b0471d9db2093c765435b856a569205ac6310c5a059c2e88f271e4a3c8c766802d8b52164c0c88c6c800302d40168e7f09ea3dd42868f830d8e142c7bd84cf039e000447a92f327ce1fbc77a8f930ff601947ab83b1036a05fa000c0b5005a39fc2868f830a163dec1ad8f6500023c443568035099e073c0e694211db600e40ae81bb12a500b60008f11016a00b47bd85091ee100b60168f7500aa01e41ad8f6500023c4401a80b5099e18b431885db0a221c7477a85d1033621d4041824d04be))))) (q (q (q (ReplayFast.packedGroup 6 0x96012805b1151009602d81110f1a1abc98893191d09000e000811100b602cc00186bb06b60ad40228041295a0094024822b06aa00a40198e7d1cf61fd474140338066013c76c8e9f1f0e3d840d185930d52052c80d404f84b63d1c7498ecd1e5e3c8c9c581a310d100ce7bc825b1e4d00a600080030d760ad41158355016652b4088835b0092011401280070082086c17d805b0c5a106431881a500524e4c9b688410ba6014402780331d7e3af47558ec51d6e3d1c02b938a809f3bcc77887ef1df100ce02780331ef23d7c74e8ed71efe3d1c07c818f2612257a019c0330b563e247b58ee10d46406c02bc8cd279d00ce0e68033041e084452f8a2d163a10bc0f488092b2100ce02b8ee100663a9a02bc0570fde3b6202bc0330fde3a7a019c04f013e00cc7b087f51ed1014631686310ba600947b68e7b1cd6399c7368e691d0a12249e785930242027c02b85ab11122c0c42c40038166016c0c0800300b600a47348111034a3a22014c06d056d000e08880b300b606040d289590052000c003806d12ea014407b80f909f23a7a028c1110166016c0c081a512b200a47bc800300ea3dcc2d484d91e1e00ac0cd80512785000e08880b300b606040d2895900523c3c0158f7903360144316863127263e242e98147000621cc04184cf09b2260c7b940038b56066c02892f31106223c9cf8f731e2a4f0416582e5071e25d40018170828f0444059805b030206944ac8029039a03dc0a3897501f23a7c15c854101ad06960e7862d0c6201c495383ad27c6173c0c440298222099c786805b030202cc0d281ab1d96068c271862d0c62059c014800700864e4c9b68e8f0ba63a641648f0b09d6260a164ccdf1d5e0ade08a81468053014408882671e1a016c0c080b3034a06ac76581a30052124427182150c66073c31686270c6207448cf8023280e01b4363897527ce242c43c808301ee03e427c8e8e83571ae4023853d096506961338f0d09c606044b1807527261fbc78b40b380b60694043c0b3010e23fa059ce75016639f20d2c05b0592044410d86bb06b60ad40228041000e0094024822b26da0d543c982b703563db473a8e6b1cce39f473d81a511e621a62c9814a8357016c164886910ea013c47b8f791ea63a7c7b084df0356027c07c8083111621cc7b9888327f63c5247bc04f1e8e09bc7688e971e9a3d440d188f301f24c22164c2c91cfa39c412c8e7490eb3d641378f8490d33afc1378eb485230a447378e71049639d227cc1cd03a213e23b8cf2d049a3c4a368cf19049a3cc2364c6af0f1a4f3474042bb808e0aea0c0cb6f11ee39f2088c1110ace21a43648111022a046c3c988750d760d6c15a804523da08ac0e881cf256a073417b80810302096c13786f109c2136c7918f4d1dba3d6c9e083f117fd060617b81d1039e4ad420f81cd08323d8474f8ed91d7e1b4426a81d51ee61dc47a994ad03023e1c7a282f90b2e328243ac8690d92044408a805b0c6618b494d808716de23fc9b684a503021562434c6c9000e0d6c4348a4525362dbc03a82f710ea135426d8f60948b159c08849759d7e099c75749599de6099c77148759ee6099c78546c98222159c4ba44a58de60bda164c2c914890a46148826304ae3bfa148cf21049a3c1a088c1110a1221d43648291000e01b4038835b094a099c4ac42918d920a4408848ff9ea6099c783408784de021a364c875022214243c98b6f06b60ad4022833f11fe14245b786bb0456104c20c841d0d912dbe5b78f29049a3c3a5b7c25b04ce3bfa522cf5304b63c8247fc2b5067e1aec2098627295a11e440d4875822213f4284879300b6073c0e68e7d1cee21d47388259049e39d473786bb06b60ad471894ad0082001c115833f1cd63a0c73383ef07ea07542cb817f1d922fe243ac11100b60a4403680711d1239a2148c4f10c6618b40a3936d0ab10446088829110e923de738824f1cdd21d617b88f700b623fa148c11111ee1dc444882908ee3106420e83cb04de095c79486e5278201d4955877109990a4617b86f305ee23dc3c9841f08323d4c7b081811e52093478782b506721b442a782f883034f8c78a8ef305ca0a42088c2f700b6060443a897511220444133929b13773dcc26a8f60930b1ae4255497585ee016c94d88ff8de639f243ac79300b61aec1ad82b500920114020822b067e21d494d8ea290eb073403f808116de4a6c1fa8a45166a1bcc75241818f26104c20c841d0796060435d835b056a0114115833f0d930e1c362c80f08fd0b2613782571e5106063c9805b01661bfc0434111a58239ba059c26504de39ba043ce7d04c63c3a02dc6330c5a060402d8067282e021c372811d028e1562043c181010e016c03386c505ee044436494170c6618b416493850ab2019c20c841d01663aa2364c21500ce322c257849327823aa48cf80391d36071e0bd81c682231e3436d898480b71b1402d81811b6a021c07e8e7f02211b1602d81811b6a021c36280fd0a1a0442362c4f50302505c033811d14ae051e0e89466811b3afc07d8e9e80b7060404386c911fe051c17b808d09ea3d3ca0b8f591ea61b1408e8793067a0cfc16582e505723ad402d8e96828f3d4c033821519163d3420c841d10ea13749e08ea91ea202ce2e08770811b13d404684cf0832104c23f8791282e18cc3168f4f0166) (q (ReplayFast.packedGroup 6 0xbba770c763270a0bba76fc1770e513b7620d837105813b6e1f483ed18a53b5e3e58800915310e445482c10c4e0dec40f4e7d889e39f276acfed229209348864ed39f82093c7e84ed189664dcc02182be9d9f0f6c1f68c449d9b1b7c3b34ecb8cce20fc41e875911153b263af93949d331b5c74c87e09d8f0c1c1908d9684d309a4136825322993b163e591ce9d871d9417c4ec18f9237da75ec76527c21b8c4af4ebb86920efa75bc06502fd3ad636b88409d6708d41ed91409d631f8c8254e839d063f7a757c2351bf53ab67d08fa704ca3eaa41dc6f925f21b5c41d4eab82620e0a754c50d0dfd3a9e37687769d4b2594a004ea18e72562a74fc993073d3a7622b953c9d331a1c37c4e97a2aa3f7c13190f8830b01940c245bd8dba16f43f04e9588be11fa749d50d1ae620ea747c2f505de1b7c03393849d1b364411a8df08bc7178c92e4e8982d20e72715c0711c553a166b9929f047e01c42ea4e839f9e093c80b4e818fb6210273fc429084e324273ec7cb2af539ee1f881c68a8b14642a2855b241d39e628f87590e1d39de7618bc09ceb49840b24e7384360e12738c0791a9139be40783889cdb520c8ba4db58ea636d2735c843254139a639584849ccf05e426385d49c73126c2964e31850610826dbc063012d28b60678a2c9b6b199c41f4d9d81e64fa26bac1cf0696495a6a4c601039134ee11081570711342645c889899bf102416b4c8ba682001c99e4bf380e2090a5b7c15102b2008a58ec27508412c0e20d8411083e2832570c16f18e929ee20d841107091eb6622816b1bed0d361a687ac94bf0e141c38a57808a08b252acb23164e1a7a522c34b004528b632681e291171f64445495f85e2257c17a4a0da4d6511c2104a0b8682106c1cd823305f1260e18583171a2125d6036939292bf01b49c24959807e03524a7c1e103be00fc99e4945869a10824a0c6870d061f92440c881071522a621c88a8921708d48a4490980ce08fa482c27f0872000c92d82be91ff102416c48fd86460c5c6af48f7a33a520c8a448cd84420b0a454c2c106d70dac210488f8ec21a7a445c7d30d3d222621f80cf0589221e3ad851a910b010496948838e720b62440c41b058d1d4616182c704fe0cf23a5c74b0ea21a7a43ec1550876078a43cc43b03bd21de13f82c090eb115cacd487388a6541a434c6392ab921760049356859f1af4167485988ae5362148c6510521051e0fa8146901b0c2c52a480b88c62b82099c133129d1e7e22092808e0b2034382477d90161e7a28bc48d0a2d0e7e32d839e871f114c1c7418f80d2063a3b8c07311011d3635f94ac8e3b10dc6ce46d189be4e2a361c1b127f11aa621f947886e7191ca8a41a38d76068a0ccc373033105c635e81708cff124c8cf45ab886e34222a1c64f1b6d13e603a898289d70734221881f0e621c8c31a858b0d3d12e6abe829a883b4ac49d282be87430784a5580d4873f1164413438f8cae523a167c4ab0c9a38e20a4c43f2a31027e0628c5a805f027c017814885930c344bd42b7865e1202149c85125310a462ee925c844f0bc417a80a1299d083e32681e083d31cd424241ab8bde38020d2c4650eaa20ea0d1c041057a08c20cdc3a1080a0e7a0ccc12528b1063e27a922a82e3011c259414b829605c4136825b20a905c682f825320ad052e7d18fa504aa3eaa029c1cf03a2014a0a3c1ed03f22d82099c4db09c23d6a088c6b9128104360f88e0e820f018c086410194fa07cc50640f9833229ea072c017262500b638384130c4e00b44168164816f07cc5f940b58c5a1064422883e80b71abc14a405384260104011404f8d72010c2a184b2805b18b420c841d0c621eb4407883c804f1f6c2ec40038002000c016804f1cf2014c059804b00ea00b402780530166012c73c806d004d014e0298f3f04ce3c0a029c26d1415009e02786330c5a009c2ac404f805a016c1678e731cfa02cc47e40278e0e00b420e86311cf21b7c02792c700a609b412f8f731d7e3bcc787848b00aa040435d80b300963a7c00b8007004e027c986822f045a0de41bd828b1db21eb40c7812127ee0b2c0728885110e21f442e890510ee02dc33f92e50106148c7b084cf2561014e016804f1ece3b9c79d8f3f00a6099c3638f0309721aec059890b0096041c74a8879000e009c041874d031e3b3a027c04f04de09b479a404f9a763cfa016d43b009e02cc025805b059e00b407c806d00ea295a016c02d0d5e013c0598f39262100b6016804f016650ec02580730c6618b40358558805b016c02780b3059e012c0168ee71d1a094c772943b0db601d40368ef7044e3bbc7568ef109b22422016c2930d86107420c86db079218b402786af0166012c003822f00b60b3c07c837b245e0f2c31886d90bb24d6408883f524ce4dcc05a82531e763b3c0168f3c822307141fe40f981f235d478e40f984a6095c79a40b380821df2027c05b004a1b6c02780511d0d013e02d8025009e1b6c78c80518d5e4e42027c6db0d5e097c0994025a96a3c74a7b8f028007000400180250e3a02cc368871d0166016c3c682910dfe10643168051009e1ce442084790ac6215a059c6af056a1e344a2868d0e6e015e2ad86fe80a31e34a19404fa8761c7401286af02223cb43b88f7d1f2e095c15a8f59295a1fac7ca403381e60be2014c04506b5) (ReplayFast.packedGroup 6 0x39f44c7899111a6230447fc23507b623fca704909847e242403881c29d8b10dc99d946b275607342a18e291bfe4a0c35b81991d8a11749c685410e6d3b169d592830a8610dc99d946b1bfe066471494ab1a7e379c35b81cd289a108476281bb08de3cbc93ed06704821be47694ec5886e4ceca358f0927564a0c0548e290e22150c69f9397013a0bec9da906722ee3b1493e8d6e9d8b0f4c76253b59a5635dc6d0874104ee10acade53ab886e4ceca35939727864eac9da93d708ba56649c393bb043a1f2c3779137227e50cc89d53d7886e4eac9da946b27864edc93ec30f0e8249f28b6c42b22d94ed60f78fa4a75707bc648533ba72e10dc99d94e9265238a43cf871109024eac222830f274f1d0432d94b2a6773cbc9cb93a707964ca42a18e291bfe4a0c77a87af0e2204c4054933b276a08749eb53df867212029d3c437013a11fc17d845b08ba4eac99493a70e8238a4388927da4fa39f29cbc437101203dc99b946b1bf6114c9ef83f50f964e5c0f494e91c9e365c763823527c6150c714879f0d6e1efc83387a10482451a9f1c3cb1bf60fd46e883431b2e5384468889519fe10b432180ad03ae050c72c53979ba210dc99b946b1bf6357c79793971c5237fc94187111bd304c46f453df886e51ac6fd809d08fe0bec22e92fb1b2e38a43cf92831a7e1c446af80a91ba209dc215834322d94f5e21595649dd3469411a8ee8a7ab0f946d653558c9a054c9aa53d383f607bc66a53cf8dde4f36a4d8804a7930b649e3c8c1132239f29e1c1ef198d4eee0f78cb6a76f07bc6524f9784ee3e5a09fc16f027d4ed60fa8c34a75707d461353a783ea31129d2c17900c60722450c343079e196c22b87cf02de538445081eaa7470f3c22b94dca7430fd40aa8c5b2b3210543c1539781ee4bea516c43f14594e4ea1d92f90d6220627dfd2811f7e2ff2940c13925014e4610e8d5ea6e71adc9b9538bab9211fa9c3d47f2b0e2062795c7af1e554e0e3a0827729514dce33187bf0d2a036c28c8736a6df10941b25369aa7a548c6fb5357a50637fc05481312a894d5606681dca6370ae419d5319899601da98ac04326794bf637092fca62724bc2d8530d8a8e036a444c45108b237f2431c2770856218a397c72f11113a261a183d11d114c2628f8736a6071adc0e687bf0d2a0d449814f6b8cc63daa981c421289a0a240f192e9801200640b052e59bfe52ac0b04359a526218c1ac829c83d311040f452db88821082969c6bd0f7d40ce00d801501e91cfe8198cf28dd31cfc3748776a59f1f342f08800a58f1c94399888aa5830f441ce52b5889e5222955c6670d3e222c3af8840a5531eac2c68352a5371cb47c38818a52f04c41b0528586860d8a760c7cb1d810d9e3d783669e73195c79c5281827a33ca1e0c40906820f027c5c1431f1549761a783c2a4b710cc24052498f9a066a917c7db27c1237ead888dea33f1c448cf5229931a54f28cfc7af103d45de3d087e0a1631e943df50578e225702740c4631d011ece3d987b70d0141560a187b906c941462c3859aa0671784a12501ba47e21627f6c44908ae38927dfc139028631ba7d5c7a120ce1f827d3c7b91b253e96388871b090a33aa784cf091aee114c6cc4fa38e221c6c2428dc09f4309dc6bb4f97889e1d0432b949887830f047cac23305b1219e2048357053504fe22987cf26660e3a09ac135027e219a203c6bb080d3e4e11d82ee9f230d3c2104407807608ba16fc3e51ba50b6e16f840705b53e3e13190509e3b087478e44a38092128a1eac3d51b420f7c6ee43d5879e0f546d64f8ba50a0d927c4c00b0026024a7c3c2c505823e0e02085069eff006c00680d29efb010401f83829ef710f477a847e9ef33dd47608dfc9eeb1f2c3e68e609ee7211c9504f7188ba3db61968292911f109c14e475b8eb6223a7b5c559097e160a7b4c42705413d9e38485589ecb05a48644f61887a297c40f4f5f870e01141c24f5b8022001c06a4f59803a003c0684f578cb61bbc1ed88729e9f10ec7a74f53835e3d46791803b07053d3e0aa878318b538ce7a785f90be638ca7a7cc6f0be2317228ec285017e147247ec8fd1a6e0c6c7114f4d8d2a1a343f248d991b226027a5c6e30fc93d1e14280a69e8b085c10a82f09e6336747984f4190da1dca79ed17721f60a648194f3b91420e62791c3831e4608b279cc7cf10553cd63ae87630d3d3c0e78182f29e630bcc9e4823b00453cbe18983211abd3b8677082f49e5b14841d04ef59dea150a795c71110313c9ea4085ae9e4b163431a48838466220a57bcaf715f6008a3c1cf230f060e0a739c7af1ce53c8e1c186bf070d260e4c18f231afd297e1c286bb14bd3c863258f209e470c2c1808d369e431cac40f4db588be36d278ec0ab1e3309dc14d4f1788be212cacc4f1390a211fa788c74108ae492442c4f0d88ae0b763a082dc9e171bb43bc4f09889e115c6fe4f07908e3b24ac545b38f9a161c2f0816f0b653c0e37187e09dff08cc16b4ef984ca451277bcfd31f7e09947eb4db5909636d275ac6d51d693bd61be8dfe9de714bc30d859c9d931d647644ef18bc23872777c31d0642388a353c64f0d4e37fa769ced3220653f47f44ed39da6096c13390ea9dd71ffc2ca88049dd354348a44ee78c9e4a0c15c881e9d57086c7554ee585660e0a771c06300ce))) (q (ReplayFast.packedGroup 6 0x39945f395691ca2525c6cc845505be3e946cc8dfd06860c246b093f9043a10ac13b871b2b223c146f4c11b25050b7e7328435116a2f9ca4b8d99061255a4728845b09020b7c1978d61043a10ac13b871b053a150c6ff88b70f5e04c4a7548b9915a10d445a8f2b11723e94a748bad08a63c6c5c548b99e5622e4456843526ae55a4a4b8f090cb637a41848fa09bd3344418a8de89f4350e47d04de99aee34446c8871b1bfe37a49414fa19f4234ac6f8821d08561c6ca0953579e5622e445a935717594da62298315085620249c15357916a0f3c32d8bd926071bbc97cc7b910e53cae22d88ad086a1204795879f11593cae22d88b9115a10d4795946b292e193c2a193031c513cae22d8f2b086a0f2c23f4f2b916a11645bb83150856073432785431c521ebc388935726e62634a9e8bde917320244568435116a2f94a4b84591b2e22e46fd83431e563e96062832f03b64a7420b82bf058a0114a644f2ba722357c21582fd04ee56443888e28917310d445a8be5292e365c0e6845b09020bec19793911abe10ac13b8e2925061c44a2694ef2b2122b697c8fa5115a37446e98da1111222e47958d2129d23ba46b74f2ba5f222b46e88dd31f4a368444488b9062a1f2c6b48e99235123de13b82d891730bec197832b1a4235bc3a0823504ee4f22456cfa525f222b445c8f2b1bfa4da49c994e91b320c2437788f6a72708cc11a8d9908ba54ca9b4cdfd06860f3c680842d1ac2087418a8437270e525c78295851b313cae45c88ad1f4a3cac219809d29d20f2c9b493932817196c3778fa79f4e21ca9c9cee926d335dc37793929dd30c243a08ee89e5722e44568fa525f210dc9c394971e1250546958d111e37196ca1c48c786120c5468848b99f4a4be47328dfb1112196c1e78437292e53746cb48ad9f4a4be417d832f06563c24a1988b91a0235846cc8dfd085a087413b83cf068608d421b93870dde09c44568f1b11b522e697c8fa505f60cbc1959433117235dc688865b079e4da245cd2f91f4a0bec197832b1e1250cc32d8437270e502ca2348979132225c45c88c7053a3cac1b454479a5650e61e794dca867399467f8eaf1abe365c6fd8809085a09dc1e7834311b93e967d28cb7086e51aca12c1ed186950861f9809ca8371f042c285d8a0af189c82b80029f4b10dc7d25415843a0c5488653938e820c248d2939323394fa60f68c129f4b3e9422d8480a39b08f43b182f29f4b3e9421b946aa27b51fc8e64fa59dde4be4195832f05f64fa489e8ca51922196c13b821d085610dc7d29413853a406e80d88b2a27b4fa497c832b065e10dc9c381ed1826309c10e87410dde44f49c99136a81708743a086ef227a1b5489b52f9916a2e741f292f8a80f1c6c058829ea5f3501c97c845d2531501e45a8be70cb62f945ce9407175a502c1928b7726d3087421b93870f961bbc89f8873226e1ebc9b49310a81722d45ce8bad17ce196c22c94dd1715501e45a843728d64d1e5b081ed16914be645a8be517ce2e2c3a083090dde46948ce86d5a5f21b549a35405986a50060f68cb6a7d333fc9e1c1ed18f53bbe63e8ea183da340245ac8b51d424fa469f9326916b4fa445a93c308c60f5407b8465067a3bba9ffc34310c54f0e750844327854fee0bb823b07894f0e75088b5039a49ac333883f278620f2777c3f727d23bbc8be53f9a6b651dc0ed53f788420e8c17743b5876a0b8a9f4c8b50cce3a8421a845f039a49ac41e92d927871d643af8ae1839a4f0a3d6cae10f594f0e3278e74a7771bb417b4e95886a3a527c7d0331f1e1a7a957c1fb15a13e867d08d2a95c305a45704ec780320d3c9574eaf9d5e365a1dbc0cb02a6076a094c3b702513a869e98ec7116a03dc22f843308fe53a424083cb05f64edc99492fb0dde51acacc93c327760d0c22782351d424fa446a839b0f821f3441e866527df07bc67c53e99162230413980ff05b53a8675088b48a0f141c11786bb1031496e22f925a830b3e240c253e38032004c07a4f8f81ca007407a4ead9d5a09bc7c753d7a09e41a41338eaca76b199c2a692d89d8f3b1c9e953ab843a43ea763c8b501ee10dc22f8ec709014e5e22f843710761ac49b4c6af10314cee10e86ef22214cc637783e5222104a60948f38a4fb388c1018cfe9e731ea41a94ec7a5420ce245ac8b51fda3ce422188b524fa07d463e8d3f0f3e38a42a186b71cca51aca748dfd1b323b1c83382350dde090437c9144a4fb22d47f688b51ac23ce4732831b03ea31f469f8dd3250602a46ff81311c521c44221946b2b1237f27f6c1fb1c493ce645a8f2f83de340245ac1fb11693b1622987cf1e724cc4a7048b5916a4cec76293971a7e38a42a186b70f3e388c77790670dde1be48ce48fd885a49f245acec51c4623f469b933b039a110c32785431c5237fc9418f2f0f5e04c405488b51bba114c9cb8d3f1b5a10ac1ea954526e626349b448b5a6764a0c05485431c521adc7628e231a6e110c797864f039a23f49cb8d3f1b5a10ac7f6846108b21efc1a8842126e609d470e82a1116a54f27f6cd3711fa388c6bf8fed2b854e5e7629326a6773b149e9527d8c825212797c7110e3612147074ec5886e4e5c99d946b1d8a53a47848ec71e5e150c714879f295637fc69f86b7013a141c0dd927c9e5f53a4763843728d64edc9e187410f96) (q (ReplayFast.packedGroup 6 0x211c96f5557901209dc99a8858a7af11640f54ead9d5a4f5aa8cd51909c2136c8bf422b845208ac003868327093b9e2208ee68b6719642d9485d839a21721d2c4510749221e14388869e8f03c47a3441f883e000c3888413058913ae32784eaa8af191ca2b42279e8a089a25cc42b097154b632b952c9bd7114c6f5552f859654baaa5c4532b195516215957ea4eb10fc93a402d8d1e00b2a72c44d29c945860f981f913cd406e8b0901b22853e960ff8fa4a95315b4a5453c98cd20bb2583c1ff279117962f285ed160d4d2e1098ef685d7053c175407180e24d2aa99c46708413ba633185d08c5318a4774552b8022001c0684ff19eb607821c0c64f1bfe0e04a834fef9fde134c7f85519a30613548c45515a35a13548d84049809212b2a88d4d920033fe480090089fcb3fa47f184d31fc9133634184ccaa0f10f440f54fd882a10341c254f78032002c06a54f3824e0572a71c21329c553be327881ea99301b4a64531788624c5a7e2cfc522e5520e3349482a9d72dbc0ef54b5a96a3c6a76ec439044234ec76e8382a9b353648ed84d523e5538e10b82c0a9bb53647fc900189a64002a6cc4db09c24742a67c63b0c72382a6c7c63b0c72363a8b9d1731fce098c8804c3d89c230f29c9c71100050bae2c682ea84d309a49c954c9aaee512436754b98c7618e45e654a9a9522144a5acd3f11c952b60bd8ebaa953214478d5499a56212ac42f86bd0711523e327894e8d6b1ac435a838482b305642565489887a1a9aa42c7cd21b5220631e863b0c72339a024c0491101520e994814703e62cd2a3cc7cb198951a64358804a8cf07e45a64edd88723b72579c63b0c722bca72bc5e70bde395aa2fd47d129509ae21e9395103d056621d81590086076a134c26928be09541358fd2a8bf09a47eb82511fe5516631e863916b94e0e0ae8f22a1df3f149c14fd5a936201a7e2d0ef1faa09247e250ef84be094c877544d848e173aa23cf7d01b150ce2fa8e02a8630d2423183be86971aeca2f42eb86960baaa12c009000e03d29e4c1f3143d33762fa8cdc98db07fc0f98cce816f07fc0fc80b686eb17dc2f38c6c86d70dd41b550f1869250c277bd0f128264f2412782671ded504e878826f04b23bda9e4cfc304b643b2878d0f12792092c1318ef6a79345341268ff2a1e3444487882571f8d4f1e9e393c9049e099c7ea53c99f8a096c87753c7a24e4024126915e910310e4021804711014e4e9c99141228a09bc7e85393a7263fa412c8fe0a727096c12b9174a707450c7f3824d22014dce266868f0b1d4d5e0a781571b3901ae035806d1d7523960fe81ff11c93a360568c86917f3a3445f519188760734522d26b148a10825e1c5ef0bea2f0a45fc8bf1a0e0c4c5c0516185a20b348b04e8d863a3a3280dc2d523213efe3798806841f031c1074fa583f227c27d1d18f206a0a648804fa18bea0bda795c5f71e5506ae2fa81aa9eab113ca704f418be234ca78dc669264e07e478d4f2b8bde313a78dc1ff167d3ba6317855898db17bc6364e8d860a0c445b34b238ca216ba45fc30705fa2db244bc013000e058a1d2c65902de07aa16fc69b0d121efa09cd01b2ab504a616f92a10cce117c96c883d0eb21d7c09483a51ba22a4c15b8d21112e04e465b42b788be0ada44bd2a11ade11545498a970cce4b643af87590e72117c41e842f112e368411a88f7117e4a4c21b8fa302ca556c32580b11b81225e4569424874b0b7c33392d90eb21d7c22f883d074a073421a926b15c10e9616f92a108be199c96c87590ebe04a415b843705be4a84333845f107a4b643ac875f16460e94749848105f6225c6528a8114fa35dc688821d0dde4e1c9cb816521e2192c6c98e8d028602c4757c71b2b11225e16f845f2542199c96c87590ebe120417d83a5107a1ce41f28e930f82415c9c3926b1cea192c22a88971a5632446a98343085a050c3dc94e11a4a0d9244bc21d085609dc757842b198e37c46f994870286225a757c2351e0252a21d2c2df2542199c96c87590ebe04a422f883d1d5e073421a929d28d611fc19783a51d8e1084a21828903b600240b04eaf85be199c95092d90eb21d7c094845f056e10dc16f8b2325be51ac9c3939702be3efc30486ef2112429410e8d590bc2354a591c2df0cce4b643ac875f08be20f45918eaf027233fa757c2df2542365c33392d90eb21d7c094845508be20f43e087391dd237ec75783cf0686538446a88c111ee357c15bc433056d23de17e88f69dd30b7c9e188ad87e61c72094c45f107a22d44e78129027310d45704129916a2f945c58309173a117c41e87c125b21ce409c8e93175a0f3c1a1844f046a538446a88c105b20b6c13a827716ee10cc0f286ef20ae4e5c2108129217904e645a8be513a6273c5ce845f107a1f0496f8bdf0dde0f94456843302720fcc32c92c703d205949cb881917a218dc8dc8f5517b21ebc4a185870bc2200c8d6886b0a4a187a09cc8b5173a2f943778bdf16c22d2409c85eb272e057c30490a4915b22d45f286ef17160c245ce833916ee087421b9387272e440a16fc8b5115a10d416f8dd11ba62e74ab48dc1292e11646b78f1b1b423cac1978ee89e5735bc6d08dd11ba634849e394b89e37525c6b783090e82116c240832f0dde3484784cde30e3622e67a0899085bf22b421a88b51172) (ReplayFast.packedGroup 6 0x466a58cc1d3223a09442188691002e0fd4aaf824316320d2422d94531d7644841978f529633005c348955f04862a041fa84310d362ab41ed82351632463c38e87e0a31f0f6c249849722a61f2c596845f0cca44842e781b70bb12c6655686910d362c643f287cd22a544863488689002e003cad5847b04860cd419786f9045a3bda811c33527a13c8e79191212045457e39b8e28a2b7003c00e956310a203543968e28a2af07d44e95023a04628d2820c43120813c8e0988f231bfe0bb27f7cfef09b613848d550d790ae22d2852c0df1d593c8e86b90a502621a443448017001e1a6c6ff843710a23dc4a358a81155a4a948ab83351e464f4404e822f165a1f840e08fdd846a1f2c8a390f704be3f728abd11d1469435e86b89d3224207bc51a50d78d361a24348869714aa005c21b90d722ae456ca3594970e6e2ab495286f915020cbc97b515b886e04c4344800f0d36455c40c8f230f7d455e86b8afb224228d434d86890d221a5c52a90a50bb604c44238b2d161a050c54b83f52abe2a043b3874122ae1804048865b1632070c42c85870f92059ca8b51578d361a24348869714aa124457486f709361bb48f350d7a24228d409880c914ca10bc86b80c914ca10dc34d86890d221a5c52a800f07ea557c791871d15022cb44048457060609dc8ab8711101e0e241c3821b068256428abc6910d12124c24a8491251215cc08d811915d21bdc7f240c9892a124439a80c925113c8e21883f52b32027420a832f1e4544860988dfea14b04c46ff8a3502622c340a190a4a1af2a5c0a18b0ca14b00bc5748a35214a435c88ec1ef13a5435e04881caa14b2a5c1fa82eca0e307343279260a0830d241f78386a06b0d241f7845b077d408e586813b14053e7e4a4866c94474b4433649e793ce27d40f68a2293cf07dc0f889e6950707ec4fa4a5b81f603fc7cf46a19f5a041481144dd839a1924ae744d7864a4a1a257c0df1505121e2b1812185ee00be35084870242133c3488689005e51bc26e8a5a805f00bc24886a1092612bcaeb84d6890f121c01785f115893e8e1fa9316991311749834a5ba7361bda2f2c3350139121e2f284930922121c2578a5a890f133c24385e494b7575c350c02f0bea17c458645e5805e04840078017099e025c26b84dd14b61a8226ec4cf0242005c00793dd012e00bc348868909261beca1385810baa179226bc49109ba134426b91ea89bb124c24891d909ba47f252dc1210926124408e846b2b411a8624984912b19165e0f881fb134515e6324867c890f1a4434495d2852b2afc24d8ac484a34584644402f899e1a4434486fd0af20a5400780170d221a242498491095e1a8401791db04aa455a017c121001e005c26780970922296c089922b052a1a243488493095e1a842bc8099045e0d540c5848709a6457c8209071041a018412891b5036a120c1bc90d7240e42942cb802e94b7003c14a80170d121a442488493095e1a842bc91f304aa456a2bcc00f002e133c09080970926124452d8579023a461a52dc00f0d12005c09084cf012e1a442b686fa852b133c348868909260a5452d86fd23e5296e24982952242003c00b8121099e025c08e8261230d0a560078017099e048404b8491223a0a542bcc11d231a134c8c04295a23a3e8c26786890d221bec00780170242025c248922b023a0a542bc82c3206a460452d918e9f47133c3448691223a003c00b8121012e48ac08e82951f45447626786910d121bf488e4e3b886638ea88ec121001e005c26780970922044c04c911d224e09748da81b528f5296e2938a5aa23b134c88e4ff9951e055451141218922124c7fc9001099e1a4434486f70922124c7fc90010f2a0482800d4d909b2138c26f91d29ff33fe4aee879529ba4002aeec49109260482a6ec4930922577c7fdc4d109ae3fea800c493092240027fcc6890d22133c7fc84910926537437b90089ff31a2434884cf09263fe426895dc9ff3124424984cf0d221a247fb8ff909ae1bdc7fd45e58bca2c642ef8b0cabbf3fdc801c4dd2005577626e86f72005576e2a082b901a9576632f8634abaf125424b86732bab19e431a55d38f2a1bdaa56c3f1295941b606f906caba30cac91e46718cee19c493055cf8cc24982ae6c1f903e62ffaa01c50d05d10e9e1d39402ab931c1c38582f4ab871a0c3468736aa3310d4ab34fa9aa32042c0818fa8aa33417407f8fe69fcb54647f255bf886e11ea253c6ef0de638f201ac035094d55fe323957e92a301944a84f899f12058283dc04520f556f63f58004a68f4ca4a419346ab6b3c6c9938b4903ee2eea97ec49325f956c647293d3177607c45b0498b816e262cad4c1f703da3352abfc4372afd569e33a85baab4710d40ed559b88660cc42404f8386f63e0a9dfc06500724efa090c1212b36401a74bce9704ae092c7e755a1a32a462c2689184ab37476426f91f68243048480784d523c5048626884d91ffd00be090802eab2f092c8a4558f88ba565aac6d1b309a246ba42dc6cd10b54e469c88dd0aa57225cae3541faa56507a7e4d58d1f923fd41258fd8ab1b5634131825721e55636889824d229d561621b8818aaff214c40d54b1886e52c2abec6ef07b6201aabdc86d1299559618c846caac710dc4288e68aac30f342364cdb87c2336a28dc7230a35557622c953caab3)))) (q (q (ReplayFast.packedGroup 6 0x286c419865325da264c4958b0d0ac212ba419caf7108e2bcc419815a943710dca298af715e6056c0f98a1a9faf0c547694ea388ba0cb423d4c89886a514a43ac71b10e92c665798b18965b2bcc0ad928b13452bce243867515e52ab6237847506562ab2579c5ab0e22121c337909486df097c12482611fad009e013836f0ad2056a4e9d0ed21f6094c7e14753a282093c8ba436f93a60dbc57980270ea6194c39c8de3132624ac2bf8b0d8cda0bdc2ed802e852b0a5455d4a6587e649c24e9c027134608c453249bb87ea17923a9c0270ea607fc56d8231106707cc520467787ea027224bd10d226e095487c41339ffe04cc803436f8abe009a07cc8472531009e751802701f20dbc24b8e2905d9125e323911d082620721b7c0271d462c34419836f0cee2cb4176436fa4c2073442282ec81f303e434b86890e6e009c2ae86970d121cdc2a0928305d9052e532815a8267134c80b40279d4604cc013814b086e206c16f843708be1c74a53836f20ae2ab20a5c0f902961a5c34484918c961cda0a5c6271d46009c099845f086e1c74a539585155a0dbc16f402781f21a5c34480270b56157439b4027804e2c62099c8471d45009e7518435039a117c07c8b0d0d2e1a443448021002e003c00e86670eca274c1448421045a1be4a0680270ace142c19c814a804f137421a845f00421a6c2c1860f0c0a04cc013811b18b60d4a099c0210d36514c937835281f33a8c07c866720e103e609980f909220cbc176449181f2159c0998ea302b62c34249849727920944219845f24b611ec4168833191104ce2b580f99d462c3458c80f9109a199c22f883d08661a2434d9311026617fca3593768267124c00b800f0922024c2b1867505ee573c09989ba81f303e433a95cea2af0c24932511d8c8e573a84ac00324c142360fe815a9db30c6c3ba4ea38d221a5c3b38b0d0d12154476c908d0cf619d42ae9261082620743b794e901f126ee4dd8ea2a11b3b642a8815b20e2268a76cc5510ad63b64791d07105d93b6634886970ece0cac58685510ace15ac249869b092e10dc30794972b56514c9968c89837217643024b2d906641c2586cb0d0aa241c24b0c65303fa378c4b08a2294cb07fc5324b27864a322258cc9a302b52c36243815b0242159c4d1c1f303fa268a574c43508f52b460fc81ff13e92ab634b801d090210841978288952f07f40fc899c94cb07f44dc4a3b83e628ea528c4cf0c1e00ba51ac2df2055009e3328493092e05ec01347538ada124c00b8495003a199c3a985591cd603d2501c72b1c51274e0e6864d24c113b61f7847e895f18f431d8a288297005c00e80f502963b4c25789ab0612276a257c321095d08c642885431c521cb4ab1864f08861a2434d801d1bfe29441d0415b89da2b440ad8a3515d2274c11888b522b64a0a118c4ed15a221441188ae909da2b440ad8a3514062c3421a81cd0d22008434d801d0c9e4a0c69f83a1108e2a5c16f8ee7165a1ee440f9453055e2ab43f083530f960f4c2108471239508c659384ed15a2056c51a8a030d221a24007946524722a5c53282310df2423423c927e95ef10d43278d3f05be150c40f88511631280e501915715d32ba42768ad110a22c9c423815b146a4a0c6ff864f086a008400b800f003a083ca738b1915ee299440f871b0ef63b6422d8f23022e11e48904f2389da2b4459386910d1248f454b86f924fd3b6659686910d362ab43f087cb00092ba62768ad102b628d4344869b1bfe4a0c76c854322b6294619a9399013921fe10794e722bd13b62768a9708d20bb469f887f140513b623484ed255e274a276c3e109da4a0c05484430c9e3c8c34b86890042005c007801d29ce031c5328af715d22c9c39b83190e36294440f4ae986aa003c34484ed29ce08c453283e1043a2ba46ff83550042425497247918a861e4440f509586aa06fc58682df0f72445a847c64121171ee492f4f6d8c9e110c7148e691ed940ae220872d1031409622094c69fdf087418890fa95d300bc2bf8ae89edb1cb41d04f59803a0e827a9cfef2a2a3fca76cc8b51c52274c58cc6970d1255a4a7387369503211c094415b9632074c010800f02c6056c76c8b19152e3c8c3488689002e003c117824315020b7c84a908f0492422a78ec85115f71cb4ae04a818f722c320adcafb1db22a0458c8a9703a63c8c34886890042005c007847508f23d4c19a8331045e090c4e98f5914ca087405590252056056c11a8f1c9ea72bec23c8f5295f73b645408b19152e1a5c34886890d362bec52a8f6d108e2cb43b387410df20f94848c6ef2375423634d86890d221a5c52a86f9211308749984f6d95f63d4e58c81289e3b51ac5564afb9ea60bec76c8a8116322a5c2168f23066a0cc4ab189d314ca2bec78e80ab0c8655ca7a9d537013a1a6c34486910d2e295476c8a811632211c596876706121d0454b83e522f13b6676c8b2d108e117494c832b065a22d44e94ed99db2117458c8f6d025121de39688769db33d4c58c81d3152e0f94344800f045e1a5c348869b086e214452a86f90dde3b649389111043a299276cc6ef152e3c8c010800f08f20fcc93f815b14ca422476c909104fe09241d3908c9ea71a240078b19045e208454b86970d22005c34d8aad270a0f3c3f087cb10a2295437c86ef22d244d412491bf08f2) (q (ReplayFast.packedGroup 6 0x11449264abf86921ca230dc52b0c36166a28dc2870a350d6e55f8dfb06b607fc6ef4b038be2126c31f85a2958b109466d4abf8ad62ebc1ad81fb1bbd2aee17f897a94df1ee4a96435b86b62aec5378df5158a2ebc55f8dff1a7e539c0988da31a5a1ee4ab88bc512912b161ad81fd1577214c6fd4a6f988e2c0c429835b86b6311c0fa81f915762eba1adc35b1bea29bc6ff81bb037e2b148074a6f9bfe0d6c6fa83f51b461ee421a81bf158a485471490670d6e29ba562c5ef0bc237ec5628df894df41ec37c81cd0a8606643df87a114de44b489b87ef227d29be133825f14de4674171824086b702743cf8b0d06b6316ca398c47160707e46fd435b886a292cab4847f08ba027406081171c52150cae1835b0d6e2c0a586c435149655a4696847f08ba02746d193f9043a446c71492832b86045c1208e969607090437c8ef695ff1ab441e4af38fae1f4434f4adb897e3ba2078c27f01e1094613f80b5064e03c6177926904a20afa053c27f017a03c40534ad18cc2213422f883c9597199441c4ac58cba15e255fc655157715ac6fd4aad908a10f440d4a978cc2191c41e86ad107d2a3e3248d84872b1d7c3ac869e87230e541c891468727431c1c990ba950722d44e74a6b811e0224011400f814200fc00746ad8dba20743838164806b1ab42c9803494a3043c99e4a458fca43c43ef4a418086013c25986bd103d003e00792429477003ca75426b801e09aa514c00f26ad28460078a44941b003c8c849f7801e2dba4fac00f258d279e00792aa93c3003c79849db801e3cd23adc00f0eb527360078ec88e97003c3a549cb801e3c1a4e2c00f1d9526e60078d9c935f003c50649ab801e2c0a445c00f1115089e007822690f7003c43d4149801e0522390c00f0e4113ae00784ea805b003c01649a3801e4ee24cec00f272925860079250927f003ca80485b801e4c72354c00f127d059600781648d3f003c34f4023801e008a34dc48b10b5044e0898db6878751241e1823e8d2f009c9f48c9089c7138c17b46918f2a1bfa344c4db05ed19c601c8065035e02522cbc85109bb415c2104493801e118413f834924b235d40e8841f1efa008c0358f92890f106c2088382805f00bc53581f119210bb610e829e85bf003c06093ac852b013c969881e84a3003c35d887a80a7003c029804a821b31b40868cea82b7324438d8cfe805f07cc0ff8c86804f07cc0fc8bea802f1094a85400f805e009c0fd800f0ad6272a007c00f004e07ec0178017090e17fc0ad856b1399003e01381fb005e003c26e856b13c1056e32d802703f600bc24385db001e005c6d987c929ca15ac4d7414b8f925392017c02703fe056a007c0270b2e15ac00782ec804f052c2b3814b004e15ac0ad40278cd2003c1768027052a056a013c00f004e2b6c55d802f002e17fc1284295801e005c0a58ac50ac22afc31f829503a6009c56d8abb005e176c3299571129224946ff81311ff21ee42d14231aa9237fa013c00f157600bc00b80270bfe19947914027801e2aec01780270c090826493891c8297082400782df15b608c4243814a85bf003c26e814a846308240078231029609460078acb1042073400b86910d3636cc3ef8a8f05be2b143e487b90ce248ca118c017001e17fc0a54209801e26e40078afe802f005c0078209137207dc4ce4209801e08240fa89f48413003c1038a82816b09fc19382f4804f009c05a911c8243288c42c40c98cc220e200bc01702b6121c00789e70cde41c200bc66914a2003c00b8abb041227da00bc00f0afa2b440ad400f81920944249832f0866117c23d8af302b61a5c11886910d12003c4b080170d5249bc5088a3b045e1be41848ed30122070409040c98d2e2bcc0ad865501911a5e1288af3004e2bdc00b869692c32bcc34bc15b0d524582064c0c9092608c4579815b0d2e07cc3548a3b148221644c9856712562c32354c49329ce094234bc49304a22bcc0ad94e714210326249825115e6056c31b863d0c761aa40648a28892b179c336449395e6056c4d1849304a219340678b2c89272ab411889db04a22bcc0ad80270d2e1a443448493092a1a6c4e2863b152e005c57b8f8f135615647b5866713c21d044b04aad95e642324afc45b155900861f792b6803b194c42c401784a2009c348801708ba0c9413f8a6512bd005e0108017001e0074a064af788ba0c9493c4ab1a28e0b548d14a3594464bb2118c2510662003c118872d2ac62144ac28a350ada10cc992837b01392a7e1f7871c895f211c96c4251953e12bc5798250955b0fbc3674a9f8d2e1a443448017086a08c43278a9f0e6e207c16f8aad1bfe0df494195ab0236046491e92a50df209a2556c4350c9e3d6454fcaf3095e056cab48a9695133a0c537c24d04ce45aa3a9d3750ea60974130824922991d4e3a9824b1df1286e9689570895f286c2578b1894974e2c04e4a1b886a12bc007801d2506193c69f80d50a820b7c40f483388ae555a257c4af106611e42398477023a4482419c0170042003c00e84af0656503419a811d0d1208b434886f900421a6c77b818107e60fd41a98aac895f15b42579421013a0fd450d86910d121be4007822d0d3610dc240845f0fc220cc3e58a6f1666505454f4a1b801e1a241168ab1149650545444833a44e44fc13091a8895f2bcc0ad8af70ace) (ReplayFast.packedGroup 6 0x524404e8957297d290e0468a430a85284e345869d1425290e345869d269e284e6d987be8e57191c345869d0e561efc40b4a07a61618d24f6cad314ea1d0456b408d811a214c765408d9d96023434985690d16158c37b80f7042a003400a869d042655fc3df809707ea3bda046c56301ee1a4c2b4868b0dee15744f68699042e086479a84370b56281c39b8a5b05ee53a43769033011a10842378e968133085c10982fb140e026422082be940f085c1098437057e00924f6c0f7001a006c2ae80d293d7213c78349e993d207fc0fe89b493d32b340fd89ce93c711cc2b594e7095122e637787559172378a1c5c4650715102e9c994e2872707dc4f143918cc22e921c5c75505e10a36422854281b3193c0ee409981323cc44d2831913ad02664da8ad306362932012c0d90132009422e845b08be1034349868b002a007c34e821904261f841468a6d150a0bf41c5817f07ea0e0c0d992cd013a214437c438b842a0e441fa8393140d0a3634e802508be116c34987e101b2026422e8015003e0a341fa817f0716085410987cb081627ac0b490b9049242fa205c21505fa08d44f48169217d0e2e3e5838a872708d40b490ba871708548a390c7046a05a44f5428d8d3a009422f845b0d261f8406c828d07150e462058391072643021c8c39707224502205d17b0722431a1c5c7cb07b645ea146c0250d3a117c22d86930fc2036410a82130f960f6c8a982492231036604c802508b6036452440f5842a084c886959722f9036622d845d14e60bf422f8ab3081a1a4c10a80150d3a086410987e108160a341c2838b01ea11c41fa8ed52352172c3f587c901b246542fe8aa68817116c34e845f0d261f843458215042643ac885910d08e21d4c87d86fd04ae1fcc7e0850f22010a3622d869d08be1a4c3f0845d14e60bf45598215002a007c109828d049e092c2058ed522fa46a48ce83f50f924d9c0bf8aa709f6143c2ea440b8d261a2c10a821308e21d4c16ec7950df10a3634e845f08b61a4c3f0868b042a084c8a4914708e21d4c8a086fd04c61fcc7e8850f228503d6206821904260e1423891a68133009422e845b08be026454e8a6d15662a1410a821305fa08d410e90ea81330a3416e802508ba005400d80f50132116c345869d081629244d8830101be1efc831440b804a0a3416e8809088a102c4d689a50f960f4c1a1886311a25382205c69d004a117c22d86930fc20a3416e845d002a006c07a80df060e1f2c83242dd804a117400a801b01ea290c53889a908b61174539845f0d261a7410987e10f960874829810322150a3632d8099004a117422d8445051a290c5388a7308560d0c10e83cf06c6230c91f948b14e50a36205856b004a1034345869d051a2a4c0f982dd14250a3632d8809004a116c222828d13da50e41098a49142f087417e910c93db009422d844508e250e4524885107ca0bf4791428d81b24ffc146440b804a116c4c6840b150e4bb473e8a930ad22a62205c02508b61a2c34e840b0f7e55fa205c98d0cb61a2c34e840b03e64bb442c8aaf142e21443df854285bb193c3df82dd103d102e5308f7f15510a3653081f913d1036655481f913d9026604c8a470f72297204cc7af2afe009422e845b08be1034146881f0c9e026406c428d8d3a009422f845b0d261f84388828c85bb1a6434585432ad2214439b428d8f5e55fc22e845b08be0364146854301330b74329809903e6284a04cc42b0f7229e404c8aa485bb2a743dc8b12851b117c22d845d0f5e55fc06c84450d321a4c10a885108e24c8c1468a9d15662cbc542842b06860f4c181865504ee45ec8a091791e6e102c16a8397114607aa146c8090ca60a345578a8714e60c0c42c842b04ee0d644c6428d8ca6084c3e592ed13222304146821514e22a6413b830315620b72146c7cb08560f4caa5917b051a446206ccb29155229f406c8a929eff09dc215954a81b310ac32d809984ee552a012c00d042e005410c801b086e377c210804b1efe03647fb802508f615cc1fa80989fef085c10c84370842189c0018711103e1a2c34e87be9f9f084c10a87531f8b1a4c34586f89f733f3c12990f8804b084c10a80249f6708541098fc49f6308541098fb12211125e10a8213092d3ec6899825521e93e4e04886fc9f1f3f8412691409eff003400a801b039a03440254a31842e086421994e327261082254cb07095228c27accf591efe064c0ce90809eff3d647d9818d1f713d660d081a9032e3ec279acf591e6a27c27acc2070402287a79ac20313c53b2e07b8eca9e630c5c1918a6694b707bc51b46a194b61a82791c6930d160854109875321f6450437d824d01223f8266dc7cf19b53c1e006801b2a5239a406a41e9801a006c06881e91efd3a5e349868b001a005404b86fb1d2d3b2e7658ef983e207ec4cf4ecb943e07bc4da4ec98b9e17443e081672a3d3a5e10a934a90ef0ca443b4ddf839a110c9354da3801a006c068946301a9367642b881c9a5b07346964d8582c6070a696c45b086a49aa66dc34325811c3e38f8cdb107e1884315881d08221c3a66dc40d082e2074312870e978b222c96247d78fae2b2a078c46104fe0bd40e6843f08420d3c1a880f1017a032c0114b6f97ce1f2c5d6487b85ea21ec1774b33a7822bda596cffb1fed2c66008800701a52c360b783d30f9a))) (q (ReplayFast.packedGroup 6 0x7e00f81e90d261a2c34c401f83d226c4012801f011a26d45268a9d0d261a2c24b86fd012227c41f6803505fa1b4c27d8a74806b007c0f489b1004a2a7404689b50d261a2c24b86fd012227c448091950be62b0200fca9d03d226c4046800d002a007c0498a9901ea06ec01a401f8d261a2c0f484970dfa2a744d88025001a007c0488aa901ea00d41ff837d0a860572480c1e9153a125c349868b12012aa6188887e954f0fa40834a9d83d208541098ed5042a2a74124825f1fbd2a7610a82131f712a660f48025136a0c444d246d3842a084c88d824922a913ee0068217002a006c1fe83ff08c228341c9403583d2425c10a81e904263b5407a849722924434349868b002a007c37e938f099e143c27d9185232a462c01a80610da623d497993e709764e0486485a5235206d49d74a8988ae491a4ffd01b20b913760f484dd1bbd267e046899e8f2f112c22c8ad68f1b1e5c3c68e288df71bec7d281f713fd297621d820e93c718f43208b0893a709dc78649c18e360012248c49110351cae20c862d107d1bee7d28acc83d307a408e8a5d13a607a4349868b042a084c08a856b0ace1bec77b84790952215c4e089e30e560cda4f1c1e908e6278c19b4a5d93a607a4349868b042a084c08e85670df6273a4f5c24b22d527a68e09155049e446a4e9c56d03d1273e5448e8321f2096c89b49c1842a085c2328ec28e57073421f926a8b2f25a43ba4205887605546d18c5a83d3165c046800d0426006c04c89d3136a07a4220843d0886269406889ad133e0f7c10e902f040a02c44e789c1109e1caa0f4c1e913a627a20f4c08d13a626d404c89eb28e207a24e9c099011a006c52e899f03e615a44e74597842e086404c89d3086e11bc2cb49d3813215a404689b513a605fc4cf49d38132006c52e92831bfe110c3c889eb06fa0ffc04689cf136a1a2c34e8099040a267c69f87bf0f21041e10a821313a6041c7c74a978c96207a1dcc6f100fe13a21d9c3b9076610821bdc37b03452a4e34a8736950f0ca49344a85888653ba541c3f30fc529f60e78961083d0946230827f05de08ec220825112c2073c7c842518882118413f841f257609424f0c46113c129e604f9274820f0bec0834a738286423a538c4d91ff51c3e421870e92a300e44a8402188b60082533c65b27ad26ae20b89aa94c30d6c664435988560d6247fc46127ed101622788fe878310141e04a0b882a282a52dc43728ad29560e78ec6948f10ac7cb49e19e8a278251dc4651d7926160ab8edc8093261402449e7887628ea433c46313cd1006200886694870f2ca094a3d83fa4f4a51bc4511d11271623189c4805b1a74016451b8cca4b2c28d8af294631994579883c945b116c1494a138cca27b621b845f0e6b211c57f84ae819f110c9338735019e28b495c875093bb210c734472f84fe1cba4ebc34f02e64d324e3c845152d26a62208735298521fe17d887f081726c4220840b135126c62208a5a9353085c10c84dd25b50406080842093331194210487f85f600945268a43063e26945338025149a07fc2c08a608d4f0d0c09f46998df2125e10a84970d324524127919c8d330924130916a89bb103404c86990d161a747e784dd0c9e539c1078737103e1a9c3df44dd81fa02642b584a8872713740f8839289bb3d0c50f4181908a12a2083c2150426274c124825f1fa503f6349868b042a084c26e86f901fa11cc080c4710ea503f634984dd0d161be44238853086e026434c8215042e08641098ddf084213bc0c0832b08f2041c3b380fd1f0a3afc79482d5020113be518802489bb10dc10b821909ba21fc04c94a708be10dc2778999147a07cc2b58b289333117c22d86990d261d9c34582150d3a084c3f086f913321f2c89f916f049e489a4ccca730e82488a43fc43709de28dc04c86990d261a2c34e81f30ad62952277c0990d321a2c43f417f840a273a04cc08d013226d40bf81e983e2267a04cc08d02fe267c04c81f3139d02660bf885303d202642d58711011a10dc4cf8693042e1a7410c89c713ba07b44cc95c513621f843e58f990842117427789a8938f02346728e8a89df11549d389d682ff02344eb86990d261a746ef817f1a5a117c22e89b113ba26a43b3874109de273c42987e1293d13be0468ddf08ba26a422f89dd003a264c495865b2ae2271a0bfc9e9011a26d49418ddf13ae005400f84ef108a0a342328463148e284c4d4931b136205fc4cc830d1ec913be04689b51bfe04c46ef844513ba196c0fb89991b66284c4d689c70f7213bc4d4846113621f2c536927b104d13be04689dd136a275c34c869305960c343a0876713da4682046c4ef011a03dc4f44a6d879a0d0c9b74a5b8e5a538a1c5c215042e0e2a43bc44110ed13be04680f70036296c2778a5d90a2558c21b864f15f60e8252dc08d14b6377c0fe80f708ba40cc34c869308be1d9c345869d14fa2a0c52a8b2901be11cc187874120c1296e04684ef83fa13ba523ce2903d11e46221864f0f21290e18e8313149927b6773833a811b07ec0468ddf1486213c429884515a62b5c5238db314262a2c56087b90cb627b42308aa107a621cc3768a498ac60bda4f6c0f70d321a4c53a90330ece27b406f907c948f290c429934e9487290c04684430c8e03dc00d879f0aba0e82521c08d0a86191c006801f1486) (q (ReplayFast.packedGroup 6 0x25f62ed876b12fa256e2b48b1a8fcb196c48b44cd895a12ac00384cc8f2f256c2cd476b8ed618fc0fd856b13911dae3f2865b1012148c2b18489091e122c24689170f2e243448c898d1bc614ac29480a90ed60bdc94184e50bb6267a04ac06901291f9652489b50912123c245848d0b8a2c54376863f0be21394487891b124a14a42cc86e18e221ebc54245c5888619240e685630912122c146884510ce0b3c71491d90a9a032437087a10fca09442e249b98a5208242cc49b583e2148c4cf85db0ac61224247848b091a289451f81f713ca17fc5158a2f0c7e196437684e5108a243448b8f8d25923dba4d8c8e712e126b637684e4934b1c6caad499f933e268a249c4190826124a4cfc9a50cb607c42b18489091628fc422856b25421c844d08a0f133e47624d2c3730ac61224247848b091a07c45128a2b147e18fc40488e3122e264c48689191bc614a43b585f109c9268e0f88a26933f153c836499d88ca124a4bec44d12db123c24587c92a7a195c793480b86920fc4405496191c248a24a1c797126216c249fc9250b3524062218492801b0c9c006488b818e2bc243fc5af2522263caae486788c6124a418c48f091605ac2d848158f5e55fa408c431261d167e2cf86130b450ab615680d4881f09fc207834f05822a1c020801e89b7136c8f584d523f9136e27084db23b11f9e39688431c511e5e246848f11c116be30986110f9216ba3bbc77712da378a3bfcba303fa37723adc06f12f91d4e323881e8e9753f475d4735829a0b7a390c6471122207440b840d087a1af43f394288df7109cab246d38886523a345c45f086e192c3454397a2c60e5c86e46ad887e0782354c41524d91a7e232832724f11a76a738d8d2b8638a234cc7071ecd094635b87090045003600682508d27003453e468b801a1cd228dc00d13d913ee0068a1289df003451844eb801a146a007c00d001d13760068bc4897300345354395801a0e52254c00d15e5125e00686ac892700344e340f1801a03c2205c00d09250b7e00682de872700344f3426b801a09aa1c5c00d14510bc600689f685bb00345704261801a4bf212ac00d13e909260068866843300344ed4217801a1d6a10ac00d1399084e006874a840b00344e541e9801a27120c0c00d137105fe006888a82cb003473a415d801a1c820a4c00d09d5041e00689a281fb00344ce40d1801a258204cc00d127d024e0068148811b00344a14035801a1aa2012c00d02c9008e006869e803f0034011401ba73a206a00acbb503e22d6a006c01f0036213c26e8015001a02641c9401b801a005404c86fa802b07a410a82130ea61a4c34582dd003d003601283e9001a07a410a8213002a1d4c349868b1f26041a006c08d006a007c0128aa9002a07a4006821300362054221843d088226b406889a507be3cf201ac08d0426085c0f48215002a1d4c00f86930d161be43c482c1012600d40128aa9135a26941f493aa812700d400f802503d2085410980150ea61a4c3458219070605544cf86f9011a213c0bf4035804a07a410a8213002a1d4c349868b0dfa0244553402583d2009404980fd006a07a410a8213002a1d4c00f86930d1608641c18385026205543d786f90dfa214442788430122287c5608acd0f2e2b5c4f1952d0bde2b1c3008fb281fb10f420681e909de024e545803503d2085410980150ea61a4c34586fd01220f940834035806a02344da403583d200962058024802b00540c0801f1f8a02640494015806a07a410a821302ba2aa476980150122081200ac015042608540f4815d15523b4c0da81c1006a0fc4130818101fa44041279142830334fc01a40fd806a0fc410981e9042a05745548ed30382092404c81b5002a0984349869d01fa09543f0818084ab007c42484a881fb007c0f486930d3a084c12790b5072e095407e4261842a07a400f86930d3a45148c690c504920e5c8cd825590861f8200ac213042a07a40ae8aa91da606d40e0803507e20814048801515d61bcc8c685f1161d08160f4840b0409005610a81e9003e2aa4349800d042e005434e801b0dde451479f918d218a09241cb919b0fc220c421e8a1084932a8c2f88aa4840b081477c415d81320924569815d062a21fa0aec099006a0fc40ae801f1542092456986ef04aa29d423281e9042a085c178882d04263b4c8a2919b036a0e5c862425583d2085497a4249813200d41f8815d154207a400f800d042e005400d8849071629d411a8249030220c450684a884930bf443f418183d208541098ed3228e45140e087ef2285057655081e90d26085434e8ad70fc21f2c07e815d2336093c8a3415d81fa0854124826122d103f60f482150426442c89a825521ed00d61098215013200d400f8aa910fe0c5456982fd14ea03f49738a8b043a0fdc230926b10222a2c0f48fb10f722b0207ec099003e07a43bf83f708c23d1204cc01f03d211c42774035806a07a410a821302ba3f14769840b013203f4526809115a62a2c10e8ab70de2440a0aec15d006a007c428884f159a37fc583415d803e07a43498215042606ec7698fc500a221440ae4035803e07a43498215042611a401a8ed31f8a01440aec01f0d161a7442784a90f7e2a1207ac21d097100d60dd8469003e37fc01a8093909e12a201ac469037637fc00f8181013211a400f856b10ad) (ReplayFast.packedGroup 6 0x1bc2d8495b906224ec32c8489091e122c9418dff096604c439a859b0eb601bc9898922927718e431d8af0922b07fc561406f8912122c03748318cb201f4244848f091612345858af9250637fc259863f0e6a04c42cd8923125e245c2d8806f9eba07940378eb88b5f363411885af10611d6e244848f091a18e43cb45afaac619349298dff026216bc244848f091624543ad86390b36248c4978b230f9a07f44ef88ad13651d6e0fe89c88b5f01f4244848b13a222d45858a95108e2cac3dc85af0eb520c603e8831159e01f40fd89d0906307fc4db883115852456245887f128520c631c88310eb62b62418c6390ca2110c244848f0916277456a866d128e25244a6892f124a21b459185990f5e2a149338711149e0c6c3f48778846308c44f2807d140220c431c89fa9063250c504807d1402193c333851b03fe27ca118c1f904611ae6333868a846308c403e8b0a8967110c3278a4101b2011c0b884b30d722a123b5d3f50cd91c8619a929c8de308d40cd423183ee19644188931124a08c403e848903f22cac5198acf1bfe211c09885430f5e167a118c16b00fa24540fc81f50c7e28cc4e88d8d15f101f603e86f1127608c43b58721147e1924a399423015204c44e2893f8912123c24689ac80fb1bc449d89bd0ed6158c2ed807d0bbe2bbc5478a2480fb1bc449d89bd00fa2c7c5478a2e8de31dac03e856312b62b8c2f8895b127601f458f897d0ed61904244848f127e1bc24bec2310ed601f409d814313fa261c54846f192b601f4118893b163e158c57184890916243c2728db50de22c6a4adc93b0cb2256c390897d134605ac50449a3846224ec4ad87210cb225f40b795c5156925f63b5864104621224247848b0b6224c449289a292b717843b5493b8ac60bdc4ad893b0ed619042ef894292b7256c49d876b0ac625f42ef82f692fb08c4abf87af0ed6122424785991396248a4adc93b04621dac244848b0c6e18fc4ad855d144e508cabf81310f5e16be2cf8923125e16ba4adc76b0c7e26f42b185df144a361c56e493b90121dac03e895b145e196c49d863f12f924ee03e823128e602a4244848f091a24ec48f852b12fb157457a495b8ed6190403e856315c608c4244848f0be255fc3d785991252244c4be895a937b214c118475b8bc2250a390c035046308c43908ad908b226f2390c2310ed601f456485631572177c244848f0916123442287210cb215a4950856b0aba2b5453b89b7157a1bb44be80df0c7e243c4708f5d1ec61d6c75c49cb891e12344048657122d1dae118876b1585271e42292a0938b1574580476b8ed600d458a476b80fa2c142b18adf08b21daa4dec07d1592158c3b58ab89373263c1cf49b58cbe49024cdc6ed0ff9250e404848f0916123432b87c927c9245640486570b8914a6197923c80fb245429485ff128626e448a807d0a5217fc4da81ed133526d648a85290aee17fc0f689f8928707b44fd4915922a250c4dc8a2a928701f44a185290bb61224247848d0c9251cca1180a9026215ac4e489ad8c7e082629582090b3525f6244848b1359245603e89151252244c4be89b50ad6270a4dac94300fa14a42ed85630912122cab489bd09ca1bb42ba89d892fb01f44be491580fa24544beca270aee268248ac07d128624545789569139124564a18649284604c429485db091225f203ec9430a5217fc2ed84890aba271448a8af113f201f44878925136a191cabf8a2728461ebc098859e922b27144a185290bfe176c24489b913f601f4487891b138e28aca3980a9122a14b24e3c489091a02b4321852a938b15742b18add15be26e631f89430a52176c244848f091a16acabf87110f5e26e24dac641128614a42ed8489091e268e40a859892fb20542cf4943846214a42ff89f303ea250a4b6c89116e2205a294c65d248208c44a181f50ad208c456a852913e636cc5468563157219242ae848909164a0c2218ac314821ee42f891d123be1bb4264904723b514a61188529121a07bc5104529846214a4486837315b1243632e92408a5319742ae890d046214a44a1c56b136d14a6404855d0912123c246865b1276247c2b589c30a52245638885aa921b18dc33e823110a628843218abc8b8b123c2458942846308c44b643eba6e618d2118c2310aba0fac5248dff02621714a7a89c306462bc43768489091617c4272890f122224944b5859f0fdb1b843bc45c5846215742e28b0107d6292452c8dff026211343768489091e122c57885f109ca24344878915247e2494478859b0b3e1bec30887ed104d0fae4be899f07d6268c58843eb87d60f845028db31535268e52485f112fa48e44cf8a691b1a276418b8dff0262109c2e28b31089a1224103846d140a23ac6d9892515361ee42cf499f909e280a4bec2310ad22bf22e2c5c512db157411889a28b0321146c34231846216041b9476b8bd225b2118c23112fa1dac2b48b1092fb158c273c5f105ed08c64be88090ed615a4588865b09ce122431f848f091a245c491823092fb1dac4cf458192fa1dac2c0899f8ad22cc22c0c5690ed61604273c1f1147101f6244848b00fa139a2c0c6490b021dac29185630c1636cc0fd856913b2110c146884529ea4872424c849051a38a435b871f09524d7a4bec97d0b0317fc3b585810ad2281410389d88b031dac2c081f71409)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c4a85488b8f2e0dec5dc81f116be37fc0a694ab10aa2f8471b8de317121ce44f048558ad213ba41fc37b177213bc3cb8db303e22d7a3cbc37b177207dc5a3437b89de00d42778be30f2e51cca4888530b5655fca58809d06f6116c22e8ef517562e2441f81bb1506419c1208fdc907f13bc42994b108b62eac5f18b470fcb060c0b487e321d11e5e5f184ef16be214ca58809d08b6117432d81ed17562e245a383f527462e6a277cbdf09de20fa007cdff001e4a0a277c4ef01f3117c07c44ef97be13bc41f440f82ba103a277cbdf09de2e2422e8be310aa2ba41e586531ee22f843f28b9b0f2e32245eb930317551f962778b891ee22f845ef888b16ea215418a87e4911709fc22e8be310aa2ba40e68dff25b60ddc5cd879719122a0c0df8bd7175606642f787b9242521560f98b5e89df2f7c277883f83fe2ee2277cbdf17c613bc5f0801d132624ac329957117ad1f965f18bdf247a34fc5d587e30c1250ac3e5919289df2f7c0f98b5f09de166c5ba479783f22d1a2cdc64f1e3913be0f98b5f0ca609dc2778b9b08560a4c22d954b175513be428848f9dea0272246c2230709122e42a95188913214c7bd407d8d7a12aa037c06f03e601f2062c75909dd01f603e80c509162b3a062c07d161601bc03e848d140204ec3208489091e031449185f30b35031603e80c50f2e2caa246c06f0c821f9403e80c516562024247848d08b62aac32d87cb11c63a7a3f2c07d0fca2a540378641018a2cac404848f091a56649378851164a196c0f788e313a2264c1958e3714fd1f96037864100fa031459587b902861f92062c07d1616122c567843708be211c23f883f14020fd41f98a95018a2aaa41fc1ed00dd1e9e23187d310810d362c5834c8e9320fc395840d02ca18d4387c709103903160378641085a0d0c3dc83d30286549c06245b18e921c3a245c1f100dd03160378489091e050c2d0406f818a01f42d88b2b00de2c2c2f08b170cca17c457385f3140228cc2ed864f09f64a0c6ff8d3f159e05340fd89d1012224fc0bc84c7091617443d385d48b6301f40628a3300de2c2c2f985e114022c5c6ff8d3f111604c40a68a9512fa1ee42d887e49117031403e806f161617c457385e1162e17cc50084590cb628cc2ed92831bfe34fc098814d152a1ee43f285b1247203344d08a63098e072421585d507961f04413898d118a122c1b287d506862aaa245c07d018a2c2c54a87b900de17c45738a330886193c2ed848909160a5428891d7122e1efa3f2c489091e516c3cbc48f091a20243f24531a4c629b2062c0c500de17bc515452b908e529a062c1fd018a194c404806f0bb6193c298879703fe22b494594230bde272444585f52ad21cd431d852b15be12cc0428179098e214428885d510e31b5c28dc9170df1031603780c510e10b3e29f84b2818b146c037404f88860314167804f01b125f60bc897c934302244bec0cd2505250e0e6864f0a3218d42c6858b088612fc26484cb02920b3c06680d92512055435b87be819b02fc066801e8a37193c333851b03fe22b249fc2df250524ee4168496922f1ac43578a84922b132c77445318bee14c2470c043265522b62f78ac290e317bc58a47978bce17bc582475b84ee2a22298c5ef13f514ae94180a90912123c2468e290e2214c2062c04721ce26fc542406f8f2e01bc062852b1bfe04c43298809091e12340fe875b13922b0cab4893b11c23e7a3cbc1ff0189187e30082f6818b14ac037807d0c3e280432d8b0b101212246ff8d3f02622a54062923914c61ee4438859e8c3f01f430f81f7159d187e6ff8131101201f432d81f513a255a406242318f96031e51b88d31371031603e8489091e123458585b10f2d013e0278a8480df14ac118807d00de2c5c595807d0c9e13ec56781fb03ee4a0c6ff89d1140204c406380c524a6298c58585b1152a25f43dc887080df187c03786370c72245427d8b1480df187c29588ad0c9e13ec03781f9141101be6ff81312506193c27d8489162a19540fe875b13be55a40378734915b07fc30f81f90a5637fc09892830912123c24689f3158605342cd89230caa07f448b89b71b1a0b7c037c4b302f201bc776461f84622c7c30f81ff1591187e29585c58c9e256a2d7c45f10961c82295c07d146616bc4d18a21086e01f4519852b0ca62024247848d0b8a214451c88e3132607e40fe801d25da27944d08a0f2ade28622e2c43700fa28cc29586531012123c24688e313260e7c0fc89e528d61f2c50c452b846228bc03e8a330912123c245848d147e199432a89a31442117c2958847107a28ac0fc89e50b8a187c49385992b321ee450a45c59eee16fc7c0452b8c6e146a118c52b127e08c44a18a3e846314ac4d68a21046217140b788ad1431171629589ad144224fc03e8a330ca208c42e288470e3a3e040dc8efc935b14ac4d1c07d03fe28ca4adc6670a3524fe295807d146616be31c8a2a8a5701f42d7852b12b6274403e8af9127e07ec567493f8c9e01f4a11928b161604c4054893e92fb01f4244848f0262166c585495b8b5e14ac0fe89c31bfe04c44e49555127d14c648b89190a6120c60b9817705bd16c603e893b161618fc57c452b846216bc4ad85af046220c449d8489091a2bc49418dff096602a439a85b1123214aa2d8c659091e122c246892f122e) (q (ReplayFast.packedGroup 6 0x7c0bc8829170e2e145be87b92ae22524492861e905348e44f6859b1bfe053494180bd0f66535c0fe8655297228245cc8bdb17ba00744c9892b0cda2f0c4fb83f3274620a2504c9ed0f6637fc0a69283017a007c0bc813129ae07f432a9239297228245ea8ba12ae217bc3dc8949124a21a42d1858509360bdc30084c71dd128264f6859b03fa195450489f9173d28264f687b31bfe053494180bd003e05e4098859b03fa195491c87b92ae2251c4a4923f124a38dc5e9861f8996187a502d571129628061f294ba93fb1ee44fdd2ed0f960f4ca4e49f9943600724fbc60113ed187e2f7863b10d2168c2c2849b0c3e3ba24fbc01f09722bb24f6cf1b1a7e07fc78d923903fa52e41db8bb5176e2e4c32a85ef0f7237fc9418131029a02f400f817913da1994ab88949124a167c2ce849b0b0a2ecc4fac601098e17424f6c179170211545df8663099627b24f9c921100127b632995710f72251c4a4923f124a209ca0d88689053194ca5c8ba916fe2ebc2f781208f2f0fac429803306f61f949f7403387d610dc1bd864f1052494c9458dff015204c401995c128d61c444f68f711e3a15a43cb81fd1b9a3564ac48df693db00cc2a183eb0c9e5704414925306f61ca44f6855d181527b61f5837b105200cca50872893731e7c04e865f037e4902394c1fd116900ce41483eb1bfe0534327928b13da116c1f989f3137203340bb872927f608ec20d835127d600ca4dcc37b07d620a432792532516214c42889b913da0fcca5581a303fa397c6e68d591ca6392c1f2821d0f721c6ca2249f390520fac4f68c89137227c6428833893db0fac428884710a6193c414925306f607f472f8dcd1cc237dc72983d30dde196c97c49e78742028c21089c3833250dc54289bf8d0e2a4a4dcc3eb108e214c4148dff029a52ac327928b24a607341bd80bd003e26e422d83f314ca32240bb8ee705724df41599067246e1e9407287df122e0f14036806703fa42946ca49b987d620a4a558dff029a193c94580bd003e48e42598851108e214c92981cd086e0dec4dc845d064a49c413f8421044e3b8c0df8199150a50ec0c08b2700ea14442c149b983fa37346ca8e611bee26b632d93a2905326b41bd81fd0ad220a24d6c64f07d64a2c21b89b9135a57042a186b714963bd41fd845b09020ce46c3864f039a1b4c1d0873701461c1ca3049b987d610dc4d6879f0902027422d8ef507f526b61f5837b10a607f4414492982fe06923c3c0391f11006600c81250f0d068e6f381a315090fae1bd83eb03f6270a1f5c9b90ad20dec0fd837b125226b44dc8e1f03ea31446d989bf1c4215741bd89b9125207d4628865b08b237fc0a68d352506110c0e686470da60e847ad8e0d014a1c6ca5987390cbe158c1f58558937f21142c0828d181638a2494c37b03f648e44dc95291bfe04c41bd8e1f1c1a07d46288db31b5638543dc89bf093617c42cf892912260ee24f2c5f113c71ee440345a18b422a124efd2930801276e065801e93b317bc6a849d18dde536c8cf87fe939b02bc38d82a08e2f1ccc39280228dd71bac38b8778935b27444e647a984fe26b21ddc3bb0f523d2a4e8c3170636387a4e6cd350646356a4e5c2770e82037c54449c98dda1dda4e2c0751ded16863d785a0938707bc66949bf8ac6380a4dcc37b03f626e21dbc43f076d26f6066928c93730dec0fe8e1c936f14649f08667185e18d24d9c3251f4526b63b28a3b15ed2196432893c934751e467e49958dde0f944034955994608d466242b1854e0ac421047b382a6032cad1406f80de1eca09ac06f026921860378860927b01bc49e493f80de2552340c06f0d0121960378864907f1ebcad9472f86521cba414c1f518e91f960fe837a8f2f0c1c1898d0e86f70dec17d87970fca2ee40ff81f108962f7c5af81cd1a7e37fc941844329562e6c5eb8131029a10941f087b9107e54a4049879f05522f84422846d17c623a4475865b247e2314414953b1c6e29b439c87c117122eac9fd818128c120fe3cb87e5177207c45af8bd71a7e2e6c3dc83e1250602a46ff813103fe2f7c1bd82fb16ea20fc5f095510e3615745e7483f8f2e1f945dc81f116be2f5c69f8b9b0f720f8494180a91bfe04c40ff8bdf06f60bec4278e290e2255423f2c37b05f61f94198832517c22e2441f8bdf03e62d7ca6b8be3115b1d045fa483f86f61f941988be10f2e3394ae2957f17c62eac3d78f568fcb1e5c5ba883f17be3394ae2885317c62eac3f187e50f9615745af8b75179e035c0589048907f2dd43cb81f316be34fc6ff8b9b17ae04c43dc85ef107e2f84445c6ef2b660f94adc4855a88210823f2c7971a7e2e6c94180a91bfe04c421b837b05f61f9241fd283015237fc09887971a7e2e6c21b837b05f621443f2d46b1c522eac38895888a3b147400f4797968e07dc0f681f917722d7c5ef84ef17c6214c3cb87e517551e5e1bd88530f3e2dd4abf87af0b561c44a48813128e602a417d845b09122e6cad9954d05d913bea488649039a198430a8ad10a92316431a407192be01c4010437b90aa2f843cb883f17360dec5dc84ef03e22d7c6ff844307c2222c5f1884506e626740df953f1711222e1bd8bb903e22d7c5eb883f17361ee46ff813111162eac3e58a6d24f60e7a445c37b177220fc5cd844b10aa2f84212888b132a) (ReplayFast.packedGroup 6 0x187c4a986d31eda193c714854325060294393871f0427198c55880db0c6a127c10984c90c51242e0fc8a7f10a219a456f8851066a0274149841715de19a434b83350526116c42881f312162fc2577c33510a210dc815872d058a3e0c160490b951a0bf44854aed8bde28d2575cc0715b228d2573c1fd28cd2b8e0f98c009047194c511882295c310dc8114adf8a86193c3318721066a1594a11845b013a52ac307837d02c24d0c7d593a895bb115c40493fe95b7105c149485b8c9e13ea425c84b10b52b662fb85ef181d2b5e2fb89cc90b70cd492d46df8dbe2fca112c0d10e2e0b14161828310b608940114ad598c2126c6394a839e5a3daa4e9c5f70bea307a15bc847056d27362f78c22901b011c54147a9864a1ea20d1c31b1399025640680f701290316062958a808301040d1497d8606274a0bac17512f9204622d8810959b114c5664ad3864a4c5a54ec03316bd107e938827f08ba0c9420f843315392b3e2298ec8959b05b466d440b8872102a16ec44305b92b2e220872d103d21962f78c70893f10f407e881a893b127c24e88649593215c71485430d6e1cdc34a870b27d92b1e0588b6c958710f43de881895731c6c55c4ac18dde54ba55ec6ed093613a253fc1ff14fd2aee5f8933914692ade2138aba94ff29fc05b8f1b03f22adc32a8669189a2af42b68856957b3cac2a187af1c521c4431d8dff02624a0c054866d1292246c4928ef3189d2adea7392830886198c0e684631d022ace52a944321e24b9253fc1f9156e3c6c6268c1d18ae18ec05b94e70caa30243e8884318aa1c6c1818ab3129a21b4785856718951f4694180b929ce193c71485430d6e1f4439b851f0eb24dac1c980ed1b151f469af87d114fd2ae61818774956f2adc31d81f918992ade0fc8ab5956a30ea51ac65314692ad632992ed132624ac559cf2b0cd928ce3e58c3a901b20346c0831b1a0d203618783011a710256191880d062e344a01bc095006e28ca558c66329492abe75a8aa295574a0c6ff8f5b2545155e22e832504fe245477485571dc12aa622e832504fe10cc16091c50841014e13f8052954f198c94f8aa71dd113b622d84ec954f4a7ca26441da56210741604aa3922e1bda548ce290c9e2a8a283c60f1dd10dc654885d4856b10cc15a82a706e220642108225044242c21b8c2b5054e0dc42834aa5898a1be2551c01b0e2d0dc61b8881888fb116c1f9847c818b117c0624aa1a0ce20622aac6630aaa29d2207c3f30789014e11d840f00a61082078c325164e08ec0784a93847a2a4a207c351047a103a54ec36b057d131626286d70ba904be20d812f10b52a6e3328e8095330fec23d47018d0e1c0254ad3431bfd2a4e3ee83c49523162c3f04a83a762439c40f49eb88422a0c79c85d293d327a44f5825904ca43e21b8c371084127ae4f5913689af0c9413f843329aa135a547c6311505155e2ab8b329157073c4554a8da53e55dca86823f1ae638aa545cee503b52a1e9f1942502c12a0e9548420806310cc153803094ff16c425480230e9e2b2a53ec60115b51f5e3af87d6947728ec2a18e290fae1c9407e4a778cca2b9253aca4f0301012625586bd00911c3e36c85d484d7192c1354217842e13aa0b2c70f02c929ae31e863919a128ae22086230b16206c515881c94d300f49d84a638cd2160a52cc7b916a5293e0e78f24949b00f402381c494971c34766499984fe26620f1c43f003e276c0a981e2947305e40ba8a3894931c9451fd36b15090c2e1858323185128ee327843f042a1d7c542871712760d3251cc9db2505136e2f785f7168903963ee87d501c904ce26d8132946700e406c4a318e2e2a12004c00902c20362397c6291dd1033e39780ce945f162c9b049ed82f227b24edc0bd13b528ae39987be945317bc2fb8c72942318e4508434f869e4b6a356c43f0c46163435681df01960582513c543150a1cb442b4a1b8c02399a508c63b1c91187e0fe86690c3e4d1cad881f3143628445a98a1f87ea1c72508c1f303fa187c33495b11436117c71d8b630cca0f9407c88472ab20c9441e8b5d16aa28445a84a1b83e607f4334861f2b624d1c5b28a1b24e226cc53283cb16a62d5497687cb131e21ac7b88b63143e534250dc61f03e607f45b28669268e56c450d8b5307ea28845b18b51144b1d041848bf494430cc4a9b4a1b83e6187c0fe8b5116ca19a4ad88a1b268d287e3dc8b5c943719540f9843327462d54a35945310a20bec4568b6294331f2c2024a1587b63d52508c7c10bde28422dec5bd22f128463dc83432afa23647aa4a0d82f6257a434d54303022c9a30fc61f10d23c6c504d27108ba09fc0e68dff29564b6c092837702c121a630f8a1103fa28241db923903fe19545db8bb52ae225246ff92831a7e2494098814d015202f45c9801f0f7221a45068665177d284653289b324e211741db827f039a37fc94192db029a06c40df9583017a007c4fac4cb0ba921a60bc85ef0c7221a42d18585093627d417b4a0d8c7219a4410865310ae55c471489490e2256ba504c43f0c3e0ca413f8d3f0e5a3e1c54249ed82ea007a30fc1fd0c3e28344f68a091421284e0fc8b4a9423535c32a946703f22d2c507c01d132624acab88b44941b07e459c4a098b3627b2414c1f91685187e69f89ed0f6607f491c86551bfe4a0c098814d017a))) (q (ReplayFast.packedGroup 6 0x1d74a73898a8ebb21e46298ad118fa4c9c5a4898b10ae31ec6338c130e360c64077844d2506193c6ff8e290a8602a409887af0d6e37b439b8c350e121d740f08c6f1b1618fca968c7495a32b2443c898b18f6304c633871b18f6314c22581cd08ca0c649f080ef0eca1f04221928301522b446228ecf0df623a447588cf2526282c58e8f6895a3314c18c8edb0df623ac9498b831ed230d413a90f090f321e4564d327169121e6633898b18f6314c6138c13084e0c6438d92830152556c94989691e16159c62e441188220a141d041e1887621e40a882df03c12586404858712c12b0e6228c750f5a492255dc5e120a109161229473039a197c2b586350af253dc645959f0b1d09160e6845d292e120423f8f5b129e091417c4a5586320c8c59b49d1931e2644435886d13a125fe24d8b448cff17442ea858b265a3c0a20cc3270d26001c193827f08321a4c33f94fa8def110437b90470e661d4a1a7c27f08c20d3a426d51120022cb230acfe92306137c8c6430b8c2a30741858b388c2b0c341878b3e880b0c2420244ef909a2b443308615039a192427785790a9234ba26ec1cd087e2662004ce290e4e1f9c32785b108860734231849f1252002224fc8430b62127c34184dc9107118c420888307910f063e083c08e9f1f4c0bf8107158513763a784dc8c0f0e3c0b6897e82b30bdc0ac86070936433a004c4dd0e9e295408392bb288600241444ab585fa3c622f1d28f0bc5269e3ab89e0812b02544d349298b62210c49487271039121e12f912c854f0a9c2434a95850a2bfa53fd38d10ae2bda200c40110c528a69a1925d02c1274e22d88ff2b7d25fe3e7951690eb0a24a278a3e8e4329fc4a643e388560c541f1821d17060a74054840915f5141ea558a9482fb13540be81f903fe31320bec4d5105213540fc8721065605f407c8c6a82fb07e426a865510ea25fc3348721065652ac32784d503f2378c9768739187e27840be850692ff13545704971884e10945b4480d87ce10acac944d5960207fc0fc87210cd213544068f1b016e539c9418f2b18aa302438d80a911ce25c4583480d90b610dc4239497268d135658081ff03f218ec26a8f1b016e315c390866915922ad226ac1fd03f218ec390843709aa187ca418ae70c9e0e8414284db121628d459e44d5960219540fc863b1576539c94180a909aa305c63f871b101a246c296856715a920364a48a290cd9135694180a9160207e431d897f09aa2b8c38d89d311ce20344c992ed1881274e2b389d2901b195431d866d1292246c296849b15e913560fc8b0112fe1c840779283015252ac32794e7086e0cac91e91cd0082135438d880d149f17d457a480d8cc6195431d866d11ce25244c9891b1bc614bc39c8513149e278226ad2831bfe193c0e68c37043a159c08c82f7154620342fa86f3223e449c7e391ff09aa448a4bfd4e70c762bac390832b29ce305494180a9086e56ac1e586550c7648f460286ef16122a143888ad911ce25fc40387b9181d2c263d78ad928be19b2028d5c300a12b8e6238aed18e12aee3908437160207cc0fc866915c62ffc404845915761a5c38d80ef16122fc49768b0b94fe2642584c32b000656ac1e5923d11fe2fbc13a8359920a0d644b44abb83e618ec077800d15752c06390856d16012c1e62a894518112c1652792e496033dc478d4aff88c24c3a57ec8ab02c12bee94b80d881cf039c075801e959311840e680ef245e00345644af78c9e38a4ae1849e94ef210c53b4a7f90da2412283c58d0cc6293c2b385470a0d251638d8905862a53e21acc8c525260c541ac9544915335d445487110e66000c482894501a203ac43d486581de0032390ca7f0e42216c4328ae183f207cc5fb486594fe1c84432885b29052ae6abd866c90cb1c8453f886503f207cc42d8bec90cb1c843328a7f0cd207e427d80f915c212bcaac864f065e1ce434b81f32b9a21945f84a5192d2273678582f691ef0c24a7c48659572491443248c391ce22ecaad4865889e230a390c72111ee21940fc8c2091ef1c840fc8c6a90cb1c84432882983fa20a2461c23511ed219653f81f90e4207cc5fb84570ca62024a738c0d04ee2194634801d10eb264c495957118c52196a738c0d1bfe04c43278435066a2144149809d1036116c1e58ef50f5e30fc618834308564f62390c8650e4207e4615472190ca2bcc390886510ea07e40f98bed0c9e52ac94194e718061c6c4e6866303e62fb405c80a90ca618ec33688e71292264c48d8de30a5e294439c85131b16293c00f487583f230a2432c72103f2219463f8ae711864a0ca7380a9182e1c6c43a89711452239a43ac3030e362bda432c65303f21c84432861f15be21d457cc669266e284a432c653118618eca738865003a1d044c8899310da24ac55c8ad90cd921964618a7f03f21c8431d886529ce30549418a35188e159c08d8c5f247a010461b86ff043a0bf4379910295ef3c2c57ac56705ed239e31d892b11ce5602485cdff086a073422d881111564b92461c72103f22b8c0f98bff1c6e264c4958ae30ca655c45fc472194fe242c42892ef0a86166c6ff87af026207e46158c0303fa2ce419a8721013a116c1e58ef518363064215834306ca52f44614af383f207f459c4af1846a087487c4adf83fa2cda485ca7f10a219a40fc890b2906) (q (ReplayFast.packedGroup 6 0x539c6528425059223bc476886d10d61bdc39dc73922ad1bde33384631536210467c87c10e7d168e00486f71cca1cec3da93e10f82193c6ff92530262374472c856707c218fc3dc8e3d093617c44f985a28e771cec3dac1f119fd1cee6af8d9705fe193c6ff92530262374472c83e10f721cec6fd812594da2314092473ba506193c92980410cce118c19b856727222abc25391028df70f8437d46f78dee00240f8873b1a02358432792831bfe494c38d80a90262374c72d873d863235e239dc4650cce1cec648864f1bfe494c2598d211aa6159c1f08d41155e1bb424d85f1235a06fc8ed473b8e761cf422584188e7b1c6c18c873c8833109c20c473b8e360c649f0876501de119439d92930ace294239dc1cd0c9e4a0c6ff9253088602a40a68f6904ea0bd421082f9076a3ce237bc1f100121bdc6808d991ac2193c9419253084e1c6c0548dd317824a4c47582c987c20b2237bc44b00121cec37b8cc7194a00bc0ad8319084e0f5c164873d91de21b4382cf0b0ace338237bc64f250637fc92980a902620f5438286f71a421c6c44746f7861a10944bd88eb252623144d286f68e771cec017815b194a09dc3da873d196d223e73b86fa8f6b0c64405843d06920fc467c8cf30c7e17842c388e125261ed4755888e91c3109c22588eb083120c60a78157003d1ed69498925111e39cc2ce473d84ee0c6422583e10df623ac949821d111d1cee9418dff0e6a20c407683370ace0c7c25386ff0e2743140f2905e8e0b34446b78d9306321c6caa946f79aa634ac3dc8a6c8d33193c929851f9c52302c2a142158eb208541ca84a9069903a614080e88a2b147c91a427d8a2a1cf4389827d0e090abe69b80b119a9082e6d68275087a2bfa004c009041621e42b482af0d3223845a14699855e214c3da873b0b56158c44882f70dda126c37f91ea855f1bdc42986990cba19242bc84ef292251cc0e685ab2afe1e7c8ff82af013a242c77a937b25463eac51585d88d331924a489473007e10d44a794f702c219742bc8649039a16ac57b91ff0d3124463a0830f0eed23860f78bf68f8f05bc5f847c38e8228623dacb4503de2fe239dd2d516951bde32f92410ac6182a122d4732afe16ac35b88530c8e10dc1d095c30e6e028c05286950e0e09122e7ca73113a521a299c65b02710886110801e8417082c2b4800888330c44a81420b8012082c20c430b924a29ca105c30b0b9e315c2b58aab189a34142b182f7189e11644f78649087e077c098889b0152073431f85f1093613a410587110ea61ebc2cf8923247e38dc1cf8c1d0f8228cc92c85328b9f15ac68286610c9210fc0ef889b039a0dcc42285631c52182c3998725147628ac8ff84a928ba1762185c56b06162952274d53d13122aea185c56b155607ec1858b4d1a0a10fc44d864909d21c4440e87530f5e23842b1867b05ee1bb429683eb0b9e1bdc2f88b448def25fc8ed45cf8cbe245c37b9277283a13242e785d5001e18a2296d55d0f9217a44c7886b133513a60fd856b15560c2c5a689971a0a192421f81df0262226c054856305ee25ac5a2820b8dda126c2f8852d1232247491f8911124e0e7c6f184e509d2167c3e387c30e7601543da820b127925ae376955d0f9217a44c7899110d621b4402846b1e150c2e2b58d05087e2aac4ce830b108a38a4388828d0f5e0dcc2ed8099167a158c17b86ed1e160f5ca3e896a94ab07ec5a1441980121064004887914aa2aae9a88b4a94ab341494180a914aa302459f831b0e36158c17b8f0b12d2246c71c8c4e94ab29546829283015207ec59b871b0ac60bdc7858969123625fc2964a158c7e258243cc56b00111d7631f8a6e883331340fd856b168504964758ab680131d7420c9347086a254c5a481251ee221442cd86d32506193c6ff8c271eda38a42a18c130152115413b80df01460294393871f060200246228aab0332108422f8c7d0f96084c3d68eb08013214471487110b36304c21a845b001220442108c7d186a0d04404916c85a30d0c45082d11d8921a61ed82350de228540f28cde8ebb106456445339bfe52ac23083ff145110662b681258eba0d6420c8b49116a254c63d8533184e4ca4938827f08ba4b6c94194ab1bfe04941b6886913b514ce5a4830f108e22b463e44198eba0d6443c9271079653a413f845d065e31eca8980ef18fa14cc59384590e7208cc6f1898f11a621ac0068c450dde2b0c3e5819b100a198c1cd81670bb60d0433f841925b521e6613887918fa289463d4ad1932221b48ab4a19932223044c788d3143121e63ae82b706b331ec6338c130e361d741ac8b49116a211c63e865b06361164a59873926521b4c94194ab01aa02947b594db18ea259c91f955c86b32b4463e875d10f203bc6098c6715aa2ff4058832b18f61c6c21b95ab07960d6256ac75d10f22b4463e8c7b18ce03bc195845d15d20f2c609871b250602a41acc31508b2196c404845d29661ce417a82f304ea08cc1ac8c450f9656741cf4359a47a0d6461a4ad190f214ac3ae4879982631ec6138c670e361d7443c8bfd085e02c4aad88b3247e22f45688e3718f92b4622a8c7b060609dc33388470e3a12bc09483ef0e72437c62248799826309c3ae85c518fa196c94180a908ae31ec3a0830304ee319c38d8859131a264494988c110da55d414f475d9592) (ReplayFast.packedGroup 6 0x4f8443883ff26750a262318443250607341448ab315350a262218667250602e46ff864f039a1aac0a890f10512510ca2786950b1e1452355c4431a6e083c7078d7f06061c6c94180a903a61c14215955b252625a4355489d9b3208d46fe48999c3a314c42b85eb0c124842447c65b10e61ee46a9488783161c9a441c9c30172108443ac289289e48da420d17528ea43ea1e0c809247e22f446d83c1104920fe1f38da08f7b329467587410dde3c223dac5470bb11e9e94180b90ec34a0c43a890a8eb311e4094474f88be211c21e86672b16081441e87591032250439b43fd89d6314c70b85f30cca3b3c23285671c0a2abc30786ed07fa46d239fc013000e4e0a382cdad0b8a32da34fc6350b160862275c73f0e0a1a7a1a6c43d1b3909ae539952503d1085e13587230e62085c25487bb069909ae3259507110e09ac3de876109d51cfe23487278ac2003236fc7230e6205fa1f1c3e3043a1b7a382c1f7088611a4107800c8def1cc413546df8dc20da234fc4692b511a0649d883c8c43110c9fc449f8b664b5c1d2444981223522203c17f06161afca5143458f92527474e4337a0ce4f2a193c1c30b86072a0d2c5b1034a2b943108024855f3dd43f18f48844b15b4006420b8b62210c24f81870fb21d3a09ac1cd250634fc2218e290a86513c95d806f8e4e1efa024c3f104490036006804929ce0432024c00d0012352c7278e0f089604349418dff1a7e02a40988e451b821cf437d871111d623146ff8d3f150a04c441f8dc0805704d4340806f068a0d8a006c00d001200ac02482af04150afe193827f24d20afc203811e855f196c193827f0882388c41088570dde21946ee87cb07b60e7c439898f0f5e21ac40c88050e66385c768859123d64c448f8420b9afe289471140498092388c69b871b1042215c34c8cd5055e10bc19b820b1bba1f2c70b839f131a159c48d8e391c090cde38d84488417000c18a8b8304160a82024c8211a6e0cdc7118d7f0e8201222d1c21d220d0126711831510ae35a436a91a480570034004802b29ce1ed4015804910420c9c42b86ef063e4dc48ce4049809200aa28fcca5198e12363a082c7943239f2024c31f29ce07c44568ca4805700ac02487b480570124015415b901e297a015c3e91cfe0c7c226846d11de21b40f8815b005501264108d3f0083215c28f402b863e1c12006c02b0012010471295131afe00346ee8e23046a1bbc16383f71c2e0e6470e8a8d0ace012470243998f9a0f6c0b785b3251e1bc2163cddd1afe08d4163868304820e621eacd2516190b1e6ee83db1c461bbc6bf8235058e0e6454685031c3a1f348df439987b6388c377937122990b1e6b99311229907a62169054805b10b447e87b91f1500360068667005a1c4414181e907e20b1a0f4c00d1afe1154a7381e91c2d0c2e47e889d14e507a66d683e51c4635fc3338cd50f72050c3778309085a118c0f488410e72455c4b38969117a2314492836514e610241a08e1d02f6220a0f4c7b90f821f6c3ff8e1d061625e2046d3b3011a46b2016c667001a118c220802d07e20d240f480011c620b1e367834908821f640bf80fd091907a612a86ce805b539c66a8dad005a02a470b88fd07322262016cdad001a539c711802d03d2385a141c2831cf107a66d683e51c461bbc66a844102861ee40f483d520ce0b1c95f90aa858f118c44b81b1257206fc0dd8243058e106c1e487db276638742f093c687ab388c377881f215e486c31181b1037e1bfc53e8ef1241907a68e191b920ce4afa016c667001a35fc23184410e4a1ccc12a81e904922104407802d257650ec1558e170f72534a020ce250b46388c69b804107aa0abc38d83150ace381470b8f0b136238e21eacddd0e364a0c6ff8d3f015204c470b8dad07aa1ee4215834306ca23241ccc91f1c721a7a020c4651c4634dc38d86670eca4f8491787a70fb2387400186ef0082335415783991b5a10f41f88349148a4e344d7828501fa1ad4a238a5f20850e665c188b7124e29cc70b4041a45e38749f08465250637fc69f8443073221c408b80411c2e0ed477b85e1037e4f1a2d1c5a31c491a4e2d98e168b47168c69b8e231afe0c0c38d869319aa0abc217955b252625a471186ab9e161a7e2b38e048d2737749418dff1a7e02a40988e171b5a0f543dc842b0686553caad45a39a6e388c6bf871b08c60cdc1cc8cd5055e10bcaad8449a52625a44824403879620121ccc6671a6e388c9418d3f008236b493f8567155d09ce13a8f95282108961a48f4e8057168c01594e70f6900ae2d1802b29ce07c4680402baa2600aa10fc7cd0b6617844979534801b1194193827f088200340758693069e4aec112823d0ec21a7a041c0ed263100ae0f894e70012100c66383d7194a0c3414580f7073232dc3778235005633e4546856719e63384024c0490dfe126c8ac402b846a05bc3e686f111aa235c46788b1114625dc1388273074a20143ff802b01c617a4355821f114a020a1ccd4e7198e0f5c652830d08920d542128343059223a447788cf11622c3467c8cc7194a0fdc54686ef046a0e648a6827302ce39c437f4403a9ce199c652830d0dee32dc1f8880b19e633e437786cf0f820fa42f08659089220144bb8981117a24bc478954712f6059c20181e51dfe50c2367c463256e1b3c36f88408def)))) (q (q (ReplayFast.packedGroup 6 0x104062815907e6084407c84711bfa1584299421180821d640acc0c5008210dc38e815928a60844163cd111ac20c241b44211858e35bc281821d118e0842163c3030a2a1d041fe82c71b4114566e983fd87ca0874108c6ef1081056628a82fb02b208441b4cd11091a34aa108c1590a2a08446b78d770a06502a11bc65b1f4d0846020812908e6056428a82fb0e3a10dc22b874104ee14ccab483fd085e196c71b8a89106626344c880e301c2084446288c105b21bbc50c82370eaa368438887190e2a087454b87af07ca00ac1b4453384ee031402084370b460ff421782a10e3602c429942a1854237022d1c1cd1bfe220c94141598a2a0bec0ac88ad1a2105666f482fb02b235bc652821d0b4615846c845a3a80e22ec43794871b250566020871d1bd2116c28a82fb0ac209dc3a0845707c610bc1e081588a2b010421b871d1ba60f943778d61043a36646f48d010a2a3944325956b00ae444228ac139117621bca438e5a8a0735bc1e98d7686b300b46c9420f840a1c6c68882c71a5508166c882c71be103161078041018a0caca5380f9247a08142b0835887f321b4388890486b33bbc34b835907f2165c38d86ef062a1f2c1bc80511d3200121bcd1972336570c4df87e0840b0104062845d0656083c91e80f9086e56ac32795691bfe07840a8948906b20de41be80eb2b86572428d87370d0e1f8410286ef0a060c5469581690f96438c89a8eb70d860dba281d19923361fac28a918c840b35846fe8169062a1bbc8628eb70d863b4a062c0410a0616f434b80c501f23bbc18a8704818b16f402085030b4610dc17d847908de1c147778e930e26165c97886ef046a0314325848509f61cc40c187ad107642f2062c5bd0082140c10785a308f20bec3828eef0e264bc42cb82350dde11bc74984370e9e081406288190d5e45aa389c879184e3114637864b073213ec63a45a38d2e1c74777870505f60c0c2d18c268e0b1aac613848d18891aae2cb848d25e116f61078041086e07346ff92830b7a3bd4a44847106da51422dec5030ace16f234ec3090eed16f625386ff0c1e38cc76791b48b47165c1ee87cb25e20c0c3a085bd22f5165e0f68cc68a07083c020843707de1c7401085031826344434b8d610e824a0c48594430b2d140e2b08041086e083c01083ef0692116c23f815b06b20944281459787da4242281c3f90e360fb437791b880430fbc1a486b50df2140c36b802084a337a491e420f8082083cab4869700820944195820f2ad2501432584372ad649fc2b986fe84a30104107956904a21a5a1e8c3d1107d0946020820f0c9610dcab59569280a094407c8eef0b460c5410e927f0daa165c88345a3984e0c5410e927f0e821b548834251aad2192c094895b08f23bbc12883e7043a1bbc88886d5222a165e3a092f084a3309c10e86ef07ca1d0488886d52229083e0208359041e0cac07c82511a4235842cb82311a55165e1288041041e0cac1ac86ef0d2e52ac6ff80ef239a146c6a993430be651ec28ac5670c1d0ffe2f989e284a3010410784372b5609441fd42a19ca237c4138c65b2a950946020820f06b210dc12883f90e36500437780ef0656000c4e98275062a56ac1e5842b043a0a8439c82f3053a08cc45b88af04e10fe60f68cea85430cac00189d304ea0a74949859684a30104107832b1bfe52ac128873901de47344f083150dde146c09187128513159c331951c84a31884020832b01f203bc8e6851b04a20a2493f8dc085131c6c18a88b884a349fc6e9420f841e0d6402082510d2e4a0c05c8761051109461ac81ed041e0fe41fe8dff25060a8409880a904a20ffc6b78d910e3656b21ffc3030e82374c7578e5087fb329465b8d0126d2331a150c20f05420d621fcc35903da083c02087a707c7329468083030f790a866ff9283026202a41508de3131a264443688c525260fe41f18d6e87f30c0c1fc8dc10e3654821fcc8c525260f8e21583e707c50a866cc8dd31ca20c0c13b842b0dde1c6c150834da52625a43b942899a4234446b08d2b1cfa1f2c4c788d3146d09466d08d771be237f4215871b0a65083e540804082b3259c8ab4041910e010209cc42f2a1101062758c532b52193c221820f02b20104128834d2b86377471284430c9e3b3c42b87cb10363bd409c425198a637746d683d11c4a110c327885707f21f2c40d869d027345dc8e7404182b213ac62995a90886083c0e6813908c201041a48a7e808313ac0ac8c53008256a210ac3150b450106221820f008104e627581591c4a196c69b8c532b52110c1078e0f0c9e35fc3a081391b5a07841a680ed2b864d4c42b88991036362c3dd82508273389438d9283015210ac09c415989d634dc62995a90886083c707871b02b208541fe8c531c2e17cc6ee81691c3a060c30487cd21b643644a08f4d0e6d085627581591bba34dc62995a90886083c707871b250637fc32781cd1afe0c0c14487d107fe078470b85f30a2a1ce441a9443042a0ddc48b8ac08a2b132c07685670c52046c3078aa713fd0ffe6ee80a90262074c69b95890e090a266ee8e1d0732385a0acc4eb18a656a4144922f09d6314cad482891c3a17ac1ff8c532b52110c10784b30c12385c70e816b1c1e37fc9f0856710e238140ac85cd277e54421ffc4eb18a656a41448d370c42314c0e9870507ce) (q (ReplayFast.packedGroup 6 0x120c0da85cb103e188c0974215823e154c2a791e72026493c8fd419b8e2200ac220872710f205b4006819b03cf365c6fd89ad1ba1066e43c8727001a00aca738567088205b40f38ca51aee140c6b78d8906861bb40cd8d9283cf159c253874106121d52006c5610ada00320adc8510bca045e56d8aee801b056c43c802b001a0cbc07c8e6503ce26cc08b41e780560cbc07c81e70152539c6808dfd1ba60d0c1e9802d1cb5083e197827f1f0d079e015832f01f239940f380f9083e045e1fa8d990612045a102c0ef057d079e015832f01f237f46e983d3068600ac19780f91ba63994a738d010ace38fc3768e5b033707a40c3d54113c9056e015887929ce056c220816d1c4a003466a85b104161cb419988431c2e36b4815902525be061c2038e1c82db0cbca29415b8ac211a41124159a9ce00aa09cc51710c104d642889ba82472644460898f11a6114417e8868822b0bc46ff40c583325142043d1491ae646a202ec84308c604d2020c657159a1f3c0b685e2805715b402080c51bf6021c73284eb1c4600ac02e87cb2abe365c6af82fd073e37ec73287cb1b2e115c4c7899111a6230443440c58082357c015805d1a7e33fc21780871cca13ac711955f1b2e115c13b83f5086e514c1a4946b05f639640ad8641022a263444a9293018a048c0109453085e0fd410d826504c6512c09881d705320ff2062c04109d6388c0438e6500560174aaf8d9708ae10dc22d83f5022a2634949945305f600846af8d3f19fe10bc13b80c50436048e14d85610162393a08ac39f2a7a1f045068e5e818b34fc67f8e590c820d247328d9708ae512c1c281310f5e54b472f817b295a15841e18f1502e202147a985671c79017602080871cca31ec02e8dfb0f960f640b4839f03da263c67f889311a621ac6ff819b1cb204c42f981ad04b6201202ec4eb0082388c0158c7b03da094467f402b808237440438e651abe4e440628dfb0686114c3e583e508562c8432d839f2a9626344c7827b04f22314469836306c20e741cd87b70262017411c802b1bfe33fa062c0411ba20f949c884eb1c4603140438e65086e0fcca2995ab1b2e0454a3b946d0386072c0bd85db1cb2397c3dc8344822b048c08a904e8247365c73281e5216e05ec72f87c9223225bc123911505aa43b2062c0411abe37440438e6509d6388c21b8c7b07ce03146fd83fb0f960d0cad58d971eaa2b7446840c580824e446e8808709d6388c6af80c5086e56ac1958c7b0856399407781ed08b233fc0e695691bfe4a0ca5589d31c9e04c4054827502461ce46f1898d2526231415186e12b65048e09880ef13c20bcc0918127075e396414487b90c7e54b472f40c589d601047118c7b03da1e9c67f4087808213ac71185c519fe117c42380872b324f0a043c04109d62a0471140418082021c19580f90272358421b80c528a634acaaf8d210dde56ac1e5888e82731bbc09c83150082021c21b95ab07960cac07c80c528a6557c07781590ac2159c37f927f03ce368438887cb06f1079e377831524fe440c8cb905f1b420a5c38d828f03ce0a8443987af152d04e60208087065603e421b80c528a6557c19581390e72374c6fe8343043a10ac18a845d01de08140ac82f50e22222478282752b2104e66e98139040b374c10e831501de056493f91050dfe1c6c2b98e5082b34d6ca36811e8273561c10a943b24fd021e0628041086e05641fa871d010e4b8c23d8415058e04e46bb8d99118e1bbc1ed87cb22ea45ec35a931082730104062815907ea1c7404392e30606045c3a08d3f0a3e158409c41179bfa1bbc75983db1cd9021e0208159018a0fd438e8d3f086e0bec0438205022e35dc6cc8ca50dde0f6c3e5842f0cb60e7c439898d131e1ebc44a886b041e2a5ca838d931b2218dc77580b103ad083e6bb87cb073e0fe44c8420586d2358208bc0870082056406283f50e3a045c3a08dfd0dde0f6c9b8889d229a0abc12085612b85045e0438041018a05641fa871d0dde0a7408b41398dde0814107834d02710a7637782fb0eed045e6fe889d07b654bc36a9150810f0bec0208159018a0fd438e8d3f086e116c1a4802128d6056c0438d11194a364c377842f0c82045c10d85611b221c6c05894071a12145208bcd9908b234fc6528d930c821bbc1a4838528961ebc098952d1b2a05eca5685612992364438d9076810f0104062815907ea1c740438d6105f622b2043c1170e8209dc062815900820fd438e82fb08b610dca3584551a7e0d240ad80210dde021c14e856107c610bc1e088b3027212349a49531045a001c9b6448d8e82391432d8e371512263c0f29291247643840bd8e4a853b0d2422d83f522623c3ca988a4b1021045e062815900820fd438e82fb086e51ac1a4815b004234fc68086ef091a045c2178277053a4a4c4b488f68a2b075c82181310f0512361578263022e0ff608e9010855f46e408bc71b0ac23942043c34908b60fd410d81172a623b34a0b870d010e204208bd1bb2432098c14c9013022e4112108c23329590566062804102b20fcc10880f9058e010410880f9018a05641f983cb055e366437782379aee08dc6b742af8082084407c80c502b20fcc18183fd055e04a21fecda1091a374a157c42b008203140ac83f3042203e413b830307960ff41a1823511ba0abc5468f1e87fb) (ReplayFast.packedGroup 6 0x166c05d40b5816a030609a87e4817707e40f98bfa816b07f41bd8335247a10c49e88851091e07e40138c790246310a04fc02b057e096c0fc81f303fa0dec05a832f0182027c9378cfb08be33f400e809f065e49bc22f8cfd0e8248f466289a301750306a738bfa816b07e40f981fd06f602d41fa84551a7e1c746478cfb19fa0c0c107874119d215cc4e482f6816b11545fd956918ca31dc60885c5041e31e2041d569006500ae15f825b05e6148c26a802b026a187c0fe81f30a46135478b84311a7e21445a78b6528d6048c5aa402b816a148c26a83f5086200ac0f980b50106148c26a83f50182115432a82c51926340c67a812314c205ec4af87c1104e264c49592dd15e9048e97687cb02450b160f98655058a32544fc8c8c858b07cc22a8655041e1c6c67b87212ae102d60fe81f308aa148c26a861f010634fc5b18b4f041e2d92041c523143e1352015c16d065e020c015847a81070bd430f402b882a105c05a802b01060b12179c2bf04b60bcc0f981fd0666558c69f8b5b295226ea199c1f30caa287c1998d3f19da33bc71b8993125655c467343338ac251940fe81f30caa2d8c5b28e3713262d744959570861317d469e40c185d6055462d80b901820b7c4f6808503850bce179856102f90bd6197809c85e705f415f825b0abe195417981f903fa2d2c5078b4c85e705f4332868a857f07fc13ec2bf04f90b560fc8c64858f17d466642bf857e043416386690ada56c2163cd3f02f90afe2af810c857b17bc6ab42b794ba3c6ca3288e4821b096ca5a81ff021a07e40f98c551a7e335a086c10d04fb07e40f98c511a7e334a086c29d021a07cc11c410d853a02dc53586690caa07cc50e8cd10ac204343368947247e007466c880b197a0c244a3894d125609f4489886d055e1bac374893f12062bd4376849b157a139402a84bc855f1ec42c487c5068e1df2156c7410eb50a8e0fc8c50854318f431c8cf4853b34fc52e817c85231504542425b84c607fc6b381f3192e096c6b68d6b0caa55c44a385c5247e0a4212dc26303fe359c0fe8b7d03e6325c12d8d6b086a1954ab8894710b648fc6b892ed1aca0a5e6f49452852355746b8428382aa07341fa843108b60d2464482b12895098e12d82911a7e098c09a81f303fa2d42131cd3f03e6098c2f78ca084c707cc69f83f50e3a32a4653865508620a0c64c802104c6328437782970512328a14bc45b0caa0fd40bd94ad12be53243e0947b073e18044c982f712564b72141cd3f07ea1c740f98ca904c628d2111c3490cce1b3c3e087fd0f5e0e14141822302fd0a4612d81ff03e634fc64d42638c7a098a06cc3f1069210f40e6815501b243c41c18f7d01460ab2147c3f102f61f741e286e50ba9096e12d8af303f219540f98bed2ad2171456b817d1b1e30ac61282899446557213dc3c32069096e0ff825a84f329744c542658bce28d2131c6391941096e0fc8c1c84b31eac1a9425186123a9a127c7cd07b61bc446c8804849b0f6ca8d4087846a021a123c5e72865083e181820e84831f345d842398bde334211bc7af2a5908961ee8ed6842b179c3e48822841f194c3a0871b296508162fb933883cf2ae43ba41b58f9e0e3ca40829082e74aec2c741718686113c431945482bf2c3446c92ce82b705bc79d83a482b305cc92e411f823e3f2c899825b21e9053e89d84792225002e0058007031105160b881c4825f3fd40ce9098823f047c12782671fb5047e8b3824d202903b6076811f04ca092c8b2411fa25e096487940eda372444c127914e8187030c074c0e904b209bc7ec40e9a2ca095c80840c3a3723fd412d914e8057030c466400d81da00ac22080e9065e003413f8ad308ba22a2006c11f01d2051401594e7065e00340ad8ea103da04bc67f4145856e00aa097d2f106121aaa08fc0ed005614a407441178c4e18b4340872a81db045c07480ed08ba00ac197800d0316110454c411781da219401540ed805603a4a73800d0316047c076940510a200ac815800d0316212c7d594e702be0f44006818b0056539c7779281065e165c3e581172135047e01580e908b603b4428959a81db00aca73800d0316501401594e701da003475092f103da0f9c67f8e370dde263c43583ff19e503b601582b701d300340c58159131503462c389330b6500362b6800c811710943e5928524f654ea006c56100561c9c1978879001a02741fa8128801b1c9c43c800d01160fd4015832f24de10544d9844102da208405a8145130a020c76087e3000a20843f18ec101a203a46cb8e5f07323962074c6ef07b645ec8df876d0daa4722068c0e91bf5020e1758083010a034205dc9911182263c4698404810702ec17589ed151a020c06840e9944a35da05ac441101e34ec1c28387057a053c074801f010a03b408f408b8056022c06184410e4e21e40b6832f025e09fc22e80ef016a3b8400985490aa206d41078aa90c4e207a0dac27f0e221ccc409887b00064bfc96d412f8e4e00ac04580a9088221e40b6800d03ce1c9c015844110f205b4a73812f0019066e73e83090f8504be09787411c6e26341848a19112a368466388fd1be504be6528d771ade140c1a18358811700ac22082050e4e21e4006819b00560cbc0a282c309460f2c22082c502da159c25386ff011608540f38741046d022e220808b010a))) (q (ReplayFast.packedGroup 6 0x2c3470d8ddb12520172203c1ff0caa0144017806d080a18ec123866d129a21b40ff802f1bfe4a0c09880a90412251470c44059b4e38346ff94cf1c1604c449643ff83fa2eda17ec27705fa0e721fec42b043a55e21fcc0511a3a082468c43e384120bda1efcdff25061cd404284b30c02286c2bf84c710e21442104c63b093617b41ec89490cda186430b820887b3246c492861a878714c41e143d183f62f6a1e4c71b0e790f0e22395608367110c4ee406d8ac201b40ff81fd16d901b62af81ff0ac207f41e18b8104ee115419d8095005e4a0c6ff814d019a02a45db80510c422e4c2158bbd0caa19a40d9821d01ba003c031806d156a3c147888fd71166236c1ce8bbf122e0d043bf846326220f221e1c02f250637fc0a680cd0ac207fc0fe805117262ef432a855b05ee0f0c5db41b3a50637fc0a680cd067e0c5410e904d03ca42d40ba81b100ca06cc1f585dd22e50f0e33485ed25ba252c43583c283b316142c381d90cc60faa1e1c7b90dda27943fe83cb07a61f049fd877e874b116422a8d82873b0d0c1e794f082e305bc0b8437f847219b2017c02f11c90dd63dc8cd0868f1f249e642bf8bea32ba017c56d03fe07cc66b86550cd200bc53582390ac20afa15bc3df1fdd058e0b181cf27e50ab618d82ac82e3113c1a1865107a6179c3e68171073a187489c42a1a95e235a13ec3cf1d8909ae22b8a6e84c702c41a183d30059093e3e487cd1995055e1a183d304d504d610e8c8080a3014431c863b026a055c1278a5d03f207f45a2424f80a204d431c863d03f22fe20abc1f918c504d6028863724a604d40fe9458826b014431b9253026a07fc0ab421782de093a0abc20514d504d60ab81ff06aa00ac13180510c6e494c33586390c7a184c3088a6b191a33dc09a82771d3a0a843e4898f06061d049488b411511055e028955f0c6e494c0ff8a6a820f055c04781ca81d707cc6468cf70246330a028c1ff03f21954028820501d60adc69f817d1812313479582a3020e0e5c62a40eb80a20814472856d00a219a4102802f042e07cc0ff88e519ae07842f380ea842f08140f981ff0caa0d5413e8cd314ee085c11c8cd7057f0e5c636420586aa117c38e884707ea3dec01b94a7290506d60b781b480a301440ff81f90caa081415b8dff1a7e4a0c0988c4d18ae05f46278f2b01520a8c14ec45912c2557427489930a4a239a102c05103fe07cc66c865504720a240f981ff0cd2262c1aa827d19a60a740ff81f304090a7621e83f106fd081651a8cbc83c3158463640eb8caa0e5a028c43d03f20d5433483a5006e3dc422e82050c9e3dec15f95ab2ba2363414e81e12912060c3f1805106ea1824075947b06664cbc86d81e520e50cce3778c76857f0afc1d282051bfe054409894ab0c9e07341aa80371ee207e432a81fd169a2d2c5a284db08b21bbc1cb8829068e0d3428c818114ae0f041bd955d0f9254b44c787af252221ac2d9923b100a2cf40b383cb247a0ccc3a543c18cc61a7c6c5420586aa00dc7b8843d03f207cca418c012b9a56acae886ef07962fc43e592ed131e21ac1028804874b0f0caaf8263026a0f0469f81f30bce0f4467b83a519e90f461e18135078234fc15f856103e6179caaf82630caa0f441448d0287a309dc0f9865506060f4474e8741131e2a2494881e524750f4632a839719dd0f0e1e083f51a7e10f40f9865503fa2d94aae898f25222d745b285a5247616cc0b38b5512be40d41a486e327961f7c1c290410d0e295a1e0c3f51a7e10f40f981fd06aa00acaaf8b65153a2d742f78a3516aa0dfe1bc837f02f6070a1cbc71b0e4219b215fc1f903e607f41aa8669078200dc59b8beb2ba20a740c187e3180e30441cb8609057d0f0621e81f303fa0d5469f83f5169e3254ad5813504c600ac64985e7074b1f243a08822872f179c4ec4393887a0fd475143878f261e6c71443838bde32321bfc34907e20dfa184c5ef06110dfe1bc8f5086a74f041a9938486f30d2476f883103a3074454a437188623a8a1b4c37f28110d8e22c845118910d6628c81810992198c10c855886a71b8c2ea434d8d061a1437b43478c9a21741c9433385ca08ec28e42f58cc6146453a42f38c7a18ec5fb42c5aa2221348008a71200502de05b9194841716943f1932f0cd218241ba9216816f121c807409f869210c4171903480e30dc42e840378056096c0fc809f006e07cc5fc81f3180255744c9892b0ca255c201bc1f9013e02dc2d2807110a23dec77a845b013a1f8c19a803680e316941ba86690c1211540fc809f016e082cab494e700e2060c3f182bf189230fc603820f188d0afe0b79484841707f45099467168a1d043e48639104502de78d85a506ea19a413c865103fe315ca678288813f027c0f981f908be16943348847153e3dec304837503061f1c86e409f83fe07e43348f1b016e09e4a67809e820f169433486090bce1694421820b030630ec0b790dc813f313c21d81cd0ca255c44a38949250637fc4978925026216cc92f8c3b0f5e43c4a278a8480e30fbc1a481cd29ce193c40892831bfe3d84a20809f00e100de2d28183086219a4ab188510c9e12cc30483751036570486e921723c61eec2d6810723ee130436c8037253e482c80783971879030621884ec816b199c9ed409f8d1a4f2a015c25b057e00ac04f80b50182) (q (ReplayFast.packedGroup 6 0x73494188511eda028c21b85431bfe51ac0cc842108be546409181cd250621447b680a3086e150c6ff946b0332108422f87af2a320a6c16f846f037e46548b182cd20e90b7e428809d0f1a27a214dcb8f13f62dfa091c25b1722048c5d0424783fa0174042802f0bde0b7a0f3c29b0e2210241b38a84810b07f40424091908e4f7a042c02f010a017402880910c42091c0f387b90bde10ac6ff81310c72171410e83e517d237ac22c8baf2a5a0fcc1bd8601221d091e028805d010a02440f385ef1bfe04c409f41e78bde2e7c32a8639072e156c5cb413f8f72222a048c05d02420174048805103e629642f7865514090246028809081d718e43288246810b07f417b802f01d601740288dff250604c40548209010a558c0c38b96810b37fc0989283015208242f7863903ce04fc0428dfe827f2e7c5cb86550cda251c91f8dff029a4a0c0668ba1027e01b41cf8a3506f6096c3e08b9102ea08ec20740eb8bde0bdc02e80eb03fa00bc16fc1f31b6a0144017809110a210dc5b28a5913f62d541f99387053b08741f2911a81d70174028865501ce0484ab886ed129621ac07541e78d72298a09fd55d174104860fe81f316c5039e0fe809183e62d4a02ec05d0afe04fa02ec05d0bb600bc0288121027e01de04884352ad207346ff94ab250612cc34c814d01720b7c0f383f3036211c44e1842110ea039c261851100ee1b6c28d41e79bfe053494182df096602440e480730a22146c4ae9067150904fe7d0805c826b039c33184cb0cfd04860f9805d0ace3372075c3e513c90216098818680bb00bc028843700ba0cd47b8885127a2514c2f29387016e02140f98a17195232644fe8ca0810b096c0f98cab024632ea02ec02f086e01740288655010a1714332845f2ab2211c07c84fb0d1612bca5393871d260bec31b873901d604840f9813514c22bc465341358e36079a090c135024207cc676413583e6339a090c7b903e604fc66040eb8caa03ac0f98397197103ae0f98cb0810b1954017805d00a203acab486211bfe4a0c09880a907be1a6409086ff026a0a7431d808507c638d4379821d07ca28d488883f306b50a76ab495cb1c8e061c7164135942204d41cb8e5d0412390209ace49030e38ba090d5690caa04d40908dc91b8608246dc4121880a55a46de8639024228d412d844f1b3d04d66e58dc5041236ea075c0eb026a07cc02e802f00a2340c67a87b913f629841f9817b0892338c37f821d07ca1bcc888947f237904d632a840500ba03ac017843700a20a740f9813519ce192c2038cc307e605ec224956b0dfe4222203c3d325da1f2c9e7413583e600bc21b80510c72101c1f9817b2b56112403686ff193e04d464e864b0dda0f94ab644078f7227ec31c81f3005e0144660864b080e01b464c4407886e0cacab5821d062a49fc88083478c021bfa14ec1f3080d04fe1fe95412af903ae017805101d607cc65c40eb81d607cc65940eb886e18e407581f3146a32ac1f995ab00da096a075c1f3197501b6329812080bb00bc028843700da0cd47b8885127a2514c2f293870796017405bcdff037e06ec05b405d80a201740f980eb19e233f44fe8cc481d704fc0758ca0827f1ee40af8ccb068a326202ec1f300b901b6017806d00a204fc2e28dff2506195409880a9053a10141a38e551cc61ee44fd84471bf10d1e0178dff0262171431d892d1cba55744c788d3161a111c6fa429d8c7610146e78dc9053a375209fc02f00da18ec028865503e604fc1a3839719f50d1e0f98437010a33d43dc815f14c20fcc38e95ab1a060764653413f83e632e4042c655080901b6017806d00a218846ff92830e6a021409f833510a217940df80b6827f00bc0368dff02621714ab4813f068e390c72687b913f6111c6f74347aad2120c72383471c91120e31c892c889f0cac644413f80a200bc2e29569027e111e6f48c88883f0f9410e86ef222e51d48de406d805e014421b806d2ac60cd49e89453027e07cc6608ce702be33a209fcd9f1b7a36fc0da8dc480db07cc036802f086e04fc1f9871d2b56107c67a8cf119ee0d1e1f286ef068e557220fc7b9080e107c67d8ca308770f943778fd50039107e3dc955d0f92263c43583e51001101e2b08cee827f101c6618cf107a60d0c0b8813f194214ac67b44078856101c22f871d108e03e41e594a71d260bec20f834302be328c4aa82771e66237220fc6b91981101e3dc840719fa27ec66244078f72057c5308cc1199614b42b98cbe83b30f941a2406d80a207cc2b08cb080bb32ec6598cb5036a32aa017c05d03fe34cc32a9571129224940ff806d00ba34c431d80511a2e00bc0fe8dff25062db409880a92116082469a83df05ed06ae2f783fe80bb01740ff83ff0bde01b40ff805d005e4a0c3278443074202946ff81ab00a2053432a83ff026218ec3368949124a07f45c987b903b21672123c76b211506ae0fe8bb480bb091c31d805d03fe01b401780510c9e110c6ff928307be06ac09880a905ee082432a8da90cda252446284051c3256cc3d788ca880b18ec1cb424780ba07fc036802f00a2369c6ff83df1c1604c417b81878f720f9437981872b6501762b3805c82bf1ee41e9815e80bb0144017806d03fe101417b84070caa18ec123866d128e233c91f864f088637fc94181310152082470a8da92aba) (ReplayFast.packedGroup 6 0xcd4149845b01f221440fc820a826b00ac0fc81ff0cd2262c15194e700a230b4626863b047204d461d42398cd200ac4c59283015207e40ff8c4d0ada315412d823929ce37a432794ab1bfe302438d863b039a0a8429785130eca199c31a812713c10a8601581f903fe3134151863b0caa246c4a4849484b700ac0fc81ff189a15b462a82a30cd2262c01b8c1d185a539c604842b0e364a0c05485e7118508e601581f903fe315c01581f903fe19a44c594e700a230b46ff813108b2313431d82a32a7a2634492908b189d088e2f3839683c316bc01581e0803310d46ff94e725ca22ac00c870b147d0786149885108b6082a0dac1f11b5d0696220872d10862a840d2402b83e615b4015416d884a0c14a9c415b86860f3c0ad410d865e4a7420b8a78805700bc08694e7065e03e40b6865503c229846818223194e00ac9d18cb8805703e4681802b036a33d2111d4e7065e03e4681816d14c24bb44c788d30f96114493889b3079632e41a1839b046603bc59341e1805e0434a7381e10472096c31d8223005e05b41508a2519310a865278a34844708e432a802f021a05b4a73832f01f2088a12dc02f021a158432a94e7065e03e40b68c9f19824e8c6774239805e04340f085610caa539c19780f902da096c11c863b054238dc4c9892b0cda0b1c2b382be858f179c01542a184b600bc08694e7065e03e40b68cbb199600ac1cc8cf6847333040cd8cee83c31954017810d29ce0cbc07c816d086609fc22e89a903c203bc59394931dc23a3c2b380750e720bdc20e86ff058a176c11c8de3132624ac440866c84731954111ccf719961ee42f795712a0a55f20f0c02f065e09fc4d489b329ce03e40b68cab197632c431d8a350bde32ca086c02f29ce07fc1bc8c9b021a19540f08c6d19ae0b1c31d822319a608e433682a1129a2a6c436873a854304340ff8cbd07a607846368cd706f2326c1118cd306aa0dfa111c6550c76179c336894b10d60dd44ca41358caa179c1508b0c821b07fc32a81e118da335c163863b005e32b41bc810d0bce19b44a5886b026a0fc433384390d9e1bbc12a8222826b326c66b813519790dfe1fb8a8d046a1bbc8a691ed22950de61bc82c783c231b431d81ff19ae195466c82c7193600744c9892b06fd0b1e31d802f0ace0b1c51a886519790e0e31d828884fb0d0c13e41e1805e148c91c81e086f3544c017414b8bc2052a1b3c3f106f1056e228815a854705f41514021886200821a7c6570c0d0af621f82bc82cb18ac0b2412182424bea16ac17d05a90d1e32b923a834b210c0d242c9884a0b22184c44b07490bce0fc82f2822f104c08b416d886605b216fc1cf069d096612d8d6e806f0d5401b402b86aa00aa096c12d04b10b36220929a857b073454841658c4a059214bc43f15150a4620d83ba8033073c00c421789fa25b2104c749107104d63778216816f548c3e593cc80ef12e4925801e80bb1bbc02e406d858a0bda02ec21d2b9644da017c05d00da00bc0fe8b72805f0174036865500a234740178077066a10dc4288f7101f211f46868d572746349a03bc05d00da355432a802f00a207cc64695690b8a351c6ab80770c7619b451a8289128e04d491f88591a1901b605b806d0caa0174017843710a20a440e68dff25065464714854328d60664a27842108be08240fe8b6716f64e8c5b54291816e017414840b780da017405b857f061102de14b802f086e01440368851270e179419a847d01f23dc432a805d03e602dc6408c952746321214bc02f00da214419a843708fa03e431c805d00a2348c5768d1480db01b402e829703fa2de214bc5ef052e19543dc8a04852f01b402e820980a207f45b4406d85be0b3401795690c7201746ff92830b8a04c4054806d1ac6353422c87b9041254b46a183df1ab501b6028802f00ba0b3403680778bb601dc184406d857a1164166802f250602a46ff813105be55a421a863900ba1ee44fd952d026a01b41ef82971a5101b631c806d05ee082468541359bfe4a0c39a814d2ad21a642e294ab086a0cacad58c89036206fc09a8d28857b0b340179283015237fc09885c505be55a402e8d4f057a08240758d4507be357216fc2cd005e55a432a805d00a2346cab889471bfe4a0c2e2923f026202a469183f92aba0f7c68f42cd80ba0a4402e82cd068e00bc21b82df03e600bc02e83830f7227ec64283f32b5610ec640434783e6324a16fc1f300ba0b340178c950706117c38e80f9108e0fcc1958c851d2632040af82350dde323c8b1834722d50b3602881f319050a460fe81f3169d02161f28fbe80bb07f401782cd010a01740288b99052210d46ff928310a23dc409880a91c5251ac5c387111bca2ea2148c2cd010a017401782910b8a2f72148c051059a021402e8bdb17320b7c6ff9283297204c4335888b0f5e0a4216fc05d010a00bc1668bdb08b20144310865517320a2401982df17860d9c5c3820f0ab62f321b3c05d17860b340178dff029a52ac327808517b610d433481810ab60c5437783a10eee1ce409142df97b610d43368a35128e2ea491f83f302f651ac00e8b871526146cae542898caa179c14442cd83fa017404281f316b90a6e38d80af1705091e0a689b6824714847b5408580ba00bc0288437010a2144ab182470c424a0ca8c946b0da63d6c11f81fd0bde))))) (q (q (q (ReplayFast.packedGroup 6 0x39e0759283295653dc06a80a3014a006407385691c49039e2b4801901ce385a075c59b003254a43f38e2481330d5404c80eb02e605f600c811714b6396a0b9c3551bfe04c408b8a5b00322f9c7328e511b32358431f842b04ee068c45b89272115045e423869881d7026408b80191c2e03ac70d41178132006419d8095250652ac25986d329ee035405180a5022e2efc6c18e251c26158c06f8e090936416a08bc0e701d7211434c40e78886193c2d281cd0cce03ac31a846302e502661aa809901ce00646ff864f29ae396c429879f2989039e00c8e171c36158c25981171c010266073809902fa37fca6b817f10a626e20bfc01902be37f20bec0191912161c6ff94d72b8a3b9c0988e651ca21ebc2f0863f29fe265204cc0991bfe04c494180a909660d5432c80eb0ac60bdc2ef81171bc2360c1848e1302de037c31f849b03d60f6444f41178cbe158c3278dff039a21141b9828d1c5206f483390470e2e4c3409940eb8032057c6ee4099a50637fc054813101d6158c04c82f71c26389c24d85df0c7e0f6448783b881d700647078e230c7e17843dc908b124a25e44ca40e78032039ca6b8be702be57145d840e780322eec5df809902be2e8a02ec019108e57145f3402f861a2b1200cc1ff03e60062015c85100b5009e20888fe803b32241f983c5066e3b9a00cc1fd01ce0074013802b2ac621440fc8019166a00bc02dc24f00a30fd4510402b81ce00740158027901219a4013805b0b36558c7b8885100a200bc31081f902fa150c59c8b3b166e00cc3d786092856115c2158277068a44b474e83572669016e6ff81310c9e009c1ff8f1b08b218e4017861f159608dc019401d81ce007402d817f29065164017861f06f60174532826516a901765a88b630e8200bc30f837b28b2085202dc0e7003a00ae3348b570056262a00ec01d004e016c1bd861f00a218840758af90c3e01440be81f9022e2cec02b805c80b7009c07581ab247201442d28af928561bbc3e481f92aba2cec02d898e835707e41c18b4281e30b144b140eb805e009c30f8033035652e4144401d804e3c6c0138bbd0ca600bc91c861f176e52e401985dd0cda251c91f801d071e2e040788ba281cf07f4073823d0415039e11e80e716ca519c6ff81310b4a039c69f8e5717ba03ac5d0420b81ce2d941bd820b02f908f601580e7004e07e4600420b8356519a0aec519267d029e191831916f5014e21f81cd014e1d5c194827f08c24aec105823d00a6057416042bd864a3222078c02f014e193c13f80e70cd2118416f821903c61a0c07982bd01e2215a10cc0a70c9e09fc21f81cd08c20b7c95d92db03c6086411d80f30d5109e63968acb04fe0ca47c3417f8ac20062073c17f01ce19a4163802b04f20062163c17f01ce52d20bfc1ff058e00ac0bf80e703f230b2163c17f01ce07fc0fe8b92844310e41f881d106ce0d24a258edf044109560c08254816b073432593e118b202d212ad3e10eca0a420d5d239005d05fe07381ab005619a40bf898a835705fc07388e482ff009c0ff84430c9e077c09880e71e3606ac1ff802f0c3e03ac1f540cba7c21f4c3ec876508860734524899905be0954518817f0522060435f80cb0ea10afe18c8b6a856b049c0b042a3840a2f6c18b8d54840b0c8c18c8b7282fb05f430f802e81cf3dcc0734117805e2b7a073c2c7022e211c6da820501f2039c3cf8338822f07e407c82bf06aa211c21b8db5022e00ac2e2832f2b9a2fac9cb938700b9045e2e280f90e3a211c22f8117086e36d43349347005e51ac30f82b51d264e5c3f289cf0cce562c3af81c1037620f42f392ad05450afe15f82c78d72006215fc6b9057e0b1c017861f0fc90b1e0be87e4857f074c423845f022e10dc6da86690242520c38e80f928d600bc2f382b51d264e5c4e786ef0382482a151d12d242a0d7c854429185221aa2150c6630e5e1d8c038425b97b6127c5d7424fab360cc420b82cc84733a346984223849e268a107c3f31d29082e194927883c31cc439184a882e30d0c13b821d046a0f3c78088de818b119c062414f88560bf209ac7c90f9a3782092c3cd1bfe04c409240ef89360bda05dd5831bfd016e1f29468804f363400cc1350032211c2e2845f03c210dc015817d03f219a40f982052b9a03e423f8bef17ee0cbc1e59387004e1c6c10e814f2b16570c2b393b51d36016c47c82f70c1a0b1200cc1350032078421b802b02fa07e4ad581710176539c028862118660fec07794e718220cac63b91cd0a3601720b8c02b03c2082ca73865503f205c46358c7f182e18ec11141718056078409a80190656082ca7380510c4207e41c18c3118d230343e4821d00ba0c5401bc8712215006601b802b03f200641b181e102fa309416a80bb18f231dca73820f182100de00c802b006e07840fc820b29ce05c46108c3118d631a461f8a47181905c60fc8037047207e41c18c39182e05c4624401983c200ac0be81f90032309463c8c7706661d0434e40198056006410542398c760a246154019805600dc09a845b0031082e0f981f905e60a2460041e1826a0cd4015817d03f207cc7b88037041630cc0f08bee841704d419a8851013a0f2c149845b088a00ac7b880f902fa07e41058c25017631e462194e70a8637fc404834318221ebc098842b04ee4f62105c02b026a) (q (ReplayFast.packedGroup 6 0x21b43f687fc824b1c443bc40e78032211c45a40cb803207cc017c01d005e3dc40ad813f003a00bc22e80e702de19349469423015204c40928019019605c46f98e5b02e70f94353417188561694048817f073e263494988c5062608740f382ec81970064065416f83b237fa073c01d005e16940e680e70c9a091ca11415b827e0074017843508ba073413f92390f6649c419284d7084202f413f864f1bfe12cc0a68199037e06ec11381e3150a50ec0c082ef00ea03c209fc02f1bfe05341f9843528d600742d281cd027e26f476f93fb06a24fac0798290827f0064017801d086a2994a3583f30e3a04946ff813119120cb49fc815b043a04fc7228e592b960f9438d895d222504fe00c8bcb027e393a0adc0191bfe04c40be813f1cc9049600c86591ac2354c3dc85e101b30f9405dc7c908b2565205ac0af0e360a7a017c02f016a02ec00c8ddd161a235c49a8692816b02d405dc1fb017502d600c80b50c42208400e85a5177634dc3e490d71bfe52ac70b814d0bc2269c3c8906707ca08749e5912b037e446205dc657024902d600c843f003a195c410864f04f2435c0b7402f803203640178fed0176007423285a51bfe39ac05a81d8817718840fd801d0886193c49493e1003234dc711833f10e249fa017c01901b23fb4017801d09ba02ec9f040d980322eec5f380d9019600645bb84430c9e112c00e892917ca1bec476886b02e22f6206cc019005e032e5d6815f17b100be00e85a5034a032a00ec01d1b66056c017801d1b6603646b381fb16f9036606c801d1b66056e42985690aba056a06cc0d9003a00bc0b981fb1b6636c432c80df0356345c18082770ad23c446d741ab9b6654a40d58dae82e700746d9802f17262e8432c8455173255744c79291068e05cc5b4827705fe07942b48f11173d05ce6ff8131247254a45cb8b9f142a18fc18684e90a4a533206cc01d009336cc075401d805e007469f8258803b00bc00e81730429007606c802f03fa00741418048803b00640fe843528d6322417d84550b4a2e746e98dc70f9254f432c80df10a2263c4c88dd1252223043a0954712fa0b6c0b38d21046600720fec1fd03fd036601780d9042b006469f8dc6841f00645ec420b803207ce0f98dac81b300bc06c81739a7e00645ce81731b41036606c802f0416322410788430671082e0ff804903e507fe00c8d3f1b590366a6b802f01b207f400c8bbb02e6377206cc02f01b207f669f81f3803207ec5ce40d9803236b491c80d883d7018c06641d9a506110c32781cd13cd05be0928bba818b1f24120409180323de2017c02f03f60242017c019018a00bc2b48b8a818b03142b4802e818b02440fd8019005e024432c80c517ce049600c814b17b103163f385b1108600642a18e290d6e1ebc5bb84430c9e0d540e69283024a1efca208bad08c6006a017c091005e07ec062835501d605bc32b814b170d05be0fd8b8e81d7211407540c5803207ec5c5402f812205bc0fd80c5005e19640a583d0818b37fc221947108d20d540e681eb03b2150c71480eb0189076642281d883d7110c43381d997d22f746ff8131059223ac492908b0c7e15745ea416f82de02420b8c7b90bc226520b7c01903f62f9400c8bd905921ee42f08099940223b2048c0910132076421a92831bfe21442cd80a9026238a4a35871102de15a400c8b8b1a2235dc189958882df37fc21a885128d6150c0cc81cd250638a4a278421088a558c2cd8f5b047e15a46ff814d086a2144a3585a52506558c2cd8f5b031221442a187af2ac6166c3278435129e0d54a55822928d605c406f80191042169476087e32096414c0b7821d1a5505c600c8b77175a10ac0b841d983b2157404c81d9012200643269423026248e40f58d971b2604fc68841eb8c9a508c098928d015248e432b81eb01be07cc22b87c90bc21ee4537955d10fe26344c7892510d6167c3fe84d30ab60bda0f5c0190cae2f645f28b7710b210ac18185e10f72263441989df0689076604c81d906aa214c0ad41d9812200646ff813103d607646c88bcb1b2507ce00c8e59055a354a0ecc01903e639142f087b903b107ce22b8dff02621d7400c8e590dde24420f5c01917b22e2c0f98bd08133024432b809903d6267c00c80910cae02640f5923910122eec6bf8d3708b2110c9418f210602385c054955d0f5e17841a2898d252610020f5d2390aba006404a8bbb1afe34dc4e58e228133024404c8569003237fc0988e0f1796385a04cc091013237fc09881ea83f350dca9941f38c7e09aa0f5c459036607ac0d5c563035507ae6bd875d1af906ce708875d1c3106ae71b874113220bdc436825083472edc5e58bb48133006432b88091c1e2eec6bf8e2308b237fc04c830f1c2e04c44c68993299a161c31f892511c61c4429285a08133006471b8e22812302640d180912472558c2ae80191cb605fc19c8c88812348e421a845f2ac602420d1c099034600642ae8e24834700640d992390b0237fc70b8d371c4604c409fc5e1027d05ce06f849e82b737fc0a694ab0a86193ca5f895714b604a63cf809c822f006409440eb8a8638a435b864f039a1984833936b0f7e0b7406d85490191039ea6b81168133026407580e7086a07349418dff2956214406a854328d6028c0cc842108be15a400c8be71b3222746fe80df02b5) (ReplayFast.packedGroup 6 0x37fc94180e5019e215c94180a91bfe0534a5580370c42110c327801d006627dc05080d5035e01bc045844b119601de03787af03f600645bb807711d61062045c08b27e1035694194ab1bfe05344fb80a50c02193c0e681c90a960352067c01d006618046ff92831086033c072c1bb097e03561678510819f00dc31080cb867e032c0fd8019173a0adc5bb40cb803234dc6d6927f1c4502f648b85430886193c00e8033039a419c9b58099804a0a94558407780322ddc188807681272a8c93b870e811b1efc2c587a127f9022e00c8d37043a36b2029c0530032260a042d4f701aa028c4f54077803223149498b9d01ea2dda037c01907d24f52029c01917762ddc17f8b8a806f004c3d9801d006610fc01b827f08ba0af454784d7017a27b42ab8013006e49c40df8dfe806f007401980370bfe24340094037806e01bc02980130f660074019843f039a166c51c8dff25062924438814d017a007c03b8fab1d0a1c04ac18a851dce150c117944f020101de1f987dd03924e943b380690e5d01be009859b2472007401986010b05014e00e803300264a0c6ff814d13b6286c2cd94ec806f004c00e802f90b600ca009c02f01260edc0098037030200dc13f802f003a00cc2ff809302f203aca9485632996132c39782a10fba1f5439c8461047628c417782fb05ee2a8c21f827f039a0eac524806f0de60fa4029406f887e09fc0e683ab05ee1bcc02983e51b621ddc6d74053a36a023426891b0806f0074019802f012605e421f864903be226c2ff81cd01d62924a6589150b1600dc0fc8fab289e1d4a01bc01d006617fc04981790c9210fc91c95291136290448a862f0996532c2b180e5122e4d246c5806300d900be017801900dd00be00c8077173a0f840178037144e2f9c3d7865b010a21dc029821b01162eb2042c019005e00dc5f3865b144e1ebc00e80331472215c5f28a2b1c5229f43998bc704321bb44398bac80ef00645dd806f805e09fc21f803721ae289c194872d1f0d00de00e8033005e033c51c827f087e11943f3922f151e29f42c1402f805e07ec00c8e172472383c0178dff026200dc86b80191b5a1ee42b282f70be22c0c4908084806f006400e80331bfe4a0c91c8d7f005e12cc3f38e23061e00dc6ee8a8d067a0fdc75940378fce0074019814d13b6132c51c8a9b0fb61d7c2ea8a1b037a0bdc551833d1fc900be00c8b8b00322e745ec87b9177648e45e88dff029a4a0c4ed8131003a00cc265802f17ce05b400c88e911d648fc492839f16061f0450d8bc6805f00641f08425003a00cc51c87e717ca0c3416483c311da2eb443587db0baa00642ed8601100e1bb45e3401d9a7e00740178037002f01bc01780772472267c0fd802f01d6005c5d08b9f12e22da418c927280df005c00e8077005e4d5491c85a501d637fc941899f1b5236c40a68daf0bc21f24066839f131e4a4443585b31b3601bc19f86ef0806056a03bc077013200bc32485a5039a110c6ff92830da60e840a68f5b014a197c31a93730b1e18a434387a30ede1d4a04cc077002e00bc324843f03be04c4065809903f62e845cb8b951732113424d863f09d102666d38db11b4a36a424d863f08b213a203bc563005d01be2308649039a110c2a18e290d6e1efc95d827f1b0e104200bc017003a00bc01bc48b10a616acabf94e91b0e302a00bc03707c200740178017072201bc32c80770d4e04fa03bc01d072207ec32c80f302be2f7201bc01d005e005c1c8806f026a16943f1801d072200dc2d28649088654a46ff9283133e213c4a7814d1eb638a483f81890f26079408190c680df0074017801708c219240e684432a52267c42784110036150c0378e28802f01dc00b80e707c2052c0af86a70131052e32c813f83f603ce5d8814b175101de0738017026a01dc01740a787a6565203bc07707a6057c3538e1a80ef37fc0a681311bc2376c1ad955d08b21ee42f0898d131e29bc296887f124a21ac31f8dd7096a167c3fe8dd90c06126437389a10a2100de5df81731745005e01b80e70cb2005c1e8814b03f62fa200bc037002e039c03b8205158a02660fd8bdc80ef00dc00b844b0cb20f8421280e70f7217840a580a7013211b200bc0e7003a11840178649039a10fc13f81df026201dc00b834125b501de0fd8bdd063e2b1200bc44b07c210943dc8365118a23ac00b403781e600dc09f8e18806f03cc073802f00ee05c46998e1b063618843e4833f043a00dc93f417181e604fe2f09283005e37fc0a686212956110c00e84610c92169419f813f019a08ec0b88edf27f6056c20d8497044d05c60df81bb21dd056e2308edf27f6106c1a893eb044d04fe0178dff029a110c00e84610c9216940e6841107424aec052858f2bb101de32c8bbf176e1f2422c8dff29564a0c3dc85e1026205342969595027e2ecc1e580bf0c0601da079c0e7005e192400e843f0126226c91c81df026204fc0798e2708b206ca079c43f03be03cc70d87c92aba0f944e840f38bc208ec230827f02b603cc177415b8b4a08ec0e68461087e09fc95d82b31dce419c3ef851b27f606fc0dd93c6827f068c5df40e781d600ba065c02f003a16940e6843f01260edc4cc801304a900be01780cb003a3dc410540cb803200bc5ce80cb0032374437783211b8e17840738dd30f9255744c7899110d6))) (q (ReplayFast.packedGroup 6 0x1ebc12087fe818f06bc063817104ee10ac11482710b8a0292063c1af045200dca6b80eb014a0904063412f825e11e4849819d1fd504be09781a7033e3ed2127d239268d003e00795b080a300340aa80512b6104ce09982f6823b04743384247950a110ca289282834b10f41a4880f10ae0fbc7af4019802e32e40f78b9f0ad60692004c0190011090600c8b6e847b00649c8423b80323b3a11bc01925c108be00c8c12845300645d6422780322e2a10cc0191a21085600c8be4842700645dd420b80322f42102c0190bf507fe00c8d7683fb006466341f9803236820f9c0191be1079e00c8e4483c7006463741df8032364a0ecc0191cbd074e00c8e22836b006469041b3803237020d7c019173906ae00c8c34834b00646e841a38032374a0c4c01918e905fe00c8c4482fb006463e4179803231ea0b8c01916ed05b600c8d2a82bf00646a5415b8032357a0a5c0191aa5052600c8c90827f006466a413580323402087c01919d5040600c8cb681eb006467940f380322d82075c0191691039e00c8ca481cb00646cb40d5803233fa067c0191cb1032e00c8dfa817b006473240b980323942052c01917cd026600c8d988127006471e4017803237443248093186e02646e7865d0bfe005c33e4099803237440498c370ad60072049c0191ba207d42b58b9e802f214c00b8daf03ee30da00bc0171b9e024c6d781fb173d024e00c8dd10bfe37242bb857d1b8636e42f8849b036a32e494184b3295602e4087906b13da0794867408d949a12b200bc0271b5e07dc61b8017173e07bc65c408b963248aa042c64924a6008a02cc40d00b101c600c927c80df00646fe83d31ba5014e00c8f2e809f00649db400d80320032013c0190ad60032012c0190ad20032011c00f0aba00dc007802325063d6ca558563012d008e00e8033039a003c32e8649006e4a0ca5585370c6a162c2b484430046245c3df87530a82570c2b18aa28047008c0fd80268047009c037800f250619242218037003a00cc01287530a820e84051865d0bfe15a4ae186d30e22008c0e694ab0a6e18d42c582950152188407581d3009e1f84042805305ee0bec18d8f411f51014e02982f71e161bb44b38969247e246c038808b2a46376a045c7b91c72369a038d01501fe41e2029cdb11c36384c70487b909361bb48f4404f874e0cfc47f808c804f01bc00e8033001e19742ff8569088600943a98037250619242a095c30e22008c1e581cd295614dc31a858b052a02a46ff814d0262188407581d3004e25c4029844d00e21f84027846d11de21b417b8f0b14c2032c5ed40718c921504ae180a50e0e0262013cbb317262ef45db86ed0be21ee49034025801e37fc01181b108864a0c324801d0066073432e8037295614dc31a858b052a18842ff856901d619f40e9880f20ce4dac0378025004e1f84038854f0a9a022c17d8fa905ee042c08185f11f5a3ebc151876d1c31022e0fd942f011602165308e271c0e032c70c40279bfe192400e8033295605342b48443067e009c2ae833f29564a0c2218092804b01bc007936b20ce007401985ff0cba192433e880f0f5e37fc01181b10796110c94181cd006e52ac29b86350b160a540a681310c4215a407581d3014a1f842ae80a9010a0094222897100a6013c23680bd11da21ac17b86ed100e1ffc2f887cb1751013e92a804f0546032e2f887cb201a482427091e0817b29841e18b9e8117022c17b40a58c920074019833f004e157404cc33f012707341d080a313c20e9c046c8bf1da5022e3768614804f19240e687670aba1554013406f8ac6003a029cb7b17aa2fa45d083c917b900965b68bbd176a00944e0404f857e2eba012cbbf0f962e8a011c00f08864a0c324801d0066073432e8037295614dc31a858b052a17fc0e480d50b8e01b2007c04f001e00740198dff037a06bc05e891700461e240468a848047245c5528092801f013c01b801d006607343279283122e003c011854320ce4dac0458aa28047003c0279283006e008c542878915461504ae14023809e003c83389170df9003e02789170886193c00e80330c02003c2a1906726d60092007c01d006618040278917001e215c3c486f5246e2a14011858b0f424d82007c01d006618046ff804f122e4a0c01b86651086014c542800f036213140378a850a720522037ca850886193c36993c51505003e00e80330c0237fc0a694ab250607244fb8175001e02949e28f6a80a718049b587bf095228ba027c01d0066073432784431bfe01bc0df81b1009e150c714906726d61adc04c404f809e014c2af885680a7013c42b8dff00de06ec94180370c42110c32781cd0da60e8405183f7074e1e143cd946100a63b4a027c0191bfe01bc0dd81bf019e013c00e80330cca210c2c180cb1c0a07ec5e340cb803a00cc4a182c480df37fc00e803300de150c71486b701ca06f40d7808c8117280c03bcf6d0da60294109406f819e4a0c0548dff295600dc310844301ca06bc065885700de025c6db808b1eb6112c03b8f20819700dc310884301950396067804f0c9e007401981cd01ca072417b92b30589039600e8033006e37fc0a680cf009e52ac31092830c9e073403782f71ea616ec05289c5003d033e221864f003a00cc30080cf0a8638a4833936b0d6e00960128a2f0f7d033e00e80330c02) (q (ReplayFast.packedGroup 6 0xcc0bd93fb078a033400f82e7024501fe014832d0e5211dc00283e5025e03b2032c057002e0cb4394847700520014195832507ca06ac010834900ca254c171873f0332290a02bc017065a1ca423b8029000a0cac192845d00fe015c117808f1bfe52ac03281ab2b9621c45144065865a0084032408f86564d1a02bc32d0e5211dc0148005064a04bc048805701260014014832d0e5211dc09783250dfe02cc04780d51f86041481740b3865a1ca437f845d005211dc0508005025e3d1c00f84b902ee3612050c1cf13ae0ed40ac4057865a1ca4002802908ee04bc048832501260cb4195832500ae035a049c6ef01aa4442048c029000a0cb419583251bfe00740a6803302f62a4c28d86ef2196020c0f2906881074a0c17286d303d63bda03fc15b02f204bc11e8019024237fc00e81532506053409880cf03b2061c0bd82f7216e27dc0f280a1209d005e196802906560c9422e807f02f2056c0908dff1a7e05bc00e81532506053400b80bf0262033c0ec89f7030e024a03fc32d0e52211c23b80b300fe00240be817f0c961f2c4e8839e80ff1bbc192832d00521ca405988470656020c05a807f0fc602448df86ff01861b0481c40c3815602bc2ad810e80ff0c94196800500521ca419580b30dde020c05a8477018603a417b86ff00fe44447f9941f206e03ec14c906923720e2c73740e985d618042ad810701ae3d1c4fb40c38dde020c05a872901861bfc30080e901db07bc08040e98e52211c029845d085607bc32d81fd068609c413a8663097e2a3c56740d583de052410e8100818707bc0a495cb0201020e394884708ba37fc69f816f003a054c941814d017e020c0ba80cd13ee0bdc37f807f1fe6063c0de8063054102ce11d83e507b607e469f809f83de07f2044c1f5001501960e8944b06920734178809f05c6019477b400b81320cac005808907da03aa044c00b065600a40028089086e04bc1f281ae81130f6c114400b865a02240058477022d002e0058029000a0cac1928171011206bc10e911308ba11fc0b8821d101e445c3dc820e81130cac196821500520014218808928960e243d786ef2b1e211c0744089886200a422e847f005210c40028089070a0cac05980eb065a002c1b38229042a0bec42380a50482114c1c586ef0eaa0e7c39c898f11a6282a044c32b016603ac218832d000a00a4005800308ba0da414282e110621b147e480ed01121bfa059c0b306560354052884701850356014800508620e243d7832b289608a419682150dde0352061c431005250b2059c4310052117423f84310656002c0018029000a11740598a7b070a20441a08229108e0294120845302d24ccc1cf40b380060da4170818b101e083c7e480ed0be6026c28791b680170cac1928171065a0854014800508ba1c44128800b0f5e10dc2428847014a1bbc107813b01d60fb405985f3018603cc403821d039a37fca558977035e05441b4923f069a1eecaae89ab06b20dea09dc32b086e00a4002813b07ca0f6c0d7812f045104ee195832d000a00a419281710e22094400582150dde10dc24288470f5e1174061821d035e03a4097c367289503a6052822901ab196c43940c3842a1bbc88893b30d62446437c938904824adc83340b3842a1bbc1f6820f085e1ebc320813b0be6201c4bc889503ae0a6488891ed221d00a6195832d08f2117408b83f51ef64d1a002c32d06560c9422e800508f211d43a687290016000cac295870d760dac143849080171c440144005865a0c94002935b28ea51dca36800b0e5211dc9fc80b30186056c06a8019015603a40a180ce818751fca3a80c3036a52dc0a540c3ab0e51fc38d80c281d340a4813826f1f35030e54b81b303ce1ee420f40b380160c94002946d28ea4d6cac380c305ca1a82005c325000a51fcac3832d0656002c014c251086e2a5a005c005065606bc192947f28da51dca3a9587018608ac170800b238e42cc1ae922c8017000417d8477025e0ecc0e180ea800b00a4192832d065600141c081210702086c17d800b016602d60f7814881671c6c05a929312d253e2005c381001600ee0f7810e800b0cac014832d064a0014128800b869a192c4428544800b1174218847f00520cac19682150dde0c940b88847070203cc0029359045a0d3410580d70162410a002c02900020cac19682150dde10c417d803b008a04bc07580050692008417180e9237100160e1824100160c9c002402988620c94196832b08ba1c4405995a5005211fc0ed88471026069400181cb042a05c412080a516160e7a0e5c34b2b4a1aec99481c30396002c2dc851926110266006822704ca1ca41988255086a09ac9d08255086a0994135946b03fe089c3948331043209649fc821d079e09e474a809904b207fc0ef87b90f96445c7d5911884f3095413282270e520cc4012426584aa099410c847708e607349418dff29563b9c1548369115600dc0b0426ba68a089a132c28b13e10956027822684a316ac10581710e3608520ccd3bd1ea101de0cc936b10a9009621a864f10a2009440e83fb08b61e4c1494025886a193c428881d0e3e206c35b80252ac6073400e928300ee00ca063c1af1bfe4a0c09880a9018e089c7b8821504a205c401b83fb24e10946215822907a60d0c18a86ef043a56241b08711118a38a45428979108e) (ReplayFast.packedGroup 6 0x3ce04e800d00ba26cc11f83f5009e0c1c04f8eb303360cc4032409d801a023e69f8036810f021c047810d006e02740aa83f52b32105414b408f810e003402e40878e520cc407b808f08660cc423e8e3b2ace014c0278307013e1f2c043409d80ba023e33b803680bb03ccad8934700ba08a40578437011e211c0528241073e263446280f5044e002c22e926f08f606bc1e58343013903d6ad8934700ba02bc0478847014a066c114408f886e023c3b482290336029422f9599022d023e113800b292901769a395b107e6116c02e82cb001656fa02ed5b108b64d1c1f980f3011e017401480bf886e3c4a02ec22702e209dc217845508b60fcc181805d035e1c74052865b106621643a08341131a264449288c105b208cc1df817b017e0dea02ec30304ee030422a845b00ba196c42c87411e22083c4c7899103ca4a44460834705b208441bd408fab624d1c1f9871d011d02fe539820e811f10cca29833100ca1bbc17d8227011e029205ec3490cb60fcc22d843310b22644460874128a60bec22a8811056238c413a8281054e29ec1398f0d106203f40f281770dba438204ec1e9041d016e14581af07ca44f414e402d844e002c98b402b80ca02f4057802b0012558c993402b815e019407a802d0056019405780f5005a016c07b8037147900b602d80bf020e016c04e80cb024205b40da83cf036a027400b816d068600b40a5412180b6041c04e80cb01ee035c4288437270e0c4c06a902c813b2144012809c820f0e1c02d80f701ae032c05f8851086e002c9c380b501aa3a440f781fd029e040202dc0f71a7e041c428805b1ee20fd404e80d70196002c0f781fd01be08d41ed90212aee40c2083cd3f147903d605780f700ca558c0488065015e558c51e40e983fa1f2c09a40cb81ee032a028c3f506e20cc402889091d65039689a826d1f9902be05e8065001a03ac072885100b60034ab180eb02e203a41c98d3f07ea035c057800d0452089c11a871d04820f6c8188d73207103a600681712ac6082c11481af018e03cc131820e81cb003405e80eb001a024400695b08197024c057815e817b062c03280cb017a003421b956303ea4d1cab3859b1c52150c0638f6d1bfe3bd4008877b013a4ef411f86c91ded033e9a38dff014a150c063837d0e3902f600680bc8197062c038800d2b6902f60c595b480e32144032c10701d20034014872901ea032c42380bd0f960e7c4c688c5024201941fa8019001a37fc01b80cf026256dc0ad406580ca1ca407b80e5108e01c2074c06501ee01c603880e881cb0034096802901ca07ec0e9800b08ba2ba409040719a7e01c2096c0bd01ea032c00687cb073e26340908d3f006e006456e815a81eb03d40068029266e04b4074845b02422ba401b812fa86a002a096c00d00524cdc69f812081d303a401440f581ea074c1f98107a66e019207ac00d005203d4103817881eb0034014846907e203a6011807081c7064c7da40e183da0022068c3e507da06aa066c6470019030e32285192bb102fe07b8023147902ce3dc80f4815f02bc10580b101e502be05780ab021d02b60ce8193210902867db818d1f79026604982390156333a049c0ad015e005a048cd3f0045023e3a08776811300a4041c1fb00ff07bc66b4065801a00a2020c1f7001100a610a8041169601940148b63003a56ec1bd402981060dec0208b4b042a019401495c52afe2ebc3d7807f16f20f541fe407f80ca085401a8be9101201045a595c5175e01fc041837b005210b4a748b8d079e2284168839d05a609f203fc07f00c9020e0208b4b042a56ec032c041169600a41aa80232601015e2c68160808301040fb8bbc8083015c1bd802902d60854abf88530c8e570435b87af006a2fa421b835517b6010409e8baf08b612043df83470f4a415c4988421118a0aac4068b7880af0854abf88530c8e570435b818b00520d5432e81ed16c64dac3df9067160a141c16e858b0f6900a600c8215005208545de957f177a08544298bbd00ca015c5f4865b00320304a468bae80cb0854032865d0f5e00644c6898f124a224c435807f01822f6c5d7808316c607b4a878b4a8107015c5f487cb042a197400c864924a652442bc8b4b0262176c2fe816907ba167c5e4880309c206b203fc8530429019610a885300ae2fa41bd87c90f5e116432d801901822ebca0c87e317b6096c1a38931252224d4492898f055e20ac0328b4b030607b41ee8b631dea4332032c5e10b0e00640608baf00ae2fa432d8809042a27546d9959916c611743208b8d24be03442cc80e101c61d143a18141026e127409c40578032015c5de8215130e2d2c27781ed16c5015e10a8019005311a40fb93011b662d2a00fc6471559005e00b814900ae00a400f405790a6321a014c56b0291005e0a480170ad62d3a00fc1fb169d005e00b81fb190d005e0a48035003e2fac0148017192a324c0a484372afe16ac32395c50d6e1cdcae18c850d2a1c1c38487e10f963e649188741190211749c6865f2b3204b431a40298aba052200fc1490ad607d45a740178ad20522005c09900160224002c32d0e52211c23b8029000a0cac192845d002e015c03280a100fe37fc00e9283006605ec549851b01060f9400e803302f6054c0e680a1025e0bec00c81a30dde007c1da83bf0d521ce43bb401f803a)))) (q (q (ReplayFast.packedGroup 6 0x1c6c4e6404988c202f200fc01f176a1574010401f8042007c09b8049088610f42208b571726173c5b640498c7e008400f81370b0e17840598867174616cc49889250ac603bc2cc401f803e008442286470cc24b7c5d180b116ae01244248e2912022cfc35b846500a205a43eb80c90f4220dc38b8209012a0cec2db85c92185032642284930c8e198406483950a92036a058c021108a191ca6f81ed167d007e01088450c8e198440b801f051a206c5c98b57081a110441e8b6d01620fac96f81e11746098c5da40b18042191c422881b08822db4330840d107a0a345ab801f1726205c185815701622e8c36f8bb481671ebc3dc801f1725001e0598007038226d208cd3bb0051042622087170ea102ce0598563000d02ce0b88119016607040dd808b111a12940bf8143030205d40bb8109002a045607791e28213022c0fd811501de40ec0849403230106060c3812b01de0604273909c83030754273903a82ff05fc0c0818701de04ae0f7812a830f005410181148303427c0ea903c82ff05dc8ed817501de2d6c0bcc1fb022905de2738175825607ec66841718ad6001a08cc55d000d01fe0fd832100fd035e8c1918903224632065d1810d9645fa059c007010a06ec08c9378800f001c007c3f3001a0fc400740078146001c1fb80b3064200aa059c3f5002203dc0ba817702e202cc06b801128da40b42af80ca816703dc05940d7a83e15c406b4177837637fa0bac0f7037637fc1fa801101aa00820b8c3f5002251b401080650e5211e406a86ef1d52440a0b6c4cf0409059626784a082c3133c25d415b899e12da0acc4df05ed054e2fc82f682a317a417b414b89b20bda056c4d305ed028605680a081eb21f407a4031806228f208dc11b2bb50526319816481a7062c06941438a1a1a420a0c0f7010904f607b8022827712240574007801a001a00fc01f015d029605295068273198c4a14137806a0faa096c027067904ae5ae81f1176d04865d181f116a9045e5b281f1177d04560f78cce821b1ca401041078ed200aa07ec63f07b103ee2ae824481d71574004402d81ee00b2069c1cd019f4c840fb80cd83da2d5a062c127025601ae0e2806a815f003401640a5819a191c01640a3801a0082040c0c506f5017604082f6805b0084016802b000e56d49a381cd0c9e37fc94194ab02a20294165845d001656fc1e5948906da0df41bb92570146017408a834d0a7207d40f1817f0dde087c0c083c1006502969a2802b0ed21ca4423804f2472016e0fa8008809f0c3c0fa80df045e05f413b865b1e2100b600383492b6a4d1c22d923d01820734941800b10a24df4a1a4007804234fc016805b009e56c438e800700a60294038c0310602027c01587411cfa26444368ea700e20bdc2ad803a80b70fd451e402d80420b2cad883f501a50086010805b0059017632781cd0822091a016c02d2b69016e69f805c805b016c22d802100ba48f41a481cd005a4df4941402d80b600841f7802d0596029622d923d017e0ce2016c02d0041016e114805b014a02bc02e864f0042494c0758241073e263c435820f0be6093202dc05d0c9e0084410805b24a6211c067405b80420174327805b24a603aa02dc1f704250086010805d005f008cada40258f5e195c3e485eb2b29008601781710042019402e88510a861ebc012805a805f0084032859b00b900860d78021041e1ee401780a501f603ac2f9813d111605c407e8e371402263a07ec05d044e09fc48540fb80ba00bc052865b0042116c21a81af039a00dc6448171001610ac165883325060d04210824726d65102017c05d005e06bc10787b900ba169400e85e10c1203ac1f3816b01760294423850721b902ee32c80ba81eb4a2c01140f388b6009405f40c7818e0044125825d079607bc69f801701a609dc22a80df05ae23044c8884710a2014c71b806481a7002c98b804e818f0f9400880d50022062c07b885107b607e46448005800a0ce2059c01100160b2c19c879b0022002c16583390ed202ca05ecd75044102ce21b946b005502760e892e8810f027491280872465027604e87e90fea485a04ed2270fd6482a043c7ef242901c638d8ed880d73d640044013a9ea36cc00940518be62eda018c0f7016a00449a34021818e0172008c09d001a017421980310dde0044a29800b01ea24440294011813a003402e80310042001c04f8011009e1ea404f86ef01da0f94029865b016621ca018c071010d008604e800d03de0172008c09d001a01740cd80f2800f0274006805d010e001c0328011108e014a003c09d001a01744d9804f060e001c028809e802326cc04e800d00ba013c003819b013d001e05e809d001a0174219945302ee002c198895f00ca1f04003805308aa1d045688824800f10cc04e800d00ba514c1988065136602f40bb895f010e0fd481a806703921bbc0108f1508b601ac1a480070022202c417882d0c0a156c2ac80d30c6600c475680ff01f63e72079c0f500a502f604e800d13660fd4043843301e6514c005833100ca008407e817b0f2e041c4238433013a003402e9453066201944d986ef0042002c1a4845b07ea014ca9887411f0a02f2083c05d0dde090c1de936d0d1e1a0c346824900a61f243a0922081fb0d2422d827a81e7021c42380f281eb211c04340f381e60274006805300b9) (q (ReplayFast.packedGroup 6 0x1609a800500f2039c0068071004101e6165800b0063001407c80e9026a003401080af020210dc015934700620e7c008898d252601e414d958728fe2a5c0874005801a008405f843700624d1c0a3828b000a514a05fc03b145902f6453819123f101ee02b815c80a702f403d8e29150a02bc010800b017e014c0328a851c520324057862100f1032605f802103ea08ba05fc45d108e02bc644805515d237fc7d5816f037e06c40a689f5137902f6057807b0c4238a412c8219017e019405e800b00f102f601080af017902fe057802110a202f609e934480f702bc03d80372b6901ee057803700424d147148a8504fe02bc005807a817300ec09740b581d600340758189016a002432681e30bc202bc4ad81ab02fa1ee406880ba816b03ac9a340b381d60192055c27f08c2496457e409781d605f203fc0d7019602b4453918680f30c5410e802280c3405c4538ffe809b403c80b86cb200d006607b80190c06180402a95b10032180c30080f700aa018200cc04d00320c840324019809a006408340618022018200cc019009a004417d8c8900c30c4c05a4055803a00ca026c01905f601340e094c0809b15a408586ff094a19ec80b4043808614fc98f4019803201e451e81550279006618e80550bb603dc2ff814107d601341c88061003219640f78cad01b23362030c14100c203dc2ff83eb063a013408182fb03de127c65e831307e2102c00b404d83de0c1c64d4019863a0c84189804d0f72345ca948018809b0c4c18e804d2a5234ca03dc441101e3e1a03ccdff1479018607b81ef02e9017e18e8321062634e202ac07f027a0504057404d863a0c8470c402380f644040268fc10046138c0a58159220643fc87e86d901664d72011c04d1f8201ec88081a9004601ec880806122161fac884910d00be440c3ca80aa8047017c8818055009a3f0401180ea80c34434030805f220613fc87f804d1f8243f43ca80be80c3017c279910280bf013403d91010dce1fec3f790fb221601e403d91010fde442c3fa91090dce01347e090ff0a22008c04b80b8809b01ec88080bd0a1a440ca1f80bd00f64404003804d0ade15f40048061210e254402f4061817a001c026856f001201ec0d09100809b003405e8007009a0024286910300f6440403087ef22160ec402f4061800e0134004807b22023a9402fc1972169013629180bd0a1a440c27a90ff0d8e035447a92f3009a03240b0805f00c242d41d690ea819301ec88085a70b520324885404d817a13d487f807b220201342d285a9030a42d2026c0bd0a1a440c27a90ff0d8e140487e807b2202058402693bd046e421a06ac0bd0a1a440c28090fd0d4601ec880816511e61644843910906fa1e1a05ec07b220202f487f86cb01a902f605e80d5a206050c88640bd80f6440445390fd0bae50f203cd2951da5008e03d91010046052a02ac4f321fd008e03c807b220202f487e80d5004616a485a92a721d63b4c12b86b321f64c441d887690af600aa011c0d5017a43f403c807b2202008c02a91031da61fd42b792a7028a442202ac0bd09fe43f2011c00d0316015405e90fd01aa02e4884807b220200840768595210e011c08280ff205a413429f9315263e00440aa802281db01ec880816d126e4bcc0ad40b98d7a1e8405c40d5817a43f403d910122161fbc27f9102817b12d40c5807b220202f42be80d52216169c9cf89070fe6443449c90fb0f2e05b42ea85930362421a06ac0bd0af6062c05fc07b096a01e424c85110dae44049d986f92212164436888fb1272035205ec07b096a01e424c85110316440405e88f511f64bcc49c939f22161b5c05f86f9257e44242c880d582da1fe42d285a921f62504064c3b1216902fe03d84b500f21264288910125e64e7c88586d700aa1e043c59107220a1b34352870302c216942d490b5254e43ac10682570d3643ec3ce92bc817b01ec25a80790932144488086d1221202cc05540b9815e1efa055c6b10df202bc83340978ade002203dd10d012e142c7e080ab00f603dc05c910304de43ec76984f121fe19ec37780650ae2002430081b90f2e42d407f85ad209a25d488540ab812e159c05e8020812f02f406490fd017e14f429f82c3205a14ec06a80b92206025c87f86891f8207040de930521f6421c0ee9109071202ac1ae8100812f02fc06490fd0a7e40b404b8fc1020a15840104097819243f401e8069001a025a064c0d50172440c97580ad1f8243fc0e080ec817f03540648fc1038202e488180bf21fa02b487f80ed878e1fc205fc0d501923f040e090fb017202fc88140c98172440c34492eb21fe43f45b89109099a16fc06440d5817a183a064c7e9221502fe98287f7221102e605c8fc10a1e02cc37f40aba1f6421c884838906ba06d405580a2817302f405c90ff0a12493c87e84b1205a041405140bd8cf6443205cc4f701671e54886409f88d2027c0428040813f07ec5ad403b866a00ec2b48020812707d40be405383ea06aa01dd563005b15a40058db5066200ec05980b901260cd49a380b500a600b413b880901da10ac55a88b3256a027c22d83f3017d02e62b48331016600b406a40b3866215a401680f3020d02c632480b0807702cc2b4802d007636d405c880903660cc40af80bd029e07ca05ec33101e502ce2b4800a81630074a6f8032812b) (ReplayFast.packedGroup 6 0x575400240bd817a0012058c0b10009036e4da80048027004c00240c381860012066d5bb0009031e4e38004817f490400240b98ea60012057d4910009028eabf8004813f569c0024093a9620012045d5c5000902162d5800480ff51cc002407ba97e001203bc373000901be52d8004806b00d4002406d8cde0012033c5ff000901962fe800480c7197c00240618c06001202fc8530009016e2ba800480b3158c00240538cfa0012027c67b0009012e33c8004808b19d400240378ce60012017c647000900ae015918125d63f9a015c4e3114e3f8a011c0711a0900862ae8004802306840ce900a80170ad431a4005814600440028769017e00aa002c0110e52002c0f78004802303dc017400f81f60432005c0f70016003c42980af006e2822007c0f70016003c32784352956253c02c82f500a9002e005885310a2019407b8021101e014c18780af00961884011800f01ba211c3278435039a07d40088dff2506253c0228055191204e49a0851901b63eac03b87bf00c6286c23886b1018e0332025c85301ee012c007402190a603dc00784350c9e207c02580f7001e193c21a92830a82253a005c8530042003c42980f700160b2c025cdff015e00dc543400f90a602bc00781f50095003e00780f710a6214402d805300ca211c0274011861e024c0fa865b0e821d6c117400f90a6214403280f700b6014c18782cb150a02bc423864f086a073400880f5246e419c6ff80df0ece003c03b847308e2418482c874100dd003e429801110a2003a02dc853015e211c428864f01ee016402a801101ea150402d84352b860e840b7812308ba4d4a02dc01101ee003e22d800f021d016642980af0c9e07346ff94ab03ea02d403d8008809703dc01b8009006e093a022c66300aa02d2021d3bb011100e6077800d82f20052003c00d0bfe1574021817b000e0fc44058db3051e39eca4c81c90ad200e4ae3808b02261bfc2658067157e1cbc81a94ad025a4d4c02c88bf00fd001e00685ff0aba010c0bd80070392071ca9595c70c92021409484351fe1001e00685ff0aba010c331817b07e6001c0e2885f0ad21bfc036854d0a9e011419f812d04fe118417c83af0746174c31892da808b17fc2ae885f00da151c2648085008a03a425284e7231901162b48085112e198c32394df02c6011401f804b2baa162c084805780be00ec18a8028808715ac006c00d07e6116c21b847b001a0044010400d801a00ba01ec4e302b247aa012c061201d008601380b8802b00945cb8015176a041c5ad8021007a2f544c380e0807b00945cb8015176a0084429803d01822e9a01ec025172e00545da8021179a041c5ad87cb073e263c94885b306f656ec070401588d200945cb8021002a07dc6d98008804b00840128bb503e2027a012c021007a00240f68b5b09de2f540128231174d0096010803d001207b45ad949106aa51cc01f802500ae197432481cd08b616aca588635057214da012c021007a00240f68b5b09de2f5422c83e706f60094abf403d979a008401e95c5174d00f601088532b7602c41bd815716b500662b590070162006401e91d925d647f402d86fe8033006407f8105231641bc81f804323b24bac17491fc817746cc00480a7834e067c0ca9007214619c486a405b80b600f48ec85750f32462c053838d200e097c129912507524572053d39b025e2ed40778bb680b700f48ec91f701e6229c8fe815309ce2d14058855d179a016c3c592010a4e40fc58c874680b747648fb88a70dfe47f201ec03d23fa1574964403da41e449402d803d04ce401a02dc4ad0aea046201dc03b16da04dc010403b804202ec1bd803b10a610dc2d595bb00b651cca4894ab02761204974811a80b7008405d837b2b76294a01dc0210cba00ec2ed92408077116c5b5845f16f61f2c32d844500762da402d80a68077008408085750076041c1fa8a52820300a422f8b7b08ba2d9c71b898f10d6116c5b580212afe56ec3d78225166d02ee09e8b6d01762da45b985870bc204fc5bd8101018205045b5845d07322d9a0a0c0bb16d20304acc8b6b069e2cda09fc035004104f60108469026f07c400b808503ee2cda05dc0bb166e0084ae2803516d605cc5bd40bb87ce17ac02d8021006a02ec5bd405b902a0082016c56d0ed215a4010805b005a04f40f78005191200aa016c55f0ada15a4010802d026d016e2b685690042157c02d413d8ad204de2b6802e819f033c0044135a38246bc05691b2825f11ac8d9412b90a60212094cdb3006d043e09795be805f02bc01795b0807700ec9cd40bd8cf602f2083c0210ad209144298ef5025104064298020819b45c47f0868922e902f608080bd019a1b2c8ea4101a3ba481405691f481f3139c07440f381e6052c0ac91d881e7401c0c88ffe81db07bc64d40eba3fe182a074c12b02e9039e3e4953d29361ff2071c0e301ce1b2c344900a81cf401427191f481c74044902814b23f1036680e9201249e47ba06bc0d520163ff4453901081ab03548ee84e323c903569758159240903460689005201606447fe40d181a247740a591d481a3056492791f4819b02f48f240cb87ae1f2c5ac40c9819206740c68fba8193038c84140798852109c00b4071a6420332018d3bb02a22012002c00d004200140fd813e800b0014018803b004e008439484790e39))) (q (ReplayFast.packedGroup 6 0x42c000401383f60002008c31b0001003e0818000801707d4000c05900c6009c010800100aa002400d882100be021405f81110016006401e800f0b8600444b292c3005607b401b401180c6000402f80bf003200f4042811100420154004845b01260384021400f80c6000401c80be8017009c01680630042000405f84370146017c0178055039a02bc03f81072956003c075945d20ce002c01c801302921762000c02d004e00ec01080010012014400d802900b24eec0338ba30022110c0674011805a009c01d8021002a2edc02c80ef0002002400d802901a601c46ff9283026202a407e898d1c6e00fc5c04001805a018c01380110042005401d8001003a2d5c3218005003600a401780530f9201640018151277654f4073898d131e1ebc44a886b01720294018842308822e4c1ae804503ad004600d8821008d000601383eb005a009c00d803b005201640038ba327761f2c1cf898f10d6000401983cb00822012000c063005a009c01d801b005e01640038ba30f960e7c4c7886b00524eec010800500a6000c00a80010e362db422080b90f5e03943fe4001805a0164001800100224acc44686ff0179006e00f805f005a007c0108085014610dc35b802508b60304240805700de1efc155801a804b018c0168027006a007c010805500122ec40b480250052021400a80bf022201945ee93bb01de01240f686ff16ca01748684049804e00d4010801f00aa0024083804a806b00d400fc02700762efc013803b003e2eda020c4e7176d00ee020802d004e11a4048802900da07c432d8049007601e418c806100e62d52024c02d004e11a404881f100d601a40248b53084a01b4014831f00e749cc1f58059000d01a6016802708d2013c04881f100da00a4090803707ae0e7c4c7899110d621b4220831f0dde534403487af017101b601384690122013c074406b83e200b4013804f08d202440148b6516a20c344564069804e00b4092802880830084020406787ba02da030c4530195006e017801a80bb0134283401380261ab201ec0050079015e02f905680670014019401380aa004a026c02701be02c2023c02708b2112c5df4045804e026403a8014806702240e44025808a016c02a816b004e00cc1bd82010049011602a818300be015a01bc027281d00660138019006e026c00cc019008a00b400280570dfe011c099807d03263a1c07540478032001402380a100f900660708019009a482c030900f0d1201748fb404d81c2019c034804d09c6052c8fe406980ba0062033c0e100320186035808680b7015405a40578042016402d90e500ce437402b90d5015a1a240304057808a001477d807300ae47fc047806926e5019e02d90e5114e138c030d0d3111a3ef202dc02d013d015e7de805909c64bac86e90d300b60084050805680b70014278804725d6434a01fc03f013a02ac4ac404f800a01da025c1f50095010e0278005004e04cc9bf813500da067c021811d0042016a021d0a1015a42b201cc60b000b018401686ff004e00e40308004807306dc040400580ce015401680910086013c010803923d613340278021008a085c002408980b2038401b80810042009c02a802d111a037c0444081809e00de02c8021004e02040458037016201540168043007247aa045c08d016201540794081805a3aa202ac0db00c2029c25280cd00aa009c01a808b01021f8c02f9226810302040f7822280ab03340138054814f036c03080e0813f016437f4033804e00ca047c58d0c1501d65638b56808f0aec023406d814e46ca02dc009026a02ec0ca90d3015a439201ec7710079012e0f68b648023004402d804b01c6013c90f86892401011e022806d10be011c29f853526c618d43438075024e019c2c7404b80960044068804f01b101f6010800880b7004403e808f00b61bfc071408f802201f407192c901a101f6027901c80eb011c093897329e5004600880e10932035c03e8001007a3eec2a7807480fb000401e92eb0a9e41da03ac1e51f59004601080110002151c03a807d099a027c964920500ba56f490d4075805a004437f91e480971acc01084aa802300447fe804b203201ae010807c80bb00842e6885f00d5012e02587f52015012e03a85c10096217c0648056809701d42da800101850046025801100ba01d601084cc80e7018c2a3863480bb01742e0802110be0322008c04b00ba138c010885f0022429a02ec4e300ba483c133912880bb008402bc00900ce1332025c6e701aa013c8f7403d808a01b49b28547140d00de282888c805747c4901924f203d00965fd816919890066012803d24164bac8f14005800a006405686891ffd006680b924f23d5000e3c780270006006402f833e8033017c02788910dfe0174047808880071bfc07a804f112203c42a3805d009600dc388800301ba00ac02b880f0e4a1ccc1308019039209a495984f88033031437f80f1003201cc959937280331bfc035907b003213e403a800706a5015e02f8056805700ac8c1918d02b23fa202ec4a501ea1bfc027800902a6017480440f5804e026c53486ff009e017c048808881d3045c0fd81ef19b102260748089001a03e49dd80ef23b503ce00680e901f20452072c09101f100e601c80e881c300b437f4019a78e3b4c1b7811f0fd60392002c0190009037e095800481bb) (q (ReplayFast.packedGroup 3 0x4c003805b0036008c0028021001a01649dd8151005e031c03d8cd900061164aae80e713221ebc43680b9002e004404a400780b2001c02a807c800f4eec0098023000e008465e800d08a2007c32d87cb104e263c4c8899310d621b44518009012a2734388801701721ebc01487fc8013004c0118005001e005453381670112038401490088003004c0008a25003e015400486b9012d007e0098023009e0092000cbed00aa000200ec00b003e0154026801c802f110c2208016801b009c0064029804e03e2012c02701d1008e0138022800303b4000401f805a02ca00ec001005a020a00dc02707d500660f78000802b) (ReplayFast.packedGroup 0 0x20134005807c8003002c00e80190002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42266 : (runProg 6 (evenMask 217) (s42266,get4 s42266 0) p42266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h79 h80 h84 h103 h104 h106 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s42266 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R u60 Z3075 60) u64 64),Z6849,(R u1 Z8 1)⟩,⟨(R u16 Z788 16),Z4103,(R Z7790 u64 64),(R u16 Z788 16)⟩,⟨(R u29 Z1469 29),Z4920,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2277,(R Z5710 u106 106),Z2277,Z2277⟩⟩,⟨⟨(R u20 Z161 20),Z3378,Z7181,(R u20 Z161 20)⟩,⟨(R u93 Z1076 93),Z4404,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1656 u80 80),Z5088,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2505 49),Z6014,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z359,Z3642,Z7505,Z359⟩,⟨Z1204,Z4619,Z1204,Z1204⟩,⟨(R u104 Z1857 104),Z5186,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6351,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z560 u79 79),Z3864,Z7645,(R Z560 u79 79)⟩,⟨Z1353,Z4815,Z1353,Z1353⟩,⟨(R u104 Z2076 104),Z5538,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2872 104),(R Z6651 u64 64),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3211,Z6890,(R u65 Z32 65)⟩,⟨Z926,Z4147,Z7838,Z926⟩,⟨(R (R u93 Z1499 93) u125 125),Z4970,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2313 109),Z5742,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3463,(R Z7256 u64 64),(R u65 Z221 65)⟩,⟨Z1119,Z4470,Z1119,Z1119⟩,⟨Z1733,(R Z5108 u106 106),Z1733,Z1733⟩,⟨Z2522,Z6082,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z408 1),Z3677,Z7532,(R u1 Z408 1)⟩,⟨(R u20 Z1220 20),Z4693,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5438,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2764,Z6406,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z578 16),Z3979,Z7682,(R u16 Z578 16)⟩,⟨Z1385,Z4837,Z1385,Z1385⟩,⟨Z2161,Z5593,Z2161,Z2161⟩,⟨(R u113 Z2921 113),Z6734,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3263 u125 125),Z7016,(R u65 Z67 65)⟩,⟨(R Z984 u84 84),Z4188,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z4995 u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2336 45),Z5785,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z284,Z3540,Z7332,Z284⟩,⟨Z1143,(R Z4526 u106 106),Z1143,Z1143⟩,⟨(R u103 Z1797 103),Z5129,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2558 113),Z6150,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z477,Z3738,Z7567,Z477⟩,⟨Z1254,Z4741,Z1254,Z1254⟩,⟨(R u104 Z1966 104),Z5468,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2796,Z6474,Z2796,Z2796⟩⟩,⟨⟨Z611,Z4014,(R Z7722 u64 64),Z611⟩,⟨Z1408,Z4859,Z1408,Z1408⟩,⟨Z2224,Z5620,Z2224,Z2224⟩,⟨Z2999,Z6794,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3321,Z7114,(R u1 Z104 1)⟩,⟨(R u20 Z1002 20),Z4350,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u93 Z1590 93),Z5020,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2411 109),Z5856,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u15 Z314 15),Z3594,Z7384,(R u15 Z314 15)⟩,⟨Z1175,Z4566,Z1175,Z1175⟩,⟨Z1834,Z5152,Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z6226,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z509 u106 106),Z3817,Z7614,(R Z509 u106 106)⟩,⟨Z1328,Z4763,Z1328,Z1328⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5502,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2831,Z6546,Z2831,Z2831⟩⟩,⟨⟨(R Z721 u80 80),Z4048,Z7752,(R Z721 u80 80)⟩,⟨(R u60 Z1426 60),Z4890,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2245 60),Z5662,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3047 u124 124),Z6818,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 (R u29 Z3121 29) 45),Z6863,(R u65 Z20 65)⟩,⟨(R u16 Z796 16),Z4119,Z7821,(R u16 Z796 16)⟩,⟨(R u29 Z1477 29),Z4955,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2291 u106 106) u124 124),Z5716,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩⟩,⟨⟨Z176,Z3412,Z7209,Z176⟩,⟨Z1091,Z4424,Z1091,Z1091⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5092,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),Z6030,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3649,Z7509,(R u16 Z367 16)⟩,⟨(R u20 Z1208 20),(R Z4654 u106 106),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u104 Z1861 104),Z5421,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2713 113),Z6362,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z564 u79 79),Z3880,Z7654,(R Z564 u79 79)⟩,⟨Z1357,Z4820,Z1357,Z1357⟩,⟨(R u45 Z2089 45),Z5546,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2877,Z6666,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3235 u64 64),Z6911,(R u1 Z37 1)⟩,⟨(R Z930 u84 84),Z4156,Z7844,(R Z930 u84 84)⟩,⟨(R u29 Z1503 29),Z4975,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2318 109),(R Z5754 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z247,Z3495,(R Z7277 u64 64),Z247⟩,⟨Z1124,Z4494,Z1124,Z1124⟩,⟨Z1737,Z5114,Z1737,Z1737⟩,⟨(R u49 Z2530 49),(R Z6098 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3712,Z7547,(R u65 Z446 65)⟩,⟨Z1231,Z4706,Z1231,Z1231⟩,⟨(R Z1945 u40 40),Z5448,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2773,Z6426,Z2773,Z2773⟩⟩,⟨⟨(R u16 Z583 16),Z3994,(R Z7687 u64 64),(R u16 Z583 16)⟩,⟨Z1392,(R Z4842 u106 106),Z1392,Z1392⟩,⟨Z2198,(R Z5601 u106 106),Z2198,Z2198⟩,⟨(R u113 Z2934 113),Z6741,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3298,(R Z7036 u64 64),(R u65 Z71 65)⟩,⟨(R u20 Z990 20),Z4322,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u29 Z1555 29),Z5001,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2359 109),(R Z5801 u106 106),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z289,Z3568,(R Z7342 u64 64),Z289⟩,⟨Z1147,Z4531,Z1147,Z1147⟩,⟨(R u103 Z1808 103),Z5134,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2579 49),Z6170,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z483,Z3759,(R Z7577 u64 64),Z483⟩,⟨(R u93 Z1281 93),Z4746,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5475,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2815,Z6487,Z2815,Z2815⟩⟩,⟨⟨(R Z616 u80 80),(R Z4023 u106 106),Z7728,(R Z616 u80 80)⟩,⟨Z1412,Z4864,Z1412,Z1412⟩,⟨Z2231,(R Z5634 u106 106),Z2231,Z2231⟩,⟨(R u60 Z3005 60),Z6801,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3328,Z7122,(R u65 Z118 65)⟩,⟨(R u20 Z1006 20),Z4355,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1606,Z5025,Z1606,Z1606⟩,⟨Z2435,Z5958,Z2435,Z2435⟩⟩,⟨⟨(R u103 Z330 103),Z3614,(R Z7397 u64 64),(R u103 Z330 103)⟩,⟨Z1182,Z4572,Z1182,Z1182⟩,⟨(R Z1844 u40 40),Z5159,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u60 Z2633 60),Z6250,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u15 Z518 15),Z3827,Z7621,(R u15 Z518 15)⟩,⟨Z1333,Z4800,Z1333,Z1333⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5511,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2840,Z6558,Z2840,Z2840⟩⟩,⟨⟨(R u15 Z741 15),Z4062,Z7756,(R u15 Z741 15)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z4900,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u60 Z2250 60),Z5667,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3054 60),Z6823,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 Z3197 126),Z6869,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4136,(R Z7829 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1486 93),Z4960,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),Z5721,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z185,Z3427,Z7232,Z185⟩,⟨Z1107,Z4447,Z1107,Z1107⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5097,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),Z6047,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z385,Z3654,Z7516,Z385⟩,⟨(R u20 Z1212 20),(R Z4659 u106 106),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1868,Z5426,Z1868,Z1868⟩,⟨Z2734,Z6382,Z2734,Z2734⟩⟩,⟨⟨Z569,Z3884,Z7669,Z569⟩,⟨Z1368,Z4826,Z1368,Z1368⟩,⟨Z2150,Z5554,Z2150,Z2150⟩,⟨Z2881,Z6678,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3244,Z6960,(R u1 Z42 1)⟩,⟨Z934,Z4170,(R Z7851 u64 64),Z934⟩,⟨(R u93 Z1527 93),Z4982,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2324 109),(R Z5768 u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z267,Z3512,Z7285,Z267⟩,⟨Z1132,Z4500,Z1132,Z1132⟩,⟨(R Z1762 u106 106),Z5118,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2550 113),Z6118,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z459,Z3718,Z7553,Z459⟩,⟨Z1242,Z4719,Z1242,Z1242⟩,⟨Z1949,Z5455,Z1949,Z1949⟩,⟨(R u126 Z2777 126),(R Z6446 u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z594,Z4002,Z7699,Z594⟩,⟨Z1396,Z4848,Z1396,Z1396⟩,⟨Z2211,Z5607,Z2211,Z2211⟩,⟨(R u60 Z2949 60),Z6748,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u126 Z3305 126),Z7089,(R u1 Z90 1)⟩,⟨(R u20 Z994 20),Z4330,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5006,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u45 Z2383 45),Z5810,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z294,Z3574,Z7356,Z294⟩,⟨Z1158,Z4536,Z1158,Z1158⟩,⟨Z1820,(R Z5141 u106 106),Z1820,Z1820⟩,⟨(R u49 Z2589 49),Z6190,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z491,Z3763,Z7584,Z491⟩,⟨(R u93 Z1293 93),Z4754,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z5488 u106 106),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u103 Z2819 103),Z6506,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4031,Z7734,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1416,Z4871,Z1416,Z1416⟩,⟨Z2237,Z5643,Z2237,Z2237⟩,⟨Z3037,Z6806,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3339,Z7152,(R u65 Z128 65)⟩,⟨(R u20 Z1011 20),Z4370,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1639,(R Z5038 u106 106),Z1639,Z1639⟩,⟨Z2467,Z5978,Z2467,Z2467⟩⟩,⟨⟨(R u103 Z342 103),Z3619,Z7495,(R u103 Z342 103)⟩,⟨Z1196,(R Z4595 u106 106),Z1196,Z1196⟩,⟨(R u104 Z1849 104),(R Z5172 u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u20 Z2647 20),Z6266,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z536,Z3831,Z7634,Z536⟩,⟨Z1342,Z4804,Z1342,Z1342⟩,⟨(R u104 Z2068 104),Z5520,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2853,Z6574,Z2853,Z2853⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4078,(R Z7768 u64 64),(R u16 (R u15 Z780 15) 16)⟩,⟨Z1442,Z4909,Z1442,Z1442⟩,⟨(R u60 Z2256 60),Z5675,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3061 60),Z6830,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u126 (R Z3206 u125 125) 126),Z6875,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4143,Z7833,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1491 93),Z4966,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2303 45),(R Z5734 u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3455,Z7243,(R Z191 u84 84)⟩,⟨Z1114,Z4454,Z1114,Z1114⟩,⟨Z1712,Z5103,Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z6062,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3671,Z7520,(R u104 Z392 104)⟩,⟨Z1216,Z4676,Z1216,Z1216⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5433,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2747,(R Z6398 u64 64),Z2747,Z2747⟩⟩,⟨⟨Z573,Z3974,Z7675,Z573⟩,⟨Z1381,(R Z4831 u106 106),Z1381,Z1381⟩,⟨Z2157,Z5580,Z2157,Z2157⟩,⟨(R u104 Z2885 104),(R Z6710 u64 64),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3258 u125 125),Z6990,(R u65 Z63 65)⟩,⟨(R u20 Z945 20),Z4175,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u93 Z1531 93),Z4990,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2330 45),Z5775,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z275,Z3531,Z7318,Z275⟩,⟨Z1137,Z4515,Z1137,Z1137⟩,⟨(R Z1788 u39 39),Z5123,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2554 113),Z6131,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z471,Z3729,Z7559,Z471⟩,⟨(R Z1250 u84 84),Z4737,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z1960,Z5460,Z1960,Z1960⟩,⟨Z2787,Z6454,Z2787,Z2787⟩⟩,⟨⟨Z601,Z4008,Z7718,Z601⟩,⟨Z1403,Z4853,Z1403,Z1403⟩,⟨Z2219,Z5613,Z2219,Z2219⟩,⟨(R u60 Z2962 60),Z6772,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3317,Z7107,(R u1 Z100 1)⟩,⟨(R u20 Z998 20),Z4335,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5012,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z5843 u106 106),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩⟩,⟨⟨Z298,Z3579,Z7378,Z298⟩,⟨Z1170,Z4551,Z1170,Z1170⟩,⟨Z1827,Z5147,Z1827,Z1827⟩,⟨(R u113 Z2604 113),Z6210,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z502,Z3774,Z7591,Z502⟩,⟨Z1316,Z4758,Z1316,Z1316⟩,⟨(R u103 Z2029 103),Z5494,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2827 103),Z6518,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z715,Z4035,(R Z7740 u64 64),Z715⟩,⟨(R u20 Z1421 20),(R Z4884 u106 106),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2241,Z5654,Z2241,Z2241⟩,⟨Z3043,Z6813,Z3043,Z3043⟩⟩⟩,⟨⟨⟨Z141,Z3359,Z7160,Z141⟩,⟨(R u29 Z1050 29),(R Z4394 u106 106),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1650,Z5046,Z1650,Z1650⟩,⟨(R u104 Z2475 104),Z5994,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z354,Z3635,(R Z7500 u64 64),Z354⟩,⟨Z1200,Z4603,Z1200,Z1200⟩,⟨Z1853,Z5178,Z1853,Z1853⟩,⟨(R (R Z2676 u84 84) u124 124),Z6286,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z547,Z3859,Z7639,Z547⟩,⟨Z1347,Z4809,Z1347,Z1347⟩,⟨(R u104 Z2072 104),Z5532,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6630,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4087,Z7782,(R u16 (R u15 Z784 15) 16)⟩,⟨(R Z1462 u124 124),(R Z4914 u106 106),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2262 60),Z5694,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3068 60),Z6841,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u60 Z3076 60),Z6850,(R u1 Z12 1)⟩,⟨(R u16 Z791 16),Z4104,(R Z7796 u64 64),(R u16 Z791 16)⟩,⟨(R u29 Z1470 29),Z4952,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2286,Z5711,Z2286,Z2286⟩⟩,⟨⟨Z163,Z3382,Z7183,Z163⟩,⟨(R u93 Z1077 93),Z4408,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1657 u80 80),Z5089,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2506 113),Z6018,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3644,Z7506,(R u16 Z361 16)⟩,⟨Z1205,(R Z4649 u106 106),Z1205,Z1205⟩,⟨Z1858,Z5189,Z1858,Z1858⟩,⟨(R u49 Z2682 49),Z6354,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z561 u79 79),Z3866,Z7646,(R Z561 u79 79)⟩,⟨Z1354,Z4816,Z1354,Z1354⟩,⟨(R u104 Z2082 104),Z5541,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2873,Z6654,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3232 u64 64),Z6896,(R u65 Z34 65)⟩,⟨Z927,Z4148,(R Z7839 u64 64),Z927⟩,⟨Z1500,(R Z4972 u106 106),Z1500,Z1500⟩,⟨(R u109 Z2314 109),Z5743,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3465,(R Z7264 u64 64),(R u65 Z226 65)⟩,⟨Z1120,Z4474,Z1120,Z1120⟩,⟨Z1734,Z5109,Z1734,Z1734⟩,⟨(R u49 Z2525 49),Z6086,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3707,Z7533,(R u65 Z434 65)⟩,⟨Z1221,Z4694,Z1221,Z1221⟩,⟨Z1924,Z5442,Z1924,Z1924⟩,⟨(R u126 Z2768 126),Z6410,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z580,Z3980,Z7683,Z580⟩,⟨Z1388,Z4838,Z1388,Z1388⟩,⟨Z2162,Z5594,Z2162,Z2162⟩,⟨(R u113 Z2927 113),Z6735,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u126 Z3292 126),Z7022,(R u65 Z68 65)⟩,⟨(R Z985 u84 84),Z4314,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z4996,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2338 45),(R Z5796 u106 106),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z285,Z3563,Z7336,Z285⟩,⟨Z1144,(R Z4527 u106 106),Z1144,Z1144⟩,⟨(R u103 Z1798 103),(R Z5131 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2575,Z6154,Z2575,Z2575⟩⟩,⟨⟨Z478,Z3739,Z7571,Z478⟩,⟨(R u29 Z1255 29),Z4742,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1969,Z5469,Z1969,Z1969⟩,⟨Z2802,Z6478,Z2802,Z2802⟩⟩,⟨⟨(R Z612 u80 80),Z4015,Z7724,(R Z612 u80 80)⟩,⟨Z1409,(R Z4861 u106 106),Z1409,Z1409⟩,⟨Z2225,Z5621,Z2225,Z2225⟩,⟨(R u60 Z3000 60),Z6795,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3323,Z7115,(R u65 Z115 65)⟩,⟨(R u20 Z1003 20),Z4351,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u93 Z1592 93),(R Z5022 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5859,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u15 Z317 15),Z3595,Z7386,(R u15 Z317 15)⟩,⟨Z1179,Z4567,Z1179,Z1179⟩,⟨Z1838,Z5153,Z1838,Z1838⟩,⟨(R u113 Z2616 113),Z6238,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z510 u106 106),Z3818,(R Z7617 u64 64),(R Z510 u106 106)⟩,⟨Z1329,Z4764,Z1329,Z1329⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5505,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u103 Z2832 103),Z6547,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z722,Z4050,(R Z7753 u64 64),Z722⟩,⟨(R u20 Z1427 20),Z4893,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2246,Z5663,Z2246,Z2246⟩,⟨(R Z3048 u124 124),Z6819,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 (R u29 Z3124 29) 45),Z6864,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4132,(R Z7822 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4956,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5718 u106 106),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨Z178,Z3413,Z7212,Z178⟩,⟨Z1095,Z4426,Z1095,Z1095⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5093,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z6034,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3651,Z7510,(R u16 Z370 16)⟩,⟨Z1209,(R Z4655 u106 106),Z1209,Z1209⟩,⟨(R u104 Z1862 104),Z5422,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2714 113),Z6366,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z565,Z3881,(R Z7659 u64 64),Z565⟩,⟨Z1358,Z4821,Z1358,Z1358⟩,⟨(R u109 Z2121 109),Z5547,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u104 Z2878 104),(R Z6670 u64 64),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3237,Z6946,(R u1 Z38 1)⟩,⟨(R Z931 u84 84),(R Z4163 u106 106),Z7846,(R Z931 u84 84)⟩,⟨(R u29 Z1505 29),Z4978,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),Z5756,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z261,Z3496,Z7278,Z261⟩,⟨Z1125,Z4495,Z1125,Z1125⟩,⟨(R Z1759 u106 106),Z5115,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2531 49),Z6102,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3713,Z7550,(R u65 Z447 65)⟩,⟨Z1235,Z4707,Z1235,Z1235⟩,⟨(R Z1946 u40 40),Z5449,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u126 Z2774 126),Z6430,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z585,Z3996,Z7688,Z585⟩,⟨Z1393,Z4843,Z1393,Z1393⟩,⟨Z2199,Z5602,Z2199,Z2199⟩,⟨(R u113 Z2939 113),Z6742,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨Z87,Z3299,Z7066,Z87⟩,⟨(R u20 Z991 20),Z4324,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5002,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z5802,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z290,Z3569,Z7347,Z290⟩,⟨Z1148,Z4532,Z1148,Z1148⟩,⟨(R u103 Z1809 103),Z5137,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2586 49),Z6178,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z485,Z3760,Z7581,Z485⟩,⟨(R u93 Z1286 93),Z4747,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5476,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u103 Z2816 103),(R Z6490 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4024 u106 106),Z7730,(R Z617 u80 80)⟩,⟨Z1413,Z4867,Z1413,Z1413⟩,⟨Z2232,(R Z5637 u106 106),Z2232,Z2232⟩,⟨(R u60 Z3006 60),Z6803,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3333,Z7130,(R u65 Z125 65)⟩,⟨(R u20 Z1007 20),Z4356,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u16 Z1623 16),Z5028,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u16 Z2448 16),Z5962,(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩,⟨⟨Z332,Z3615,Z7489,Z332⟩,⟨Z1186,Z4574,Z1186,Z1186⟩,⟨(R u104 Z1845 104),Z5160,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u60 Z2639 60),Z6254,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u15 Z519 15),Z3828,(R Z7622 u64 64),(R u15 Z519 15)⟩,⟨Z1335,Z4801,Z1335,Z1335⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z5514 u106 106),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2841,Z6562,Z2841,Z2841⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4066,(R Z7758 u64 64),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u60 Z1432 60),Z4906,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2252 60),Z5668,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3055 60),Z6824,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 Z3198 126),Z6870,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4138,Z7830,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1487 93),Z4961,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2298 45),Z5724,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3434,Z7233,(R Z188 u84 84)⟩,⟨Z1108,Z4450,Z1108,Z1108⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5098,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z6050,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u104 Z386 104),Z3656,Z7517,(R u104 Z386 104)⟩,⟨(R u20 Z1213 20),(R Z4670 u106 106),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1871,Z5427,Z1871,Z1871⟩,⟨Z2737,Z6386,Z2737,Z2737⟩⟩,⟨⟨(R u16 Z570 16),Z3885,Z7671,(R u16 Z570 16)⟩,⟨Z1369,Z4827,Z1369,Z1369⟩,⟨Z2151,(R Z5567 u106 106),Z2151,Z2151⟩,⟨(R u104 Z2882 104),Z6682,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3245,Z6971,(R u1 Z44 1)⟩,⟨Z936,Z4171,(R Z7852 u64 64),Z936⟩,⟨(R u93 Z1528 93),Z4985,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2326 109),(R Z5769 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z268,Z3527,(R Z7286 u64 64),Z268⟩,⟨Z1133,Z4510,Z1133,Z1133⟩,⟨(R Z1763 u106 106),(R Z5120 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2551 113),Z6122,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z462,Z3719,Z7554,Z462⟩,⟨Z1243,Z4720,Z1243,Z1243⟩,⟨(R Z1950 u40 40),(R Z5457 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u126 Z2778 126),(R Z6447 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z595,Z4003,(R Z7704 u64 64),Z595⟩,⟨Z1400,Z4849,Z1400,Z1400⟩,⟨Z2212,Z5608,Z2212,Z2212⟩,⟨(R u60 Z2950 60),Z6757,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u126 Z3306 126),Z7093,(R u1 Z91 1)⟩,⟨(R u20 Z995 20),Z4332,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u29 Z1566 29),Z5007,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2385 45),(R Z5838 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z295,Z3575,(R Z7361 u64 64),Z295⟩,⟨Z1164,Z4538,Z1164,Z1164⟩,⟨Z1821,Z5142,Z1821,Z1821⟩,⟨(R u49 Z2591 49),Z6194,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z496,Z3765,Z7586,Z496⟩,⟨Z1304,Z4755,Z1304,Z1304⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5489 u106 106),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u103 Z2821 103),Z6510,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z671,Z4032,Z7735,Z671⟩,⟨(R u60 Z1417 60),Z4872,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2238,Z5646,Z2238,Z2238⟩,⟨Z3038,Z6807,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3351,Z7156,(R u65 Z129 65)⟩,⟨(R u20 Z1014 20),Z4374,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1641,(R Z5041 u106 106),Z1641,Z1641⟩,⟨(R u104 Z2469 104),Z5982,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R u103 Z345 103),Z3620,Z7496,(R u103 Z345 103)⟩,⟨Z1197,(R Z4596 u106 106),Z1197,Z1197⟩,⟨(R u104 Z1850 104),(R Z5173 u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6270,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z541,Z3840,Z7636,Z541⟩,⟨Z1343,(R Z4806 u106 106),Z1343,Z1343⟩,⟨(R u104 Z2069 104),Z5522,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R Z2862 u64 64),Z6578,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4079,Z7776,(R u16 (R u15 Z781 15) 16)⟩,⟨Z1445,Z4910,Z1445,Z1445⟩,⟨(R u60 Z2258 60),(R Z5688 u106 106),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3062 60),Z6833,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u126 (R Z3207 u125 125) 126),Z6876,(R u65 Z29 65)⟩,⟨Z883,Z4144,Z7834,Z883⟩,⟨(R u93 Z1493 93),Z4967,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),(R Z5737 u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3456,Z7246,(R Z192 u84 84)⟩,⟨Z1116,Z4455,Z1116,Z1116⟩,⟨Z1723,Z5104,Z1723,Z1723⟩,⟨(R u113 Z2518 113),Z6066,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u104 Z395 104),Z3672,(R Z7521 u64 64),(R u104 Z395 104)⟩,⟨Z1217,Z4679,Z1217,Z1217⟩,⟨(R u109 Z1905 109),Z5434,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2750,(R Z6399 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z574,Z3975,Z7676,Z574⟩,⟨Z1382,Z4832,Z1382,Z1382⟩,⟨Z2158,Z5587,Z2158,Z2158⟩,⟨(R u104 Z2886 104),Z6714,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3259 u125 125),Z6994,(R u65 Z64 65)⟩,⟨Z979,Z4176,Z979,Z979⟩,⟨(R u93 Z1532 93),Z4991,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2331 45),Z5778,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z276,Z3533,Z7320,Z276⟩,⟨Z1138,Z4516,Z1138,Z1138⟩,⟨Z1789,Z5126,Z1789,Z1789⟩,⟨(R u113 Z2555 113),Z6134,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z472,Z3733,(R Z7560 u64 64),Z472⟩,⟨Z1251,Z4738,Z1251,Z1251⟩,⟨(R u104 Z1961 104),Z5464,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2789,Z6458,Z2789,Z2789⟩⟩,⟨⟨Z605,Z4010,Z7719,Z605⟩,⟨Z1404,Z4854,Z1404,Z1404⟩,⟨Z2220,Z5616,Z2220,Z2220⟩,⟨(R u126 Z2979 126),Z6774,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3318,Z7108,(R u1 Z101 1)⟩,⟨(R u20 Z999 20),Z4336,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u93 Z1580 93),(R Z5014 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z5846 u106 106),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩⟩,⟨⟨Z299,Z3589,Z7381,Z299⟩,⟨Z1171,Z4552,Z1171,Z1171⟩,⟨Z1828,Z5148,Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z6214,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z506,Z3801,Z7598,Z506⟩,⟨Z1321,Z4759,Z1321,Z1321⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5495,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2828,Z6534,Z2828,Z2828⟩⟩,⟨⟨(R Z718 u80 80),Z4036,Z7748,(R Z718 u80 80)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z4885 u106 106),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2242,(R Z5656 u106 106),Z2242,Z2242⟩,⟨Z3044,Z6815,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3372,Z7165,(R u20 Z158 20)⟩,⟨(R u29 Z1051 29),(R Z4396 u106 106),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1653 u80 80),Z5047,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u104 Z2478 104),Z6002,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R u16 Z355 16),Z3637,Z7501,(R u16 Z355 16)⟩,⟨Z1201,Z4604,Z1201,Z1201⟩,⟨Z1854,Z5179,Z1854,Z1854⟩,⟨(R Z2677 u84 84),(R Z6290 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z548,Z3860,Z7641,Z548⟩,⟨Z1348,Z4812,Z1348,Z1348⟩,⟨(R u104 Z2073 104),Z5533,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2867,Z6634,Z2867,Z2867⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),(R Z4095 u106 106),Z7783,(R u16 (R u15 Z785 15) 16)⟩,⟨(R (R Z1463 u84 84) u124 124),Z4915,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2264,Z5698,Z2264,Z2264⟩,⟨(R u60 Z3072 60),Z6842,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R u60 Z3077 60) u64 64),Z6851,(R u1 Z18 1)⟩,⟨(R u16 Z793 16),Z4107,Z7818,(R u16 Z793 16)⟩,⟨(R u29 Z1473 29),Z4953,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2289 u106 106) u124 124),Z5712,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩⟩,⟨⟨Z172,Z3384,(R Z7187 u64 64),Z172⟩,⟨(R u93 Z1082 93),Z4418,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1658 u80 80),Z5090,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2507 113),Z6022,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3645,Z7507,(R u16 Z364 16)⟩,⟨(R u20 Z1206 20),(R Z4651 u106 106),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1859,Z5418,Z1859,Z1859⟩,⟨Z2705,Z6355,Z2705,Z2705⟩⟩,⟨⟨Z562,Z3868,(R Z7651 u64 64),Z562⟩,⟨Z1355,Z4817,Z1355,Z1355⟩,⟨Z2083,Z5542,Z2083,Z2083⟩,⟨(R u104 Z2874 104),Z6658,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩⟩,⟨⟨⟨Z35,(R Z3233 u64 64),Z6903,Z35⟩,⟨Z928,Z4151,(R Z7841 u64 64),Z928⟩,⟨(R u29 Z1501 29),Z4973,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),Z5746,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3489,Z7272,(R u65 Z227 65)⟩,⟨Z1121,(R Z4486 u106 106),Z1121,Z1121⟩,⟨Z1735,Z5110,Z1735,Z1735⟩,⟨(R u49 Z2528 49),Z6090,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3708,(R Z7538 u64 64),(R u65 Z440 65)⟩,⟨Z1229,Z4695,Z1229,Z1229⟩,⟨Z1930,Z5444,Z1930,Z1930⟩,⟨(R u126 Z2769 126),Z6414,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z581,Z3990,(R Z7684 u64 64),Z581⟩,⟨Z1390,Z4839,Z1390,Z1390⟩,⟨Z2189,Z5598,Z2189,Z2189⟩,⟨(R u113 Z2928 113),Z6736,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 Z3293 126),Z7023,(R u65 Z69 65)⟩,⟨(R Z986 u84 84),Z4316,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1553,Z4997,Z1553,Z1553⟩,⟨(R u109 Z2357 109),(R Z5797 u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z287,Z3564,Z7337,Z287⟩,⟨Z1145,(R Z4528 u106 106),Z1145,Z1145⟩,⟨Z1799,Z5132,Z1799,Z1799⟩,⟨(R u49 Z2576 49),Z6158,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z480,Z3756,Z7572,Z480⟩,⟨(R u29 Z1261 29),(R Z4744 u106 106),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1975,Z5472,Z1975,Z1975⟩,⟨Z2805,Z6482,Z2805,Z2805⟩⟩,⟨⟨(R Z613 u80 80),Z4016,Z7725,(R Z613 u80 80)⟩,⟨Z1410,Z4862,Z1410,Z1410⟩,⟨Z2229,Z5624,Z2229,Z2229⟩,⟨(R u60 Z3003 60),Z6799,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3325,Z7116,(R u65 Z116 65)⟩,⟨(R u20 Z1004 20),Z4352,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u93 Z1594 93),Z5023,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2420 109),Z5865,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3596,(R Z7387 u64 64),(R Z323 u39 39)⟩,⟨Z1180,Z4568,Z1180,Z1180⟩,⟨(R Z1839 u40 40),Z5156,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2617 113),Z6242,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z511 u106 106),Z3823,Z7618,(R Z511 u106 106)⟩,⟨Z1330,Z4767,Z1330,Z1330⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5509,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u103 Z2833 103),Z6550,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4051,Z7754,(R u16 (R u15 Z729 15) 16)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z4894,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2247,(R Z5665 u106 106),Z2247,Z2247⟩,⟨(R Z3049 u124 124),Z6820,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 (R u29 Z3125 29) 45),Z6867,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4134,Z7824,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1484 93),Z4957,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2293 u124 124),Z5719,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z180,Z3417,Z7221,Z180⟩,⟨Z1096,Z4427,Z1096,Z1096⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5095 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z6038,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z380,Z3652,(R Z7511 u64 64),Z380⟩,⟨Z1210,(R Z4656 u106 106),Z1210,Z1210⟩,⟨(R u104 Z1863 104),(R Z5424 u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2720 113),Z6374,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z566 16),Z3882,Z7667,(R u16 Z566 16)⟩,⟨Z1359,Z4822,Z1359,Z1359⟩,⟨(R u109 Z2122 109),Z5550,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2879,(R Z6671 u64 64),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3242,Z6947,(R u1 Z39 1)⟩,⟨(R Z932 u84 84),Z4165,(R Z7847 u64 64),(R Z932 u84 84)⟩,⟨(R u29 Z1506 29),Z4980,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2321 109),Z5757,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z262,Z3508,(R Z7282 u64 64),Z262⟩,⟨Z1127,Z4496,Z1127,Z1127⟩,⟨(R Z1760 u106 106),Z5116,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2532 49),Z6106,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3715,(R Z7551 u64 64),(R u65 Z452 65)⟩,⟨Z1236,Z4708,Z1236,Z1236⟩,⟨(R Z1947 u40 40),Z5450,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u126 Z2775 126),Z6434,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z589,Z3998,Z7691,Z589⟩,⟨Z1394,Z4844,Z1394,Z1394⟩,⟨Z2209,Z5603,Z2209,Z2209⟩,⟨(R Z2942 u125 125),Z6743,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨Z88,Z3300,Z7083,Z88⟩,⟨(R u20 Z992 20),Z4326,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u29 Z1557 29),Z5003,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2364 109),Z5806,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z291,Z3570,Z7351,Z291⟩,⟨Z1154,Z4534,Z1154,Z1154⟩,⟨Z1815,Z5138,Z1815,Z1815⟩,⟨(R u49 Z2587 49),Z6182,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z486,Z3761,Z7582,Z486⟩,⟨(R u93 Z1287 93),Z4750,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5477,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2817,Z6494,Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4028,(R Z7731 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1414,(R Z4869 u106 106),Z1414,Z1414⟩,⟨Z2235,Z5638,Z2235,Z2235⟩,⟨(R u60 Z3009 60),Z6804,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3335,(R Z7136 u64 64),(R u65 Z126 65)⟩,⟨(R u20 Z1008 20),Z4366,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1628 u64 64),(R Z5036 u106 106),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2456 u40 40) u64 64),Z5966,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R u103 Z333 103),Z3616,Z7490,(R u103 Z333 103)⟩,⟨Z1193,Z4576,Z1193,Z1193⟩,⟨Z1847,Z5161,Z1847,Z1847⟩,⟨(R u60 Z2645 60),Z6255,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z522,Z3829,Z7625,Z522⟩,⟨Z1336,Z4802,Z1336,Z1336⟩,⟨(R u104 (R u103 Z2066 103) 104),Z5515,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2844,(R Z6566 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4074,Z7761,(R u16 (R u15 Z778 15) 16)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z4907,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2253,Z5671,Z2253,Z2253⟩,⟨(R u60 Z3056 60),(R Z6828 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 Z3199 126),Z6871,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4139,(R Z7831 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1489 93),Z4962,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),(R Z5732 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z189,Z3452,Z7235,Z189⟩,⟨Z1111,Z4451,Z1111,Z1111⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5101,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),Z6054,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u104 Z389 104),Z3660,Z7518,(R u104 Z389 104)⟩,⟨(R u20 Z1214 20),(R Z4671 u106 106),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u45 Z1879 45),Z5431,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2738,Z6390,Z2738,Z2738⟩⟩,⟨⟨(R u16 Z571 16),Z3886,(R Z7672 u64 64),(R u16 Z571 16)⟩,⟨Z1370,Z4828,Z1370,Z1370⟩,⟨Z2152,Z5572,Z2152,Z2152⟩,⟨(R u104 Z2883 104),Z6690,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3246,Z6975,(R u1 Z45 1)⟩,⟨(R u20 Z941 20),Z4172,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1529 93),Z4986,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z5770 u106 106),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z269,Z3528,Z7308,Z269⟩,⟨Z1134,Z4511,Z1134,Z1134⟩,⟨Z1765,Z5121,Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z6126,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z465,Z3722,Z7555,Z465⟩,⟨Z1247,Z4733,Z1247,Z1247⟩,⟨(R u104 Z1951 104),Z5458,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z2780 126),Z6450,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z599,Z4006,Z7712,Z599⟩,⟨Z1401,Z4850,Z1401,Z1401⟩,⟨Z2217,(R Z5610 u106 106),Z2217,Z2217⟩,⟨(R u60 Z2960 60),Z6759,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3310,Z7095,(R u1 Z92 1)⟩,⟨(R u20 Z996 20),Z4333,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5008,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z5839 u106 106),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩⟩,⟨⟨Z296,Z3577,(R Z7369 u64 64),Z296⟩,⟨Z1167,Z4539,Z1167,Z1167⟩,⟨Z1822,Z5143,Z1822,Z1822⟩,⟨(R u113 Z2602 113),Z6198,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z497,Z3767,(R Z7587 u64 64),Z497⟩,⟨Z1307,Z4756,Z1307,Z1307⟩,⟨(R u103 Z2019 103),(R Z5490 u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2822,Z6511,Z2822,Z2822⟩⟩,⟨⟨(R u16 Z682 16),Z4033,Z7736,(R u16 Z682 16)⟩,⟨(R u20 Z1418 20),Z4875,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2239,Z5649,Z2239,Z2239⟩,⟨Z3041,Z6811,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3352,(R Z7157 u64 64),(R u65 Z130 65)⟩,⟨Z1042,Z4378,Z1042,Z1042⟩,⟨Z1643,Z5042,Z1643,Z1643⟩,⟨(R u104 Z2472 104),Z5986,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R Z347 u79 79),Z3632,Z7498,(R Z347 u79 79)⟩,⟨Z1198,Z4599,Z1198,Z1198⟩,⟨(R u104 Z1851 104),(R Z5174 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2660,Z6274,Z2660,Z2660⟩⟩,⟨⟨Z542,Z3854,Z7637,Z542⟩,⟨Z1344,Z4807,Z1344,Z1344⟩,⟨(R u104 Z2070 104),Z5526,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6582,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z4080,Z7777,(R u16 (R u15 Z782 15) 16)⟩,⟨Z1451,Z4911,Z1451,Z1451⟩,⟨(R u60 Z2259 60),(R Z5689 u106 106),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3066 60),Z6834,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u126 (R Z3208 u125 125) 126),(R Z6877 u64 64),(R u65 Z30 65)⟩,⟨(R u20 Z894 20),Z4145,Z7835,(R u20 Z894 20)⟩,⟨(R u93 Z1494 93),Z4968,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2307 45),Z5738,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3458,Z7250,(R Z193 u84 84)⟩,⟨Z1117,Z4466,Z1117,Z1117⟩,⟨Z1729,Z5105,Z1729,Z1729⟩,⟨(R u113 Z2519 113),Z6074,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u104 Z398 104),Z3674,Z7524,(R u104 Z398 104)⟩,⟨(R u20 Z1218 20),Z4689,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z1906 109),(R Z5436 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,Z6402,Z2757,Z2757⟩⟩,⟨⟨(R u16 Z576 16),Z3976,(R Z7677 u64 64),(R u16 Z576 16)⟩,⟨Z1383,Z4833,Z1383,Z1383⟩,⟨Z2159,Z5588,Z2159,Z2159⟩,⟨Z2893,Z6725,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3260 u125 125),Z6995,(R u65 Z65 65)⟩,⟨Z980,Z4186,Z980,Z980⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4992,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2333 45),Z5779,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z281,Z3536,Z7326,Z281⟩,⟨Z1140,Z4519,Z1140,Z1140⟩,⟨(R Z1791 u39 39),Z5127,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2556 113),Z6142,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z475,Z3735,(R Z7563 u64 64),Z475⟩,⟨(R Z1252 u84 84),Z4739,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u104 Z1962 104),(R Z5466 u106 106),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2791,Z6466,Z2791,Z2791⟩⟩,⟨⟨Z606,Z4011,Z7720,Z606⟩,⟨Z1406,Z4855,Z1406,Z1406⟩,⟨Z2222,(R Z5618 u106 106),Z2222,Z2222⟩,⟨(R u126 Z2990 126),(R Z6778 u64 64),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3319,Z7111,(R u1 Z102 1)⟩,⟨(R u20 Z1000 20),(R Z4342 u106 106),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u93 Z1581 93),Z5016,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),(R Z5849 u106 106),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z300,Z3591,(R Z7382 u64 64),Z300⟩,⟨Z1172,Z4555,Z1172,Z1172⟩,⟨Z1832,(R Z5150 u106 106),Z1832,Z1832⟩,⟨(R u113 Z2612 113),Z6218,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z507 u106 106),Z3810,(R Z7604 u64 64),(R Z507 u106 106)⟩,⟨Z1323,(R Z4761 u106 106),Z1323,Z1323⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5498,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u103 Z2829 103),Z6535,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z719 u80 80),Z4046,Z7749,(R Z719 u80 80)⟩,⟨(R u60 Z1423 60),(R Z4888 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2243,Z5658,Z2243,Z2243⟩,⟨Z3045,Z6816,Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z159,Z3373,Z7167,Z159⟩,⟨(R u29 Z1057 29),Z4402,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1654,Z5050,Z1654,Z1654⟩,⟨(R Z2484 u80 80),Z6006,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z356,Z3639,Z7502,Z356⟩,⟨(R u20 Z1202 20),Z4607,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u104 Z1855 104),Z5182,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6291 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z554,Z3861,(R Z7642 u64 64),Z554⟩,⟨Z1349,Z4813,Z1349,Z1349⟩,⟨(R u104 Z2074 104),(R Z5535 u106 106),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u104 Z2869 104),Z6638,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4099,(R Z7786 u64 64),(R u16 (R u15 Z786 15) 16)⟩,⟨(R (R Z1464 u84 84) u124 124),Z4916,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2273,Z5701,Z2273,Z2273⟩,⟨(R (R u60 Z3073 60) u64 64),Z6843,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R u60 Z3078 60) u64 64),(R Z6855 u64 64),(R u65 Z19 65)⟩,⟨(R u16 Z794 16),Z4118,Z7820,(R u16 Z794 16)⟩,⟨(R u29 Z1474 29),Z4954,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2290 u106 106),Z5713,(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨Z174,Z3385,Z7203,Z174⟩,⟨(R u93 Z1083 93),Z4422,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1659,Z5091,Z1659,Z1659⟩,⟨(R u113 Z2508 113),(R Z6026 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z365,Z3647,Z7508,Z365⟩,⟨(R u20 Z1207 20),(R Z4652 u106 106),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1860,Z5420,Z1860,Z1860⟩,⟨(R u113 Z2708 113),Z6358,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z563 u79 79),Z3875,Z7653,(R Z563 u79 79)⟩,⟨Z1356,(R Z4819 u106 106),Z1356,Z1356⟩,⟨(R u45 Z2084 45),(R Z5544 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2875,Z6662,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3234 u64 64),Z6906,(R u1 Z36 1)⟩,⟨Z929,Z4155,(R Z7842 u64 64),Z929⟩,⟨(R u29 Z1502 29),Z4974,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2317 109),Z5749,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z244,Z3491,Z7273,Z244⟩,⟨Z1122,Z4490,Z1122,Z1122⟩,⟨Z1736,Z5111,Z1736,Z1736⟩,⟨(R u49 Z2529 49),Z6094,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3710,Z7546,(R u65 Z441 65)⟩,⟨Z1230,Z4696,Z1230,Z1230⟩,⟨Z1943,(R Z5447 u106 106),Z1943,Z1943⟩,⟨(R u126 Z2771 126),Z6422,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u16 Z582 16),Z3992,(R Z7686 u64 64),(R u16 Z582 16)⟩,⟨Z1391,Z4840,Z1391,Z1391⟩,⟨Z2197,Z5599,Z2197,Z2197⟩,⟨(R u113 Z2933 113),Z6737,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z3294 126),Z7029,(R u65 Z70 65)⟩,⟨Z988,Z4318,Z988,Z988⟩,⟨(R u29 Z1554 29),Z4998,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z5798 u106 106),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z288,Z3566,Z7341,Z288⟩,⟨Z1146,Z4530,Z1146,Z1146⟩,⟨Z1800,Z5133,Z1800,Z1800⟩,⟨(R u49 Z2578 49),(R Z6166 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z481,Z3758,Z7576,Z481⟩,⟨(R u29 Z1267 29),Z4745,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5474 u106 106),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R Z2810 u39 39),Z6486,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4022 u106 106),(R Z7726 u64 64),(R Z614 u80 80)⟩,⟨Z1411,Z4863,Z1411,Z1411⟩,⟨Z2230,(R Z5633 u106 106),Z2230,Z2230⟩,⟨(R u60 Z3004 60),Z6800,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3327,(R Z7117 u64 64),(R u65 Z117 65)⟩,⟨(R u20 Z1005 20),Z4354,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1604 u79 79),Z5024,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5954,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z329,Z3613,Z7390,Z329⟩,⟨Z1181,Z4571,Z1181,Z1181⟩,⟨(R Z1840 u40 40),(R Z5158 u106 106),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2628,Z6246,Z2628,Z2628⟩⟩,⟨⟨Z512,Z3826,Z7620,Z512⟩,⟨Z1332,Z4799,Z1332,Z1332⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5510,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2835,Z6554,Z2835,Z2835⟩⟩,⟨⟨(R u16 (R u15 Z733 15) 16),Z4052,Z7755,(R u16 (R u15 Z733 15) 16)⟩,⟨(R u60 Z1429 60),Z4897,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2248 60),Z5666,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3050 u124 124),Z6822,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z3195 126),(R Z6868 u64 64),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4135,Z7825,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1485 93),(R Z4959 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2294 u106 106) u124 124),Z5720,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨Z182,Z3422,Z7224,Z182⟩,⟨Z1102,Z4428,Z1102,Z1102⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5096,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z6046,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u104 Z383 104),Z3653,Z7515,(R u104 Z383 104)⟩,⟨Z1211,(R Z4658 u106 106),Z1211,Z1211⟩,⟨Z1864,Z5425,Z1864,Z1864⟩,⟨(R Z2731 u125 125),Z6378,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z567,Z3883,Z7668,Z567⟩,⟨Z1360,Z4825,Z1360,Z1360⟩,⟨(R Z2133 u106 106),(R Z5552 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u104 Z2880 104),Z6674,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3243,Z6948,(R u1 Z40 1)⟩,⟨(R Z933 u84 84),Z4167,(R Z7848 u64 64),(R Z933 u84 84)⟩,⟨(R u29 Z1508 29),Z4981,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),Z5760,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z263,Z3510,Z7284,Z263⟩,⟨Z1131,Z4498,Z1131,Z1131⟩,⟨Z1761,Z5117,Z1761,Z1761⟩,⟨(R u113 Z2549 113),Z6114,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z455,Z3716,Z7552,Z455⟩,⟨Z1241,Z4718,Z1241,Z1241⟩,⟨(R Z1948 u40 40),Z5454,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2776,Z6438,Z2776,Z2776⟩⟩,⟨⟨Z593,Z4000,(R Z7696 u64 64),Z593⟩,⟨Z1395,Z4845,Z1395,Z1395⟩,⟨Z2210,Z5604,Z2210,Z2210⟩,⟨Z2946,Z6744,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u126 Z3304 126),Z7084,(R u1 Z89 1)⟩,⟨(R u20 Z993 20),Z4327,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u29 Z1564 29),(R Z5005 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z5807,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z293,Z3572,Z7355,Z293⟩,⟨Z1155,Z4535,Z1155,Z1155⟩,⟨Z1818,Z5139,Z1818,Z1818⟩,⟨(R u49 Z2588 49),Z6186,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z488,Z3762,Z7583,Z488⟩,⟨(R u93 Z1292 93),Z4753,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5480,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2818,Z6498,Z2818,Z2818⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4030,(R Z7732 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u20 Z1415 20),Z4870,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2236,Z5639,Z2236,Z2236⟩,⟨Z3018,(R Z6805 u64 64),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3337,(R Z7144 u64 64),(R u65 Z127 65)⟩,⟨(R u20 Z1009 20),Z4368,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1637,(R Z5037 u106 106),Z1637,Z1637⟩,⟨(R u104 Z2466 104),Z5974,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R u103 Z336 103),Z3617,Z7494,(R u103 Z336 103)⟩,⟨Z1195,Z4587,Z1195,Z1195⟩,⟨Z1848,Z5164,Z1848,Z1848⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6258,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R u15 Z531 15),Z3830,(R Z7632 u64 64),(R u15 Z531 15)⟩,⟨Z1337,Z4803,Z1337,Z1337⟩,⟨(R u104 Z2067 104),Z5516,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2847,(R Z6567 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z4077,(R Z7762 u64 64),(R u16 (R u15 Z779 15) 16)⟩,⟨Z1440,Z4908,Z1440,Z1440⟩,⟨(R u60 Z2254 60),Z5674,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3060 60),Z6829,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u126 (R Z3205 u125 125) 126),(R Z6873 u64 64),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4142,(R Z7832 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1490 93),Z4965,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),(R Z5733 u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3454,(R Z7237 u64 64),(R Z190 u84 84)⟩,⟨Z1113,Z4452,Z1113,Z1113⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5102,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),Z6058,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z391,Z3665,Z7519,Z391⟩,⟨Z1215,Z4675,Z1215,Z1215⟩,⟨(R Z1894 u39 39),Z5432,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2746,Z6394,Z2746,Z2746⟩⟩,⟨⟨(R u16 Z572 16),Z3973,Z7673,(R u16 Z572 16)⟩,⟨Z1380,Z4829,Z1380,Z1380⟩,⟨Z2156,Z5577,Z2156,Z2156⟩,⟨Z2884,Z6694,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3255,Z6986,(R u65 Z62 65)⟩,⟨(R u20 Z943 20),Z4174,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z4987,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2329,(R Z5773 u106 106),Z2329,Z2329⟩⟩,⟨⟨Z270,Z3530,Z7309,Z270⟩,⟨Z1135,Z4514,Z1135,Z1135⟩,⟨(R Z1787 u39 39),Z5122,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2553 113),Z6130,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z466,Z3725,(R Z7556 u64 64),Z466⟩,⟨(R Z1249 u84 84),Z4736,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u104 Z1954 104),Z5459,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2783,Z6451,Z2783,Z2783⟩⟩,⟨⟨Z600,Z4007,Z7713,Z600⟩,⟨Z1402,(R Z4852 u106 106),Z1402,Z1402⟩,⟨Z2218,Z5612,Z2218,Z2218⟩,⟨(R u60 Z2961 60),(R Z6763 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3315 u124 124),Z7101,(R u1 Z99 1)⟩,⟨(R u20 Z997 20),Z4334,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u29 Z1568 29),Z5011,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2394 45),(R Z5842 u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z297,Z3578,Z7377,Z297⟩,⟨Z1169,Z4550,Z1169,Z1169⟩,⟨Z1826,Z5144,Z1826,Z1826⟩,⟨(R u113 Z2603 113),Z6206,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z499,Z3773,Z7590,Z499⟩,⟨Z1309,Z4757,Z1309,Z1309⟩,⟨(R u103 Z2022 103),(R Z5493 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2823 103),Z6514,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z696 u13 13),Z4034,Z7738,(R Z696 u13 13)⟩,⟨(R u60 Z1420 60),(R Z4883 u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2240,Z5653,Z2240,Z2240⟩,⟨Z3042,Z6812,Z3042,Z3042⟩⟩⟩,⟨⟨⟨Z139,Z3353,Z7158,Z139⟩,⟨(R u29 Z1044 29),Z4379,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1647,Z5043,Z1647,Z1647⟩,⟨Z2473,Z5990,Z2473,Z2473⟩⟩,⟨⟨Z353,Z3633,Z7499,Z353⟩,⟨Z1199,Z4602,Z1199,Z1199⟩,⟨Z1852,(R Z5177 u106 106),Z1852,Z1852⟩,⟨(R Z2675 u124 124),Z6278,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z546,Z3858,Z7638,Z546⟩,⟨Z1345,Z4808,Z1345,Z1345⟩,⟨(R u104 Z2071 104),Z5527,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z6599 u64 64),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4084,(R Z7781 u64 64),(R u16 (R u15 Z783 15) 16)⟩,⟨(R (R Z1461 u84 84) u124 124),Z4912,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 Z2261 60),Z5693,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3067 60),Z6839,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u126 (R Z3209 u125 125) 126),(R Z6883 u64 64),(R u65 Z31 65)⟩,⟨Z908,Z4146,(R Z7836 u64 64),Z908⟩,⟨(R u93 Z1496 93),Z4969,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5739,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3462,Z7251,(R u1 Z195 1)⟩,⟨Z1118,Z4468,Z1118,Z1118⟩,⟨Z1730,Z5106,Z1730,Z1730⟩,⟨(R u113 Z2521 113),Z6078,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3675,Z7525,(R Z400 u80 80)⟩,⟨(R u20 Z1219 20),Z4691,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5437,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u126 Z2762 126),Z6403,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u16 Z577 16),Z3978,Z7680,(R u16 Z577 16)⟩,⟨Z1384,Z4834,Z1384,Z1384⟩,⟨Z2160,Z5589,Z2160,Z2160⟩,⟨Z2916,Z6726,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3261 u125 125),(R Z7008 u64 64),(R u65 Z66 65)⟩,⟨(R Z983 u84 84),Z4187,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1534 93),Z4993,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2334 45),Z5782,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z282,Z3538,Z7330,Z282⟩,⟨Z1142,Z4520,Z1142,Z1142⟩,⟨(R u103 Z1796 103),Z5128,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2557 113),Z6146,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z476,Z3737,(R Z7566 u64 64),Z476⟩,⟨(R Z1253 u84 84),Z4740,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u104 Z1963 104),Z5467,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2794,Z6470,Z2794,Z2794⟩⟩,⟨⟨Z607,Z4012,Z7721,Z607⟩,⟨Z1407,Z4858,Z1407,Z1407⟩,⟨Z2223,Z5619,Z2223,Z2223⟩,⟨(R (R Z2996 u106 106) u124 124),Z6793,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3320,Z7112,(R u1 Z103 1)⟩,⟨(R u20 Z1001 20),Z4345,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u93 Z1583 93),Z5017,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5853,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u15 Z308 15),Z3593,Z7383,(R u15 Z308 15)⟩,⟨Z1173,(R Z4563 u106 106),Z1173,Z1173⟩,⟨Z1833,Z5151,Z1833,Z1833⟩,⟨(R u113 Z2614 113),Z6222,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z508 u106 106),Z3816,Z7612,(R Z508 u106 106)⟩,⟨Z1327,Z4762,Z1327,Z1327⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5499,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u103 Z2830 103),Z6542,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z720 u80 80),Z4047,Z7751,(R Z720 u80 80)⟩,⟨(R u20 Z1424 20),Z4889,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2244,Z5659,Z2244,Z2244⟩,⟨(R Z3046 u124 124),(R Z6817 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3375,(R Z7172 u64 64),(R u20 Z160 20)⟩,⟨(R u93 Z1070 93),Z4403,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1655 u80 80),Z5053,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2498 49),Z6010,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3641,Z7503,(R u16 Z358 16)⟩,⟨Z1203,Z4608,Z1203,Z1203⟩,⟨(R u104 Z1856 104),Z5183,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6350,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z559 u79 79),Z3863,Z7643,(R Z559 u79 79)⟩,⟨Z1352,Z4814,Z1352,Z1352⟩,⟨(R u104 Z2075 104),Z5537,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2871,Z6642,Z2871,Z2871⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4102,Z7789,(R u16 (R u15 Z787 15) 16)⟩,⟨(R (R Z1465 u84 84) u124 124),Z4917,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2275,Z5708,Z2275,Z2275⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6847 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42266 ok42266)
