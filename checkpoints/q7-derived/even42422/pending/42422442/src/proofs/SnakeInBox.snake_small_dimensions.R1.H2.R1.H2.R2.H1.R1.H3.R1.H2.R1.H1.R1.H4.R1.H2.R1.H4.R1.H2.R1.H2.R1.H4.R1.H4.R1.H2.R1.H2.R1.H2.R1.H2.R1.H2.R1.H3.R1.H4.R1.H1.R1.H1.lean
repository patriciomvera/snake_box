import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s33599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144003925751349272) (lf 57349) (lf 57349)) (node (lf 135801968320663) (lf 139646432690204) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 138001997414408) (lf 778333) (lf 778333)) (node (lf 140204310192311) (lf 17180262408) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99516071190661) (lf 131948912074782) (lf 99516071190661) (lf 99516071190661)) (node (lf 16980091053) (lf 1135039055815114780) (lf 16980091053) (lf 16980091053)) (node (lf 140752589652184) (lf 882795697320525860) (lf 140752589652184) (lf 140752589652184)) (node (lf 141304224686305) (lf 82468741185558) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 303139) (lf 1144019869408149568) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 1135030259721961502) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 135250333057072) (lf 16577781959) (lf 16577781959)) (node (lf 3309873) (lf 1044936275599491120) (lf 3309873) (lf 3309873))) (node (node (lf 11142328850567594852390) (lf 8855211858086892765208) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14564352149) (lf 9371810780636921724982) (lf 14564352149) (lf 14564352149)) (node (lf 140203907735787) (lf 1044953871208480856) (lf 140203907735787) (lf 140203907735787)) (node (lf 3309923) (lf 1062957271447371844) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2483200005) (lf 105557411520540) (lf 2483200005) (lf 2483200005)) (node (lf 11511056563710617616408) (lf 112155286683676) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2056415) (lf 17181925384) (lf 2056415) (lf 2056415)) (node (lf 7047159865) (lf 972886377069330440) (lf 7047159865) (lf 7047159865))) (node (node (lf 118209782161559) (lf 1008900885470511148) (lf 118209782161559) (lf 118209782161559)) (node (lf 1581121) (lf 105557411610654) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 1130537657895387172) (lf 1892547) (lf 1892547)) (node (lf 3416479) (lf 1107967979624726550) (lf 3416479) (lf 3416479))) (node (node (lf 15369412773) (lf 1008923970718318659) (lf 15369412773) (lf 15369412773)) (node (lf 119310502125765) (lf 7527172396562072010796) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 1071957876786708536) (lf 1925227) (lf 1925227)) (node (lf 3522875) (lf 130849266335792) (lf 3522875) (lf 3522875))) (node (node (lf 8929043885775664726162) (lf 8855247886883911794712) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098997070428668052) (lf 8265060184905422045248) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 62129722695729) (lf 1130538761970434152) (lf 62129722695729) (lf 62129722695729)) (node (lf 3506545) (lf 1107994367903793222) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1188963496369373188) (lf 131954482479132) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1564861) (lf 900819985864507420) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 1130531059751780372) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050138345532) (lf 1062977062656868360) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5972893717) (lf 131952334995502) (lf 5972893717) (lf 5972893717)) (node (lf 1630403) (lf 1144013269854748702) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1130531060959739942) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 140748494602276) (lf 3375389) (lf 3375389))) (node (node (lf 12349391012) (lf 1144052854756982908) (lf 12349391012) (lf 12349391012)) (node (lf 12249124497688531386436) (lf 1008906378532012078) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 139104396091627) (lf 1130534361507938372) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227975) (lf 140753461166128) (lf 3227975) (lf 3227975))) (node (node (lf 93091568007182266614972436) (lf 7527172385566955733016) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311441649815) (lf 9371954905720602493000) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753663541480) (lf 140754334679156) (lf 140753663541480) (lf 140753663541480)) (node (lf 3506557) (lf 1099005860212703312) (lf 3506557) (lf 3506557)))) (node (node (node (lf 10134659219) (lf 100060054863902) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 1008916274136809500) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 85222218137622) (lf 17114587351) (lf 17114587351)) (node (lf 115457101795695841518534718) (lf 828743700665794580) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1269787) (lf 900827140072210486) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 918844280247222302) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 108862053597232) (lf 7986815079) (lf 7986815079)) (node (lf 3211559) (lf 1153051257985663012) (lf 3211559) (lf 3211559))) (node (node (lf 11068532865974057410602) (lf 810731499300306968) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1958111) (lf 8265006135112823734324) (lf 1958111) (lf 1958111)) (node (lf 9298240007368016167116) (lf 1130534361642156102) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3539287) (lf 9003074058645175894072) (lf 3539287) (lf 3539287))) (node (node (lf 31339772796967) (lf 9298167903037351002136) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401625) (lf 10402881616) (lf 5973401625) (lf 5973401625)) (node (lf 139104664461493) (lf 1098960780235292680) (lf 139104664461493) (lf 139104664461493)) (node (lf 89620398587928) (lf 9076861061328427384936) (lf 89620398587928) (lf 89620398587928))))) (node (node (node (node (lf 548883) (lf 4496539676) (lf 548883) (lf 548883)) (node (lf 9076626847213796245654) (lf 864785690750451740) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007711) (lf 138003205521416) (lf 1007711) (lf 1007711)) (node (lf 1144050111280234678) (lf 1071957873766367240) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 810731505810817156) (lf 138551552344094) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362592287) (lf 810742494416699422) (lf 4362592287) (lf 4362592287)) (node (lf 827427) (lf 90170356006948) (lf 827427) (lf 827427)) (node (lf 1157564759124345056) (lf 8781478923887937257494) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1368227) (lf 963880284506996808) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 1144052852273938462) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 17181925424) (lf 1908841) (lf 1908841)) (node (lf 3522869) (lf 1107986671322202160) (lf 3522869) (lf 3522869))) (node (node (lf 62126769446957) (lf 864774695634190360) (lf 62126769446957) (lf 62126769446957)) (node (lf 16443482329) (lf 9298059833138968330294) (lf 16443482329) (lf 16443482329)) (node (lf 17114734831) (lf 1071975468972752984) (lf 17114734831) (lf 17114734831)) (node (lf 3228009) (lf 140750642348100) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1351813) (lf 109955995164700) (lf 1351813) (lf 1351813)) (node (lf 12953526455) (lf 138546786975772) (lf 12953526455) (lf 12953526455)) (node (lf 1728667) (lf 747682760227078164) (lf 1728667) (lf 1728667)) (node (lf 1693418338057388088) (lf 1107994367903711240) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 117659959230615) (lf 1135001675037114412) (lf 117659959230615) (lf 117659959230615)) (node (lf 141300197728441) (lf 123151745138718) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925283) (lf 91269867372582) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 1153056754604359702) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 1080987066810892384) (lf 1368103) (lf 1368103)) (node (lf 118760746303684) (lf 9371846803936382615596) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943819) (lf 140754334187576) (lf 16040943819) (lf 16040943819)) (node (lf 3440961) (lf 1044953867785797680) (lf 3440961) (lf 3440961))) (node (node (lf 64325255864371) (lf 7896026202248525037592) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254343) (lf 9371909865326282195008) (lf 65426915254343) (lf 65426915254343)) (node (lf 13577312605488510992432) (lf 1130537662727225452) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3408249) (lf 8707908146763358076998) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1188989885655097350) (lf 139648916504604) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 2056381) (lf 1080963973643681820) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 1130538756333289492) (lf 16980353229) (lf 16980353229)) (node (lf 141304224653533) (lf 140753326931976) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5972893705) (lf 864790095440904244) (lf 5972893705) (lf 5972893705)) (node (lf 42336097181701) (lf 963870381587218462) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443580645) (lf 1130534359494672422) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 882795692287361060) (lf 3522845) (lf 3522845))) (node (node (lf 15570763942) (lf 810731499300290584) (lf 15570763942) (lf 15570763942)) (node (lf 130305886871749) (lf 963880277192015918) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639725) (lf 1130538759554515012) (lf 139104127639725) (lf 139104127639725)) (node (lf 3424585) (lf 7305793459875714990136) (lf 3424585) (lf 3424585))) (node (node (lf 101716973625493) (lf 9298059816646293913624) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 8265105227498765598796) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896691) (lf 891794094777597960) (lf 16577896691) (lf 16577896691)) (node (lf 3408255) (lf 1099008059235991632) (lf 3408255) (lf 3408255)))) (node (node (node (lf 14161207443) (lf 107215269134366) (lf 14161207443) (lf 14161207443)) (node (lf 8389140541) (lf 963882476215304220) (lf 8389140541) (lf 8389140541)) (node (lf 6510338129) (lf 1062934734277804054) (lf 6510338129) (lf 6510338129)) (node (lf 141304358887647) (lf 8560181044298291658772) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10478164998020038606868) (lf 1008906378532118582) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 98531217821732469624815622) (lf 1135017065582231582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 118757658394672) (lf 7449927751) (lf 7449927751)) (node (lf 3326247) (lf 1098969576328527910) (lf 3326247) (lf 3326247))) (node (node (lf 130303739125925) (lf 918817891967811608) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192781) (lf 8265060178308352278580) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298226494919463764140) (lf 118757658394704) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3440987) (lf 1153055657374416952) (lf 3440987) (lf 3440987))) (node (node (lf 65424767508503) (lf 9372080980121890029592) (lf 65424767508503) (lf 65424767508503)) (node (lf 12691792317210438467608) (lf 137998775795720) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023543) (lf 90165322481672) (lf 2023543) (lf 2023543)) (node (lf 864774695835664408) (lf 1153055660864077932) (lf 864774695835664408) (lf 864774695835664408))))) (node (node (node (node (lf 1597573) (lf 10939121692) (lf 1597573) (lf 1597573)) (node (lf 35737953558581) (lf 1008900880973791260) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608356753915930) (lf 138004547862536) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7986913369) (lf 972885277557686280) (lf 7986913369) (lf 7986913369))) (node (node (lf 47832447000599) (lf 94568939110444) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341879) (lf 918828887084204062) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 1130522264732368932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157564758318907584) (lf 8707745990788493377558) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 10773348927599370608674) (lf 1135017065582231619) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57730333745221) (lf 7527082324569524437036) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789404873) (lf 1130512370469748792) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506487) (lf 1044942872669356080) (lf 3506487) (lf 3506487))) (node (node (lf 1466419) (lf 1080947480969199640) (lf 1466419) (lf 1466419)) (node (lf 16443449493) (lf 8855401025763917086774) (lf 16443449493) (lf 16443449493)) (node (lf 1974385) (lf 140751984877656) (lf 1974385) (lf 1974385)) (node (lf 3162479) (lf 8707908145663846449220) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221798021) (lf 117658683621404) (lf 13221798021) (lf 13221798021)) (node (lf 106115288703129) (lf 900818886352863260) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810525) (lf 1130504671472320532) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 129749620490248) (lf 2072827) (lf 2072827))) (node (node (lf 13745439023113) (lf 100066497314862) (lf 13745439023113) (lf 13745439023113)) (node (lf 140750441922748) (lf 819754091852234782) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876069) (lf 1130511269750145062) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 882795691481890852) (lf 3260681) (lf 3260681))) (node (node (lf 10847144907794593103878) (lf 1135030259721961539) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5167996939) (lf 9371864818334892130348) (lf 5167996939) (lf 5167996939)) (node (lf 62129722712141) (lf 138001863278660) (lf 62129722712141) (lf 62129722712141)) (node (lf 3547567) (lf 1071984262045827120) (lf 3547567) (lf 3547567))) (node (node (lf 31339638464533) (lf 9371765728147973521432) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 9298239982621621616704) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192107241) (lf 140753326931995) (lf 132507192107241) (lf 132507192107241)) (node (lf 3539321) (lf 1153056757825585222) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1679493) (lf 107213926793246) (lf 1679493) (lf 1679493)) (node (lf 2056383) (lf 918839882200645660) (lf 2056383) (lf 2056383)) (node (lf 6510338079) (lf 747682760361295894) (lf 6510338079) (lf 6510338079)) (node (lf 9445872513900345000124) (lf 8707538824106122330132) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 119309428007063) (lf 1008905279020490804) (lf 119309428007063) (lf 119309428007063)) (node (lf 11953940559313576148996) (lf 1144014369366392862) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676933) (lf 1130538757541249062) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 1062939679261327396) (lf 3490079) (lf 3490079))) (node (node (lf 3154468875) (lf 918817891967795224) (lf 3154468875) (lf 3154468875)) (node (lf 15906480325) (lf 1144024264971190318) (lf 15906480325) (lf 15906480325)) (node (lf 132507057823917) (lf 138001997496390) (lf 132507057823917) (lf 132507057823917)) (node (lf 3490125) (lf 9076689898154307928120) (lf 3490125) (lf 3490125))) (node (node (lf 134702322458773) (lf 8855355973274968883224) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 9298167937122211463254) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007157) (lf 747680004065902600) (lf 2007157) (lf 2007157)) (node (lf 3539327) (lf 1108016358136594512) (lf 3539327) (lf 3539327)))) (node (node (node (lf 29139004465171) (lf 112163272884254) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094009373) (lf 1144026463994478620) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 1130538756467507222) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099197104318) (lf 140747421122580) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6509813789) (lf 1144021519950659638) (lf 6509813789) (lf 6509813789)) (node (lf 15503909063) (lf 1080976068271767582) (lf 15503909063) (lf 15503909063)) (node (lf 6912794663) (lf 129752774836272) (lf 6912794663) (lf 6912794663)) (node (lf 3506477) (lf 972868784883367974) (lf 3506477) (lf 3506477))) (node (node (lf 26941189349415) (lf 1134990677302820888) (lf 26941189349415) (lf 26941189349415)) (node (lf 1513271053890756680) (lf 8855446060660679245876) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856929839) (lf 138004279394384) (lf 62129856929839) (lf 62129856929839)) (node (lf 3408225) (lf 8560181070686570725444) (lf 3408225) (lf 3408225))) (node (node (lf 93696104730989123407855654) (lf 100059182252060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509769) (lf 137999849668616) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800663) (lf 891803990382395400) (lf 8523800663) (lf 8523800663)) (node (lf 963859940656201752) (lf 1153056760912593012) (lf 963859940656201752) (lf 963859940656201752))))) (node (node (node (node (lf 1089541) (lf 98960543219740) (lf 1089541) (lf 1089541)) (node (lf 3825655833) (lf 98959536537628) (lf 3825655833) (lf 3825655833)) (node (lf 2056413) (lf 138005084798984) (lf 2056413) (lf 2056413)) (node (lf 7986683961) (lf 1098986069003108360) (lf 7986683961) (lf 7986683961))) (node (node (lf 84023517546404981246148614) (lf 900814494413422636) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953575607) (lf 1135001672419213342) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 1130533259848810532) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 972859988790345750) (lf 3195139) (lf 3195139))) (node (node (lf 12148121765) (lf 1008918473160097859) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852041) (lf 8264961094718503436332) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175145189) (lf 1044936279022436408) (lf 16175145189) (lf 16175145189)) (node (lf 3391803) (lf 1044943972181000240) (lf 3391803) (lf 3391803))) (node (node (lf 12148170899) (lf 7084360455804573614104) (lf 12148170899) (lf 12148170899)) (node (lf 16443285653) (lf 9371954895824997842998) (lf 16443285653) (lf 16443285653)) (node (lf 62129856913489) (lf 1071984265065775208) (lf 62129856913489) (lf 62129856913489)) (node (lf 3375473) (lf 1044943972181082182) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2617434119) (lf 123151745310748) (lf 2617434119) (lf 2617434119)) (node (lf 499755) (lf 1080962874132037660) (lf 499755) (lf 499755)) (node (lf 8389369933) (lf 1130512368053829652) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 17180524552) (lf 2072701) (lf 2072701))) (node (node (lf 31337759301641) (lf 109962102112302) (lf 31337759301641) (lf 31337759301641)) (node (lf 581699) (lf 963869282075574302) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 137999850012710) (lf 7047258149) (lf 7047258149)) (node (lf 3195157) (lf 1044925280483147812) (lf 3195157) (lf 3195157))) (node (node (lf 12416508069) (lf 1144037463741677664) (lf 12416508069) (lf 12416508069)) (node (lf 1679437) (lf 9371954890327439704108) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 1130531062973005892) (lf 62129722466349) (lf 62129722466349)) (node (lf 3293509) (lf 1099008059235991600) (lf 3293509) (lf 3293509))) (node (node (lf 64324987297813) (lf 8265006119719660945432) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038389123694614) (lf 8265105225299742343240) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153054011731837160) (lf 1108016360619688046) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3391869) (lf 1108004263508508752) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1204243) (lf 98966985670686) (lf 1204243) (lf 1204243)) (node (lf 1400987) (lf 1135012667535654940) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 1130504671606538262) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902529118) (lf 1153011674492731412) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 972878684850667668) (lf 1144013272338382900) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 15369576645) (lf 1008911876090232862) (lf 15369576645) (lf 15369576645)) (node (lf 15369543845) (lf 101163324604464) (lf 15369543845) (lf 15369543845)) (node (lf 3260709) (lf 140748494864420) (lf 3260709) (lf 3260709))) (node (node (lf 26941055131685) (lf 1134990677302804504) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663175) (lf 1135030259721961518) (lf 1663175) (lf 1663175)) (node (lf 139104127590605) (lf 1130531063107223622) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359063) (lf 1107986671322398776) (lf 3359063) (lf 3359063))) (node (node (lf 9002839869819446395028) (lf 8855401009271242670104) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 9372026976508780085344) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549875) (lf 82468740972552) (lf 16980549875) (lf 16980549875)) (node (lf 89620398456856) (lf 9076843038133824847960) (lf 89620398456856) (lf 89620398456856)))) (node (node (node (lf 10182836929063844724740) (lf 123156241842206) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953559213) (lf 1144031961552699420) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095064) (lf 1130494776941264932) (lf 123709958095064) (lf 123709958095064)) (node (lf 141304359002305) (lf 1153055654958497812) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 4362313753) (lf 1008911880586788928) (lf 4362313753) (lf 4362313753)) (node (lf 48933166964805) (lf 1080981565829988382) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 138004682096688) (lf 15638257831) (lf 15638257831)) (node (lf 3506479) (lf 9076897053841562697766) (lf 3506479) (lf 3506479))) (node (node (lf 61026049810471) (lf 7379472332187444281368) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728659) (lf 7379562420672666271798) (lf 1728659) (lf 1728659)) (node (lf 69826438291503) (lf 138004682096720) (lf 69826438291503) (lf 69826438291503)) (node (lf 3514795) (lf 9076689904751377694788) (lf 3514795) (lf 3514795))) (node (node (lf 135802102669479) (lf 117653515780124) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272217) (lf 138001057775624) (lf 15101272217) (lf 15101272217)) (node (lf 140204310421719) (lf 108856349163528) (lf 140204310421719) (lf 140204310421719)) (lf 1008913529116033048))))) (node (node (node (node (node (lf 155653) (lf 1143997876692082712) (lf 155653) (lf 155653)) (node (lf 7010591510958326464662) (lf 94561087356956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 10402529288) (lf 761939) (lf 761939)) (node (lf 135805189939383) (lf 882806686598234120) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10268876933) (lf 131954482479134) (lf 10268876933) (lf 10268876933)) (node (lf 1564735) (lf 1144046255204073500) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 1130511269615927332) (lf 843877) (lf 843877)) (node (lf 141304224686273) (lf 1098960780235505686) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 319523) (lf 918844286085726280) (lf 319523) (lf 319523)) (node (lf 44535120453641) (lf 1144037459110920222) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 138005219033136) (lf 16577781927) (lf 16577781927)) (node (lf 3375413) (lf 1062950674377408560) (lf 3375413) (lf 3375413))) (node (node (lf 35737416622125) (lf 9297933715856727310360) (lf 35737416622125) (lf 35737416622125)) (node (lf 14161584277) (lf 7896107283534492270646) (lf 14161584277) (lf 14161584277)) (node (lf 16175194347) (lf 1130531064315183192) (lf 16175194347) (lf 16175194347)) (node (lf 3342691) (lf 1071964470836330564) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4630683653) (lf 105564055535644) (lf 4630683653) (lf 4630683653)) (node (lf 106115288719541) (lf 117653515911196) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826971) (lf 698140415546802196) (lf 1826971) (lf 1826971)) (node (lf 1693418338862825560) (lf 1044943972181000200) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 100065759912082) (lf 1008913530458210348) (lf 100065759912082) (lf 100065759912082)) (node (lf 4362543153) (lf 109955994992670) (lf 4362543153) (lf 4362543153)) (node (lf 1892515) (lf 1107975678689460260) (lf 1892515) (lf 1892515)) (node (lf 3449251) (lf 140747555340310) (lf 3449251) (lf 3449251))) (node (node (lf 99517413499013) (lf 1008923977362178134) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147973) (lf 8265042159511796252716) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 1130534360702631992) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 134148203872304) (lf 3350935) (lf 3350935))) (node (node (lf 1482805) (lf 9371756720948718764056) (lf 1482805) (lf 1482805)) (node (lf 1098999269451923604) (lf 9298077853035035983936) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 62129722499121) (lf 140754334580840) (lf 62129722499121) (lf 62129722499121)) (node (lf 3391859) (lf 140750776565830) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9740205143286557491204) (lf 138549404860444) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1548467) (lf 918834384642424860) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 1062934734143586324) (lf 16980386013) (lf 16980386013)) (node (lf 114852565098911132447113276) (lf 1099005860212703240) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31337759285257) (lf 138549404860462) (lf 31337759285257) (lf 31337759285257)) (node (lf 1663171) (lf 864791188308672542) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1062940781927301158) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 828752496758816804) (lf 3391773) (lf 3391773))) (node (node (lf 127555698213028) (lf 83564897206296) (lf 127555698213028) (lf 127555698213028)) (node (lf 12249124504285802504266) (lf 1080963973643681838) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507057873101) (lf 1098986071620747332) (lf 132507057873101) (lf 132507057873101)) (node (lf 3260743) (lf 1108019656671526960) (lf 3260743) (lf 3260743))) (node (node (lf 93091568025198314593222676) (lf 7896107267041817853976) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415255) (lf 9298239987019668127816) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753663525096) (lf 140754334695542) (lf 140753663525096) (lf 140753663525096)) (node (lf 3539325) (lf 1108013059601662032) (lf 3539325) (lf 3539325)))) (node (node (node (lf 12013707411) (lf 107214597963806) (lf 12013707411) (lf 12013707411)) (node (lf 4362575925) (lf 1080973869248479260) (lf 4362575925) (lf 4362575925)) (node (lf 2089183) (lf 137998776270870) (lf 2089183) (lf 2089183)) (node (lf 141304358953199) (lf 7305793440084505690132) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 237595) (lf 963870386754863158) (lf 237595) (lf 237595)) (node (lf 1630279) (lf 963880277192015902) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 138001997414448) (lf 7047274567) (lf 7047274567)) (node (lf 3227943) (lf 1153055656032239652) (lf 3227943) (lf 3227943))) (node (node (lf 11068532865973856059428) (lf 819738698689265688) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130856783528134) (lf 7527172400960118521908) (lf 130856783528134) (lf 130856783528134)) (node (lf 9298240007368016167084) (lf 1130537660177088582) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3277145) (lf 9076861034940148318264) (lf 3277145) (lf 3277145))) (node (node (lf 31339772796951) (lf 9371954879332323426328) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510288969) (lf 85222083428360) (lf 6510288969) (lf 6510288969)) (node (lf 16980549813) (lf 90163174998024) (lf 16980549813) (lf 16980549813)) (node (lf 810737553325326360) (lf 1153056760107286632) (lf 810737553325326360) (lf 810737553325326360))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13086474268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9076653869361651826838) (lf 900814488306286620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778267) (lf 127553751547912) (lf 778267) (lf 778267)) (node (lf 1112522164304265398) (lf 1107986671322202120) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1237015) (lf 139648916504606) (lf 1237015) (lf 1237015)) (node (lf 8523358271) (lf 819749693805658142) (lf 8523358271) (lf 8523358271)) (node (lf 876647) (lf 90168208523300) (lf 876647) (lf 876647)) (node (lf 1157564759124345024) (lf 9076626829067826954262) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 1400995) (lf 1008916278633300040) (lf 1400995) (lf 1400995)) (node (lf 48933703852101) (lf 1008900880973807660) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584161893) (lf 882806692436803640) (lf 7584161893) (lf 7584161893)) (node (lf 3359031) (lf 140749836845104) (lf 3359031) (lf 3359031))) (node (node (lf 1369155862660497452) (lf 900803493190025240) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14832836757) (lf 9371846809433940754486) (lf 14832836757) (lf 14832836757)) (node (lf 17114718443) (lf 1130534362850115672) (lf 17114718443) (lf 17114718443)) (node (lf 3309929) (lf 8560262135479863541828) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1613957) (lf 112161125400604) (lf 1613957) (lf 1613957)) (node (lf 106115288719513) (lf 139646432821276) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056395) (lf 1130494775867523092) (lf 2056395) (lf 2056395)) (node (lf 1693417238545760312) (lf 140750776483848) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 117659959222418) (lf 1135014320024813612) (lf 117659959222418) (lf 117659959222418)) (node (lf 106115624304824) (lf 131948911902750) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990851) (lf 137999849750566) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 747687701318516772) (lf 3178761) (lf 3178761))) (node (node (lf 30239724199943) (lf 1080987063388209219) (lf 30239724199943) (lf 30239724199943)) (node (lf 127556839325892) (lf 7896125292435443646508) (lf 127556839325892) (lf 127556839325892)) (node (lf 15772246187) (lf 891820488761327684) (lf 15772246187) (lf 15772246187)) (node (lf 3473729) (lf 1108004263508508720) (lf 3473729) (lf 3473729))) (node (node (lf 29140480991253) (lf 8264961083723387158552) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 8855446067257749012544) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510795824) (lf 1108015258624950299) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3424633) (lf 9003056051943247773766) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1188989885655097348) (lf 139646432993308) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1564851) (lf 1135007169977434140) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 140754333892628) (lf 1826911) (lf 1826911)) (node (lf 139104664527037) (lf 140753863868424) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 48932092846089) (lf 918833290969448500) (lf 48932092846089) (lf 48932092846089)) (node (lf 11953940561512800755778) (lf 1008906378532012062) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15638241477) (lf 1098969578946330662) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 891802891542118436) (lf 3359007) (lf 3359007))) (node (node (lf 15570763940) (lf 819738698689249304) (lf 15570763940) (lf 15570763940)) (node (lf 13758980293) (lf 1008916274136809518) (lf 13758980293) (lf 13758980293)) (node (lf 130307900154029) (lf 140750642962500) (lf 130307900154029) (lf 130307900154029)) (node (lf 3457353) (lf 882806687403638840) (lf 3457353) (lf 3457353))) (node (node (lf 134702591025317) (lf 9371846792941266337816) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976533143) (lf 8855446073854818779212) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880275) (lf 81369229328392) (lf 16577880275) (lf 16577880275)) (node (lf 3441023) (lf 1108015258624950352) (lf 3441023) (lf 3441023)))) (node (node (node (lf 7748434236364146507923) (lf 109955994902558) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074925) (lf 1008918473160097820) (lf 4094074925) (lf 4094074925)) (node (lf 6510321753) (lf 1130534358420930582) (lf 6510321753) (lf 6510321753)) (node (lf 9445881521099734106334) (lf 1044916484390387732) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551960982613777399830) (lf 1008913531129298998) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12027736550504384708614) (lf 1144024264971190302) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927719) (lf 138003205521456) (lf 7449927719) (lf 7449927719)) (node (lf 3375405) (lf 7305793449980110340134) (lf 3375405) (lf 3375405))) (node (node (lf 15906218155) (lf 963853888912605208) (lf 15906218155) (lf 15906218155)) (node (lf 62128917192777) (lf 8855355988668131672116) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007367613317292) (lf 118755510911056) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3490139) (lf 1153056756886061112) (lf 3490139) (lf 3490139))) (node (node (lf 65424633258023) (lf 94560953024540) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101272279) (lf 90170355646472) (lf 15101272279) (lf 15101272279)) (node (lf 8523800691) (lf 1044925280483049480) (lf 8523800691) (lf 8523800691)) (node (lf 878307490654584856) (lf 9076897093423981297774) (lf 878307490654584856) (lf 878307490654584856))))) (node (node (node (node (lf 1335443) (lf 4496670748) (lf 1335443) (lf 1335443)) (node (lf 31339772813337) (lf 1080958476085461020) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827037) (lf 130852286480392) (lf 1827037) (lf 1827037)) (node (lf 7986913337) (lf 1044942872669356040) (lf 7986913337) (lf 7986913337))) (node (node (lf 47832447049751) (lf 810742501865848876) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 963864884028997662) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 1044925283906158628) (lf 1892581) (lf 1892581)) (node (lf 1157563658807279808) (lf 891795194960723990) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10773348923200854310916) (lf 1144024267454660680) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166948361) (lf 8264952087519248678956) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175145191) (lf 101165472284728) (lf 16175145191) (lf 16175145191)) (node (lf 3522871) (lf 1071964470836232240) (lf 3522871) (lf 3522871))) (node (node (lf 3691421747) (lf 1134990677302951960) (lf 3691421747) (lf 3691421747)) (node (lf 16443482309) (lf 9371909859828724056118) (lf 16443482309) (lf 16443482309)) (node (lf 62129856946281) (lf 140754334449752) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244399) (lf 9076843027138708570180) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1543577607) (lf 117653516083228) (lf 1543577607) (lf 1543577607)) (node (lf 12416622745) (lf 918833285130780700) (lf 12416622745) (lf 12416622745)) (node (lf 6510321741) (lf 882790749048438804) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 130849266335752) (lf 2089211) (lf 2089211))) (node (node (lf 48929945346069) (lf 100060054863918) (lf 48929945346069) (lf 48929945346069)) (node (lf 140750441922744) (lf 864790088797028382) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315726437) (lf 891803996086911014) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 891802890870849572) (lf 3293449) (lf 3293449))) (node (node (lf 10847144912192639614982) (lf 1135030264486920288) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1679563) (lf 8265105209906579554348) (lf 1679563) (lf 1679563)) (node (lf 68726792478797) (lf 972885282054144068) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178821) (lf 1108013059601662000) (lf 3178821) (lf 3178821))) (node (node (lf 64325255864357) (lf 7379562404179991855128) (lf 64325255864357) (lf 64325255864357)) (node (lf 103366625961301253300994070) (lf 9372026958916594040896) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303419363565) (lf 140753327054956) (lf 141303419363565) (lf 141303419363565)) (node (lf 3187075) (lf 1044953867785797712) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1679533) (lf 10939121694) (lf 1679533) (lf 1679533)) (node (lf 1466539) (lf 963875879145439260) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 1130494776001740822) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513899808129212) (lf 9002686729286012026900) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 119309428007061) (lf 1008913530995081268) (lf 119309428007061) (lf 119309428007061)) (node (lf 11953940561512599404548) (lf 900825483422728222) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676901) (lf 140754334040102) (lf 15906676901) (lf 15906676901)) (node (lf 3178789) (lf 1071946878650286116) (lf 3178789) (lf 3178789))) (node (node (lf 7181033515) (lf 963853888912588824) (lf 7181033515) (lf 7181033515)) (node (lf 15906611405) (lf 1008918473160097838) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091597) (lf 972886381565771846) (lf 139104396091597) (lf 139104396091597)) (node (lf 3244369) (lf 1062950674377605176) (lf 3244369) (lf 3244369))) (node (node (lf 6936804533563976614036) (lf 9298077831044803428376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 9371954913417183887446) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852679221) (lf 828744798566531080) (lf 7852679221) (lf 7852679221)) (node (lf 89620398440472) (lf 140753863868496) (lf 89620398440472) (lf 89620398440472)))) (node (node (node (lf 29139004497941) (lf 117658683621406) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107757) (lf 1008923970718318620) (lf 8389107757) (lf 8389107757)) (node (lf 141302345490649) (lf 140747555692566) (lf 141302345490649) (lf 141302345490649)) (node (lf 9408965512754617893054) (lf 9076843000750429503508) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 4362330137) (lf 900825483422752832) (lf 4362330137) (lf 4362330137)) (node (lf 1035945575462789314) (lf 1135019264605519902) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927463) (lf 129750627352624) (lf 16040927463) (lf 16040927463)) (node (lf 3359023) (lf 1071947978161913894) (lf 3359023) (lf 3359023))) (node (node (lf 61026184060971) (lf 1143997876691779608) (lf 61026184060971) (lf 61026184060971)) (node (lf 1728595) (lf 9298167918430513791028) (lf 1728595) (lf 1728595)) (node (lf 62129856897071) (lf 129752774836304) (lf 62129856897071) (lf 62129856897071)) (node (lf 3440993) (lf 8707755023276515573828) (lf 3440993) (lf 3440993))) (node (node (lf 93696104730989123407855638) (lf 105557411479580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509721) (lf 10402267144) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800631) (lf 91264834125832) (lf 8523800631) (lf 8523800631)) (lf 963853888912908312)))) (node (node (node (node (lf 1409359877) (lf 100066497314844) (lf 1409359877) (lf 1409359877)) (node (lf 4362543157) (lf 100059182383132) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 135250333057032) (lf 1810587) (lf 1810587)) (node (lf 7852597337) (lf 1107993268392067080) (lf 7852597337) (lf 7852597337))) (node (node (lf 84023517546408279848181766) (lf 900814488306475052) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 17114341567) (lf 1144008871808172062) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 1071946881670430756) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 1044917583902015510) (lf 3219847) (lf 3219847))) (node (node (lf 11611185285) (lf 1008918479804039244) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874249) (lf 7527136367765052981292) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 1130531062167699512) (lf 15638241481) (lf 15638241481)) (node (lf 3440955) (lf 118753162035248) (lf 3440955) (lf 3440955))) (node (node (lf 16308936883) (lf 7527082313574408159256) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269854691524) (lf 9372026953419035902006) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 62129856913457) (lf 1130534363923857512) (lf 62129856913457) (lf 62129856913457)) (node (lf 3408241) (lf 1062958370958999622) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4764917767) (lf 123158389325852) (lf 4764917767) (lf 4764917767)) (node (lf 516147) (lf 1135006070465789980) (lf 516147) (lf 516147)) (node (lf 6241755165) (lf 85222083919892) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050675347548) (lf 1044953867785797640) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 48929945346057) (lf 123156241842222) (lf 48929945346057) (lf 48929945346057)) (node (lf 614467) (lf 1008905279020367902) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 972868789379727398) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 1071946878650023972) (lf 3277077) (lf 3277077))) (node (node (lf 15637733541) (lf 1135039058432458864) (lf 15637733541) (lf 15637733541)) (node (lf 59928820162629) (lf 1008905279020367918) (lf 59928820162629) (lf 59928820162629)) (node (lf 59930162339885) (lf 1062957274601717828) (lf 59930162339885) (lf 59930162339885)) (node (lf 3342661) (lf 1108015258624950320) (lf 3342661) (lf 3342661))) (node (node (lf 93089501971846011145191444) (lf 8855301930079440338968) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441748167) (lf 9298122893429356281928) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153054011731837160) (lf 1130538762373087342) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3416479) (lf 140751984590928) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1543675923) (lf 98960543219742) (lf 1543675923) (lf 1543675923)) (node (lf 2056363) (lf 1144019866924613660) (lf 2056363) (lf 2056363)) (node (lf 1843423) (lf 882790749182656534) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902529086) (lf 81369229557780) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 972878684850667668) (lf 864791194952532022) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 13490495621) (lf 1080969471201902622) (lf 13490495621) (lf 13490495621)) (node (lf 9003074085041038983332) (lf 138001057775664) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309861) (lf 8707908128071660404772) (lf 3309861) (lf 3309861))) (node (node (lf 59926672416805) (lf 1143997876691763224) (lf 59926672416805) (lf 59926672416805)) (node (lf 1958091) (lf 1144037459110920238) (lf 1958091) (lf 1958091)) (node (lf 139104127590573) (lf 1062958374113345606) (lf 139104127590573) (lf 139104127590573)) (node (lf 3408215) (lf 140749837041720) (lf 3408215) (lf 3408215))) (node (node (lf 9002857884217955877012) (lf 9298122867041077215256) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288983) (lf 9372081019704308629600) (lf 6510288983) (lf 6510288983)) (node (lf 139104664576181) (lf 1044917583901540360) (lf 139104664576181) (lf 139104664576181)) (node (lf 83567380250648) (lf 9076861052532334362712) (lf 83567380250648) (lf 83567380250648)))) (node (node (node (lf 99516071190675) (lf 123151745310750) (lf 99516071190675) (lf 99516071190675)) (node (lf 16980123837) (lf 1080987063388209180) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942040) (lf 90170355744804) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304358904033) (lf 738672805482364950) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 6509797401) (lf 1008911876090257472) (lf 6509797401) (lf 6509797401)) (node (lf 57729259987013) (lf 1135024762163740702) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 134150821412912) (lf 16577847527) (lf 16577847527)) (node (lf 3178801) (lf 1153055656166457382) (lf 3178801) (lf 3178801))) (node (node (lf 11142112670088899674150) (lf 7527046284777389129752) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 14430134419) (lf 7896071254737473241142) (lf 14430134419) (lf 14430134419)) (node (lf 13503584177088541573222) (lf 138005084799056) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3539297) (lf 1153030369411907652) (lf 3539297) (lf 3539297))) (node (node (lf 135802102669463) (lf 123151745007644) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564270233) (lf 107762541953032) (lf 14564270233) (lf 14564270233)) (node (lf 140204310421687) (lf 5369102344) (lf 140204310421687) (lf 140204310421687)) (lf 1080953530968047640))))) (node (node (node (node (node (lf 155655) (lf 1144021517937393688) (lf 155655) (lf 155655)) (node (lf 9076653869361651925158) (lf 810742494416699420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 16844980232) (lf 761931) (lf 761931)) (node (lf 1144050111280365782) (lf 891813885987192840) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 12147957909) (lf 138549404860446) (lf 12147957909) (lf 12147957909)) (node (lf 4362592311) (lf 1144052852273938460) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 891802896575283236) (lf 876645) (lf 876645)) (node (lf 141304224555201) (lf 1107967979624464406) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 417827) (lf 918844280247222339) (lf 417827) (lf 417827)) (node (lf 57730333745223) (lf 1135039055815114782) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 17181138992) (lf 15503777959) (lf 15503777959)) (node (lf 3391797) (lf 1071957873766367280) (lf 3391797) (lf 3391797))) (node (node (lf 62125695688749) (lf 9371720692151699734552) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443400341) (lf 8265042165009354391606) (lf 16443400341) (lf 16443400341)) (node (lf 140203907735783) (lf 1062968269717995608) (lf 140203907735783) (lf 140203907735783)) (node (lf 3178857) (lf 1098986069003206724) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630814725) (lf 105557613084700) (lf 4630814725) (lf 4630814725)) (node (lf 12416639157) (lf 123151745138716) (lf 12416639157) (lf 12416639157)) (node (lf 1728715) (lf 1130485979774369812) (lf 1728715) (lf 1728715)) (node (lf 1693418338862825528) (lf 1062958370958917640) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 117657945956498) (lf 1080958479508570156) (lf 117657945956498) (lf 117657945956498)) (node (lf 11806208975238779568176) (lf 112155286683678) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 1130538757407031332) (lf 1990891) (lf 1990891)) (node (lf 3482023) (lf 9076770944255903072278) (lf 3482023) (lf 3482023))) (node (node (lf 125906229502117) (lf 1135024764781297750) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668906183) (lf 8855337969871575646252) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960235) (lf 1130537659237564472) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 135247849717808) (lf 3375425) (lf 3375425))) (node (node (lf 31339638579237) (lf 7084369463003828371480) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269854576788) (lf 8265105220901695832128) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 62129454063665) (lf 1071986464089030764) (lf 62129454063665) (lf 62129454063665)) (node (lf 3252619) (lf 8560262136579375169606) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188989884648439812) (lf 138546787147804) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1548459) (lf 963870381587218460) (lf 1548459) (lf 1548459)) (node (lf 1810637) (lf 1071941933398343700) (lf 1810637) (lf 1810637)) (node (lf 141304224719085) (lf 1108013059601661960) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 48929945329673) (lf 139648916504622) (lf 48929945329673) (lf 48929945329673)) (node (lf 1728707) (lf 900819985864507422) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1130533259983028262) (lf 6778560549) (lf 6778560549)) (node (lf 3473693) (lf 7969822192339821985828) (lf 3473693) (lf 3473693))) (node (node (lf 15570616484) (lf 774702701744455704) (lf 15570616484) (lf 15570616484)) (node (lf 12249124504285601153092) (lf 1144014369366392878) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132507057873069) (lf 1130537660042870852) (lf 132507057873069) (lf 132507057873069)) (node (lf 3293511) (lf 140753863868464) (lf 3293511) (lf 3293511))) (node (node (lf 101716973740197) (lf 8265042148516679974936) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116164807) (lf 9372026963314640552008) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913395) (lf 828743699054886920) (lf 7986913395) (lf 7986913395)) (node (lf 3359103) (lf 140753058463824) (lf 3359103) (lf 3359103)))) (node (node (node (lf 14161191059) (lf 105564055535646) (lf 14161191059) (lf 14161191059)) (node (lf 4362575917) (lf 1135017065582231580) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1044920335768289302) (lf 1843297) (lf 1843297)) (node (lf 141304358953183) (lf 882786896194338836) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 253979) (lf 963877534855512118) (lf 253979) (lf 253979)) (node (lf 12027664485213765386246) (lf 1008916274136809502) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274535) (lf 10402529328) (lf 7047274535) (lf 7047274535)) (node (lf 3260711) (lf 1153056755543883812) (lf 3260711) (lf 3260711))) (node (node (lf 11068532865974057410596) (lf 864774695634059288) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 53331750395977) (lf 8265042163909842763828) (lf 53331750395977) (lf 53331750395977)) (node (lf 8855504637150434525356) (lf 1130538759688732742) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3359067) (lf 1153051259327840312) (lf 3359067) (lf 3359067))) (node (node (lf 31339772698647) (lf 9298239960631389061144) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288921) (lf 137998641561608) (lf 6510288921) (lf 6510288921)) (node (lf 16443547829) (lf 882795691481792520) (lf 16443547829) (lf 16443547829)) (node (lf 819744752580083736) (lf 9076870070726705397868) (lf 819744752580083736) (lf 819744752580083736))))) (node (node (node (node (lf 1204357) (lf 94568939094044) (lf 1204357) (lf 1204357)) (node (lf 9076653868811560468630) (lf 918828887084204060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007699) (lf 138004279394312) (lf 1007699) (lf 1007699)) (node (lf 1144050110474928310) (lf 891820483057057800) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 30238650343447) (lf 139646432993310) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309039) (lf 864785690750451742) (lf 4228309039) (lf 4228309039)) (node (lf 843843) (lf 137999715794980) (lf 843843) (lf 843843)) (node (lf 1157564759124213952) (lf 7305793441184017317910) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1466531) (lf 1008916280780783688) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 1080958476085477420) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161865) (lf 1130511270958104632) (lf 7584161865) (lf 7584161865)) (node (lf 3408183) (lf 891820483057057840) (lf 3408183) (lf 3408183))) (node (node (lf 1369155863667154990) (lf 963853888912736280) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16443449541) (lf 8265060179407863906358) (lf 16443449541) (lf 16443449541)) (node (lf 17114718439) (lf 1130537661385048152) (lf 17114718439) (lf 17114718439)) (node (lf 3342697) (lf 8707836088069808390212) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11074183301) (lf 112155286855708) (lf 11074183301) (lf 11074183301)) (node (lf 12416639129) (lf 819754091852234780) (lf 12416639129) (lf 12416639129)) (node (lf 1663131) (lf 85222083657748) (lf 1663131) (lf 1663131)) (node (lf 1024123) (lf 118753162035208) (lf 1024123) (lf 1024123))) (node (node (lf 1253401) (lf 1144008874291871788) (lf 1253401) (lf 1253401)) (node (lf 1153027620231151800) (lf 138546786975774) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 1130504672680280102) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 747687703466000420) (lf 3211529) (lf 3211529))) (node (node (lf 56628540203047) (lf 1080987068958376032) (lf 56628540203047) (lf 56628540203047)) (node (lf 127557845983430) (lf 8265060173910305767468) (lf 127557845983430) (lf 127557845983430)) (node (lf 9224444023324234301610) (lf 1130512371275055172) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506497) (lf 140751984590896) (lf 3506497) (lf 3506497))) (node (node (lf 64324987412517) (lf 8855256894083166552088) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254295) (lf 9298167925027583557696) (lf 65426915254295) (lf 65426915254295)) (node (lf 13577312605488242360368) (lf 1108015261108060268) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3449251) (lf 9076843028238220197958) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1197998185629564939) (lf 139651063988252) (lf 1197998185629564939) (lf 1197998185629564939)) (node (lf 1564843) (lf 1144014369366392860) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 738675561106538518) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345131228) (lf 140753998102536) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 101715094462613) (lf 963869287243235380) (lf 101715094462613) (lf 101715094462613)) (node (lf 11953832472922519257092) (lf 1080963973643681822) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638241445) (lf 1130537658029604902) (lf 15638241445) (lf 15638241445)) (node (lf 3408159) (lf 972867685371740196) (lf 3408159) (lf 3408159))) (node (node (lf 1400875) (lf 864774695634042904) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 1080973869248479278) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091621) (lf 140754334285892) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391821) (lf 9076680890955053170744) (lf 3391821) (lf 3391821))) (node (node (lf 134702591025301) (lf 7896125281440327368728) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 9298167931624653324364) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880243) (lf 1044916484389896200) (lf 16577880243) (lf 16577880243)) (node (lf 3473791) (lf 140753326932048) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1220629) (lf 109955995164702) (lf 1220629) (lf 1220629)) (node (lf 4094074909) (lf 1080976068271767580) (lf 4094074909) (lf 4094074909)) (node (lf 6510321745) (lf 1130537656955863062) (lf 6510321745) (lf 6510321745)) (node (lf 9445881521099734106302) (lf 1062930883168305172) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2080612377) (lf 1135007172595253302) (lf 2080612377) (lf 2080612377)) (node (lf 14430052551) (lf 963882476215304222) (lf 14430052551) (lf 14430052551)) (node (lf 7986798663) (lf 127553751547952) (lf 7986798663) (lf 7986798663)) (node (lf 3391789) (lf 882796791798988838) (lf 3391789) (lf 3391789))) (node (node (lf 15906218149) (lf 1008889885857398808) (lf 15906218149) (lf 15906218149)) (node (lf 12396716473473078755400) (lf 9298077846437966217268) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1957999) (lf 138003205521488) (lf 1957999) (lf 1957999)) (node (lf 3318163) (lf 891820483728162884) (lf 3318163) (lf 3318163))) (node (node (lf 65424633159703) (lf 3087253532) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384969) (lf 137999715434504) (lf 14564384969) (lf 14564384969)) (node (lf 7986896951) (lf 140748494503944) (lf 7986896951) (lf 7986896951)) (node (lf 900809545872900120) (lf 1153055660998295662) (lf 900809545872900120) (lf 900809545872900120))))) (node (node (node (node (lf 1597587) (lf 13086605340) (lf 1597587) (lf 1597587)) (node (lf 3825655861) (lf 1135001672419213340) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 138004682096648) (lf 1810643) (lf 1810643)) (node (lf 7986815065) (lf 1062957271447273480) (lf 7986815065) (lf 7986815065))) (node (node (lf 47832446984199) (lf 819749701120606252) (lf 47832446984199) (lf 47832446984199)) (node (lf 8523341871) (lf 1008900880973791262) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 1130531060825522212) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 8560181045397803286550) (lf 3162371) (lf 3162371))) (node (node (lf 10773348927598900822020) (lf 1144024269602144328) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259970569) (lf 8855247897879028072492) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 138001057972280) (lf 15638257865) (lf 15638257865)) (node (lf 3277113) (lf 140750642249776) (lf 3277113) (lf 3277113))) (node (node (lf 7717969971) (lf 1143997876691910680) (lf 7717969971) (lf 7717969971)) (node (lf 14832672917) (lf 8855446061760190873654) (lf 14832672917) (lf 14832672917)) (node (lf 62129856946257) (lf 1062977065811017832) (lf 62129856946257) (lf 62129856946257)) (node (lf 3285391) (lf 9076861041537218084932) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 117660831105052) (lf 2617319431) (lf 2617319431)) (node (lf 12953526425) (lf 963869282075574300) (lf 12953526425) (lf 12953526425)) (node (lf 8389402717) (lf 1130511268542185492) (lf 8389402717) (lf 8389402717)) (node (lf 2056435) (lf 134148203872264) (lf 2056435) (lf 2056435))) (node (node (lf 1677910025) (lf 107214597963822) (lf 1677910025) (lf 1677910025)) (node (lf 140750441906360) (lf 900818886352863262) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852597349) (lf 1130512369261789222) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 90165322580004) (lf 3326217) (lf 3326217))) (node (node (lf 15503646887) (lf 1144037461594194016) (lf 15503646887) (lf 15503646887)) (node (lf 15772262603) (lf 8855446056262632734764) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 1130522266879852612) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195205) (lf 140753058463792) (lf 3195205) (lf 3195205))) (node (node (lf 64325255864341) (lf 7527136356769936703512) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151126) (lf 8265060189303468556360) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419363561) (lf 140754334613612) (lf 141303419363561) (lf 141303419363561)) (node (lf 3219847) (lf 1062968266563715152) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13758734469) (lf 4496670750) (lf 13758734469) (lf 13758734469)) (node (lf 1466523) (lf 1008911876090232860) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 85222217875478) (lf 6376054815) (lf 6376054815)) (node (lf 9335178535360133824700) (lf 738671705970737172) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 101165338640532) (lf 1080962877555081268) (lf 101165338640532) (lf 101165338640532)) (node (lf 13758963909) (lf 918839882200645662) (lf 13758963909) (lf 13758963909)) (node (lf 16443547845) (lf 101158828245019) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 1098968476817162276) (lf 3195173) (lf 3195173))) (node (node (lf 15772000427) (lf 1008889885857382424) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097464516) (lf 1008923970718318638) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091565) (lf 1130522267014070342) (lf 139104396091565) (lf 139104396091565)) (node (lf 3293521) (lf 1071957873766563896) (lf 3293521) (lf 3293521))) (node (node (lf 9002857885867424759972) (lf 9371864807339775852568) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 9372026971011221946454) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 882787994900283400) (lf 8389566517) (lf 8389566517)) (node (lf 83567380234264) (lf 140753998102608) (lf 83567380234264) (lf 83567380234264)))) (node (node (node (lf 29138736029701) (lf 117653516083230) (lf 29138736029701) (lf 29138736029701)) (node (lf 8389107741) (lf 1080981565829988380) (lf 8389107741) (lf 8389107741)) (node (lf 141302345474265) (lf 140754333909014) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304359002353) (lf 9003074038853966594068) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 6509813785) (lf 963875884313002048) (lf 6509813785) (lf 6509813785)) (node (lf 1646665) (lf 1144026463994478622) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 138004547862576) (lf 16577798375) (lf 16577798375)) (node (lf 3408175) (lf 9076861025044543668262) (lf 3408175) (lf 3408175))) (node (node (lf 61026184060967) (lf 6641602569237720039448) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761491) (lf 9371954894725486215220) (lf 1761491) (lf 1761491)) (node (lf 69826572574767) (lf 138004547862608) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473761) (lf 8781541999571487998020) (lf 3473761) (lf 3473761))) (node (node (lf 105015777091735) (lf 109955994861596) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441666201) (lf 16844718088) (lf 119311441666201) (lf 119311441666201)) (node (lf 7986667575) (lf 101158828245000) (lf 7986667575) (lf 7986667575)) (lf 1008895936929988632)))) (node (node (node (node (lf 2483101701) (lf 100060054863900) (lf 2483101701) (lf 2483101701)) (node (lf 3825639449) (lf 105557411610652) (lf 3825639449) (lf 3825639449)) (node (lf 1827027) (lf 138005219033096) (lf 1827027) (lf 1827027)) (node (lf 7852597305) (lf 140750642249736) (lf 7852597305) (lf 7852597305))) (node (node (lf 100615582834835) (lf 918828892922937388) (lf 100615582834835) (lf 100615582834835)) (node (lf 17114325175) (lf 98959536537630) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 1130534359360454692) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 1062931982679932950) (lf 3293443) (lf 3293443))) (node (node (lf 15369347237) (lf 1080976073842098252) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745161) (lf 8265006130714777223212) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175145161) (lf 1062950677531951160) (lf 16175145161) (lf 16175145161)) (node (lf 3473723) (lf 127550328799280) (lf 3473723) (lf 3473723))) (node (node (lf 12282388627) (lf 7896017195049270280216) (lf 12282388627) (lf 12282388627)) (node (lf 990910679371776148) (lf 8265042170506912530496) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 62129856716849) (lf 1099005862830047336) (lf 62129856716849) (lf 62129856716849)) (node (lf 3457393) (lf 1071965570347958342) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4765048839) (lf 131952334995484) (lf 4765048839) (lf 4765048839)) (node (lf 417835) (lf 1144013269854748700) (lf 417835) (lf 417835)) (node (lf 8389369885) (lf 1130522263658627092) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675347516) (lf 1062968266563715080) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1677893641) (lf 123151745310766) (lf 1677893641) (lf 1677893641)) (node (lf 680003) (lf 1080962874132037662) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 1130522264866586662) (lf 7315693637) (lf 7315693637)) (node (lf 3162391) (lf 1098968476816900132) (lf 3162391) (lf 3162391))) (node (node (lf 15637880999) (lf 1135039060579942512) (lf 15637880999) (lf 15637880999)) (node (lf 100344827939109294114947140) (lf 900819985864507438) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 1130533261996294212) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162439) (lf 140753326932016) (lf 3162439) (lf 3162439))) (node (node (lf 93091568025198314593337380) (lf 9298023787849274884120) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881991) (lf 8855446071655795523656) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507124990184) (lf 140754334629998) (lf 132507124990184) (lf 132507124990184)) (node (lf 3441021) (lf 1062977062656868432) (lf 3441021) (lf 3441021)))) (node (node (node (lf 3422740499) (lf 107214463729694) (lf 3422740499) (lf 3422740499)) (node (lf 2056347) (lf 918844280247222300) (lf 2056347) (lf 2056347)) (node (lf 17114603743) (lf 1130511268676403222) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902398014) (lf 1044916484390125588) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 118759605084310) (lf 900819991971561526) (lf 118759605084310) (lf 118759605084310)) (node (lf 15369609413) (lf 1135012667535654942) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 107762541953072) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 8781695104366632828964) (lf 3326245) (lf 3326245))) (node (node (lf 11068316686594672508964) (lf 774702701744472088) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1827015) (lf 7084369478396991160372) (lf 1827015) (lf 1827015)) (node (lf 130307497500845) (lf 1130533262130511942) (lf 130307497500845) (lf 130307497500845)) (node (lf 3424599) (lf 8560262128882793775160) (lf 3424599) (lf 3424599))) (node (node (lf 9002857885867424645268) (lf 9371909843336049639448) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348761) (lf 9372081028500401651824) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443662517) (lf 1062931982679457800) (lf 16443662517) (lf 16443662517)) (node (lf 107212584501272) (lf 1153056759033544792) (lf 107212584501272) (lf 107212584501272)))) (node (node (node (lf 10268876947) (lf 123158389325854) (lf 10268876947) (lf 10268876947)) (node (lf 12685058221) (lf 1135030259721961500) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668572) (lf 137999715532836) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358904001) (lf 738672807629848598) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 6510092317) (lf 1008913531800387648) (lf 6510092317) (lf 6510092317)) (node (lf 40136939708425) (lf 1144031961552699422) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 138005084799024) (lf 16040911047) (lf 16040911047)) (node (lf 3211569) (lf 101160438923312) (lf 3211569) (lf 3211569))) (node (node (lf 91277957943850287122169894) (lf 7895981166252251250712) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564352197) (lf 8265006136212335362102) (lf 14564352197) (lf 14564352197)) (node (lf 13503521126143666995246) (lf 138005219033168) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3162467) (lf 972885277557784644) (lf 3162467) (lf 3162467))) (node (node (lf 135801968418983) (lf 131948911771676) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622395033) (lf 138001863180296) (lf 123709622395033) (lf 123709622395033)) (node (lf 140204310323415) (lf 127550328537096) (lf 140204310323415) (lf 140204310323415)) (lf 1080947480969371672))))) (node (node (node (node (node (lf 286739) (lf 10938990620) (lf 286739) (lf 286739)) (node (lf 9076653869361651925142) (lf 819749693805658140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778315) (lf 118757658394632) (lf 778315) (lf 778315)) (node (lf 1144050111280365750) (lf 101160438923272) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12147925125) (lf 138546787147806) (lf 12147925125) (lf 12147925125)) (node (lf 4362592303) (lf 94561087356958) (lf 4362592303) (lf 4362592303)) (node (lf 827459) (lf 1130512369127571492) (lf 827459) (lf 827459)) (node (lf 141303419248833) (lf 828744800177422358) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1351843) (lf 918844288233209928) (lf 1351843) (lf 1351843)) (node (lf 48933166964745) (lf 1144046255204073502) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 17180876848) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424565) (lf 1098979471933243440) (lf 3424565) (lf 3424565))) (node (node (lf 62126769446959) (lf 810731499300438040) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832836805) (lf 8855337975369133785142) (lf 14832836805) (lf 14832836805)) (node (lf 16175194343) (lf 1130533263338471512) (lf 16175194343) (lf 16175194343)) (node (lf 3211625) (lf 1107993268392165444) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1220741) (lf 107215269134364) (lf 1220741) (lf 1220741)) (node (lf 101717107974297) (lf 131948911902748) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056403) (lf 738675560972320788) (lf 2056403) (lf 2056403)) (node (lf 1693418338862694456) (lf 1098987168514752520) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 963870386017198226) (lf 1080971124496269356) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 141300197744825) (lf 117653515911198) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925315) (lf 140754334023716) (lf 1925315) (lf 1925315)) (node (lf 3514795) (lf 9076861016248450646038) (lf 3514795) (lf 3514795))) (node (node (lf 8412526040113556504708) (lf 1144031966183538774) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107668906181) (lf 9298059827641410191404) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 1130538758749208632) (lf 15906726059) (lf 15906726059)) (node (lf 3408193) (lf 17180524592) (lf 3408193) (lf 3408193))) (node (node (lf 31339638579221) (lf 7379517368183718068248) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 8855401031261475225664) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510992464) (lf 1130534364192292972) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3375481) (lf 8707836089169320017990) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9740205143286557491204) (lf 138551552344092) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1548443) (lf 1008906378532012060) (lf 1548443) (lf 1548443)) (node (lf 2072797) (lf 1130534358286712852) (lf 2072797) (lf 2072797)) (node (lf 141304224719037) (lf 1108015258624950280) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3825410057) (lf 819754099167117364) (lf 3825410057) (lf 3825410057)) (node (lf 1613893) (lf 918834384642424862) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 1071947981182058534) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 7305793448880598712356) (lf 3490077) (lf 3490077))) (node (node (lf 127555698213028) (lf 83565970948120) (lf 127555698213028) (lf 127555698213028)) (node (lf 12249124504285802504260) (lf 1008911876090232878) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 139104127639757) (lf 1107993270875504708) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342663) (lf 140753998102576) (lf 3342663) (lf 3342663))) (node (node (lf 134702322573477) (lf 8855337958876459368472) (lf 134702322573477) (lf 134702322573477)) (node (lf 118211661586583) (lf 9372081006510169096264) (lf 118211661586583) (lf 118211661586583)) (node (lf 111830139851395719213236274) (lf 882786895388639240) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3383707) (lf 1071986461069115472) (lf 3383707) (lf 3383707)))) (node (node (node (lf 12013723795) (lf 105557613084702) (lf 12013723795) (lf 12013723795)) (node (lf 4362575901) (lf 1144024264971190300) (lf 4362575901) (lf 4362575901)) (node (lf 6510338137) (lf 1130531059885998102) (lf 6510338137) (lf 6510338137)) (node (lf 141304358953151) (lf 891794095449096212) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1269907) (lf 1008906383028650038) (lf 1269907) (lf 1269907)) (node (lf 12027736542807803314182) (lf 1080973869248479262) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986864231) (lf 16844980272) (lf 7986864231) (lf 7986864231)) (node (lf 3309863) (lf 91264834207782) (lf 3309863) (lf 3309863))) (node (node (lf 11611234469) (lf 900803493189894168) (lf 11611234469) (lf 11611234469)) (node (lf 62127843418185) (lf 8855337974269622157364) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368015970476) (lf 140754334302278) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3391835) (lf 9076897063737167347768) (lf 3391835) (lf 3391835))) (node (node (lf 65424767508519) (lf 9372026936926361485336) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973286937) (lf 85222217662472) (lf 5973286937) (lf 5973286937)) (node (lf 1135041812513980596) (lf 891802890870751240) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 864780748853870616) (lf 9076897092324469669996) (lf 864780748853870616) (lf 864780748853870616))))) (node (node (node (node (lf 1335429) (lf 107213926793244) (lf 1335429) (lf 1335429)) (node (lf 1515577) (lf 963864884028997660) (lf 1515577) (lf 1515577)) (node (lf 1007691) (lf 129752774836232) (lf 1007691) (lf 1007691)) (node (lf 7986913385) (lf 107757508788232) (lf 7986913385) (lf 7986913385))) (node (node (lf 47830836387863) (lf 139651063988254) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309023) (lf 900814488306286622) (lf 4228309023) (lf 4228309023)) (node (lf 876579) (lf 972867689868099620) (lf 876579) (lf 876579)) (node (lf 9482770506746634698944) (lf 882787995705966614) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1351717) (lf 1080973874818842696) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 7379508371979579588652) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 891813891691561016) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424567) (lf 107757508788272) (lf 3424567) (lf 3424567))) (node (node (lf 1369155863667154988) (lf 1008889885857529880) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14564237461) (lf 8265105215404137693238) (lf 14564237461) (lf 14564237461)) (node (lf 1144046262788374758) (lf 1130538760896692312) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3195245) (lf 1153040265016705092) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13221666949) (lf 112163272884252) (lf 13221666949) (lf 13221666949)) (node (lf 12953526453) (lf 864790088797028380) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956932425629850) (lf 137998641790996) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040507) (lf 127550328799240) (lf 1040507) (lf 1040507))) (node (node (lf 1677910037) (lf 98966985670702) (lf 1677910037) (lf 1677910037)) (node (lf 1153027620231151800) (lf 139646432821278) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 882796796832153638) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227913) (lf 828752495148138532) (lf 3227913) (lf 3227913))) (node (node (lf 10847144912193109418018) (lf 1135030262339436640) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 127557845983428) (lf 8855355984270085161004) (lf 127557845983428) (lf 127557845983428)) (node (lf 1941613) (lf 107762542051396) (lf 1941613) (lf 1941613)) (node (lf 3522881) (lf 1062977062656868400) (lf 3522881) (lf 3522881))) (node (node (lf 64324987412501) (lf 9297978751853001097240) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426780905495) (lf 9371954901322555981888) (lf 65426780905495) (lf 65426780905495)) (node (lf 13577312604388730732592) (lf 1130538762238869612) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3506553) (lf 9076861042636729712710) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1417349) (lf 94568939094046) (lf 1417349) (lf 1417349)) (node (lf 1564827) (lf 900825483422728220) (lf 1564827) (lf 1564827)) (node (lf 8523620447) (lf 1130493676490096662) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513900345131196) (lf 6789077440436839301140) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 119307280507029) (lf 1008905283517022260) (lf 119307280507029) (lf 119307280507029)) (node (lf 97926681079912863791333380) (lf 1135007169977434142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 1107976778201088038) (lf 16443613413) (lf 16443613413)) (node (lf 3440927) (lf 1044925280483409956) (lf 3440927) (lf 3440927))) (node (node (lf 3154485291) (lf 900803493189877784) (lf 3154485291) (lf 3154485291)) (node (lf 14832738501) (lf 1135017065582231598) (lf 14832738501) (lf 14832738501)) (node (lf 132507057823949) (lf 108862053679174) (lf 132507057823949) (lf 132507057823949)) (node (lf 3457357) (lf 891813886658396216) (lf 3457357) (lf 3457357))) (node (node (lf 134702859460757) (lf 8265060162915189489688) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061571270) (lf 9371954907919625748556) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9224480056519836713138) (lf 1062930883167813640) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3506559) (lf 1099009158747635792) (lf 3506559) (lf 3506559)))) (node (node (node (lf 29138736029715) (lf 112155286855710) (lf 29138736029715) (lf 29138736029715)) (node (lf 8389107765) (lf 1135019264605519900) (lf 8389107765) (lf 8389107765)) (node (lf 6510288977) (lf 1107970730551590934) (lf 6510288977) (lf 6510288977)) (node (lf 9445881521099733975230) (lf 1071938082557263892) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4362330141) (lf 1144014371850010678) (lf 4362330141) (lf 4362330141)) (node (lf 15503794375) (lf 1008918473160097822) (lf 15503794375) (lf 15503794375)) (node (lf 7986798631) (lf 138004279394352) (lf 7986798631) (lf 7986798631)) (node (lf 3457325) (lf 891803991053746214) (lf 3457325) (lf 3457325))) (node (node (lf 1062952877763674276) (lf 1080947480969068568) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1513271052884082760) (lf 8265105214304626065460) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 69826572574827) (lf 127553751547984) (lf 69826572574827) (lf 69826572574827)) (node (lf 3375457) (lf 7969885260326791331908) (lf 3375457) (lf 3375457))) (node (node (lf 93694038668630720082395158) (lf 98959536406556) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564384921) (lf 91269867290632) (lf 14564384921) (lf 14564384921)) (node (lf 8523800679) (lf 882796790993436680) (lf 8523800679) (lf 8523800679)) (node (lf 900827138058944536) (lf 1153056760509939822) (lf 900827138058944536) (lf 900827138058944536))))) (node (node (node (node (lf 106663500726404) (lf 98966985670684) (lf 106663500726404) (lf 106663500726404)) (node (lf 4362543159) (lf 1144008871808172060) (lf 4362543159) (lf 4362543159)) (node (lf 1810635) (lf 134150821412872) (lf 1810635) (lf 1810635)) (node (lf 7986815033) (lf 1071964470836232200) (lf 7986815033) (lf 7986815033))) (node (node (lf 84022336846697872777953286) (lf 864785697394393132) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8523341855) (lf 1080958476085461022) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 1062939682415673380) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 8707754997987748134934) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414894044026257412) (lf 963882476215304259) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333810761) (lf 9297969755648862617644) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789388489) (lf 1130522266074546232) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359035) (lf 108857020432432) (lf 3359035) (lf 3359035))) (node (node (lf 12282405043) (lf 6715425574329711493144) (lf 12282405043) (lf 12282405043)) (node (lf 16443482261) (lf 9298167919530025418806) (lf 16443482261) (lf 16443482261)) (node (lf 62129856946225) (lf 1130533264412213352) (lf 62129856946225) (lf 62129856946225)) (node (lf 3342703) (lf 972886377069412422) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4764803079) (lf 123156241842204) (lf 4764803079) (lf 4764803079)) (node (lf 499763) (lf 1008905279020367900) (lf 499763) (lf 499763)) (node (lf 6510321693) (lf 891797948303196180) (lf 6510321693) (lf 6510321693)) (node (lf 2056427) (lf 135247849717768) (lf 2056427) (lf 2056427))) (node (node (lf 3825410071) (lf 105564055535662) (lf 3825410071) (lf 3825410071)) (node (lf 565315) (lf 918833285130780702) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 91269867634726) (lf 7047258181) (lf 7047258181)) (node (lf 3522827) (lf 972867685371478052) (lf 3522827) (lf 3522827))) (node (node (lf 126456052375714) (lf 1144037459110920259) (lf 126456052375714) (lf 126456052375714)) (node (lf 1925323) (lf 9298167914032467279916) (lf 1925323) (lf 1925323)) (node (lf 68727060930605) (lf 1044942876092203076) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227973) (lf 1071986461069115440) (lf 3227973) (lf 3227973))) (node (node (lf 64325524299813) (lf 7896071238244798824472) (lf 64325524299813) (lf 64325524299813)) (node (lf 103367511432038939215052822) (lf 8855355999663247949896) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303419347177) (lf 1130537662861443182) (lf 141303419347177) (lf 141303419347177)) (node (lf 3375485) (lf 1071975465952673872) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13691617412) (lf 13086605342) (lf 13691617412) (lf 13691617412)) (node (lf 2056371) (lf 1080969471201902620) (lf 2056371) (lf 2056371)) (node (lf 8523603999) (lf 137998776008726) (lf 8523603999) (lf 8523603999)) (node (lf 2089087) (lf 738671708118220820) (lf 2089087) (lf 2089087))) (node (node (lf 118757524684948) (lf 1135006073083625524) (lf 118757524684948) (lf 118757524684948)) (node (lf 112713432342661) (lf 963875879145439262) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 101165472088112) (lf 16443547813) (lf 16443547813)) (node (lf 3227941) (lf 1107975676206120996) (lf 3227941) (lf 3227941))) (node (node (lf 1417261) (lf 1080947480969052184) (lf 1417261) (lf 1417261)) (node (lf 16040681671) (lf 1080987063388209198) (lf 16040681671) (lf 16040681671)) (node (lf 132507057627309) (lf 1044943975603830854) (lf 132507057627309) (lf 132507057627309)) (node (lf 3342673) (lf 1098979471933440056) (lf 3342673) (lf 3342673))) (node (node (lf 9002857885867424759956) (lf 8265105198911463276568) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 9298240000213807661152) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 891795194289242120) (lf 7852564533) (lf 7852564533)) (node (lf 107212584484888) (lf 8707908156658962727000) (lf 107212584484888) (lf 107212584484888)))) (node (node (node (lf 10182728842672787832836) (lf 117660831105054) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953559221) (lf 1135024762163740700) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942040) (lf 747687708499165220) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304359002337) (lf 9076861015148939018260) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 6510092319) (lf 963875879145463872) (lf 6510092319) (lf 6510092319)) (node (lf 44535120453701) (lf 1008923970718318622) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 130852286480432) (lf 15638257863) (lf 15638257863)) (node (lf 3457327) (lf 1153051258119880742) (lf 3457327) (lf 3457327))) (node (node (lf 61027123601455) (lf 7084324427007554584600) (lf 61027123601455) (lf 61027123601455)) (node (lf 1990867) (lf 9298239976024551850036) (lf 1990867) (lf 1990867)) (node (lf 69826438324271) (lf 130852286480464) (lf 69826438324271) (lf 69826438324271)) (node (lf 3490145) (lf 9002902928456405270596) (lf 3490145) (lf 3490145))) (node (node (lf 101717107859607) (lf 112155286552604) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 101165472088072) (lf 15101272265) (lf 15101272265)) (node (lf 69826975031351) (lf 107756703318024) (lf 69826975031351) (lf 69826975031351)) (lf 1008889885857701912)))) (node (node (node (node (lf 4630585349) (lf 107214597963804) (lf 4630585349) (lf 4630585349)) (node (lf 4362543129) (lf 109955994992668) (lf 4362543129) (lf 4362543129)) (node (lf 1827019) (lf 17181138952) (lf 1827019) (lf 1827019)) (node (lf 7852466233) (lf 108857020432392) (lf 7852466233) (lf 7852466233))) (node (node (lf 118207768879251) (lf 918841537910636588) (lf 118207768879251) (lf 118207768879251)) (node (lf 139650863194294) (lf 100059182383134) (lf 139650863194294) (lf 139650863194294)) (node (lf 1990887) (lf 1098968479434702884) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 1098960780235767830) (lf 3350935) (lf 3350935))) (node (node (lf 12148056197) (lf 1135019269370642508) (lf 12148056197) (lf 12148056197)) (node (lf 99135754527527676485877828) (lf 8855301941074556616748) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080992019110461640) (lf 1130533261190987832) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506491) (lf 129749620490288) (lf 3506491) (lf 3506491))) (node (node (lf 16308953267) (lf 8264952076524132401176) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269854691476) (lf 9371846814931498893376) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 62129722695761) (lf 1130537662458789992) (lf 62129722695761) (lf 62129722695761)) (node (lf 3482023) (lf 1098987168514834502) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40133852209159) (lf 131948912074780) (lf 40133852209159) (lf 40133852209159)) (node (lf 94905178124558540946620442) (lf 864791188308672540) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843421) (lf 1044920335634071572) (lf 1843421) (lf 1843421)) (node (lf 14020088513050675216444) (lf 140751984590856) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3825410069) (lf 123158389325870) (lf 3825410069) (lf 3825410069)) (node (lf 1614019) (lf 1135006070465789982) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 1044926383417786406) (lf 7315693605) (lf 7315693605)) (node (lf 3277079) (lf 1107975676205858852) (lf 3277079) (lf 3277079))) (node (node (lf 15637880997) (lf 1144046257687216240) (lf 15637880997) (lf 15637880997)) (node (lf 12249052440094493458500) (lf 963870381587218478) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 110016824881924623630630956) (lf 1071964473856475204) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3211591) (lf 1108016358136594480) (lf 3211591) (lf 3211591))) (node (node (lf 93091568025198314593337364) (lf 9371810764144247308312) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 9298167929425630068808) (lf 135804250415303) (lf 135804250415303)) (node (lf 140753663541484) (lf 1130538762775740532) (lf 140753663541484) (lf 140753663541484)) (node (lf 3473789) (lf 1071984262045827152) (lf 3473789) (lf 3473789)))) (node (node (node (lf 5570224147) (lf 100066497314846) (lf 5570224147) (lf 5570224147)) (node (lf 9224227824150015983770) (lf 963880277192015900) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827031) (lf 891797948437413910) (lf 1827031) (lf 1827031)) (node (lf 14093884496544365527102) (lf 140747420860436) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 118759605084308) (lf 900819985864613942) (lf 118759605084308) (lf 118759605084308)) (node (lf 13758931077) (lf 1144019866924613662) (lf 13758931077) (lf 13758931077)) (node (lf 7449944167) (lf 138001863180336) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 9076861023945032040484) (lf 3162407) (lf 3162407))) (node (node (lf 90673421238059478307651620) (lf 83565970964504) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1958087) (lf 8264961099116549947444) (lf 1958087) (lf 1958087)) (node (lf 139104127393965) (lf 1071965573368102982) (lf 139104127393965) (lf 139104127393965)) (node (lf 3490135) (lf 8707836081472738623544) (lf 3490135) (lf 3490135))) (node (node (lf 1499191) (lf 8855446045267516456984) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 10402881584) (lf 5973401673) (lf 5973401673)) (node (lf 16980549861) (lf 1071939182068416520) (lf 16980549861) (lf 16980549861)) (node (lf 774708756306296856) (lf 8781713156148537688168) (lf 774708756306296856) (lf 774708756306296856)))) (node (node (node (lf 12147925139) (lf 131952334995486) (lf 12147925139) (lf 12147925139)) (node (lf 16980091061) (lf 1144037459110920220) (lf 16980091061) (lf 16980091061)) (node (lf 140752589668568) (lf 828752501791981604) (lf 140752589668568) (lf 140752589668568)) (node (lf 141304358772929) (lf 7305658333195195957270) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 6510092313) (lf 1135012670153392192) (lf 6510092313) (lf 6510092313)) (node (lf 48933703852103) (lf 1080987063388209182) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 135247849455643) (lf 16040911015) (lf 16040911015)) (node (lf 3244337) (lf 972878680487821360) (lf 3244337) (lf 3244337))) (node (node (lf 11142328850567662002218) (lf 8264916047727113371672) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 16443449555) (lf 8855301946572114755638) (lf 16443449555) (lf 16443449555)) (node (lf 13503584177088541573166) (lf 17181925456) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3195235) (lf 1044942872669454404) (lf 3195235) (lf 3195235))) (node (node (lf 135802505322663) (lf 138546786844700) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008925627905540248) (lf 108862053597192) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 140204310323383) (lf 130849266073608) (lf 140204310323383) (lf 140204310323383)) (lf 1134996726496591896))))))
set_option maxRecDepth 524288 in
private def p33599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13e40848201026d455600f801b22a9455e02480450162007c8aace5722a70e3c76450d5820602e40f290d50091453e7658ecd21de3b0c8a7813d1d59453e766914f1d95452e2da8ed8a1df00dc15c80cb0c32187c0248ed91dae3b5435a86b309ea1724391876d0e8e1b9c8a88ead21de08048a58e7ca1df0ae430590ef074e3b4c27482e8a2a30ae408184f102660ba40ef83a70c15453e01b80c9229d123e7658ecd006e3b5c8a4873d0f661aac247514f80921ad48a6c7230e8e43728a5c3ab05c9452615c84ed07520ba239fd05d0e7d44c689886e8a28f016c72b51458c12182c27d8346a2871db43735141883e0d5289fc66321de44f6252858ea27742c43c25139803e3b241938ecd05ea123e06480488917123c245913782ea04c289ac56706720b32899c2b709820b42898c7230e8e0b9a0dac1b500f144be30f8ed4a25b0fbc844512b8b921354257512989da0ebc17451278f16011c105c76d0d650826104824b041542660809098a23f040c88f512587820bca891c00d01454486081813121a6011a88fc4e5007204ca0eec11f010e07660ee824303b1447622f82ed079d446e21f845908f1446622d847ca22f118c2c4866aa22b10fc2b5c3f708f1159e2b584950acd444e3df86ef8f3e1bba888c14f02fd443e26c8126a21b0e0c217510b8b92179a884c43f08f1441e2568016a20b01840525103892612542c7500b82fe18bc80551018e461e32376d1010dd91a5e34b87849e3f117c217460d8c6618c434646098c12127c3064f1d9e3e3c842c98f1ca2031eec3e450ff821243f62818136a1f7110484d50f98826105c1b14481887e426a23fc481082611fa87bc7d10e4308fc3988720a1eb07cc879c7cb0e1f1eb438750f18bea17c44d850ef89f6198c30350ed8b121a32846c6070c0a08041e84f01a11a3c02875c10b002d43a617390c90091439e01b90caa13f3fec84f50e583ce04ca871c037003a432a870c6ab0d2f1a5c39e82e6a1bf0ddc2e750dd89e20b9e15c82e6a1b70ae401e82e8a1b3042427f84aea1af040c05a81ed0082435609990d3a0221aaa868c0450dab1b54867c7b50d591bfe3d286fea19b143c09890c7a0221e123aac76d0ea91bee3d986faa17b42f48638044a1970ae4173804521931cf4863c7b30d55431667e860f1a05430e3078d7ca1830c6c1808c00a17f12bc31a85cb085d42f615c81030dbe1cf409985f505d142ee193851ea173086410f8b78822f04048298116a16f0a1c15247ab8f7a189c351c6a30f5542d621a863aa1670adc16750b18f661cf2857c9ed01ea251a856c0f112bd044e0808112a157293c4fa80f3129d18f6316863c9c9f02f405a80c71c9d42a62b080530ac5429e1bf842e8c7718b431d50a598462f9c0578be2984702f405a8c22a14718b4137863ca14313cc28f509f846a022284ec2b7096e0c34167509b88b611e284cc1b10972008408a50978bc6194284ac63308c2180433750938bbe1764257465384e614f432044058c660a6c22e867f0cde13ec13d84430ca6149415a434788ba424a1a0c341080a0d1a802c4390a6a4012849c6330cfe424614d8670a11f1124329469b866e18dc231858b0ce2093429642b58c62194432985c9099e12ba159c2b504820aca34cc00b0d361a62799cffd0edd3ca61e690829e033ca478086191e6542368468eff0c2e3caa846c6210c2a3c22845c4b9022542261ba83d2a10f0efc1795085872610ba841c20120d542062e481fb0c1541fe0cb8204a0fb018405346738c6619ca38ac7950e2941ee15f81070062005a83cc375085d41de222842e8f231ecc3c8507589b200c417047398eda1ce2839c7b50da941ae2e4860a8dbb018c12f469f8d3e1b723b1c7950ec51b2e83586caa0e318cc09b84ff0a0619ca837c109026d019e03380a2a0db0184051506b8f8e1dba834c07d0106005a833c4450739419611a9038a0c704242828136a0c30dd41d1470984f60ac235dc7950d751aa63548708a0bf18c4329505d8f6a1cd23acc7c70eb1416e3dd86eca0b3400c3b8475f8ef21d7a82bc6a30eb941563af87790e21414e39c876d0db519b6319866ca0a31cd43da8786a09f18ac0f38622a09b1754137863ea09714942b150498f3216aa823c7070f5a1ef2822c4f50a3d410e26485e7093e147a3e2c4930c0d1ee635387c08f3b13ec30346a18f7214dc350879b0b5d1e663e287c70f311a96352879ca04309c48105041842a406a81fcffd0f6d40f63e4903ba00640b281cc279055540b6136902ca06f08d41554ff984623fe281ac23703e540ce085810d04bd40c605080d6a05f18c4140855f0ca9405e3169016a05b18b421e85d50c7d40ae142901a8d871eec3615029a03a0a92382c7bb0e09409e16182c5085d40960c981bea04714dc0b05021887a14dc320501f8c5a086c2ea82a50c7a40768018726a037064c0f95019845a037280bc43d0c7d405604280dea0271b4c808c7b30dbd403e3e882a50e5f1aa4397477d8d2e1df4248500ba016197a806c17f20171f3437bc79f0ded1bce3e386f2a013018400b500786ea0e7a802c5ab0c821e6c801c7bb0f7140063e386ca9fff1f3c368c7790da13ff63e387c49ff708bc7fcc27705553fde13e816e8d8f1f143e387248d4f1a9c3634335866a0d527fac52d04b210ba7f9c33706c5) (ReplayFast.packedGroup 6 0x4de09b8140a29f19ec8a6c45d08f904de8a68ecd026e00dc6f4514d800e06d61838de8826f06d409b8ed7000e37a417e914d1d911c5e3e38717047d45368a68ec2826f04dc767514d871a43ba0dace7d1d86001c6f482fd22aa02e476480410d5a1ed435c838f071a395c76a805b0369123627b848ca2970a6c33e82b0a2871724302513f898e14942d8856485cb0ae4172513985363fea1d2c03d22724582003c0071bd10e861d08415074944e68a686e8a26b0ba41d380a8a24b109420f83cea1df184c76a418d8262063437dc6fb0dbd43968a58ed2a19f1ecc35e45c7857e00ac2e344bb871e0e4425d8ec88f47040c3d150bd874e1822843c02720110e0e27b82c1210d0d3e27b82c1191a322400c801f00363b2472b84cb06460b841a7834b05e60e0c78f5087864a4492842c2b903da44a48b0877fa2861d12325c2c1098e00ac19185c786a20b82295c34f069610ba246c4cb0919002602386ad0f6a1cd400441cf858213d41929086800f3b3c0e780068977130476a448fa19201221e4c03705cd0e5e01b9148839f12c42448483039e0e5c1e48ecd0976123c76b84b1039e0e5c1e4877f1d99149e2318672891f120c25881cf072e0f247668489091e12ee756803521c9123e8b284b1039e0e5c1e48ecd0196012429586ad0f6a1cd408484b1039e0e5c27b82c1191a322428f83231d92007c2608ed50b9212bc293848f20c607fe0fe81ff04bd123e25884870c96179c13e9134879313dc19285c6872f120c765839709ea459c24743979d960f241cb848e8917120c87343c99d96073c1cb8ecd07923b2415f80370962122c022801906a244e4170448b890643821e4c037003e130402283c91da90e5e2419166839f12c424484831da212ec25e8ed51d92122c1c68ecd072e3b5c0e780350efe3ab20e7c1cf0d661db4373877f219e3ab23bfc13d0c323b0a1cbc4f7057e0c8c179838d1d9a117c28f8ed1191a32242e483cd078a39f401981cf0d6a1acc391876d0f2e1b9c3328ead0266077c30383971d69199615f810922560cdc842448b89063b2c01b848b09f213d47568ed7091e455485e448b806e3b4425e8ec909763b541c68ecd09161ad4391874722923b5c1e4c5c90791122e06480488793121c24186b50d661c8c3b687470dce0ba48a883a707560f2475643cb8f6a1dfc248409b817a395a003cecf000e0f2c3328ecd01363b5c2458ec3027a3ab4081803509de43960e786b30eda1b9c867c1310a423ad2645c103006a1e8e27790e489171994766809b0097186476b404980920004025409b8cca3b3427b84c701363ab401a81cf0d5a1ad435987b50e461db439a87970dce0e1476483230a3e16442d88ed31d6a13ac24581750af91236191851e813745943328ecd019612340008033009639f435683cd04021ed439a809a891b199476681cf0d5a1ed439a84f7098e3b642db848d0a3d199627b8325098e171a1e5cecf0796001a2e3c52b0a3d15fe0ab856487973b2c01b857f1d8604f4756810309e2171c8b0813103be191c8aa848f09ea3b642db913f0795191e27890e68b8f00dc15c86e90dbe1c8c3d987470d560ba4024804507c24554766457f806e43bc7669155008a1ad4391874722ba00dc8778ecd22aa011435687b50e6a13e48aa82b9098e14ac85d915a8a5716dc76c43c98c16080473e40079d9e3b448a791571d9a001c75680350792073a290c35f02ea3b4a1e4c6b30eda1b9c35687b50e6a0f24246c323070a3b221e4c4f707910f2e76981751d690f2601a8103070a3b24265851f1d6a3b642da8ed309d644da1cbc5910cae1624769852302ea15fa1c2c2b70011073e27b82c1191a322402480450176031400c801f1cfa395c764832309960b841798375072a0d2c1e5842e800f4594768800720c5026e27b82c105e6182c19185c91d92017476a405fa19e1cd202ec01f2265002600f82d0800f077c8ab8ecd0196042427b82c10c32187c76c8ed71daa08040fe81ff0992172473e84af00663ad402486ad0d6a1aac3da87230f661dfc39a87970d7a001c246800901320e9c8b482f3003e457a004c5c9191a322402d8e57072e00241e283c9085e14ac12f81cf0c8e179a004c5c90c0a199419b8385085d001e2908ed71daa172476c84f7191a32248b683a7078a0f2404d8099000e016c02f805d1cae0e5c21785291da600242cb8c8b0922171c3d187bb0f9215f42bd817708ae19728b6c6050cae198c769916b8b2e15ea8b4c4f705820e9c17982d122bf0c8c764515789ee0b0419282f307820efc73e8ed70066455c35686b50d661aac3da87230eda1ecc3bf87970dce1af48af8ead020613bc0f68132a2bf13dc160832505e60efc76b83c11cfa457c0f49164a2bf13dc160832505e60efc76b83c11cfa0e9c8af9165827a3b0a8afc0330172184c04c8ed51db2002400384c90a3e16442da8ed30a46139c2bd85eb0921453e7678ecb229e3b3c01b9155008a1acc3b686e722be077c8b08ead09f21ad439187470572459473e91291dae459c2748ed31db2198c2da82b90b1e129417283a70c09459e8aa90e684430a8c1105165806e455402286b30eda1b9c8af81df22c23ab409b8ed722c713b48735161820613c4099515f806e455402286b50e461d1c8ac915da1ba3ab28adc2d11d91456627c906e826f)) (q (ReplayFast.packedGroup 6 0x1da372c4fb0dc91e9608490708f3f18dc7fa478384e6408a3c0c2bf22551de601e90848eef040484546538c5a194a3b6c631212d101620283468ed7132c85d46438c5a190a088c10102210456080811481d3038c07442cb856e0b2a166c2b705990b4e15b82d28ecf084481540eb81ca03aa174c2b905d104c60818130825f040c097465b8c5e196a330c62f0cc11976317865c8cb318bc32c47658c5a4082398c62d209918fe316863e85d70ae417546418c5a190232fc62f0cbd0136398804c8e271cc438946c98e621b2238ec7790e391d463bc87768e471de43a846b58e461ad234ec76d0d391d163b687448e9f1e7c3a7474b8f3e1d2a3a4c7ad0e911c1e3d687068e371eec38d46958f761a523a6c7bb0e9910463e384108e171f1c38547538f4a1d4a005c7b3001512463c184908e3f1e0424844118eca104238ec76b08211c6e3b38410847f1c7c11f47198e3608fa35bc71d047d1a5638c823e809b1adc026400b8d2a002a34ec69d00153b5625285629da70fac88d4ed1807a45821cbc307072d3b3e083910e9d9b18d486f4ecb8c66445a764c03d21b93b0e318908e9d6b18cc848406b81ce01aa2e7c6350b9d19ae319866a8cdf18cc33746718c6619c2093c107024d14b631b852c8ca318c4328464f8c62193a326c6310c990bce16082f2834304340d046558c621952756c275202d0b8615f82e0879b14041e64e7d853a425272bc2bf20e937a6224902e991b094c126820499130dd41e74b79801a02922e3c4d10b8d1ba639186e88d7313ec35c47b5820605d42cd90cc8f2b431c287478d89c644c23b4c4e30d2d1d7689d850e8e7b0ccc1b147358a0607e483546e5a27a181235fc39522190b4615b82d08267040c099400380063ad235ec4e321c11ae633186048ccb031c02445218212080487e400789c60b9a001c5210006001c284866502891ace00d80c5008d199600183c70c2a3b5a290c003000e188476144bb820644da247c2b7096e0b42167c3b1013710443ae87ad0ed1025e25b84df0b36143a003c0071d99002600d80bd008d001e0018509029605140038e7d01a207dc00483c10151002600185090296001c73e81451bd23b2c01b80030612138c15c81f70012025c1d382e90e7a1ecc35580bd1cae011400f9152812f034405380610135002601b80030612138c15c81f701a2025c89a40079bd202d46f48033000614240a58145000e0bd400483211d920adc25b801f008e1ab435a87b50e461cd43c682cf0672123c1e38ed6891f000c1908ec9096e0bd4270850f0c1e16442d0859b1db23b547688ed3099e14943228560878f04240fc90fc8013001c17a8de90066000c284814b028a3b2c15c84e3012e44a41748ed7074e140c0fc8008826f1ad4880850e800f37a400185090296051400381df026e418c76543c5a2021ad21a7c5f3139504de01980030572138c184809722520ba476b83a70a06002683586091daa12d40048e570036011c35a87231db21e34331850f0b363b4a04bc0030612123a03bc5a10a1d0026001830905720e3c25d8ec9003e0022025c05f008d001e019804b1cae006c02d80071d960b0428282f3074e026435f87950d620102003c04b1cae016c00d803300060c240038047046a08b435686ab16f21ed43d986b90d7a025c07780768097034c0038ecb0a0a0b0417983bf1dae000c30783911da9001e019800305720c244d381f91dae123c89440039bd2012c01a81031d9e04dc27b82c1000e0bd46468c89000639f41e682f3069e0e0c76b845f078e3b3427783131d92132c3328e571d6a03141e291570261000e76781370006012c0f68ed71d5a3b3475a80bb006a040c1a783c500821acc3b686e721ca04c21e2c04b0a4204da001c137000e3b3c00184cb1d920c4c76683c5070639f236fc381085d0f160038ecf0006132c76483131d9a012c01a8103026e073c76b84ef21de04ca001c04b006a040c767813709ee0b0400382f5191a32241e28ed709de04cc36f87b30d5644bc76683131d92000c73e82f3069e117c1e386651cae031402040038096040c01a84ef02661b943ca86bf0dbe1ecc35583ad017602640018040a28f0d74217512f8096040c01a83c51dae13bc0998ecf026e0e0c73e90ef816a455436f87b30d56012c01a8040878b001c17a8ecf026e13dc0258035079a39f47568ecd062602ec764800705ea04dc76784f7079a39f40258103078a1afc3ca86e502664396275835f1da53ab609b81cf1d9d0f3616083cd05e50f16767813709ee0b0400382f5191a322417983a708be0f1404c8665228d012e7678ead027a012a332c02f05c20e540da404b82823b0c8728de91d9a012c766813705823b3c00383131d920bd46448c8d09ee0bcc22f83c50cca44ba872c00705ea3b3c09b84f71d86073c76b82c105e60eec22f8c8d19120d64217838921dd1e3e3da878e836b0ccc21741379d96001c09b90e5036a3b323c9c7a50f25439675a80071d9e37a401b82fd22aa3b241c78e5721ca137427c84f31d5a3b4c081817502621b7c3d986ab017a0102872ceb51bd23b3c00382f505fa3b24265813d1d5a13c4081851f071e395c8aa8037017a43928adc6fb0315439602086b30eda1b9c098817521c90636081818c826f04dc76547978afa1ba43918796a2af1b7c3d986ab0081) (ReplayFast.packedGroup 6 0x40fc31f51698c4e459635187caa0ab1c743e74fe7a1ee19827f0c5f70cb93f2e1488faf8be619727cac41d07353bd60c9871688b3116477a4f63846a0aca77ac3eb08f53b7e3af87ce9cff1c8c3e04e778f7a1a8c3154e47852e03ac32e808b1be317a41034dd181da298a6d7c29904560aba6d6cdad1b5e00f401d8dd09b5f36b46f880391bad36b60198035006e39fa35fc0c323061b54024404d809a391c6d78dad06c20d6c76f801f00363e5435f8e769dbf3b7c026835f1f5e391c7e5830320aa011276fc04d06be3ebc7238fcb060641547f086ad0d56417483990b11d920b9c77a8483027604f476f8f63003a466408981151fce055c0d88e77004e0e647ca90e3a34242ca865c06120f5415602690551c8d3f860268e471fc2415601b90549fc3013482a8e472196007c7ca801b1cee3f841c790e2a197391c7f0830909c6432a8b0c4e5006a41d40998193051a45760bf86f70d6d43be27284b90b4a143a82ac35f1f5d012e02591329fcb1e2c2874fdb874e077c8774f3b8e0606fa753c7170dd60582244c01b091136ae82a83b48f130bd41684699898606e4020857d8daa04522bdc4c522c9122618982d0890f1d6c1d84485a31a01121dec2991ff10e562718309003a0e4e25c8136866300740224177803e011a09bc137008901e61de83bb085d01361ca8fe11c8e013418d8fca80b301e408a404d9fca0e547f084df1c8e013476f84b900b23cec2cd850f0f16082c0244059872a3f840268edf09723f9426f817700b2082c3c5850f0b363cea0bbd15d1f5e391c01980351d4e3bd4063915f1ec501663c480451c8d0136014915d1f5e0b0408380171fb639dc3c48fe5072a3f8426f8e471b5e36b47e58f3b0b3202f4024820b0f1641c42878f95096a3f9c02680331d4e01a41c99146809b3f941ca8fe10b32137c7238e77017a0124105878b0a1e122424384850d5e1d4c35587910d5a01646d586990afa0dbc1b8857b02ee05cc19884690cba01343e84fdb8052041c3c4915d1f5e0b047f283951fc2137c723801700c23a9c019804504161e2c7e5859920e2143c7ca84b507323f9a3c4cfcb072a3f84723801d1dbe007c7ca801b1cee0e647f384b522ba3ebc7f284df0b32143c3c4875306de0dc419c8e57064211bc7ed515d9fca0e547f084df1c8e0b8c01b90e70032007c00d8f951cee3f2c2cc875d0e8212d48b4832ca1c70e648b0475d89be1d721cac3951f5e46247f283951f5e3cec87190231de9438e7f283951f5e13a4723813b21c63b7a843c01f21cd0e5679d8fe51c8e3f2c2ce8395006600d47538ef50706463c7ed831900921ab48b6905d1f2a468c7e58e4707063f6c18c81090582462c8438e76872b3f2c7238daf1b5a0e548ae8319061e3f6c7ca83bb070e451a1cacfe51e76391c1ca8e770036464402086ab202212ec77a86ad20ba3f2c2ce916d1f2a462c8d1c13b1dbd462e723801b098a0b428b6c6af0ea63f2c265836f067200ac8c543959f96391c6d78dad22da468c00e801f1dbe3e541918e571db20e541a58f1ea2db391c18c830f22da3f6a8d1cf3b1fca0b0472380450d561abc808875309763bd408480272346005c0308ea6a34b132c8c551a381163f9479d84bb1dea04247e5859d09ee0b04013906f002e04ec0ce813d040e0904126816f06de468619c8056a28f0d648a344bb89d612ea8cfc7530d5d46660d99198a33b132428f519b898a42ca865d0cb1c8d46662618114a32f065c1035195a1a604c28c9d18d008d464672380b1018a3a9c1c18fdaa31f391c09e83831ec6032c7ed518da1161ab28c5c32305c1462672383031f95461e2d283010a1d461614c8ffaa0a342cc828850ea307008c0d88114a3030e9c175517f810a401a8bec09f00d545868b08fdaa2f741cc3c3850e9e3f0dd478f5179887e0e7420e8478a2ef009426282d103621cec34f8114a2eb00f427884baa2e7164428f50dd86f201aa35dc4f321b901e636c86bb00f145c6262811322df414c168516d871e3e528b4c3911fcd459e3698114a2cb009416851618c363f9a8afc1f720c5457617a831b1db23f828aac70d03e51ace01a86b2a1bf1a4c34482a70ce5408e278803d02ea408a3a0c4e306020b9c3a090b10ea61e1486f515389fe41ba36fc38b0dbd420e2819082a2a308ac155514385320ab289dc6ef0d6d44de2d285991d7544d60cb81d2a2630e640ea419f833e3b32897c49d0ac144ae14d82b0a2530cec84e50bba1760dba890c4430c9907360e6839aa22f116c88a510fa1fa3aea3aec2e70b321d72886d0b11d91172e2e5860aa20301fc03550fd8b921ae2877c1330efe0ba23c9c7ad0dc612143c950df86de143c19c90dea1cb3adc1d68ebea1c3132c17050df89620b8286ec5b50a3d435e27a9142a19b0d9457850c7833a01aa39fc73f05d142ee3a98736a12f3214643842ea12b41741665091a0a241c2847d071096e008c846c78721174174168508587b60f944e1507589ca04c2838c4b70a1d3b762d2859d1db941363bf8ed0a047408c764502f89a20b8276dc5a50b463b6a815c6870565408e3a386e90261408621f9118a02f26e44b680ef12a940160ef80aa8f271e4c2be4ff58a0a0bca76cc4f705e53b5e01e91508f8f140c84647bb8066435a3dac03522411ece31690048f5b13943da40778966))) (q (q (ReplayFast.packedGroup 6 0x48d62278faea46708d4157523195461a0c33c8ae715d614e41b481850aea113c8d69048a44b002c54791b315a6416c912868315ce14e4551922f829e06140b0522d9ec6259a915c4470ca148968d98ad3056608d44b392250886489c5725225a3662b4c912922995ca46cc56982b3046a259c913c0fb13e94896361827b0d0a27d421d80e9056608d44b380730eda2ad290ec53d0872190a90cc4390ca546d61998354a36746d48d95217845a050290ac23d02b206f28dac43f236946fe11980dea36b470415090aa8e3f1a0488c4237821e0512005c00b054208dc85546a9837e189c35487b08d3b1a7438f4237a38a002c11b91b395ca03f44fa50378bf617fc2a2c5510a8a12ba6fac4532369002e11b921515d62b4c13c89f523662b9407d896722a22b14148844f086e17cc32e87c92006002c573823510d70acc155868304962ba439892171d59002e11b91b315ca48545758ad304f227d407d896722a22b14227815724322ba481b824b049a2a8c11a82b30016479455a400b852217cc32e87cb0d461c3c3e4862f01c621b4435826d03260854005869503e2175c2e98153025a05c41e58df50d5a012281bc23715a627d48d9903715c9454614c9150a36708dc90a8aeb13ea2b4c13c91b315d21a148df844315ce19442e8921d158a0a64158521d954615d48d6862f10da21ac0ab85f30cb61f243e5870f0d46002c55a8071845e0aca005c70501c609b40c982150d2a06f40df81f10c4a054401080710256142c00586d3022546ce11b8ad313ea10f413a921515d609e490e82ab20562a8c8d6829915ce15d456285f30cb61f24801864100a646ca90ec23715a64874911c2291589487611b820f15a627d490a8aeb243a259c90f9221845e2ad290fc43d2355487690c8ae724371a1c5b1521984f208d41558aa3235a092c14c8575158a17cc32d87c920063ab481692178ba2471c55a5215846e2b4c13c9215231e2b9290ac23715a60a6c4fa903784f203ec81b8966a42746147e58ac4a42308a4155520f88e21d443d7520d8aea1eca905c1190332074a904c44f1f95481e14091bea40b110423c5203809e005a900c4f90a3d47fe2ba865ea3fb04640a051fba00203aa814d0290c7d47e622b8fcaa3ef14d48fac2a5203a190273fce7f067947ce3cc85a688f7117433b847aa3e3064c8e9c26f23a547be1478455012617d407581f30e1e1b3a8dfc443237d47b622b8faea3d7110c8e04237846e2cf421f8237167a470485551bf8d0246fa8dac5f10cb92cf68da8a4f01ee298211bc279046e2cf48f4c29b206d477e072862d086a09bc8eec7170f6e1cc259ecb3d046e47748e28bc0a3bb03c453351d3837e1c1c3de863e967b09e48ee8b3d23a60aac14c824d0496164432b82b30d12115c14b91d50be619743e5870f23ca476410a819323be07c48f3c509025205228f2c11923c2478e322816ea3bf09e459e91dd05560a648ea8457052e17cc32e87cb0d461c3c12582370c5218941eb85d123c2477c8ec51e1823207528efc19303e6022c06e51dd846a08da8e9c23723a63d8a8eccb6501e228c28e9cb3d23ba2cf411b91d3045608c48ea91d723b1477634191db977a03c453151d3a3a647665df80f114c9474e8e9827905560a648ea91d788ae3f2c3e4900323ae29848168b64a3af03c421a8731146147565c280f11481474e13c82ab049647328e8cead239f02142e881d6a39b02148e4c11903a52d8e1fc847e967b08dc7b18237046a2cf25a4ca6317862e1c5b3903d1f952cf6343868508ae09e459e8a6317860aac1258299170e3f2c3e490031d5a40b42e891c716cd2cf622b829716c6197c32e85750bd217c42f9845b16922cf45ddc0a107e60f4c20a909a97133fe4042824b03ad2d8e3e786d10d0a115c14b827916c60aac14c8b8901d6024c7698bba96c71f2480182790556092c8e4805316c5472e1f9909aa39310e429a87310c7619042e882751462471e04281d696c7400c3618a5d1d5a40b413a843d01d217445b1806d03ad471621f91c187f2426a4c5c57520910d3e22d847a846f08dc8de8237069e271c13c918f13960a5c22b894f131640824e0c17103e1262e13c918f1396262c34289c904ea10f432f87c92006190429a80531381262e2ba898a869f08dc1a791bca37f155482f434f84f21a1c1588299134e452c21f8459069e02a430489c301263aa28dec9c501e2253a8ddc7c1236f1d442384237815a03b407a91b7215608dc53091bb0d0e0ac414c902b08ae0a5c520808d237a1c4436880eaa37b083c1178a310be6406a11bc053046d40d67698a5e846f29748de8a6114c646fc22b82970cbe1f243e587cf20061c3c368823705660aac342829914ca290421c8535011a08642f990350c8108de14b820f23821a1453284390a6a1cc43208a31046e4614520808d238717cc0f951c188ae0a5c15882991482023407551bf8aea287a8deca612377463c5335049a092197a8dcc687223146de13c90aba15646dc07c80ef12cd46de4d980ed15a546d607880ef173946ce573853515c146c629b8765235f444c0af4fe78c5e17dc0c98fe6a35b0a5414b8aa2a357064c13785d50e6201cc8d4d047037d469e3e490030e61468e0ed91a184a605ba8c8c2ab049a05ba8c7c29b0cfe0ac28c5c5f31fdd462629e8a80a2db) (ReplayFast.packedGroup 6 0x2d462a98354969f18048de4a418886117433b847c8e3f110c38f46f98baa14f490e901f0f6e1ef438b87072429002e00581650df22ed45204b49832647ba591c70b0e05298e221913c94bf10d43984a41846a2904592902b1645290611a8a5f14c62d2457082b30cfa290413b91d8948308d48a882ab04960a0c8ec8a41229a475407884570be62efc32e8b4d8f92400c8e84a4194c246e4532914d1482114421a8fcb0f92400c8e7863e9693476c531c23520562d9c11a922294bf08d40d18a5f1ec61a1c33f8685178a2f0c22b8a63169240b414c91510f6e090c8008ffd1c8d297e5c28a5f046a2d345a88b4f05060aaa5a8d21b17892d3e11a8ae1229645445e38b51177a2e2a5a6c297170a297c228826b01ca2d3c5a6814f22a2270c5c34b4f846a2b848a88b4e977b053c0c991de969f0a5c228826b01ca475491a89c30f921f2c0a787050e1e1a8c9128b4e94bf03c422881a3046a090c120827b14c629947b184350cfa453414b91d70e6247543db8ffd0cba17a42f88a5e970b068c11a80e5177a2b841598bbf0cfa2f0414b8457170a090c1208a6123ae40b48ea87b71ffa19742f485f1040e02845dc4b8584d645445a58b85029e270a914c27b20bd2ba622b82970bee2ba25dac6f902ca002c8e28bb4a44f09dc11882aea4470fe480a5221830a053c29c8160a3cf15d48d94a5f94be46f60508206a3670a5c22b865e976b2ed4591827b04c2479c5df8537237a1efc37782612365479e0788a65237a1efc3778537236748bc8d94bb5964608d48f385390a6e14bc9118bb524422efa911d1e70a7214dc29780f114ba2994910c4490caa0ccc1aa8399071a037a8f3c2352446298422891b3052606140a792210aea197c3e686f70d4a05f48f385a8a44703c413891b32446486c5e052238526115c2ba865f0f92416c9175221a29a486e14d82aaa4270a6c33c82aea37b14dc3208765086a29828dcc27304e229928d9cb4b01e2287a8d6c36920912c8e59180f11415453653380f1178144f6342905ea06b127c89e49cb85320aaa4e4c4390c81271e0a78ea6938718bc2f9819321ee19724c5c159037525e60c2898a8df3271c0b2800b0df2272c14b8457206a25e44a7923713921d943db8ffd0cba17c476989c2a06b1be40768a0b206a48dc532503581da115c37c82730a6e40d43e487cb2006415c32084031da6297c04783e10be20ed281ac457052e1be432e85f12069272e0b286f9139603b45758a669ba309dc15749cb93962bae33f9020938f05945758dd1138d2bae0b286f9087e05948dc86f895d3024c3308ae39ffe03aa562c67f22992ad614c921090d71c5c375815e8df346f407680f514c11aa614780e50d6e1bdc0bd41e18e1e1c620e1c6d10df105968d98ad302ca2b9c0e1820f03c2488c4b341e18386083c0b28ae723662b4c91081c302ca2b9c0f08ae923662b4c21a820f056619f4575844f0d522ad413b92130f92400c43546a9841e1cc410a87b7158a3ff414c9151048648b48d6865c83870594573800b151e078457482730c5a46cc56986a912ce486c5728435046a489c33e8aeb089e48a43db87bd0f823ff438386a71f962b1414c8ff9156a27d42ea9239037a070c11d806d0cba037c2f883ef15c548e607191ad247248c60d580e8a45b17a42f8820701422b8a914c16515ce46cc56981e115d21aa44b3921b15ca08d421a8731156a09dc435c86b13e9489e8d98ad30d5248b2823d0470379486e90d89668d53059457391b315a61aa4911d227244340ac5725025a43a1ee63dc80e88d5346cc569922323662b4c0b28ae7204a002c54781e115d209cc9189221245217540c986a8a46317a42fa85f315c62bac230829b0cfa19ba812c3e507c22b94571868708b310fc22c416580162a3c0f08ae923662b4c0b29221041e14dc13985d50c7a1ef438382350452259c5629025245301cc4fa4aa38686101c238416583c22ba40058a8f23662b4c0b282ab05320a6c5628aeb15461f24801876513e92a8e2f98aa282cb0594575800b151e078457489f50eca1edc3798ffd0482090c9148ac5246208142f48aa3954646b491dc5750cb548c60948aa3235a053c0c29230a4731c5c0a78aa2a453059457591b315a6002c54781e115d227d43b287bd0d461c1c3db870b04ee2ad4139922583260a442ea82150be606f431281f1021e1424094814282cb002c547922502c9335603683d701bd149e0c98215037905968d98ad313ea0acc33f8ae500162a3c0f08ae90eca1efc377853704e6149c284814b021e0592293c1e115d246cc5698277156a17540058a8f13ea1d943df86a50f7a1a8c12085370b5216bc2b6846f0c4617a429341e180162a3c0f0827113e92b8634182b283c346cc569827b00162a3c57086850d0619e45728ae715d6489c4b38cd5156a27d40718231244a18bc155918505062b145519235029e15d43e487cd0d2a1bdc0be812903c205040a48f0502421aea66ad1b315a62b843428ae5244e259c33c8aeb0d062b9c13d800b151e08d4912862f055645441418ac5154648d40c98215029e1f2466a8694a44b06145514ae1a4522b84224911895c346cc570922515ca2b4c91bc6852467110c88c52318aea05f2912c9f5244a1f240058a8f23662b4c13d80fb12ce2a8c9188daf158a0a34919829b15d6)) (q (ReplayFast.packedGroup 6 0xf141608c0f01ce33c46a1833906a208dc84b80450d5a417484e8c81020e005a84bc0e7006a005c0838c76846f0f141608cf1046d350e1e282c119e2303c5c2c05702da05123c9c3c50582303c00c801f003a006c678879306a2171c02b832102da323c93f8c268f27320461984d302da049c0e48148878b303c3c98b85078a006400f801d00364a7402b816d1902309c2e3838f0659123e952805702da000a1e2c3c5229a353a1e2c48f078a1ab40228049006e00d40198cb318be454c0fb80c71a1d0f16839925b181e10b4211841b08520d442e38057065a0e340ab816d0eee425c64f803709c612d402283c5230d123e6078525009e014424743958b4a0e52247c029004e00ac24786ad008a012401b8035006602b46958c37190a32cc62f84b70d7e448c687448f981e41cc2478c3324ae32042c884b9022a15940dc84cf1a85123e82e848e970b303c670803725460114356905d20e62e1492e80570056490491f525d86720d44672909d19b92e16607815702da1ddc63d47938f2604249438b85229a357c92e80e71a564aa615f802b002d4a9e0ab8056a54b0d446974b858212303c07380010032007c00e801b254a166c94f8017057e495c619816d170a350c25a875d1a5d4a7e2168423083610a484b929f1a554a9669f929f19354a1e607928725470064951529b99c2042487380e70032007c00b82bf19b91e4e607929b09ca1e4c67092a121ce4a8e00f801d19ba31ec94fc35102da015a3c9d29b09ca1e4c6af929f25430064873529f8f26357c6078d770b4a0e5464d816d00ae4a76005835106551e4e272803502ea166c3c984baa537303c6548cb3198e00dc2cd839518ee134c0b680290292049c0e58ccb196e12d43ae5299865a002a2e7c5cf252e0ad22e7c423049e095421485cf0c8a19ba94bc5250cc616cc2c75287a50e33846768cf709be439a949ccbf198e025c65752918c8a307a93fc3990c36327a843d0871add036605080d8a1a3434493ad27501de03dc41d5275904e03c447e50d190d2202c07e887ca10f49d46ab4da581ce49fa6cac0e7094e12a400b4d8585ea01126b9c2f5210d303e6078d7280b3130c0dc80588f7713bc3dd4d5b862a002a69dd0130225347617e800a99e3039c661c109002d325e013805698d313140128c43a1a2044a607ccf12526325c216825901ce091c20d816f252e303c00e8d1d1886015c00b83550212330c69d929106be31a49448da49a7700d49498c97003a002c0228323041636543c590ee988734749498c97181e00ac0138d3b18860c3c26280bd00160124356820b20ba1e2c2448d85064a36541af80971b4934769498c9704b2091c0b78c0f252e039c6ad830300164a646618109002e00ac0138d3b0656310c26286bf027a347294cd293192e303c00e83030c8d4a5e20d8011178a015a949c0e7020e00a49498cc3252e41ec00b8d3b0582356c607801f0c8d4a5e014810701ce41ec94b8016a5274a4c6075297858234ec17b8d5aa5274a4c073830f20f634ea94ac0b900914a4e01480e720f6041c00b82c1001604ec195529186060c6c18c8d5b1b2a0e0c6c24393863613941c9528f81e22b52946c4b30a1d495692f92551a5d4a2e21e82750c8131be04985f718dd4a2605a9156a50f33b41848ce08fcf1f9c0768864a50b1bbc395418b8dfa062a941c59722b705d48ad84baa50320540788856a4ff126424d8016a4fb0c041868d2aa4f70b041b1527989be423a93bc2e306c549d617b8d368ff31fe441d80ed10f949ce427880d01da1f7a938c2fb001549be1719250a4db08cc0a050a1898e16c48504d69a4da34cc1878d68a4db0c4c18c8d2ea4d732dc1878caea2af00d48ab84baa4d335dc1878d3ea4cf2c7450480f115194996123824f0555498e27490e6a37b46f436d402d805a2e12930cbff05f62fea92fd25f062a0c6c697525f98060c345fd525d812e12dc846457f867215fa92dc32b001549669218c5aa4af34ac1ca8c80a4ab47448384395806e0e52929c0bd00914946216842306c5493e01e87aca49b00d4022524b806e0ba2924c52521b1491e3eb87dd01de1faa922c107021205120e6c0e7083610a40e68088a487039c1e080a4a48312dc25c8cdd006231ea67dc6ad20e6417400c82d119ba00c467d8c7aa47f0b4466e510781ce12ac8834cfb822a0e3c1c68c2d037233ea91ec0370196011a91cc87901de23e291ac2f7001548b624e8568a44b1a7c2485095808a42543565223898e16c428f521b8632002a8efc6d50081476e1878ce4a3b300cc0588040a3af106c214839ca17742ec8594137806e1684259830909c604da8ead0b300bf017c02246fda0e61bf2891c1f7224547461e28044a39f00d425d46fb82ea13ac01a818b0df604c28dec73905a546e628e832aa1a7434c022517b864605128a6c4e321cd44f68bd87768edb111c13f876c8a9f021411980da8a87150c2a784aea1571344267839a8a5314a4217502b889e18bc07184370e352f1e1ba83ed07392e160e88b84978b0afc1618354978715342a084ae9783176c2f084ae977f113c2288ade977b3dfc71782fd1f31059617b830f1c09002e0b2800b21552ed68698132970f0a5c5714b3d8722426a0b2c00b02ca471459e4b6784ca060c5b34b8589ae049a329c4332376194a5b3c14f02c1) (q (ReplayFast.packedGroup 6 0x91c12782c7098a0e4c019801718be04f41558d0f00160a8c06386bf06521fac0678c36839b029402f8055181e32cc01a81cd021e05b494f8057003e0ce484a41cd80be029465980350132015460780e1098e321400e80450d56404425d8d5f0a4a13cc1c98d2b0b8e0afc88384af1a9e03842118327222a07346a9405f813201540708c0f01ce108c20d82c119e2192c00b81070916017c697800b064a1224699405f858233c40738017020e017c00f80450d56404425d835f0789017e02f8cae8917041c211841b006a00cc65b8c51070632ec244c479039b032423787f5106e21e40a080ef046a23e202fcc7700be073463443c599360e4c69f405f98ee32bc00e805f2335029660780e1014a006c00e801f078a000c6408c270b8e0c9c6478399193e00dc07380c908de012435586b121621d8c8a483e91946187c1d383ab18fe31340fd80aa878b303c0708055014a006c00f803705c6131c073824f020e05b4093813b027e015c1a88c33195e342c27890d518b63fec00b800b018e0ca40679246814b49bc60780e1098e14942d890a900aa303c07085b109e6029401b80450d5a41cc82e9107098e191c873848309da29041e2805706720d448598d47252e352a1e2cc0f0a4a091c127815702da044c63b8ca321b2454c94b81f9055a4342052cc0f0a4a163a04cc3c50132338405280e109120c9c66e801f091e13d424545cfa166414c089448f81c21224247832719ba007c02a809919c2029401b9107008a1aac80890b11dae32a404c8c0f19c202942e78cf709d24a6a2e7d2971a09123e04c8ce1014a1224070832719ba007c245d1631a01122604c8329181e015404c8ce1014a00dc951835100ae055c0b68c7b008a1ab4839848b02250f1604c8ce1001602961818ce481330b0402a8cf1195200d40708c0f01ce005c951864b020e337463d84c523b6026467483c5014a315405d80470d5a4174839919b0226073619c92a6814b041c0a0841b08520294066839c814b039c20d80a5039a2f1a1e2c0e1181e192c66e91db00150266654824f04aa073c1c183251a02083462a81ed11b90156015805519ba476c0138055185a00a463d802b19ba038404c813d22ee335a04cc055013233840158cdd005231ec2628027185a00640708ca9006a0114356800b20ba0c942448ce88133303c07083c524dd015604c805524a108de07e80f712850316078894c80ab303c07080c509f20152062c0c50132303c07083c5005632bc65982fd0032498c66340c58132303c07080c5046e0f162798054846f006401a80450d56404485884bb1d92357a062c02b018a0bf41878d4e818b34ac1818d2e8133009c015801901c2303c27b8099018a0e0c1929223001649a46119156818b00d427b8029004e00ac00c8c0f1ad2031411b8c27008a31a435686ab02ae4174808919b09760ce489f8c44846f00ac6b480350052006460780450d5a1aac82e9011097608dc24490b3191e362419c8c6902ae44fa11bc029181e131464d8055801e00442638247083614942d884af0b1e173c2b080550ac5031661980c522ae0d7c69f409981c2026411b83c4890b009c8eb43c7898a460a1e2c429083600ac013839c846f0c9400540998056026493580e10052009c0158019061e35a461d8003070604f42628c611a26476436a91828133009c0158c33195e0264062c0c5078a34ca04cc02b004e30cc07082f5003235a476c83a7039e0e0c6a38c5b0066476402d86ab219e026409e81e91a15038660780e105ea171c92f8236878b02b40589258846f038460782f50b8e34dc1878d6e81c303841e38cbf090a355c11b84f1254108de07083c7197e00d467682371a6e007c60783c5008a324c35684d302da049c82e8149039644cc6ce4485878e038465f8ced006a08dc69b801f008a1aac80884bb06be36621e3c0e119da08dc69b8485058233c40138029187e324c26286bf078e34640198c65224602b406880491b021ab482e8488878f038467682371a6e12141608cf10052324c26283c6890b08dc92d43c7803e12121e2c2371a6e0e4e262801f008a31a4356815720ba438a11bcc0f01ce0afc01583510b8e015c0ab816d192608dc6618cbe846f007401a80450d5a1aac8399011022612ec2618d991b3a0e341af832c81c3303c07082370032007c00e848e846f0f141af83c5046e0b041c98cf10056009c0148cdd1a7e166c5ef439381c208dc073839320f6000c6bb8ce5196e12e41e343938726337211bc3c506be08dc16380e1072633921e3c0350f590e4e6bb84df0b3632dc01a9254846f0f141608cf1004e038461d84b7231a494a070c3c50f2608dc0158027005203841c985a506be2f7c25b908d012e41c464d8c4509c21afc6dc83c71a412f7e6408c33097234fc26f850f0f0e1e2c839820b213201248ec8d0b015a448c62d4393846e49040158027185a002c05e832f19f60122070c237004e1e4c1e280e1008a012401a8033015a30a46289243018a32ea070c237005200ac0078793078a082c3c58d43072600d4070439384161e2c356905d0582303c6548caf2526169429284fd226641c466584e1099e333c2e484ae81c312e43569073022a1ddc135820b0f161aac80880e121de0e4c83a8bdf0b32053c8b04d43990231ec63b84b70b4a139428742378f26) (ReplayFast.packedGroup 6 0x41e28a6c51d0b8145261ba83a3073e0fb42e3513f9dbe0ec2899c37b085d448e2f48622a20f041c08681d4a1df40fc6ce4d0184e6058488986428d3b111c2a9865482fb0a54379817c825b0204680412b825a04ac34e4d3f851a3ff43858d3f0e2d425614d9094997f0a3465f50e7828245640a550e3853619f4913500d8aea0a548068be6a1ab0a542ba817ea19f0ccc62a50a18a1a16ba84ec29b0cfa0ab284cc293052a2c0a84bc4cf099216e284ac67d19d942361f780aa9d9f13cc76741c784a6071c0b7508b8be6189a0e2c28d1a8505a613e81c502d1421e27f858ea10b118c338866f0b16308a83ac6830ed9414e2f4912ca093151481bcc61095d40d634482b2a03f17c45c7500585f6387a0b4c16904bd3f863db8ffd0da93b5e28984ae9d9f13d43394ec985da3b0e22f836298a3117c6284de989ea181a690c56d1a4136e63e7873e9b3b0a546fa4d9982aa31826cac4fb206a181a6c4c1250abd360604681f29aef117c14e86011aa535a60cc806103a5357e134863e9aaf18043394d538b1219ca6a7c40b0cb9352e13382651421351e22386549a8717cc91d4d3f9976196a69bc24b0e6534ae11380d898a331441e84d218bd219ca68cc3370b1614b2687c2ed0651342e11381970e65341632a85d10c49340608f81d8999f111c13f8cce984f178c613457182a615c40bf4cfb8bc637a2678c29d19db16246614ce98102074a670c5531d85337633a876c99af09fc2a98449199f178c32a4ccb821a317a0f5c63702aa097a0bec1eb02f9331e29b814f02bd330e2318670997f064438b4cbb847a05e40f84cb787ea0372659c3d701b932be091808103b132a610b8a46994714746034c9f888a30a264dc28705122aa2649c08503b1323e292816e990b13fc08484af02aa097c0138d949903085c5654c7f93ae024c4b64c7780f6005a634c9ab171e023c565492d8d4a1caa494c929125a12ba596c5371659319621c843d14d5318619b852c98bf066400b4c238bfe308a62dc37307693156222835498a310941b14c4d85aa0caa622c5010c1530ee1438c3a987f1624231829d206e19ca61dc285168130de24b84930c1530ce12f903302aa12ba616c2c324f530a616a8354984f0b541fd83a0984717ec2574c1f8dde2d9a60dc27d0232468a60bc42506a9272629a89c8982704840a545838b06161c2574c078232052a4bcc29512f12ffe13a91b08d33008434c42d185f60b425fbc4e525192fce183923c97df09ac90a475d86021d725f5c4e3230d2f9e14a91fe878f130c1e343938726421a5a7c29d169d2f8e13e91e08d670c743594bdf804a45c25dcc3e321091cfe22b873e8dab0a4436a46bf88b61afa5c2c27b24250176189805c94c709cc90e447b888611ea47cc3c321051eb6134901e869b134c1a6479584f6298a3c9c0311d9d1cfe14b865c8e6709fc04285e303ad1b562298fe08d7f110423b41eb9ffa197c32d840b03d61c5a34fc24d048205ba325c187216d173e34187088aff0a2c2ba8187209115ee1298243023205ba2afc27d23420752247c55f1d850d36014816d024d0d261a4834d085d0b4600f84b72326138c00f84b707c21cfc168448b888a0ccc78f448987ce0f941f08bb8890b0efc30443c78372045212ac025211504c63ca813080bf03bc5d0405580be015460384230836300c23c846f04aa2fec185800b06520cbc16083c719e204ec09e802717d62fdc8bb8be2878f0b04603846f01ce121400b883710f203b407787f5020e23e41e2c2350281095607382bf005641ec00b8109106e21e40a080ef01da23e411a87f4839b13140e6412f80a61582070c30d0015017e02a80e105ea017c1908bfb064a302c160812f19e2009c5f18bf31806169412a9279182509561af805e825f0c845fd8325181612dc5f98c030b4a0bd45f784e520e21e14808835f17de139417a8bf301ce304c3d68175007204bc176900517cd038602f805501c2302c1c184f7181e131c5f9824f04aa0d7c0e78c1322e60f1409e820720c50f1660d84e717ce093c12a8bef041a00e40ba81ed031a2a7c0778a1a81c3002c60785c724bd017e02a8c0f01c2017c2e3926100150e4e93e8d4f05f634ba02fc05f00aa302a0e6c0250b9d038602f8c0f0656038401583511709038608480e725520caa02fcc0f085a108c02f85b106c5017e02a80e1064e2fec5ff8bf305ea303c26381cd17de017c2928393027e2fac012910d0da61ccc04c857f23350e4e607852500aa0c9c5fd8bf305ea039c123824f17ee0f141c981070052005c15582a310d2209c93a80ed07fa491a1e2c4c7028205b49488562839b0154070832717f60bd42168423027604f40e6839306c6172460f83ed0d710e4e5fb8beb004a131460b916f2331073609e8055064e2fec09d8beb05ea2fdc0e6857b0e761a7c1e3839117c507365fb8c1b0c26305a070cc0f2142494204cc025098a044a02fcbff1806304c5fd8bef05ee408a02acc0f01c2017c17a90a124a20b0402a8cf100be0bd460785c7013200d4935409980be0bd460785c70582015467880e109ee026426380e706be49ac934801702ea13ac42988110a3e1644077818c814b02d4630405f885a108c02f836300be029460780e1039a04ec64284f90212026402a84c70a4a0e4c69582bf220e12ba1c9c10901ce))))) (q (q (q (ReplayFast.packedGroup 6 0x16f42978055085e0ddc9228542825b19d497c82d908c61624616932104660fbc981838906c63fcc212811f002e440402b827d1ad1047e1199303023e04b40a585e50bba3b5a1c4d3071db2052216cc4630b1230b4319851d0b7a14bc02a838906560b641c6838f05b609f408c8c5e871314bc02a84630c660d641c4930d00ae046498092fea61b047c0ee8145044a418a97cd31f2642118c2c48c2d0466021497c83631fe6109420b930d073e0e740a585e50bba144c98d52f984664c0c0429307259a4be400b8ed922fb0de48be53218cfa031298fc4630b1230b428e832f065a16f416d80570a5e015408c930120c645ea981c10726050b667f982d906554c7672b81d8a5f3051497c8148a6370b8400784aea63347fc02b531780a2005a880c19922014c5624d84a90ad145f60cc917ca45b124c9164c5f82d6076c1258c5ea5e34bc407880f707b6294a978d2f101fa0f6c4fc530d9cae4c3297cc1c925f14c4e2f281d4a62310d421b843314dd3b362ee8ecca61f092c766530d873a07441cd50a780fe005a16cc2d90ad10e261c490a6a60309f49804c3384fa30ca985c86501e2208a984c0f701fa201a63bc02718ed4c1e97e9062a60b4b349368056a60704240a0528f889a2a4a8d1cf971f660c247164237846e4a3c528423781ee03f44fb40ff84fa468a062c0ff018a03fc4b280fb13e503fe07f8236818b03d406253018c660a748198c3ea5ff418c0a252fd8b12118c6bb829d05e617fc33952fba0ba0e1297cce5703960e825d1c43508662e8a62fd03318be097a936c11924d94bde1f1800aa5eb11443294285850a07c2979c40908161c5a978c3db15ad4bbe28485bca5db113432952eb889a0ec26b4c1191ad14ba613686c301d14b9e22a809301d542861b390a0a01f0a2c8078df4a2c34584917469b888e118c34d864d20be424c120858d0ce14b96145828916054b7e3e481c4a5bb08ac159525b952a03b44bf521f888e424c3285161a4b61baa8aed15d041e0aca8aecf6325c23d8c8b08463053619bc75a856d24ae1c2496e915d14fa03b44f0515da5ba17a497192cb225609e48ae8b41144a487c4c7515d8c5a0a4c8ae8955148e28446c0819325721c328aec0ed25be45744bf52e394f62bfc07689dea2bb06140a7826d01ca0a340c9862d22b94586159823522c24b8655d899f25b703b451b51618566083c114823522c14a7e5f3903f139145868b0929d93c649be58180ed14fd4586965929d04f60ac4141929f08ae4b7c0c9916112aa277c4c7826d0be615d40e289c30f961c3c0f8817124dd4586076916125b54a7e4fd8aff12da2b2c554826d0be6071491580b2a53b4b7496f92e112aa4a7494f52e1a57603b48b08a7d0e7e09bc2ea80b2a5bf291c07689aaa5bb27ec4b68acb243e2c02909c5d524254b6e39f90f31b014b6681f864098ff064c95c4c6998fe31a26e8c29b1ba14b5e286800aa5ab135c2f352d389a6049a8cdc793024e134c1aa4c7fa33631fa968c29b24f54b3e1208650a59b08cc08f8140a597038c07289faa5934a7490c52c78362000a962d01d216d45968b28628a4ab185c2d44fe7829e3f9a89dc09324a937461178dd08d8b038c362913b01d14ade29b92b6a587098c0df4d4f8a6e1eb269fcffd0c5e353c69f52c184d2190295ac33b176d49e67fe927908163f2a8d4d1a9256942fe28090bea57f094424552bd8e1e17cc6c052bb851e0a5c5cc52b9829e09ac34a52b78baa18f26c0c1930426360295ac26f0c854ace269814aa563084c0df41ada0b61a540d6815ea55f412c2929286a3632cb45e68b370a722f5a596d1b10a6a2cb28d8d1b11669123e140848ea5230dd494852ad87f6037a955c28104bd4aa628c8ed6a54f0a7423192a10b1619ca952c5490ab6308a951c21303e50cf65ef833c86971114217834b07453bd61468ef4a543118c2578c230b1a19ca94fd02d13c14a7681f91f8a4bb4a7492e8b60a53b086c10a8b7ca537064c0de501f8be6407a94bc44720bd49662aa868324b149e60c99278a5270bb4196529187de0e7a946c26f1391046e08d814a8287041c0848142a4d717cc93552878926163a93fc09124a9484613c9210a4fb0674103527b84f20ac293cc62f0be634fa937cf4124d736547a352699ffa37d26abc45517a517262e486068baf0a746ab45d38ba6175c248526189ee12ba920c5d12481497e1218206a4bb085c5af525b9ffa2f9a89dc1b1034e44ec0ae46c584d61b12915c5d1245549662239228835706ac0ae41a186f20ddc0d0525784520aca7f3c28d0aea114c7f346c58d821b1438b86ef047a06940ae5255852217dc87a86d4a4a7118c05086012259494604e90dca48f1edc8165241821e06f291fd02d247b40fc6fa523b8142117c89640b383261f243e587050e1e1a8c0df81f30166189a911c10f0a5e05ba90ec43d234e47e290ac4c90bcd484e21e91d2a3ff00a401381d2a3c3478480f8b98a3c317cc2fa8bd2a3b702ac06a51d984ca057a376c6ed02c53dae3048f6a99d3047c67451d78a220bbc19551b18a7a2f2a8d0c2c70689466e048808d15ed464e252849d0c1546361f68375230f0b5483347b18e261ec28c1c5030c1545de19b8f1ea2e7444c31e517188c219ca8b7d11302c5458e1ba83ed088a0b541cd5161948e17cc53f5079888a) (ReplayFast.packedGroup 6 0xb049a88d1b099a49829a8c5090291316601a91d082ef0c540bb41e9871e31020f2c25704a2080c2108427029237a40f284dd0a2613cc27b83d503d24ddc6e141e99b5a094412b820318b207a45c9c63319c632d46b081e702ea2cfa0f4c63326a2314c66481e9075e2cfc5c9857517214d4631987a303ce1b9c3a2935118d62cfc0ba8c56967f2cfc2f88b4498b3094412b820319b632b462c8d111a4607b41d7936c8ef3353417e8c2083cb041c12b8251040605242668de90c6e18d49ae84af0292108421382c107aa095c12882030ef207949bc937b183a359417e8d48a6f718cc47281e703da31629bccbf1196a0bf465847798582095c128820305ea14743bc937719a6108421382c107aa18cc6e181e711cb23c42f888e4a6ef092412886310c662426155868a8ef332b462c8d110ef2349a0f2c421084e0b041ea825704a2080c31988e1121224542fb8d2719a207946385375a6ea30246aa82fd1a694dd69ba8bfd060e34b29bac2f9062630026f4c6350c6637a29b7d36f1a6a0c346b65371a6e234429b9c39118694dc630e8d62a6df0c4418b8d30a6db05d459f5017818a405c9b5d36b01e603b452a536b95b203e44fd53699a52185c6e15367a6ce0c041868d2ca6cf354417d8d30a6cb185c6b253638ba214bc31d4d178c2e185468b53618c2e340a9afc59919c613f467c535d8c6e18d408382bf09b212ba9adc07726b318746d44d8fa6b2185c6c75359871a185c6df5357871a35529aacd591a720bf46065353896e12d46a25013a02602629a0c27b2681044e0ad81128dfb1bf40c7500789aa401a27fc4f309fe05129a8c03b075e0baa098c4e5026141de1999076822f131408b5127803e138c8939070a69f16748ad534d807a456a9a5c32307994d2604d83b8a1b713c486d534784ee4cc41565345888a0e6a08bc11705a54d063428650a00f10fc1f59006a65f10f423890591d5949fe0c9927ea65b08c47fc932985660a6c34451c7832e089c8e34d5f8f56357a992c27922a14c760c482a4a60f09ec3418ce0a5cf144c2de52cd8b1a118c1b152bf8436403a8ffc5590bbe19528f2c2971be943de317814f21ee2f9a8ebc29701d53c46788831506123c32613c085184d0b4601b82d097e700745f95131851e4b9a632c43518c90f1e01083c6a14f007400146f984e61be2723c4571c8d270e14889c2995f09f48f24087810e047c0624087845e021c657812d08ca1a3404390a70a2647f48c2906ea20f441c40580fb0fb9441e07880f50fad440650080fb12e5429e60380869b1313246c44087810e16d408f932f01893fce14a8856883b0f041794087810e333c2a9864503ba015a043c087025a4cb2043c277083a16dc04382ab1ad205225dcc2c102124b32043c41d0b6e09dc043811f065a0aac2e3824b26320ccc1b1845f1772002c98391a3182738441868e3a883b16f428e8c130b7a107427b827705e60aac12792be9e33258c07d89f0883b09dc08f90f918260ccc8da8bc506c600ac20e845f230a332c054910120f644c2609c2770556092c98c464984e618fa043c11f025a119478c852f00aa304c3248465023e3c64609812d0b6e1a3413f85530c8a021c98c4c138b6e304c0a4852f00aa09dc3418ff3230a418a7f9c143264e4ca41ff845f06ea122c9168ff28c930d64160868d0c1a09fc3228649228e3c7c883837706fa0ffc8eb8bc2810f43e499483ff08be0dd4616931d010e332a78cc12d08ca4c942de811f08ca09dc28993030a3a14641ff845f06ea30b478c8ff3070644048ff80169fe730b487c8ff306c612bc19985dd263a077485346ed88ca1bb2985d21914114c264f886d5140149d656186d515bd4736984930aa02b3ff46ce46eda4ea21a407e880a823f119409686ed0d1a333c65785530a82015c008811e8ddb08c480a827704620aac1258283230a1a0c09691cd0666014c376533fa1f20d52376c08507de4cfc06a81d303ae14bc045810f0ba24d149a089ff15322b3c57d8b09155a09c436a814f0dd94d0685a87b70f7e3ff4377934104ea4d1c54d8aaf029e058a9a3cdf524122b229a2d34301e203ac36686d120061f3c85a93450cba2a129a2d34501e22b3c2fa8afaa68b292c2fa8a76a39b09dc11882ab049647fc8e68056a687113c228844d15f94d064fc8df5140144c689881d2a67f021462a838d03ad4cf603680d4a67716f42aa868c87a3117c1e853398a0a12ba78cc10d1e3140de01582e09e33094c0cd90369c0b380c17d8e049e233c4417e8f18a09312bc0aa9048a66f37f46fb82fb1bf14c7698e83a2a66b109420b839ea66709fc32a5331849609040ea530d820e4c32997d18522a60522996c4650d194cae1fd832ca6530cb4195838f071a0afc16d8ccb03ad4c9e210842b06c54c96667868ca6470de48804ecd83363b32990c3151ef932be2aa8cce838f43e45e2412384fa048c65781c703a54c7e16284ab0942181c1ea5307a60e3e2c17e8fa4a61b042c0b7530786120c547b753018a5e015297fc3e314b94be61f18a1ea59b14142a1517d8a2641ba76bc4c9099a07526b4c29920c5317e2f98a44838f09f40e345e588920d521c4c23305b30214956412d8cfa04b42c4846306660d8c31982d9260e30b40628233010a4b34981838922fa005a16cc33306c61114616851d05de)) (q (ReplayFast.packedGroup 6 0x632018c6350c6600c20c6c4e320e21874022c59119b500c62818604801307940c68009195600c46588045196a0e943c3905d03910e9625b8beb19710726004818d17e200c40e58cb0808b011465e81c9199a0e143078cd0870b18d431984b2808b0b0431b842b04ba108420c81070c2a334485f84d7070900c600481e5031a00c465a8421057e041c26c84190c6e10ac12e90bf19a207243078ccc806300c40048bf103ca32ac0c6813f05c600dc022832d197216943a043858c363332022ccb90392333425a8309006e2fac3c5820b008a006c1c78c2a80130e143c2901103ca00245fa818d03923064307861b183a30241d281df03f6447c5f443a58c6a18cc242879d180245d460a438583ca00245fa818d09ca18dc215825d08421064083838517fa0afc26c83a50392306425a860f0a1e307485f84fda18230121d2c5a518090e160f2800917ea063427283851832186c60486350c66183c60e8c21074a0bec60084b38a020efc30243a58c6a18c43199071012e164460a868b04521e721c2c1c903c900260c68009070a0c2401a878c870b002480887850dce082c0c684e503ca18d431884b3070a0e949ae84d9057e18dc215825d084210640838647096a358c6c690bf0c2a36fa1c2c1c90709072e25b81ca896700248088785031a13940f28107039213f415f84d926ba191c25984b51ac636a419085c68c8f191c18d850f0b4a4d7a323c6370856097421084191aa235ec85f90c289fb07940e4800920221e14373820b031a0e169a9838506360c54698438589ca143c3598cdf0b4a34c20e5c3150709002601a818d00120c6c1848ce7097635e41af8d508013079431a8631074a07940c68009039613f43c5820b0c8e1ace00f924c8c8f00d40f2818d0012072c3c284bb1a820d7c8868d2c89fb4d4c01a84bb09ca04cc0ef850f0b4a35ec30784fd003e493497d86ac89fb18d43198d490f3a35020e5c4e5006a04cc0ef86350c66072467e860f0c36340c6758607090a072c67141c98c6a18c41d24009831a079431b842b0c6a097421084190c62041c15f84d90012072485f8d030c1e0e9467e41c9a6ba00d467181cb19fa1af40e441cb896a183c68184fb19f21d7467341c987320e3461786b319d5002601a818d09ca079425d84fd1af2169400481cb039236dc62384b5003631642874009806a12ec26c82bf09ca04cc0ef86370856097421084190c66041c3238dbb217e35843718049069a369c5fb87852162436c048800918d51b8e35590b1217a436a323c035097618d4318860f0dc5002601a834d1b4e41ec5fb80610f16311c105800889fb06349ae84e5006a04cc0f284fb09fa1af43a287690c8e183c3d1834d0c6a18c496a8da88f47136431b8631039604646d483510ad11da60c681e5006a1da427e4745806a077c6be85a5008a012400d80ad189207241a6804d17ee1e1485890db074e024483e8c7089fb4d7427d84fd0c6a18c46b2860f074a358a371d2d51b6d191e2d08bf6874b072c96a42e989fa35620c6c2e903ca04fc6068cc1006a33bc31a86331ae206346cd835f1ab20e9432381df003e006c3ce8d39188236840f690cb18cd0636318863309d605d425d859d031a1b8c150875306e211943468da285d3079409f8c0d05d234e428ac30f1ae10ba60f2813f181a0ba41e78d5885d34d740f2813f1982303467782e909fa1e4c6cd81c91882006c05e9156879f0c0c6b842e9a6ba13f46cd8157006a33bc8ad859d1ae10ab60618c4083d33564022804126aa0c1c06181e91b0507960a487a3195a0924210825104ae109c08384cd24c2079428984f50a2a13cc10282e90f6a0f3c9bb82ad07de1d123dac24904a218cc9bb82ad0f6a2e2c5c187ef8be2370a3dac633042e2e7c2f98dc28e8b42e44d3821713650ba612b8251040a041c26692610842109c17487451aca2e4c69283ce8e8b0c0c9bb8d7e85d34ddc3bc8d6683cb041c26692610f4632b40f286370c6a4d7425782e91a5a007c3a2830f1aa11d1604586350c661d142f486050c0e0f0c0508d55019620143ee873f0eff115c5c34745996a00d46b290d319150ba6128825705d2007c17e877f040a1ed412b8251040a18cc3a287ef0a3a24542f988e08fdf4ddc669474583ce23c42f887448f6b340c66884f10f6a14749bc90231b751ed628f88e104321ed46e181750b6a36ea3bfc2e905fa18d412482510c6218cc3028607074e0f0c05081df0e8a32f406587ef0a3a24246694745a09a436a174c6350c6632c427882e91a92181430383a70786077c9ba8ed10efe492a174ccb109e2094412b85e91916079c10286e70e8a18cc47880370be20ba41818d308f474d4465681e5020e3034266926118021e8c9ae937d17f91e8e5f884f1007a2fd4128863304ae13d42798205183a30543d181e702ea1b9c59f874523014df6163926118022fc431a863326fa30747ed9375078618127edc4f1007a18d431986051fb6181a9becc0117e2079c1d28c0105ee3012930c6370c6a0b04930537b8c3a35ea9b6c61d183134961c686131ac5348e27b81489a2f183c68b838d1a4932b66568d0d26ba4d4468d851319b74ddc6944cad82922fe49b68d1105fa32b466d937b09e6348a9bdccdb195a4dec691d0231a454dee9bc85b51a514de631b86330b1d4db631b8635020e) (ReplayFast.packedGroup 6 0x23c63ae88e18d063d8a3aecf6311c2246c3ae89330cf224e425584990942129c494882707f60fbc486851f124618141b3850d0be23f0a470c75d126620ec071806d05860afc162844900a6228c13888e10746457432285e491c3014c451827b0956126425084a7125208c47b18b85117e24e43178295030a053c470852f0c8a07640eb810f032221aa470c2c3057e17923aec06d0c721d74434c49909560afc162844507464cb42f3475d8c7212ac24c84a1094e24a4413891b0ac21d741fd851f121a14341b38fbc904f4344413806d093212ac15f88e1034621a2470c8d3114f08c406f489f84d240a2434c5e70741209e03682bf058a2016223839c8af715ec5f147dd8fae21a407c87dc8fdf18143f747f99e6611c23f5c2c3057e2d423ebc7d70fd603b441347d781e603bc3eb47b5909a202c41a8ae9103d1e8e3d1891d0a7a229a3d1c5350a6e227a3cec75700151e5e13c91908f1f3c341518f48822712fc089478d82b6026225dc4e909751e2e88387f88ed309e48a547578a7e1d5a08bc025022d1d7625384a1093212ac494891b0a6a24ca3abc2c1057e1d5c7088e2105ee38b23abc2c1057e1d5c181830f1edd1d5e16082bf1efa0bf47cb474585820afc19446e388b630b225dc03d02ea1e5c25d46b38942126428f453f8a7e0b0415f86b28d7b0c5480246b38d66383417f8e0e8d670c2c17c8e1e8a7f0c4c29f4697832e09f48e44665887a39fc945464785820afc8dc461788ea11cc813460d8b120d8a2b2c63308ba409a29fc2c1057e0c641838f6c8a2b03d40788956893b124c24e856489af00cc26b44fd806e007462144d98972143a26bc01d0172011a088c4bf0f1e41cc29f81110c72068c2f344b59e224cda259c2730a6e10d4320448586ca08da1e7c2b3055609ec34443c989722faa1e0c525250e15821d2c44326810dbe69486211b450b46177832c855b183c30d8d7d070a35b20f4c6350c66140c0fc860683cb368c0e5c60f1b8107263088cfc831b063418182fd1a61063660282f717f9032e6008d6119c63574022c035250500c68608c0506123542004c00902760114018850526ba01dc06185151819030e18a830d180901de5fe8d39063634c2018c0450062002409d8c011ab20c6c6a84045808a00c46a881070012074426b8045027204ec6b8937b1a2901160188009027204ec083818d09ae07446888d59008a34b49ae850326c901160838009031a135c0e8803100ee357409d8d59008a04e468886370c62030c19c816d0ad1030e25b801f21661cec35a80490196030c6aa8391187101de004813b0062041c0c684d703a2356467185a50c6e10ac31a84190a5e01dc1aa832b1a5a0cec4838bb721b216f203bc045001200c4083818d09ae0744671813b1ab204e4688935d09ba01dc3c5820b0092032c9ab418d808a002409c813b020e06340e481e50a0a07449ae84b1023a07a4156859f0a1e1e1c3c5905d0416072c686929518b90ab669c8c67003e0cec01991d483d3074425881e905a212141568d1b1a1a30c42cf908e855b0f042d182ad06de0e9419d820b1fca34e2156c7570eaa1ad43c5804900ee0ab21e0d36119dd0e961b780490676030c61a42d183d210ac297841906aa14bc124842104a2106431882ab08f2037c30685c3018a46c20f4c419084e0e6c1e080cf220907960e4852f031a01140188009027204ec6888d5919c607a49ad41cb803e44a20e4c031001204e408381c9039613640f241e98f16082c33241cb839206340228009027207a42698d1f1a7a33d49ad81cb0f0d07a60e48031001204e408381e5a6e2074631b863505824ce20e4c031001204ec31b8635020e35646cb82c10a0a07420c6c0450062002409c813b0c6e18d408384dd26ba06340e48d591b2e0b040e8c4d3095d0726004813b027200c402284dd26ba041c0c681c90c6e18d426f81d109a612bc160832b1ac2243c2d98d6683a34d6468f41c9806218dc215825d0842106408381c90b4a13846718d0319ea0b0426990be839300c4004813b0c6a33bc6ac8d970b3a0b0426992491b3506360c685a30b3e33ba0c6c18d1a1a34e430e8d44831b120c00f833b217501160188009027204ec31b8635020e30345fc8c01058214140e484ae806300c40c68bfd008a002409d8c0d09c604e45fc86350c62187460c8c2125aa07449bb8be50b22423a0e4c4d726d9063600482e30c6e10ac31a8421057e136486c8362808b002409d8031181a0b8c27e4031801204ec02283cf001204ec02281391a3600dc171803126ba140c6d081c90e8e1ad40c6801b18820e3c30c8d82839300c49ae84dd079100c6004813b008a00dc1718d39003e00c40c6c009027604e40f48d1a806300dc35590b10062368427682e6806300dc01883a705c90116004804526ba140c0c6861d0c42363a0c6c009008a4d7428181391a2e349a022c30909c600dc0048139031a34340e4804520e1072600f91d0831b0634004813903920b440f28d8d074a02e463686171b7e12161e18030874b0c2401b91270b224ddc6e041e5806e00240f281d1074a05dc35681cba0ba072a1d2c2d1018602e461e8c2511f2185c62441e58c6a18c496a41c9831a35140e480cb01864dcc69a41c98612138c01b90e8831b002409c818d0c3a34320c6c00902720c2427180370d2e))) (q (q (ReplayFast.packedGroup 6 0x81c26b86ad20e61f1c1c881148dcf0f0c10093688787077c6948009194e308400e82510c66095c669820504060f346b38ed10dc21b9c839820b23322fcc6e08d9307220f0c08a90d70972368a40ac0b90081203e0048635049218c412b88512429202e428910a8723002465381b3036237041c88c4a8f6b124c3024757861e002a3a2c37507d60e6a376c29b22e11b8e13a90248d67094c12281d285830b049338a110c8f03bc54a453f8c6218cc345448f80224c5a1c9ce4f1b8a02bc6e9405f846e2bbc02f8a6a8587284429c8a7a85830b0407880f714110b064f580fd1519005600a89eb01f6257200ac0f101ea2512008c39300221b8c00a401180221bb20e3c691091d033e1b587f917cd00460e3801104f20a6c1558235019d071e3a280151272033c0e38745002a0b0442087570a7e1dbc7fe86b317ce203a0e3c745002a0b04420801104f245441c982c306d6002c76481c700a603c4438453f8e8a0054323853e8f1709d407447578e8a4a0400a46b3911e2f9c42b464780221d1400a84370866014c41742238532088a306c44f17cd12867f58ef902ea3d0a160c745002a183449c801104f2033c8a882c10942213440f880b24121f3c36891d72262022c41a845f263d12863a2801501e21d1400a860d002209e4067915109420e4c16182c106c6117c47289390d66223c323865d0f92400c08f885c8d673d8c06744ab8ff24822250d2590021126633c8eb48447088c8cb4353852a43da162c73107b646ea15fc5d5265d004616082bf0022033c1fd8328838f213440a85750f69033e3a2878a8023002c00886b312361d1400a836b1081004600883930582071c2978745002a002c02a87570c1a004498388ab094212642558353204e117c8838f63010e16dc30285e710d20b1447280d3019e0a6492f91509107347471840118022015a438c87106d2220a455c39305824c9a444c0090006056c673487784b626ca434c2bf1246246c18182f70602384a423c301063638323a2c3930dc5159681f921887270e4c2b280150e8a20ee34390208faf1a1c91947458aca005424083f90fad191e14a8291116915962b2883b0c8e211c227856d10d21f3c3a8853f88e214fc1eb874490d346cc7f9865e8a7f11c429f800a8c8f0e4c43483650c8e002a434c56510e203c4417486384620aca428c39103a5211e1c9860d111e1834407c0f110991fae13b88f08f4712dc01290508f3b4244165456585860afc62a85650726155c29787eb0c1a15b44268847101e202c21a870984e619a696c91b28acb0e4c2d9852f0fd6183443b8465251603c4376878b0f6e0acc447822b1ffa482443144a78cf21c221c9c9270f3a129c1c9843f0ac90e4e250849905820afc20d8ac50fae0ff428f83930015129e49384a7002a1bb43c586178cf23d8a253c4a70c2e1e7416182bf18aa005448e800b07f61e2a253c4a7093242a230bc9270f3a185c42888690cd24344250849905820afc22e88890fae0ff428f800b08fa11043d18f9b1f020bec7de48898886269c123905e8cd321a44288617124e1e74334888908ea111c34948898c66409c6078bc50f4619dc86848698c2e129c24c856310a24344520892690a3249c14d86170c661e742538499170e243433f86790ac621448138247181e1e8c155878b01a621a2428c01507ae1114428880f101620bc97a884690a3111400a885110ef03c44444851802a0f5c3c580f107de214443892ed10ed1e8e3d1893d115614e448f490d972610fc4864b93970e249c3199027048e44aa5c3c463124d2d4688686d30f19185e30b8927002a1bb43c587dd84f247a230bc9270f3a2cfc31984a109320b0415f87d707fa147c00583930c2d1f5e3eb87dd10152cfe13c918e934f110c2b249278942129c2c746178c2e269a472c8e50be617d449349b3801205ba4d3c2c1057e3e247d182fb1f8924761b58365123924e62278451111d1e763a2879c9083220c078884092370b0415f891b177a0bec499c3091c1d248e16082bf1ef238a418a8fac92370b0415f8f6d0d7a3e6248ac12d19d9242633a8cf091fb19d41408555252d21764058889205a2172162c2bf058a23ae22283a2917f17547b4460d85820b0c231860c907710dc219882e802b22fc47e80151075234e2f9804c917f0a8486848a38a1218aa3f5c4490fd521f62ea8f068f7319e48ae401592121ee44998ae1056612ac24c84a1094e24a445187b9126622fc33c89390aea014c48d843b11d6234c00a887d23664ba43e448a38f7224cc31888bf11d6234c13680e3094e128424c8011058612ac16288a3024e24544948185056619e449c858f052a15d47828cf71d76069422390f7089610ba48ac7b915c224ca487d03f23651ee647588d304da005421e87b90e6124361598909846a1e2a475c071117e44e411784a70942126416082c309560afc8c2906f11d624cc3c5926d02920504451810f120e24a42db85b5267e4c12483c14f030a2ffa475d18511d609dc11782ab049a092c45f8939094e128424c84ab15c232bc494858f0c0e228c2ba85f3030a3cfa00ac0150f1523c61119142802b00548684827939214d43df874f06811d767028309062a3d2200ac8f100da209c3ae8933002a08d4159867d1272035484683bd0142234c491887d107623e62f8903d0e7d) (ReplayFast.packedGroup 6 0x400e8007180106360c68d751aa2168427184d8831b16941e484d90bde07a46b241119ae2365c6068d59097e0c0c27e40cb80ee18dc31884d10ac616cc99340c38b8e002406180cb022232646cb83951ab90446065802b0012056c2d18c95190e00dc3a040cb80122fb40ad8c10812f072c0208097008d030e4448d74812f002404b835f0b7a0514282853f045241ba04bc077001218dc31a863109a2158c2b48bb9028901de12485c710ed011e02080471a7235c4005830f1819011e03b81cb0012025c0018d31098a030c6bc8047031a34c2061cd310c6218cc2d98c050186055c95740c3862a16cc00480030c6218cc0e683390781025e07080c2808f011c04b40c397fa02ee18d800a80ef0104004825b0856092420c86310c6605bc1aa80bb190634e469e8101097e056c03b8b2716522c8444d8533028a2ff40f4801d1a921ddc27085eb244902ee20c842b06aa010400480bb0186136c08881c903a2000c6bd80cb055a4d9a0e8c0110392168400486370c6a0cec1868bb70196240c2de8ca1095e13ec3078ca483930044004825b049205bc31b8635192a35c40ad833b0b462c84597889d05ee16f417484ae8223004420c842b06aa002412d824902de18dc31a84dd095e044464a8d7102b60cec44e41118212138427281c919720cec48140c3808202ec20c842b06aa002412d824902de044406184e109ca07240e8833b1642056c65281e918f107466be81e919710726186936726de0e146be41118ba2002412d824902de01041078633192a35c40ad833b0b462c845978b31061616f4315856d0f4e3ff48d98a908187030c088418d862a3012088c5a1097a0024065800306761e72065c5a1097a00940ad913c817700246ba8c991b2e1694262830d01761384272804d03d2331205dd071008f09543c34041827a072c065835f008101160ad915a80830104004825b0492108420c86310c6607440b78047008a30546c58d791b4e079418c85a311320c2459240458012044405d8c91197a30240228d86822300240018cb91aea056c0ba8597022102ee004859d01762fc45f68c1102ea056c088cb0d11220c2205dc009063202ec6628c9902ea13ac01a9195066102ee2ce842b083202ec93084cb0a320d5495a818c8177002444c88b902b605d463c4047801218cc6758cab19ce31f467c8bf519ea13ac01a83190a4612fc76c8047079a340c05d81110c2217cc67e891309924982088c1030266237c5c586e10bd60f2a05dc6350c62089490a81c8808f002463e801d006a33ac210842707a6315c6f480bb03be2ed4023404180120e141c18041195631f46818c5707862fd2020c25704a20e0c106863506de0eb465c8cc918a62fc42ce800b0066007405a830f008232c435684cb091a0e3c83985b7185633141e3852302b6044466643ad88ee0eb46dd8c1d003a4a2223bc38318d6318c5f4800b003a0c3c8ab8c5d017a0e3c61243ad82020eb460a83c3803a1eea1d6c4ef007207b409986e90c6605d445988b1168a49842f584b10a3212442b78b4286df095c128820d001232740018c79194a313c0ba859d03da22c45a183098a3249820c6c009196234f45fe8c831a8201160ad80448197072c065842b08420d8c35d84cb031a002a0f2c009193a056c6d341d18b6e11e434440cb996a18dc3188d511802338c01a80cb098e16dc35d85631ac2055c9a740cb99c6002464386370c6635740ad80cb0b6a13cc2c741cb83a2072c6b38c21060635fa0e8c1e51b4607441b780110396359c0f28da3061218dc31a8633075a36f42798d09078612bc48983a70c6a18cc3f743c38012329c26584c71a9a2d446da43ad8396359c8118d0886df04f4669430983ca368c0e58d6703a20024653813d19a6308486d801d0e8e1ad492641e586de072c6b381e5060235fa0f2c1d103ca07a46698009194e12e40e58d671fb613ec6de924f1a110bee184800a83cb370c00581cb1ace142417d81e51a990e46180800a839700441e18dc303a218dc31a825104ae0e446c983ad0396368c27b838309960e3c63a813d095e312c669820d1db230840f680b107de1f920f2c38d03c9072e1c88d93075a0f0c6e1838d03950eb60058d4d18420c3c6bf43918786370c210825104ae109c1eb83911a9a11dc63a83d3075a3fd4669820d03da135c5c144778722353423b84d78626308223bc0110786370c30a8da31db213dc1eb86370c6a108420c861d095e11dc26b461d899218446e0439187860e4427b861d1b850e461e18dc30722187630a8da2872300441eb83c31b8618dc31a8421084e132c257931b05e61afc1e9839109af18cc489890b0be60f9446e80a10fd90f0e00583851b260e4661083191afd0dbe6c9800b062e35fa0e8c1d11a520dbc6f48dc30c2618646e0880f1b250dbe69480090c6a0924318863304ae368c1b7861d26d2364c6e086070926202a0e8c3c30722359c7fa81d11b460dbc9b483bf1b2507461e181090722359c0e885051a5200246538c21003a094412b84c9099637046a691990db61ce402e8d93039e1074103439180220f0c0848d290012329c31b825b0c6a092412b83911b4613e425784c90996131c76b8dc10ef236d4684816f0366056c587439185c60f0c6948009194e308400e8635084209443198257084e0c2425c86e718ea)) (q (ReplayFast.packedGroup 6 0xa0c3f0808d04260d4c38691c286a70a644588213032609ac38281bf00e620421a8c4210c5e0394007829905060d441a9923708310d4e91b88d686a30d4c1a888ce86a718bc007829905060d4c7b1800f084f0a9c9814419915231fc476435381ca0d4c63f84188843003c14c87c90842235c4639209038a233c3eb88d48843003c14c82830842109c29687e501da206a296c7c923d9109e0078299084e1f2422b800f05063eba213c8ed0d0a2d8a210c7c908ae039421080f12412206a210c8a10492239a20cc8a101ea1f7a1a9c8e701ea1f92128c19306a5011e2e8800f048204240838047088e194415381408493053c13589c2808f003c14c829b0b660924023852f05360a6422c856b0baa236422b8fcb0f92400c9458816808f12b414d82990946181c023874104a214dc20c42519282235c44288ed1186115c135819301ca0d4a023c29b0532011c128824f0842092422c852d084e1b9a2b5c5d5118d14b634386bf236a116c272c37d0a5511662ea8858884f17541a8c0f1102d011e222843f0dce0d444a088d7110a23b4461844f04d603940234351895a128c3038350884312b4251860704920d461a8853d083301342ea88d90be6231a1a8c5d511950d3e1fb834e8493250446b888511da230c13580e50113115c023c14f1385003e0078089083210ac00080471852015a023cffb011218c402388d70c66250424d84ad0bce092400082ab041e1064213931506a20e8c1cd80d307da08a43ff892524fe23b2023c0891ff6126c25686310bce116412482b10c6610843448591008e175446c80891ff6126c25686310bce116412482b10c6610843448591008e1754155852d086a09cc0008419084e113c27285d504e6000421584190ad614f461488ca8ad7175432087b71ffa3f2c11488c689cb14bc98a864106a21edc1cd88af1ffa0fb46ce88cc808f000417a8631095204240838ca1199a33f40ad8da9262a011c19c83511b3e351427287a28a5b126c25686310bce18cc25186e7126a08a430388e70be636fa210c0890002108420c856a88b33fec24d84ad011218c42f384a90b6633f46e084590d0e158c4528da90b4635ea22ccffb093612b404486310bce16cc4548633115a3704000889311421a2421a844f0a3a1cc40a187b704523ff47e58894885b08bc98140898112003c085810d04f6097c02b9307083601542978655085a128c922919d05aa1792044c08908b215bc15982770a59160e7a2815b1dc514b624d800f002612b408383c5213e179c29685b30b06190c72c815b1cbd190e321815b017a37b2321c0bd1c0114b60838f451dc614b473c456f88b20ac2296c15b0add1166044810b021a116412f84590556003c0098ffb078a08a484f9273014642943e987ff0a5a1f943f187d90cfa4874400408980aa40cc044845985524c0a044c3c5056609dc24d800f002612b404485e708b2205c3bb822910361f4c00980a3100e02346f080bd1ca5116613b879d0026003c04482b304c208a43bc87850ffe160c3f2843d0c861edc38584590fe214cc3ec47858f0a1a6c98a478580e6126c25685e70f0a39d23cec109020e0514159820f04ee098424d8109095a14242f382290f761e743d387c701f6210c40d84350c860f943de8efb0d46413a3e3c4a9093604240838e4b1e8a3fa47718efb003a455c2b185b11fd91eee46787f50dce20dc49788e700e610f40c991a88f3b1e7440b47a78b0603ec3bb479d81f61f8a3c2c0ed0baa22123bcc7e301da21621e2c109020e0f123bbc5d510851d1e085810d04f24c34980825e8e8323542ea893a8dcf233c2ea892e8dc3473491c88368d37110488c461d8c3a1a6c733830f1cc51a6e17e83031cc918766e48dc705ee372a2f7c1750cc117ae348905e8b67224c2ea88a88b071f8c2ea87fe8adf224c3ef8073101914b63fd85370ffd107e0c992a2882f150420b86710826107c82f82450a59105e120824d20be105c29645458bfa12ba2a1c5e322fd14ce04982150bea0a3c80d44fd832e089c0eb44fb84c64afa275c183216d138e1e5866e89c317f42fc80c289b70bb41e844d988ba19fc14d866e89af14bc66744af88c219aa248c5d50436357a23cc58d0b16030a23bc01d006a34ec099440589ea173406143d3804e00421e5c4fb20be149406543c9888211f21e3c09d091d004600890088787004461943ad802241221cac01119950e16008921e86df004463b435580221a6a198c01125490c5600892a08613004495342e98022160a15ac01121090ab60088c8484b700446114257802230fa12ac0110a8907a6008906883cb00445e141d18022150a0e6c0111781072e008920283930044875418d8022436209bc0112125044600884048197004415a40c3802212ba00bc011002d025e01988148083010404b8b110a6a2c5204bc53d0a6e2daa020cb6d162e14e45bb4001808200040e586370c6a4ddc03bc01126064aa2023c4c70b6e158a020c0010012052a018c01524b6284200cc31d0015001e0048c7c8003002c020800119de0004020800719ce0c5c675400799ce001c1868cdf070a0e34862400799de339c1808ce28003011c03b80410396002404b80c3019600040018edb192a32645f68c87006e04dc00c874080030024319811100622ca40a2818d0f0e1e1483990b10eee) (q (ReplayFast.packedGroup 6 0x1b8a097c00f025d0f1600783c487a7003c1e943c7801e0f1a23cc00f08f10f2e00784e0875b003c1e54385801e123a008c00f00210dbe007926086ab003c1d64353801e0e121a8c00f06dd0cc60078354862b003c1984309801e0c52174c00f06110ad600782e884b7003c15a4257801e096a12ac00f04ad07a6007825483cb003c0f441d1801e07920e6c00f03a1072e00781cc826f003c0e54111801e1e02084c00f026d041e00781108197003c06540c3801e030a00bc00f002d02ce8dd8730808f0a5480540138b121702007c0130212041c00788650dc20d443e981410466236c10788c9032647bc2b188f4801f003c0ab80b280270a8400982a10212041c02388070dc20d443e98443028208cc40d820f102e472c0c991ef1061011e15087d301de038c02383530542128c08484ad020e213c370885f06a2110c10b81410466216452091cb1116181c43985f308a6403c4e1818902b221fc3408ee48fa70424083921706a11f1e0a790d48f77093c21186708027004c37047a784e6486429e91ae8f4745b48f2479d87fa426a3c2c21b113d1de60f4906c8eef112432a45258b8214942e147478be237d41f091648317044c0ad818a8e8b116c83b405b8162016c02c474186ee41da37cc4350baa1eac398404b803e0c4c02546e7839607a492846e381ce072a2a1c3ef0a851af621d86e28047008c169430d861a1af2271c21324fd105e0c284e2869f10fc1a744058cea105a086c10d08091b1621f87448d7f11248ff46438992442a31ec45723ad00260048bec835b09ac0d6412b84e21b12081c103025517be31686f882fb18bc0be412384d63f9a040c08102450eb617483ac8adf09ac95b456b8312353a18ac29d0629155e26392b282d300240b444e384e6331a24dc28d197512662638d8888ff0a3c6c04459846633a215ac29d0569109e16a83fb065d0f1623084e10cdd0ac614c85ce825f09ec14d812e82870dd41f684da825f19e42718498821719d467040b3884e02cc023c12f008d02ce059810b10220f143f080ed10a5042e40888b701fa004c45d40b3884e02cc08586e0825f0a042b7410b884e042c059847f07f20d42085c0b30216041c1a886e1025e481c33d80131202208c47f886508ae050c3e49003251640b42978ff71191050e14a865d1b3a3f2c2f488f511b6117c5dd412f8286011c0974143820e128c24d810905021a2c22e8145222a147a059c279261a02cc0a185b72489050e13c930d016615542ab852f00aa15ac15886430bde0a640a1881b11de217c07880ed1b3a239c3f288e307e611fa0a1c0710c86126c25685e70c7a47e422c81428c87221442180ed078a1ffa2f7c7c920064a2c41584390c8209bc0388816816709e4059812e8ad7042c08686330536097a254c6312555109e0078897109e03bc406412f8952126c097930c86a70994133880c808f02cc37083510886426c251849b0212041c1fe804686a30d443f38822816702cc21386310e8e003a059c27b05620a6c14c84a90946163c2f7863d050612b47b180710566181c10783530ad603ec076887910a6217c42c83a51a8617cc13685d1016515ae25684a30c0e12a42c7856b2316206a1a9c7e106a615d47f7463d911621240768f63100117be43f883d0952128c24d84ad01e248cc49445b38be634fa2c1c21103264b0a2b7c55526190fc61f8909a8ad7204441e85751091158e1f9911a80273b4c1a880130a5b1174250c3f9221110b61b3800a86a30d4407c80ef0fb110861fc90fa80270d44009842101de2212210c421085a03bc439442d851603e46fa87c920063ab407787d90ba2041c22c8085044e0762210c0ef1115004e1a880f900264714400401386a203bc14580131bea21ca009c35101de03e400987c920061f6444280ab1d5a116404283f901ad0d4e2f987e486a30d443e980f3100d0d4640391c501ee20da0f6d109087e3e520f3c3e10bea189a051c62f029e15d40be40478a3e0512007c42d001e0a6405188b1053623bc44a835306a218e4023849b095a179c21382730212041c7a28efb0b0605d4487863c81470d4431c8047001e0a6414d84a3093612b430385e703ce028c45782150be63d9c1538ff08147079c24d84ad06a218e405185e7008e003c0a1c4ad05360a642518607021217cc7f884a1054e16d40a141e786a603941a8862d008e003c14d828311b222b4462826f0326053c10a87190e0e0f140df880100e62122051c0a306a218e4023800f05320a6c25484a3093612b42c786070bce079c45688c5030a24fa0f3c4a9093618e42b181e71122230429b88d283cf04242f984a081470d4431c8047001e0a6414d84a3093612b430385e71e860424774801303da079c7418f07046a028a20cc4350c910d4e1a88639008e003c14c829b0506213c42c888b10be214c1a9885f1116128c24d84ad0c0e179c2f98f4286a7064c0a78273078a1f6410983530be610621a9c27308410d46023800f05320a6c141801306a2213c42c888b10be214c0a7819304d60f1405187d904260d4c2f9841908431c0c0df8073100d10663178ffd0e161c5c0f8840b0bdd0d4e14c885f04260a6c445862f03260a0c25184ad0c0e17cc67f8e850e2e02bc79d435186a20f14007829b100203b44244351808e003c1a88891078a0a6445888af0326) (ReplayFast.packedGroup 6 0x199443783ef0fe1088e111812f013603c407e8867053603ec3ed843701c60af415d871d0f820b3c443902d1ff2216a167c12f013603c407e8867056f0a6c2534223825e026c07880fd10ce03ec3ed862d0c2e221a06cc4470212193204dc3b9056e0ee41118937025e1f543fb809b07de1de443d845701b210c421e843b1262246413d8543260e234449588bd17ce1f2c38782cf22a20374474808b0be64102167c3b90faa08d43fb40d987720364474812f01c60aec15e8223126e21ec22b862f090d036609780e305760af41dc8223126e1f543fb809b10f6115c317871d0f9e16043db83ef0456036404288d1205a24c413d8daf117a1a0c5f3892a813717ec1dc89210faa1fdc1118937025e038c167809b07ae022c06e822b0ffe23a22fdc3b91242088c49b812f087a24c43eb85fb11d11f5e1dc827b0faa45443fb47d5825e0ee4076887a8ef30ee41118937052e21ea2fdc2910fda024c43d45818772088c49b877910f5121e2f9871d1b71104633a92cf19d9088e1dc82231262118c3f482b6880b0a742fd86728767160420242df866e15243cf42b987de0b7a111c3b904460ade47d812f01de21ea111c3b90c5a04bc21e82b71242088c3fb87d710f5088e1dc82b712421f54474822308aa21ea111c22b025e10f431680e3057a0aec20887b70572022c11185e91966121a111c12f087a0ee4111873111a10ae6097843d05760af431680e308221edc13a82b90766184431f47d5877217d443d845501260ae6097843d0c5a038c15e82b905764d2215bc3b9212a24ac14d812f10f603b43fb82b71ff2234215bc12f087a18cc1dc82b7057640b43df874f07de0b7c3f7891885bf111416f475b85da0ccc761412f825e1d6a3a4c4630e911de607282bd057618bc405412f8ef220943ea812f07ae1ff60f287e7846a037a3f2c37507a6461a3eac12f07ca1f521d6c6630759197e32e865f0bd215b43f2471b88fe1c3c38d47618a1218a23a4c66f0ce616243494421a432060c962412f90120ee441c8761077220e43fe8435108a18c4219882d025e10844199307107e204c30687cb0e921fc41f6882906d61f9a3fec3b9107204bc227862f057a0aec40480e5052e1c743e780f50cba1f542f48421106647e491d881c825f1084419884b08c21ff4412812f0fd22112097c84b084220cc23087fd104a04bc1dc88391012114407282bd057618b438e87c101ea1cc43ea88190fe70fbc389c085114d04be1dc8839086210d409788448843202438987f30842212a3f9c7fd104a0a6c0728713077220e422687f3057a0aec401808b012620741158b85108a18b424384110bd21edc8cb87311031200e3fe88250e260ee441c844d0fe60ecc31688450cf22e146c880d118e51ff61dc88390ef303dc404471390120ee441c87130ec303dc4124713877220e415e82b90e261ff49754713877220e421a884504f61fcc3b087130ef2212c14d8679244e36bc40488190a6620723bcc2b90ef220223fec3b9107210d442284310be2212c3fdc463025d1fce3ea875b01ea20223f4c447025d1d6e1dc88388843202407282ce877310841dc882508420ee421f875b23821fa23adc421077203b443343b987722bac425843f21360fe440180ed1119121e15e82b9090d0ee61dc8ed3222e20a44198809052e1d6a38dc7cb0e7d0ee607184210fe61c6c1dc88670572108488b88f307be1de238dc7f30ff6038c15c881107be0b3c38d877910dd1c6e88b87f30e36203c3fe4811a22e1fcc38d87fb120a203c488471b88a6038c31782bd057610f438d480f8d0a1a6a406c50d0c451ff63f980e3222e0ae4488888707be1de416747f39da61fec48b887521f63b4c3f947fb81c63b4c21d87fb087e21d43f9909a8ff718bc88b82bd0576114c38dc2cf0e360f7c3e491e510d90ee67698421222e23cc47b83df059d026e31782bd0576114c04d83b88feb0f7c00547f387f203b43f942cf8c5e0af415c82bb08a617c416747e7856e0ae43fd43b3857a0ae41d9442188421f9c43784210fce1fd2210c7fd08422032403cecf0a3d1ff6210880901f21f6a3f8c7f109150b7e1998f1f06ea039c0f2801705be0e723f8c0e7056e34cc16f80168eb70f7c3ad47e7887e426c3f887e707f2200c079888c8fe31fc43c0c43f229d121e3c084868fe31fc441f83f901f21ff23f3c3eb07ae0fe440380f30fcd203607780f30fa9202e22b84108fcf1f9c43a48078fce1fca400c92d0b5d1fc640080ef0fe12006240880107f21f52400c0f30fe3202419c911701f21f6c3f888870886426c1eb83f3148221d43f3888c8fff18bc15e82bb08a6415436a47fb8a1a0c7a332c2b7057619923fac0ef10591fc615b82bb10da21bc40483670cc91fbe29a83448fdb114c6fa8edf07711f9e145875b857a0ae42f88df508a644fa1d9c7810eb60eca1dcc2bd057217c41dc47e585da449476447d781ca0af415d845507c21c6c3ad87d68fc7117488a47e180da037a3efc5352515199629a86648fb301b406b47798ef2415c3e591e48faf0af415c808f07651f4e2318d528f331744324478185760af438d4779880610042f883b08dcf16b43cc91b28dc7085c10c821513311b8622186548c0f1214005456384ca4c72270c435234e4822256c45b0e79003e00787788947003c373448f801e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20f64b480f112a11f6e2d587d981f603d44fb45ab8b5622242d588848cbf10cc3a88723154516ae32f80c50fb2222c22784330b56255c4a1836923ce1f3c368875108e2250c44583e30016050c045863c8b571f64445844f0fb610cc23280f112de0da430685750f9a1f3c35287510b5611c401883d710d20dd4223814305da44742478329102e20a441e83d302224cd23edc7d908ca222c227889112ae25644a183690a6a479c94f89790f9209bc01890031292046485a822f0fb63fea448c44f01e225bc4b8888f84ea4a7a3ecc0fb01ea10cc4fe8a0106d2183422787d88cbf197c446c885111342b44a3488581f603d44f64875929203c44b0465f90ea031432f86830566173c126888108ca00c4445814f0b9e0a64341844f110a258c4a180e304e2270c0388960910b0394078894b24121f2443b807112912206341827b0aaa05bc09f85c290eb031432f80fb01ea1a0c15985cf0532083c13d89f1140248242f983e50f961a8c91586268cbf21d4440865f018921d64428881018a21d415948859102495c0624881910a2204444488b92b603c44b9488181ea03ec2328031140227fc227829507ca486432987b706ca3ff44404885818a2214159927b053221d432fc0710cbd21d610780f501f610cc50089f107ca48242f984ab0f960d94351800b0c520fb41768874910b2214444c0870cbf10cc444896112e225cc398844f052a1edc3e08ffd0ea2197c434896706ca11c2444c43301e2114414989591292256c39887b70f823ff43a8865f129e0d94443c3e308e1196622787f90cb12216062883901ea03ec50089f113fe138404389ee9103197c005487f8a72462243dc27b229521e61ba844707da447432888170b9121de14a862f18fd144615a851090eb142419648739612486454d487190c2219c4e4886f81f627f2436c4ab153d21a61f183e512cd219e13a826f13dd219689c868890c303ec4ff485f8a6a14e44c1485d8a6a14e454c485ba2061aea288c5110b81216614a895e904b19e4968481b94da0dac52e402f805e20922a5c3330a951ace14886b28fcb0fb43f245f98cea17e23eac5a3103515462a887d4895f19d4257454384da150a3e3c27d24151d060c287c6898318d43a040238982008a2d9c28d0b6517be10d85ee83cf08640f340598042016242bc30324c5215614085550ca9214e667896090a30d94005484f8116050a426c5352581212e08c869e9093060c4c04845a61629622d5c5390b551b1e10b92090d8e13ae13284ea884309a421048438e5e192a3d9c273030a1eca2fccecb0bf212ba2d5c1850b5512ae22784aa908320fc28e9063265520fe28e882c816300cc0588698907b18dc8bb483984f22ad2417c119105e421a41bce570b8e05ba41ac001057120ce3f684da90631464061405b9ce23a8c7e9805b1c7120be0aa8c8e905b08d40a4482b83ca037a414c631088e3c7a402c3751009094e20991408393094c03581c88baf11842eb47c5892e1f12412d02f073219520ecc11903b1207e831881e904741bc405481f9a46202e0a4880b028113fe0a284ff20dd1e9623087a48a97152c64f481d892644ba2cdcf1d10363ef42cd8fc69037165c2d08fbe8dbb039c36e4545886a10cc4e9442b88563b2400044af87660f2c0618585095d136e1fa84da8a87064c03992b086230c741888e0e882b0a0422382230ca21524084858d0a890f0e223854284b3105460b418d849a09640aa83c3031a323240cc0852319205e28084f5065920561768c50902704b42dd481187c62992407c435086e2962405c4cd0a3d1f5628c85bc8bfb19540cf87d485bf0a04223837508be17e42fe86630faa0b7c084865486af0d5c03c480987c63eea371c0e7226515761198ca2843f1574371821e8b77162476585450bf207a41aa85190b75180e1fa851d2525087e10f821b132d157637189a5043a2d722a5c55d0a96030a1e1c1970c060f0a401cbbd061a24cc7b6465f87da197a3ffcd951e091fde2908f008fe31a247b147ef8ada17a437647ed813e005a3edc5d126611f661f287f88faf48242f9821522d11ace2f990f5241106ee3ec81ba83b31acc8f181d885df0bbc966458380da160a0d5d05b04c60a1c0a781ab25711f562ad8549018507ae1408225032e2f8c0f585e10bb60c223c2cba90be62dea3c1cbd50be62e422e6c67b0b1244642e090f90a3a3b620ffc1ff0b9a460a3bec4971da91de6397871d842e192a27ec27d09f919c63b28665a2261e0a326cc5f14f117ee64f82f28ba714d429b8b2a8137026c2e941038136040a2c0c09b0ef914a62868628894f19fc34d441f851a107a19fc2c7067d121e1178c0688d3087437c444b886e29da1dcc5d50f090b3e3b2901d0ac50af613f852f0c8a076c08791d8857709a40c387b2855f0a743008748844711841ba84470c62193482f85df0482091c1e285290ce104be33a83308137088c097809b01f603f4078843701c60af415d8867111a1f6c317844f20561c743e487c1241221841578887205a3ab442d85d104ee471a157c12f013603c407d87db01fa219c111888d057a0aec81587c924122184115829904f60abc34188550c1a2202111c12f013603f407888670446112c16787e9110d0b3e097809b01e203f44338223212a2204226887508ce11a407d87db0c66) (ReplayFast.packedGroup 6 0x25220eac6270c5622c428688d0831b061c31882810886116c91981d50c8a15fc077826712e6212c2ba820f042e086c4b18961032e04642ed81d30bc232bc79b869f055a063435c8c8c83ab116c2bf80ef04ce25cc425820f0436258408c81d503ba0e52425c187201e231c85b457f9286256c22b884b0afd22e631c868b204122b6466922e8e13230c03388b90e12262445c80670e1221264af80ef128d1c2642488c9087218e442f8575115a25dc3848964915b15d431c885f087209a442686690f7e1bbc46748499092232431c885f119625dc4df845d115a4862467d22f12b9232e31c885f08b610e442688ad915a1efa464c8c912dd22e603388b9131222e44af80ef1172251a462c3f700151f6e35287da917322e4461c9b5118325a407789509173230445c84431092230c4b7896512ba099429c88c49093232c42489ba9197061c0c289769187230c46588c89187230c467898091a71c9c27548c3a3ce1f3437b8741118523168b0922f08a6416c4b5879b1189233e46788c891a30fc400548cf88b6115c4bc884b86ce212a421c2630436210a466d28509d5232e29c88c2919326ec0778956918f1cac4b586a5118b0fc43ed48c392ee03bc4a248c19182290445c48c1937e22f64b988bb81de256a45cc9bd116f25c40778958915b1a94440d0a110974454005406792da405c033884b11021da44f189cf087220e44d591f90f92400c398899f115704641178ffb0d3e4d8c9984881939e405c033897f04e618b407288ab133e17544408a630f6e1ef43e190011ffa1c1c45689ab051e08540c98bef0e4122b614c88ad156a08a44f182431c8d22b633e9256915709dc8c2914b115a26aa440c5d51102053c4c748818a7a10e4680484ba02e019c4f086830b9e0acc126888113c225fc4b6901700ce0adc4f184570b9e0a644d586830566083c141898f01ca17cc4258071133e21dc0c986618f921c34330817503e1212e80b806712fe22ac80b8067056e278c2e78299135617cc4c7814f12da115c317868305060394135887703261f2438b86610dd615b42df852f02c117be14480e5032617ba243d0f3109d097e4e181931315019e80b88b512aa25b44c7806713c6115c4ef85750526039413c91e70f961f3438786a5090e2ad44d5825f0dce169c297884f133e212c7fd484f8be6085445481931381097e286825f1389121e4ef9017116a263c03389e312da479c4e78367138a1f3c3688279156a18f4045814318d1097e3e786d10f961c3c4b682790a122ad44d58487133e14cc31e884f13ad019e80b896d0526039445a827902ae277c4e7829b25a219e415589e1041e18b429a895504ea1f7c3db87bd0f7e1c1c3a786a500ce2ad47fd89ab133e064c2ea81bd06821c5c5ef850d214205cc2d34067939e277c1b389c5116a405c968867913c225543ef87b704ea14d402a862d053618cc4b682930e1625b40728279156a3fec4d5899f032614cc38b89d7029a050c033825e916b25fc4ef898f139e14e480b895504e248bc37586ef1ffa1efc4b688b523ce278a45ac9df0eca0adc4f0484390861f42451c3d7114522ce2f8898c916317c44a945cd8be2276a2ddc67b0b761732457d2790e4922b696489e2915741d44cf48a984da270a453c10f2535229609491fc91430a042ad84c90ca9227e7bf8fb3062638ba3ccc5f50df116ae2ec85df061111a6801879887bb0f742344541839616aa288c27b088e48a4328854d0a8217642888108912713d42e041eb853a07aa20fc16f24821952048c091083d1fa617183b0839703143f49139067a072c3f4486786d246ea0e5c2b7212a03d407d8433112627f44ff844d07ba0da48dd8866826b065c14e822517c6072c2ff813520fd227614e891491370a743e94897833e0c223f4c7e9067a4d0c44b8893086603d41ee80fb13fa0da444cc4710ede3ff430689ec90cf219c4e444698be211a244bc897018921c636a887089c7138c4f84897867a10cc44980f501f628044f68d9d0f92400c44b89ef0e62138c4ff82b113e1225e07d80f5140217c48c28609015227c444ac091043208bc745489381ea224607d89f8910b4cec2e048719b3a2a7a111c4472156088a434c539176120f654b853d1609209e2558ace8fd303ec07a8a008fb30da432947b39cee1cc219ec33d0b571f6441e433d911a16ac23080c50fd20cf22ebc2710a721eca19ec33d018a175c2d547dba142002a2ebc29b212a175c3ed896312e2250c4b7828d0c5a038c13a83690fbe14d43db87bd0f821c1c7fd8961032608542ea81bd0e2e053c32f882707c62f7a3edc5d7212a10cc14d846501e214544ac87db0062053c1398ffb10d11f6e07889590a6a0da414d827905563fec107815701e2252c4ac84510866252413781930e6217543de87bf0f821c1c3a78751037a11c41f18bdf0681175e84a829b08ca175c2b6887112e21f6c4b7487188ca03c428a89590fb70da43ed486981ca03c4149895912962524316819323b90cf62d580c5056e031419e85aa8f670da432f86f1245d0cf607a80fb08ca27fc84a89fd06d221a44f89139043227fc4fe853506d20f9421989ef10ce21c40c985d50df21ef43df87c10bd21c1c351874f0ea21bb40de862b08e215b428684070f660cf2434c29b0bae15b43edc7b3242200c22d5c7db0b56)) (q (ReplayFast.packedGroup 6 0x2ce40c48f3c822b045457f8709022b06ec8d88567022a019a15dc0ef14f904563498db11b66392415d80ef022a0b3c20a823319023d92167cc3b034649741ca8b0b059e2d6208ac0ef045a2aa41608b01050e15ac08a42bb9b6636c415d8c3b083e497420a8395161615ac5ac441f846632a47b2441596e62c4c92e842116750e561318187216e1c9c80189c9166e31fc5cb42bb9c9208b47b2821b022b3d94151829d1986096c2b684b105760484770801d022a1b6c105804906ce3f3215dcb7316262cec15d814f06ce1e9c024801d0af906ee38f866903760c5658180ef14fd0766140841e837710541d88067082a06ec18a8187072a2b2c55d821703b10e560778414866f0fd440a431581de0a166858aba83770c541d88267030e1a14393872b0e0a1a940778acb03762bdc1f78375050a14bc2a4855b21420f2c88e8ae4850b111c1408655066217442c183368377064c13386850e521a8c39387050e4a1c2c10d85f50ece0a140458129037618a41eb80d700fa04da0ddc5090a1a0514572810f07f606ea18ac3b1045a086c13381870d0a1ca4351829d08c6111c18a86730b1a162c2fe43159e160c5433183951e06164c782441580ce0d4c5238217144a061c20a8a3703b30a04119845306a2076220ac9fb148e289413186850e4a1c2c2998a73082a291c4fd8a2504c61a14392870b0a6629cc23182df066e0fbc1ba90890ba64474066881e86a70a741408781198616342c583528f3f342c51b47818f0216342c586630bfb0a0422385ab0bf91e06231829d050219cc18a84470caa36642d546698cd21c7e57f870981de29ea372c21b0ac51ae60778b028cd319a4133806701de0b04554853916ce416c393879b0a72062434290a115760e2457246698cd227ea342c21b0c9519a63348a47144a0b041618265042e22b2334c28905820b0c5128b6720b61c9c2b1820f043628dc13f863f832e4c62111c3ef06ea088a19bc45f07de111c1ba82df100a0e7c2e984d50c8a1764178847901860cdc3cf45d387de32222afc2330abd1736126824b046632ba2b2c76d16c1114e1198f0a876303bc5544135826a065c0aa8cae872b0a042f483151a090dde137866886e70a5c42c40ff8baa09bc3d1407f9286024c4a5406780fe03fc41d8066855b110c342847c81ff03fc769806682e702c471840ff80fe019c07f8173246e0ab44e6896912a2274c14b8df504ea10f43e487a320061754455899a855b48dc15689d912de27944ab82971bea10e413a87c90f46400c2ea88ab13410ab691b845b04f20dcc1bb8535072a445400583671f8e15942ba82ad12bd0e5629a84390cae15b4372804d116222cc13a8669253e114c4b543778cae17344ed8971222a002c1b38ab5015218241ca89ae86e748dc297845b222a002c1b383b1087215941b986410f6e3ff4156896b1b3a257a156c45706ee0ab22b2d18501524c8c09b43b18b9a25c44c9873f0a1a15d48f9437788ae10e41b9929f130e17543d1437384de09d44a442ad92a6223c4c641dd9ffe44c20b9c0ff00fe019c91b817313a227344bd896913a647943e490030eca25420b9c06700fe48dc22d80ff02e64454884800b07ae077415689d912fa174c4b5836708ae25e44c642ad855a257409282831ff50ab614b91e5024a1f244c0894520061f7a0eec56703ba1edc3de8ffd0d460ab44ec85d3133a0d9c28685d51f92410c7de42ad8be247944b789610baa20320b9c9e512b2276c4c1885f04e2114c8b0899281ff01fc03380ff167e256c4f389d504f2277422d923712e627a43ef87b70f7a1c2c35191152212002c1eb850d06ce05cc4d19185015226c430480930bea3a820b9c5d50a6618ac4d8820f139503fe033807f01fe2bac4ea40ffa46e03fc57589e712b6261442f82750eca1efc377922f132903fe91b8aeb13d101fe0338ed300fe019c07f8172824b15946fa40ff936e1c7c4b28455129a26f413a89b508761e044df82970f4637d42f885d10baa1f243e589990d86400c82b9219251625dc29785e101fe049421f845b213644541eb82ad06e610941bb83b1056a49da2f0c06d01d10ab61d18e5701fd077621c92190e6225d203fc8c100ce05cc15685bb117a0a2c90388b7087209a476985e11bea1f2480186410c7e1cc429785d103ba306c03f8136855b05cc15680668bc325ac07789528bb717cc4d4457f9fc24862156c8490e3e22dc15680ef031a2572156c945031b14f490c8c1f0f7d05ce0338709119206342bf89b512ca253413a8173137e115c94f898882e715fc4a6818d136a14d494587bf0d4a1ef435187b72002117413a896501ca18b44c482930fc6002c28681d5214215b40b9871703220ab489883df134a0a7433985e90c52188c10785d10baa2f8c4cc457f831a230445c845d04d227243df86a50a6a21240c3888083bb25840778948831b06344da89bd03ba26221cac0931d410776221909b07ae259452089bf0502479c3e586a303ba14bc37085d107ee002c40685f1055b3b4c4db41dd937e25948f387cd0d4a15d484d88c503ab0d9c28685a6831b22dc4608a4110920634297828108861b842e8909b07ae0754077826712e6077410d885283bb061c85b900f0e5225ac35183f125ae18aa0eac44321360f5c14086e10ba2250c4ad91e70f961a8c0ea821b199e) (ReplayFast.packedGroup 6 0x1ca435183ad07830f7c2944211847a097c554823d15962aec108828712da0a8406581891a96158c5658193050e053c96587250e2e103420487590e161bcc57b833308c617d43b3808b222207942b680d706c60f5c3f4425f847a25b4685823d15762aa414386e5047a2aa414382a10196062439286f3053a097c554439585420e5406543ad984e2b921cac63105710b3e22b8d56847b08f40c480ef14fe289422b82bd8aea053c023423d8542032c11e863105420ae480b42a588c21124318833304cf1b8c1c2423d85120a84065818901de405c5398267148e024c65485f50ac61c94393870b20b614cc0f98a37047a06446678085057a1db20e1d13103864442133c0ef0542405c3cf80ef144a0a7414481891a961a1439286f304bf44442b6833308c6088e33983630bfe088c2fd404385ea010a0ecc44903b1088e2a3855904ad07661d686bf0b56225a0cac2a126d505f61d6866e82c31c1434a814d03b104e62f891691b3904ae2f4923a822b03740a483d70ec1041652389fb0be6064c145826301ca115c39f913b0f921f2c3e88a730e0a1c3c3978767054a022c12f806d0271008601083b11449008616080cb044604ac08a8161059e0c5401080ef190100860c1814f04ce10ec27587250e4e16cc0be86c320b604140ca85790aee03a45b3815d0a7600842c09166866303bc55d431581de2b2a167ca11148e04540b08ca90be613ac3928ffd0e7e27ea0b0cb7516722e6410b814f03060994275872720b6135c0b0412b8582088c14380cb022a060c0a782cf087604aa16fc1e501ad0b3e53f82c384c6086c27587250e4e0b0c93c8aca8587039443b8a468447019c0658115044606ac0778abb04fe089c31f423986a203520d5c64708760a1c0c1814f02571ae4317812b11a6060c13380e30d8606ac074422393f6019c065811503fe1e7c03341ff942229fc0c18263043613ac807872514e63ff4050845f20a61cfa0fec3b30cea088c25783c50796176498741bb8cea16242fc90970a9a193a08ac1151552337408a8abb0cea242408a8d4b18762a540c1814f13f610ec0dd872709d6341c09541bb81c6060c36180e91a0e06aa08ac395022a33740c0c0ef146d04564848c3b1a96039433a80ef0582291c0c1814f0422064c85b87251a0e1c5a086c7250e39032e02f810d15b204340658bab08ae04545d68181253e2d1a0c0c27514a904e61f780d6821b04e457f81390196195c08a868f160214d45548657030e04341e08f3c8273032c08a870908ae03bc53e8a2504d24a7a08ac11515b20454065806708ae2eac5a38575052a04e452a80e30502195c34891e70f961c3c0c08b7d059e2e9443c8b9d06ce1434373884f03422d820c0d1e70f9a1bdc3e486c3052a15d452a843b045a06ec11c826d030222945b041bb826e03a404e933c82732d1c56c8b1d175614e422b8a55023b09c48b041158196019c38f8115050204e432b86911552195c0c3810d023a08b49358aca823b3c2c10d811d157504e60778a2523ce1f44397813882cf15d422b8046827328940c386570d22043409c820f0466192c1318a3682733c2c10d8a37023b20bc8fe4115822a2bfc6a5828b15522a540c385750a7248bc375905b1ffa1c9c3cd865b24aa158a08ac0ef14f603bc22b8d4b144a0b041619160821b15d40c38f408197019c08a8baf0376032c08e8ad916fa2eac5d6853508720434107823316c2064c2ea928d23a61edc036870b0a662e941f780d7013f027c09b410d8d2604e47b2810d24b904e63498bad0aae158487384a502324b545b0925d117d0476116829d0d261d2412d811d028207f425140cb822a019c0dd8baf06a6032c0aa8ad908c62df452a828102ce083c1198b6104da064c0ff84470caa177c2ec810908f219cc126869f03b204fc09c87030a0e1c2c178831483ff2954136820f02aa2b642318281088e0cc432a866705be17440848ecf174a14cc38687050e6a229c0a2416782ce04345b0416782aa2b642318b7d14aa0a04136821503fe111c32a85d10212059c83190e70ba6043c5d2929b164614ca0b3c447042a064c0a4814102ce076438184f70e16174c18ac533174907fe5be90ff042a064c56c8141023a0f2c8f78ba48197045403381bb175e0d4c06581a18466043608c90e68197152456c846316fa0a045b0925d009e05b4223810d01962d245d287ed2259032e33380cb0a0613d40a2410d888e05b40b5852f00aa156c2a482810c6612a40d0842f021a0d6c339410d8c660f2c08681ff028905560aa8d18837706ec5a38b1d175a09cc21c8bab0a7219043df86ef245d0b3e299856483772b640dd8b7d17562d1c52a8b1d04e214e491786f10d4e416c3cd87230dd61c2c146814f030a42845ce82cf07122d82167c43b04e203a403680e5032614cc7538ba5081e111c8d08bc683772d1c58e8bab030a14e41168a55087609c491786f120b61a9c3cd80e9214201b49568b9c822b019c0dd8115059e1c7c29a82bb85762c02167c3150e3e0b3c20a86931e7a061c55444158d262aa40c38b01087209a420a8c3b190247d220ac22d15522c04143825b0f5a131c6038aba859f0aec1678187072b03bc51242cf851203bc21c826923ea083c4e487c30e5e1a4c51287ad146e301c24c871d04b6291a08ac1bb0ace46c408a8bd90d1e))) (q (q (ReplayFast.packedGroup 6 0x2bfc5ca8b7104da115c2f98193042a0582086c0210112028c03380cb20ca1a7c0878283049e08d4027828122a24b2c3178021021a28945548b411676088c13684570be6064c0b0c1610cb90436965862f0042043456589fb157607141368193042a05863e4812f888e0582086c57500420a048f387c90f961c14351810d088e17cc01082810caa174409781ab10521fb421280dd09b60f5c4068b6483572ba45b7412f832608540e08cd50c4d04363e586a30f921b0c5af8b8d148e09b421d80e9088e01b432a80df0ba20f5c1f783fb203e0416406800a81970084140915102da08d487340a38112195c01081c7019502260448105004204340519259175d043608680670042032c097818184623fe42e682b2825f008415b8b03009e2e641408b75088e060432a8b99025e1fb41f7837508be0f4489682f10b91060615b8b75088e4574322812f03ca4522097c215032647bc5e9410d8042019c082828122a22ebc48480ca820b008402982a103fe0a8406580a391fa0082044c053004302240518cd70146008483a8088804300840828b7d15b2405c0868baf0be60a3c22b865d0f9e1b4405183c322622e92086c0a319ba0222082d36b020a019a010c021202d041668580a38146022447082c1014602244708105157604140c08b60820b028c04488e103560224965810515b22df408680d9175e115c1248b46821b028c08281ab15b24b2c92e8b47029e2df413580ad01120434297812f094a0782086c089029e064c147826b015a2d245d281fd03c218bc22b85f310ee198422941058112028c010810501b3154c33a83b30216036412085850cda13d42dc4105835649740ff810d03560ec4082410d821a0c5416141ff850a29fa0d5c1ab168e07fc1d680a283ff028c010c0ad0042017a0d5c089121242640ff80a3050a06ac10d8ad9075a115c10d862f01c6083c02b81e5005200ac06f80d502960fec0458383173a03ac30e86cd034e4ae20d5c0a3011224240ff82850356028c15883ad878e0e140cec19d00fa4372158c22d0562015c0f2802901be03540a5814107f60e0c2908b9d1ea23d641818e0a856317a42f8923b174906ae0448909050a09ac31881830356403c02f80ef05722bda142c6b9175d07fe05189fb144a2954044890903fd041692e80a3020a29fa0f0cbaf00422f3a051c0310146022480b930704f61a0c22386510ba221ec97092cb00ce09ac0c9929d0c5e0a442f984af029e1c5c0f087030a8627ea051c089202e4c1c03380a304cd043613588af09d5028e04482b1202d02260868089050a028c1e28baa850b04349714089814604345d58b3516e209ac1428bd904f62ad45ab8b9515fe4b2c04441e1832603940f0847e850b04340518bab0cf21db408680a30f722eaa0ecc5d10eed059e19985e4821b0764086827b046a0aac125873302cd088e59d82151681059e0ec810d046a09ec1558283170a2ad43188223075a4b2c0b3828516262c2c54a8b191422115c24391e6850b061459d8aa9168228945a9826b0326115c10a85f3087644ec32e8b550f921b0c1f787e101d1059e0b38b1316162c642ba82150be6135a0b3d2cb02ce2cec5a08b53042a14e4781834d21cd059e0a78167050a2aea111d2cb16722dd45818b5b173229fc0a7826b0326061410a8cd925721adc38686ef0a66107c5e982b9179d0766018810d03b208bc5c284a3253a140c4b68223131d0af60c282bc8a07099c10c85f3095e06142ba84d78ffe3c22133cacb01da291a128c251018e02dc6ef42519c1202d474441d983b200c2108c2130421076608681d9056e4b8425184490c620ccc128845f04cd0946965929d04a202a46348609203e3a8474281850b3a12a4554425184d625b44c789ab08ae0942257ca2501da2aa2254c0ed052e46cc52392bd0f95129607284571385128e086841584f62ad21dbd2db157508f657780ed14d507660ec88b5021a08f454a8abb15522bbc581853904d609ec55a8acb042649e4375922e847b22d40ec810d04f62ad411e8b1316162ce458c81c50be61f2c387847e847b043413d8ab5116a03b407281d9144a28dc53f823d148d0a9643b87c883b31ee408641c38ebe1e82086c0a309462df45a381d9082a02b40658ad9021a15b42ba8baf08c60a941998ba506c6115404985f505c644c43679057184e0edc1ef8b9c821b028c56c84a316fa2c745a381d9082a02b40658a5504e21124086828d030a0a940e18ba48947105468581d8821b2ebc08684570a5e45821cac0a107de40620ecc0a3168e07645d78ad9163a088e0a7818502cd07660518ad9082a02b406581d916c22df4318925d16920e520ecc415015a032c1528415053a02b406584630666088c1998463089218c42c581d9048e10bc23cc3790709114e58e8a5501c63a9a20fc27124411056051936b1371103e0c289c687970f8409c43c5846234dc7fd43ad88920ccc028919b21cd0e5615c8ba4850b2b2c11ec87725bd084610e8b5e8147028c57f87090147028c0cac2a10581028e0ca80a2821b09fc2f540a3842208f414281891a962c0c5548acb01460432142c25f042208f41428aa9029e06246a583950e4a1a121cacaa9160615d497286f302fd097e1509016842308f44b68395047a2aa44b682a10196352c57b825f1596084464085f50e3a) (ReplayFast.packedGroup 6 0x119416081d114b209cc316901701ca068c34683550396053c6ce83a7024a1e8c3e482370ba2400c34a8641096606442978a570466073604281d7048e16fc1b081cc8787068c08e81d104620b4608f828588ca1fc20e8c46503a20b4416080f701e20a141ed8447199e33742978a5706aa06141e182370aaf0e140dac0e706f206d21e1c465202e11441b484710eea0e243ed428585a203c407b8465050a405a168c1a3170a08c408e41d18aae03dc0788465202e296c3b68ccf1a1607841e186910b6e28fc30492f109563b3430381d107f60b422abc3c50aab068c08e454d86d60e24005454994b212cc52b4547886a10dc50a45438bb62772194c33d07b60ca229dcbb90b7914a621b843312a1140e1818fa489af0784346442b9d9a030a08ec1cb023a0eda0e2c3690389047626b842b018a140c26b811d05da10ac06283a712e625c414a8df50f92400c8c280a926460e144b481251156257208ec4d708560474062850384ee2ad4078895b23ca1f3c36891311295047626b842b018a41d44b982951bea1f3c3a8844d07b6250c21b847112de0da44b48ccf19f614bc08e895c89af10ac0628277156a03d406280fb074e02a43048a0113e217c444a442b818a0a6c7fd80c485db10d421b8958836b18cc23181b4839710ac26b81cb0836074e0e980f501e2254a0e9c89112d5072e26b842b076e072c07a80f103a6254c7fc8a75053629e430687c92006060417688ab14ed074e0e580f501e2254c0e984652659074e0e580f501e2254c1188451170a283c53a82bd14f1072e57c81d315da072c1188ff913f2092c14d8afd0c1a1f2480187df0e662bea0e9caf913f203ec4b58053152609dc4fc8271029e08c4071850315f618b43b287b70f7e1bbc20b810f010a074a283cd210c45140e5498185029e08c45c29343201a2bf20e9d13503a632fc56444d788561fcc26b44db86d6002a26bc42b067a050c1278ffa895f1a8425944a990c225c2245c86f12dd121e0a781850cca12ca0e5c1cb12d510ae12e842b01ee122a215c48704bb10ac07b842b04ba0cf40fe846507860fbc0428ba301e234ac52c8a3f09520b0416d88130c0e114c2558a5a895303c4528833d07de114416d86070ca6114e1f18a4e8857114c12e833d03fa0edc232842b095203f41f780851a5608dc4f8821708420b0416d88130c0e002c3468808895310ac234c0fd13fd114e12e8ad508660cf40fe83ef010a34ac56182db0c0e2b4c1f184ab1f7604b456f425d88a603dc12e846908a512962c48915025a118c3dd873d0cd60a742608c4484bb07f42329017047b117c11e825d0571114e22984a395ae122e07e89f8821709fc085444b886a10dc4ff42d787ea0b5a194c54112d50bb621a844a83fb0edc0fe80f701fa27e40fe80fd01ee27f40fe832901ee03f423289ff04d210d40628187050e0bb402f83690a6a48348fa8a01042e0abc4f841fd83fa2b6c0788a5683fb07f4243cad708d303c452941fd865207f41eb80c507c60b6c00541fd88ca03140fe845101e2296421a845300be0da4329847114121dbc7fe860d14b60abc0d041fd88ca2b7406289f303fa2efc31982af0572017c2eb81a1151907f64f98275086a1194229805f06d207f2229c2ed01890ca61e180c485db206441a42db86ea0bb419482db10650b5e17682d7065110ae1e1833c862347f41888c06881f18cc15c43bd877a061c0c18a96877b2b6c0c28a8c876f0d5454e80f114310b5e16b801686ab22341db8355046209dc21a840f01e20ef48a88a1b1ff20a6c515805314420214956800b25f20d9425543bd881e03c4228823104ee10d40428a03255a002c97c8423144e42741de8ff91456286c12591f903ae11a43e44423886a12cc1b591ba883708c408fc11f0565103e118827722a22a7c7fc89ed04960a6c5578b4d24110f462229290876f22341aa83c5155a03c4514435586aa03dc0788a1c86ab2a8407e89ec862b33740f0431189324802182c7f923c90bc643387de85870ccc64f412182424c4a158c5f10f0908460c28210850b0f0c5294267a4d21dba124c445193e0b5421285e10745050e24580010fca050a0e6c333039a327c39e8ed90b7908f624581cd0855088e1ed81ff8be207fa108c44f0aea14e48d641e184fe07820e6c5870666130415a81cd05ba31520ffc57506d219620fed1bb139107862f1876d0d3a1a420e3c68d1ed507168dd884c82c709ac07481b102c506f60de81bf021e01b40a588a301bd07061f7882a835710f4316826b034a48643db87c10e2e1a9c91841a983260a3495c9154834b14f48b792188333027493e415f829e14dc316815f034a103a0afc62d10d606a48b9815e81130584044417d801a02aa0b0c1610622227a0b0c30b062e0c6470940cb9c5e468c1828e1e8113304c71640218042014c044876d019602240108161033204da0b0c22f195e09347fd410d8836108c0be87ba81130084065925901120edc0b08089021a08440d584af00e609b4133823d24f210ec36080e8821b0224086926e835729ec51289fb0aea12a20b0c02101960a0455a410d80422094065d36b0113008404480a38aaa111c06588550bbe028a065c4470bb22152051c355056a4b9a044c02100a6028c03383c50112028c03380cb00424b2c14091510c5e4194141810d14f6)) (q (ReplayFast.packedGroup 6 0x10cc4f9845101ca01ec5178a0904d611940a38a59108a18b42ea87b720022874149814f0e2e03ac0c9808b147e0a746bb874925e217a42ac854d041e0fec06e4147808e042c04d89f3141201ec517867519da2874120829d037628fc13283b48217011c52d8047141228740a7809b0072294421989f308a2039403d8a2f04d6270c51f822d00ae00a4013814b01be035428e83d70116181c23886cb0c79026e023803914a2295c4f98a1d1412061429c80e500f628bc04d81e507f64ab406b82db045a022c1da82dd147d026e1b4843313e611440058453081900e602389f308a2039403d8a2f141209ac01c8a1d0526053c04d84630b121cf42bb880f14b218b439887b720021c5c07581910326022c51f92fd045a0a74202851d0a76080a04dc047141228740a7803913e61144072807b145e296c04d8a5909c205fa04dca2f141209ac2a98167138628fc11683c70216035201cc04713e611445048a57143a06140a7900d14b600e421885568073011c4f98451143a282452b8185029e403452d8293104201ec517814708de0dac005819d0d9a1bd43d480eb02f644442b8808b025200e42b685730b321d6c1da9131147e04cc11686e90412026c891419d88c618cc50e89f320061524224819d076a05fc132c0e501260b720cec3330dc60b5a0a3c04713e628741498451141201ec0a386cd0ee203ac238808b07ae0b7a0a3c9f308a2287452b8185029e403452d8a2f04d6051c0bfc3ad147d051e231863313e62874149833301ca28bc0c982150d2a47bc5f090790769011e07e804681b31cc4567409d813a0672023c0f7028e0364235807b13de27ac02389ed050e060c0a7821b077213ac08f87250e5a19d4379875102fe15b4676824103760ed4978844d08e24534303404781b211ac03d89ef13d611a41e189ed0306053c023856d04361b1c27d84eb0aca0ed439680a10ea20cdc0058607110d051e06c89f713fa0da44f5853903120994235807b13de27b4143814f0d0a1c94393872b0de6416c352817b23b216bc8508129021e14240058147045a15940c992f3081f1a14396875108e2100c1eb82da81b303dc06c856b0785036620784650582099407b807b0712086c4f68183216e1c9c8018a5f01b2047a2bbc5530cea16fa2b5c40f08ca0b0407b807b071227b40c184fb047a0ed2207c0f70ad61134234840f076915ae23282c101ee0d840c4807b071227b4143814f201a28042b5811f0892155a201d2f1080504ae7fe8d9d0cba04ac1da42bf87c60afa2b0c3e31461135e29987b106a91296163880525e111b697883e308da002a251c3e314cd11b60f2918c88d710dc21989f688330fbc16d440d88e21dd435290a0880711c43bd872f0d09100615c83b487130e2455980f1145d0ed625180f101ee294a1c4c0f701fa27ba1aac2150bea0f0218acf5302b63bf216ec28d0326113410a83db0bea06a40f9840d1b550b468778a5e856b053c07181aa84ff053c3e486950d8603a40d781a7027107860c184fa83b308540c986b283a346dc38841c387b6070a0e6c5f10bea29320e1c2150f31042e1c7901880f7155403d843302164c441e282368217068c1aa81cb039a042c89c807b08d611b421b840308021194160880f13e60c546678d0b184e295c2978a3f0016061428680930bea16bc0e183b4821701ec2368437086a119415080f7058227fc0c182650216333c6858c2706c214bc4f8800b0a1a200438e41cd80f610dc21a81cd03a208c41e282d083a311940e841cd88ca0a8407b81cc83a3078440741cd83c227fa03dc07b0aa904b629e865f0f8101ee0e6807b053a245403d81d1023a068c0e5857d089a11941608361025a002c2118388825b160c03dc1cd0346072c03d812d074e1292096c07b039a068c0e583a703b204b42c48ecb232630dc2b485be83b301ec66e81cc80f7074408e85650346072c2be844d06aa11941608361077a01ec005836b084611c408f87750ee609fc35286a3056a08dc28685f50c4607642d7407b8346072c1d3823307f6037406f807b01550ad62eb836913e611c413287790ef5073615a8227032e074408e81a3039611342be83c306aa15dc00580cf06c20e9c23282c11b3a1f243e790030ea211c43038d0b09ae047c13984190c82174429781cc856b119408e82c103460d540a781d1078618bc0e585630fa20a542b286c713e609c4071872103220e9c3048577089a15f43e7875108e2181c3e490030016033c1b081e1088a3b3426b811f083219042e8852f236a073416e820f056a158428485b88aef04740d181cb0afa15dc2c1c22705b115f61d392f08aef15dc0d181cb023a07442bcc3fb078615942fb83a70c12021c7ee457783a204740d181cb0ac61f2480183c306aa0a5423282c106c212cc108811f184e08da2b2cac301fa27c20ecc52f03b10f0e1e18ade8ac749d407e93088ac32b7c56185f122ca1b52234c44f177e0f0e07e8a008713342c08f436193fa03f456d428582fa015a08fc46915b904760d1811d0462047c89c83c50509074607880f501ee0f0c4a683c306c207442328389058115363d586488713153407880f714b211440d181cb074e0f6c1c484a50ab308dc30386528a9b03dc0788a5914ae12cc3e0875108a21534238838908a50f0e89c8361878603dc0788a5b052e) (q (ReplayFast.packedGroup 6 0x4b421b8445005a00e403d80f11512059c0008a8f05722a4c2268159153642543fd8a9715320dac1624159805a04b4078807b02ce000415c8a931512056454c81c3075a2a2a0acc02d025a03c401c816700020ae4549844d151e0f8c21b930702932a5c0678a86825b00e4016812d142a151c4f5845100f628140b38a5f14161f041f1875108e20dac11a82d7142504b60168039260e284c13d863100f628144f5816714160ae450784d722a2281a041c27b0d0636bc013402d807204b40164077845602749568083002d00b603b80f1001600e40168f630cfa08d403b845100f605241358159086a0f8c2ea8a5f0f6e1ef43e090011ffa1c1c3518751033a11c41b2816305322ad412182d71c8e29c20b1c2d71485056601680391ec61a0c33e823500ee01ec54282d7262229bc1b280d7038229da0a4c02d00723d8c341823500ee114403d8a3b0ac206c416b8a32805b01dc078802c8247022c659402d801600e4016829b046a0aac130812300ee114403d8149150228e421a85d50e620f8c3de87c10e0e1a8c3a8819d08e229241b283ad1035052601c802d046a3d8c091807708a201ec0ac81490296410c0b183e30845058e11a814b028213e428f84c7099620440b183ef06ea494c9a28a4b14de085429c8f5e82c7204411a814b028213e428f84c701ca29dc26b8a4b013a28a40a78293030a0e149888a6f037614e43b88cf3035a3ce20a4c07b007201dc2288159053608d415582430f26058c0a4842302c30f5c0b04149902205220b1c29b099a04ec82286bb024e0814376800d0106476a0a4c50d02920fbc9298f5d042a292a0a4c1491fea12d40c28a2882b328ec2b08422824700e415b802d807211943f88039046a01dc03d846504f6111c1e78ab50506439c087879304fe00b407881231472292453a8265144d048e072815902c6048c0cf8211143d00b61f7837501be00b41cd419f81ca048c1088a2309ae286a0b1c26b14e228ac5268539029e061410a819319b221aa0acca3d076e08445194077807201dc096c3fb0ff901de01c8159212a00e40b1844b02b201ec00583e31ec608d416e812d089e06f411d9151048a015c0f281c1005600a406f80d50282052c1c182010b6e16d430e8c6100ee067c2e883050e6206c43db8aa5202a2bb2182c3e315e62ab457d8365258e04e2096caf5161221cc1b2812c85bb00e411a807b05af01442228333070a466c04e814122fa052a11dc44f07c6051c0d88365104d06f62278abf03622ada0b1c03911c2056611d826b007206f47b182350cf2112c0ac89fd160a175439887bd0f821c1c35186a7033a2b349298af9089a0b14074806d255a035457383c72199056601c81bd046a3d8c33c844b04760b5c16e810f029614240ac800b07f620aa0acc4b30f821a9c3df86ef0f7a1a8c29b836b095e06140ac89ed02c617541f1862a85bb12cc3df86ef0f7a1c1c13584170baa149c54f809d24a62a9c22683db0fb20e1455242d7807206f47b18679046a08ec4ff8aad060a052c0a084f905ae0fec06f807d20de494c57d83db0bae0e1457942d7846a052c0a084f91ec619e44ff844b00160b5c1f192530bae2bec16e8af2860b2ab40c28039046a01ec182800b07f6037c06e8083024e146c3fb882c860b01ec3c9803913fe08d41f185d715e60b7457d83ef06ea037c016934485bb112c15e83ad159d0b5e56782150016147c1f182bd098e2bec1f78ec51dfe056c7af42bd87c60dac226920f06a906f601c84650fe208ec01c827b037a27f45838aab01c6113c0a788a9156a2b320dec447007209ec03d81bd046a2ad487382d707ae0af216bc03904f62ad411a844700f609fc23582a500160fec15ec0df010600b49698654854b113c1b580cf10d909fe13d86bf04e3049c0068384837b111c01c827b047609ac2328a01155e038c0a78185046a2ad41e78ad1050608540c98cd90e321c1c35181bd0ba21954297886b021e439a11dc03900f62af411d8abf090e0eda11dc617157a2b0422782bd076d05f614b8df523f21cfc5078a070bd208ac14c91510142497a06bc45107b60c12013c057004e00ac06b8d0f02f9080e286836b0c461fbc2d341bb88a211c407884db150106c64288652833b08540c981bc82ff113c067800a828f2bcc57a84e1158d048e5368a4314e229a40918a208217133c2f34109889a114456b409b8a7a21a2023c30f1c4d00e604d810b0072038c023807b08ca0b041c480f1046e09c4550814f028e042408f9219035606942ea87bd04760a3435e87070d462b0c0d8822d037904262c48447076619d42088ecb112604220a3c1e5029e03c40718bbf078622a4561814707de40c20a3c2950c5e09c421b80e3076a4bc413f8df48217026c01c80e3008e01ec23282c1071203c45508445047a0e141da809d036a15941e182a50ac5026e01c804708ca0b0407883611542026c2438adc8137011c01c80f106c22a8423282c1013608dc29c83690bae107c1eb86f103ca1c8c25283408137011c01c80f106c22a841de84650582053c04d846308da042c1b5817e821718c40a3810b02ff002c0b3c38503ca0b541fd837920cd042e286810a828f10dc3ba8471089a1002085c3330e961a942d685af0ada14bc1b1816705c60b1c18f409b977e403456f40398216026c023803914a2) (ReplayFast.packedGroup 6 0x3c457a850d06d60f8c21b826d042a064c15e8afd005f111c1f78375005e174431587a90f5e1c143a68751037e11c40368407067e0e72017c447073e00bc1cd40f7801e03c458340d9816601f40139325001e03c41f1800f086e009c1528acd022a014c57840b381b201f400783e30165036600780f1078502ce21b80fd01e22b6c0bf8aa080fb002c03e802700a602cc013800f00a603dc07880d908362ada06cc027001e014c07b932501e20f8c21b80d908362b0206cc365076e113c08a829508e2036455840f781e20f8c1db843708d20f0c242838908e20a5406cc267010502ce013800f01e202cc9928147004e4c94007843701b22c2456881c3046a070457e40d987c60d94227811508e2416406c40b381e203f456e8469090a0afa03ec00f01e203f4013843700a649642348aa115aa0f0c24283e3052a0454238856502561dba007c027001e01f4029812f11fa4c443b4804f026e06d40598a5314b204d407b8388826b157401340f78386027451f40b381ee009c4fc89ff01660f6c0e184910aca17a444d40878116021a097c027001e01f428e812f107e41946b4932a825f009c007807d0a3a1194442835f265502ce2ae89ee810f0fec16f407d804e003c03e876900a608dc0058027001e014c03e88fd262216243b4813701ae0d941f1808713e6296451784510165021e07b89ff010e27ba06bc23306a21f1a043c21b0e6217543de87c10d46197c315852f25dd01f60058027001e014c03e8a7113ee03dc5289325046a3d8c5218ae1010e29bc2708a3280fb009c219836501ae28ac2518a0105261144238876f200204dc07b80eb14b6022c11a807d01a9035e0138137025e10cc1b280f7089e003c1f1811501ae11c404187712006027451f8a2d046a297c5708a4a825f045404e89f0822b0d9421983e30955003e08a8027001e11943ee87f0822b009c00782b7264a04bc09a8a4915060a3c2f992090f961c3c35183c51472064c10a81d903e2022c0948235022904d60978451004e003c9928135030210cc1b481ad01ae08d40918a1b148a479c3e7875108e20f8c20c800a8247076409184aa835b003c0978135030210cc1b48027056e4c9452681ad14f2066611a81c08303009c0078053056e4c9413c8a21148629c48f381930be608540ec87cb2276022c3518a69046a419465b824d106e297497f881f0eba18a209ac027001e014c0978451264a0edc09a843306d206048f387cf0ea211c40cc856101ae04dc51a804f036b0dec419419987b6020a0c0c00f056e0f1451e4135834228ca097c9fd004e003c15b9325025e014c50089f113da11ac4fb85750be607641b4865901160f5c11a80dc825f06044f7400f836a08dc219812f14ae27cc1b48451026a003c52c928d058a1f040e58a52801f04bc09a81b5046e295c0dd802703ca294c0e2800f053a18041168199026d003e09a812f147e08540da82370376295c4f981e514a611842288369086611c43b986a306ea0fbc223841900161434314862b0bd21744896800f073d079601389f306d210cc0d68a3f03a3027409b41ad88a20f6c0e88532826b04bc0dd802708ca28bc13e81a1032e089c08686930242096a086c29d026a04340f5412f837603dc0d689f924a606d411b843301ee0d841b481ad03ca27b44fc8287030e0ee44ff81670e561a94101846708161024393821b04c6009c2b28193025e27d41fa8f1a825f4284297812e8407059c396875104c6103c97b847083cb03dc4fc825d13dd06f613491f6835b06d411b80f706c20da421983a7089a27b40d6838904c6100a0d6c0f706c206ec01381b5046e27b40c3844d06d215f40d689ff034233940f541bb836a08dc21981bb14ae27cc5df8a5b06d206f45298a1d0c1a1f3c0e5c75108e2071620c8452837b296c1b4843301ad06ee07b8361140206ec4f688430c1906ee07b8361036a08dc4f781bb04ba27e20ddc36901ee11a450084330afa22620b1c163070906d619c802c8363145424541ad887207120d2c6570561067e13981a482fb04642af416784c61a120b1c4450369056603d8528821b091c086414988a20b3a096c54500cd033e1db8b3a8107068c0e5407b815a150201cc053004d00b60138053046d009e01c812d005a0fec415822b004d00b601c8083005a04b40ac807b0016033c84a814901e2281450a8a170e6240fc0be414980f62a244f58a9915222a6c1b2844f057d033e0058083005a00e4096815900f605240b180f108a228145068a13142a0d94067928c82c7056403d8a8913d62a645488a970fbe21741b287bd0f7e1f0435186a50ea20f8c2ea847104064a3a0a4c083005a04b403d814901e211445028a0d142e284c50a826f253e280a0a4c083005a04b40ac89eb15322a4454d8a970fbe0d9422780cf8f821d444434083805a020c067800b07f60b6c54980f1141d033e01c88e10072111c3fd802d025a05640a480f108a2285c50983e3019e280a0a4c039088e1fec0168a9b07c6113c0a440838072111c3fd802d025a05640b1800b07f6020c0b380f1141a285c509819d86d2035a0b3ca9115362a1c1118a9682c700e422387fb04f600b4096815907b2058c5488a9b06ca12ac8a88a8a82c705640788a0d142e0d9406b41498072111c3fd802d025a05640a48a9a82b310dc2198a0c825b))))) (q (q (q (ReplayFast.packedGroup 6 0x1f444f830f1f1501f618d932080f7085493c402d801e4782013c5370a6a2c6a00ad15d001f0054007811c802b009c007807b01f602cc00a80f105a2257a013c00f00f603ec013888a802b003c016801508ca405c983807e802b01ec00780fb016603c4071802708ca405c03f895f12e606c413d860d0f92043400a8877156a3c6203dc07d001e020c07a80c5010603d40138a0100f60f7409781d28107251c059894301061454043811d826a074a041c02712b6113c21a91a717cd01f6095811d004e01f49838082823b0474095c00f00fd047603e8147082a003c2aa802d036204740aa81d3215e18343e586a3025603d44f882130be60f943eb86290ba20532095c00f025642ba0aac00f0aaa047401681551296250c4a386d501ca014c3e488770029055607a84e2829b458c96b4147801e009c4ad80f52201050e10e83ca826b00b4097c143025b039c1c2412b805a003c4ab860d00a61f344a286f70e81048e0aa8308804f009c03e411f8d2639f208ec11d10e9009e15b8026823b03ec07a89ee804f009c0b1807a822b0ccc26082ef0a95009e013810d80a600b2084c1092059009e0139095002a01fc0d884871111042677a87b681fb13e410440d9839a193203fc0d900fd03de0a78694814717c42fa8b80810f028c04380f501f603160078465202e04744f74087810e028c07a80c5001e0f7488040d981ea12a2062c0a301ea00b4007807d260e12a2051c00f014602ce2aa88748147003c016807d01464c1c33e807f0566070c1148f1901e2252a051c0a3001e00b403e930705da222c1b9923f01fe250a051c07d005a4c1c007807f92b203c44b8402d801e0cf40e980b300fa00b4078800f00f601fc09684510a2a25441b480a3023a2522059c0870107020c01680f1001e01ec03f812d12b2256c07f8555129101fe03e82b700fe020e007833d03a501fe007807f005a03c403d851502b2256c0ce895080ff003c19e81d3005a003c19e807d0b9e0a6405482b701e21a0c03d90f10c1201fc754402d801e01ec19e808300fa25ac226896f12d2250c05982b7005902ce007808300fa01ec4a1833d12d611344b78969016600b64b88329005902ce03d897312d225bc1b4843304f60ca42558ab512c5028e16289588107020c043d09500f9020e03d800f014602cc0628087001e01ec041894312d225744af897306e60ad44b84087810e1a0c288800a818b02cc051800f00f6020c0ac894312d225744af897306e6038c0a781ab12e2173c194829909563c62059c0a3001e01ec19e808312ca25744b5895f03c225ca051c00f00f6020c19e807d24b2074c4a1897112e60dcc91f408786ca25a2041c55512c101f600780c4805b10dc178400f804e00b43ee800f004e0e24017c0d7026d003e00780f1005d00e62c4846304aa10140aa85bd0a2e0c22017c02d004e1f7401780d9005a00e400780fd01662a841ed844d005e003c136843701c6009c1fd8163046e0da416284711ad63eec08f876f0ea20d4c3858565042a064c2fa828d047e3ee40f8849b0cc605c47904039804e00b40178589026e0fec04e851d265616f4197906302da45ea016c039010e009c016807d08ca020c5608ff904620acc2e686888107009c043802f026e00340da80a301062ae2051c027005a4c9403e808700a6113c007843707b621c43e7875108e2028c1b481a1156d028e99281a11579021e00780f1010e009c01780a3026e2bf400681b48147021c013802d264a01f4017800f086e04dc0068053036a2bb457c8ac906d208d40914087801e03c4013802d264a0e9c30483db00fa00bc0438b0715a2014c2fa8af506d20fec7dc4087804e00b49928087052a0a4454f40878be2009c0169325074e18241ed844d001e01f401784371bea1f2c3e7870f0ea211c402980a301ee0da4563808703b103de0718acd07f6213c79540a3954a0da4555402d807201f4016802f0146036620c83b48147003c07e843707b60f0c1b081ff154101f600780f1004e00bc03e9325108101f6007807d005e028c1db83890786020c1ed8d9d0f92400c06c81df0af1028e013802f009e003c07e807d026e0f0c08f8aa1036a0a54816923d076901f60518026807303c4007402f801601f401387dd01ee0f8c007843701e200bc0d181fd089a0d841b584710ee2400c08481df00720362084c44d001e10dc1f180f1004e0d841b584710ee61a8c2b285f50782083c1884039805e009c03e8227021900be00780f101fa03dc1f1807d08ca0e241b0836b0a1a00bc08f85d5205a4cbc3de81090d460abc31582150ac900be00780f106c214341b58027071209b41f18437050200e401681150aca08540c982bd005e0ed208ac02706a601f207bc02700a6003c07880fd154201f407b8ac3051a0f8c21b8027090a0454041844d08e21dc48018cdd15ba4a2c756852f0ba205f208ac00f046e121407880fd01ee2b0c01383e301c60e241368215032623f456e862d205a175437c87b70f7a1f042f487170e0e1f4c32f814d2536090491140f7801e009c44e80530712121407880fd07c6242456e85d5265e35dc084407d80fa002a06cc02701fa03c408f8ac3205a3ab41c480850ba213f2059c0f106c101f6059807d08ca1fc403e802701664c9406c800f01ee09e40788ad100a604540d08ac0822b) (ReplayFast.packedGroup 6 0x351a065c0cb06360c641808e20835301340d485970b2a3c921edc14b240205021ecc0b51b9d0f3e24b87b4879744dc75c43c581da019a1e1c1f1243207aa1e0c5b50d110ef61db81ba877303b40dd43b781da04d21dacf2f0b2a3cc21d9c44300410ec6074807307390e7e1cf86870cfe2f721cfc11d0cfa0afa1cec21b01da060a1c4c43f1e3d0dee289883086eb43e488c43739e963d3c17e8e0686e318bc316811c86db089434b431d9cba02f46fe430186360c0471d431b81960c6418b82ff1c450c6618d83190a05032e06591a3063a0c1c7cc436586ca27dc07c8ad4861f110c450430d861e200c186884686d7490c85240f180160d9c06cc0f101f203b456d40a381b2028a1b4c3f71cad0d96079836481b303e406c436581da29421a7c4d50dc10c3e401834f061e0bdc711434f9c260c0c7b843478c1200b47f740c5818a295a0aaca6d02aa019c0768af082ab47140aa40c5818a47140a640c5818a255a19ec021057d06960d29267030e0b5a197c203030e0b120d2c18503120562051c1a501462ea20d4cf3f0b463f42083c0210361023e4f5808f128a47140d4408f81e62824197808f142e0cf45098a0b0352041c50a83470ada19fc22e83c9141a10e429a81d50f36400c6e8873114090cf60798a090352023c50b867f069d023e22b8297067a283c0478ae323c90cf676981a8865f20ec0d442df859e0b6607682d0849b11048da41fd941a14dc53741dd90ba2a4429b8af2838320f457840ff942621fc536407d865e01f206bce770c75022601086928103132c26885c2805f00bc044808705be03fc603926d093213e428f808101ae005a07fc2df05b1027e104814d01de07f2044c2df038100be017809f005e0b7c19e402f84f20b7c155829b00424c94029808904fa088c13382ed18ca03fc01782888113014c16f82a104f20aac126829b264a00b4304802105661a242c88365042a04dc04480d70435022610a814901ae02240f281dd1f950d960ab8f091eb2063c380875505620bd441b8f4d061e382a16fc23505be08cc04343619c2a38c417b8e2486ab0c3c17e8eee86a71f542cd859d0b4a3f7a1a0c135047608243ef8236867f16f487685c285bf027c1f782de83930004371416f8392090c0b7433d87de037219bc135040603bc15d4269801e09a48fa40f5957a28e407680f4801f003c64d4021801e0082198c00f1901019e00780668653003c634431f801e4b2a188c00f25750c260078b2c860b003c8d842f1801e4972177c00f21310bb60078b8e85bb003c4b642db801e25fa16bc00f16150b460078aa8859f003c4c742c5801e2d6215fc00f17ad0af60078bcc8577003c53e42b9801e0fa2158c00f06e10a960078b408517003c5234289801e2d7a143c00f171909fe0078b7c84fb003c5cb4267801e2e62132c00f1665098e0078af684bb003c5394255801e2f22122c00f174909060078bd0847f003c5e9423b801e27ea11bc00f15dd088e0078aca8437003c55d4211801e2b62104c00f15fd081600789b88407003c5d641ff801e2e820fec00f175507c60078b1283d7003c5b441e9801e267a0f2c00f16dd07860078b6083b3003c5b941d3801e2dd20e8c00f13ad073600789aa8397003c4f141c5801e277a0e1c00f12a906ee00789e0836b003c58c41b1801e2cda0d6c00f152906ae0078b348353003c50841a1801e29520cec00f14fd066e0078a6a8307003c51b4181801e0db20bfc00f16a505f60078a2482cf003c5aa4161801e2d5a0acc00f168d05560078bca829b003c53d4147801e2e5209ac00f160104c60078bae8257003c5814123801e2f3a08ec00f17b5046e0078b5a821b003c59c40fb801e2d2a07ac9a1001e47145b840f194ae031607989fc818702cc07980f913fd02ce56e800f01662eb41fc89bd01da2962059c00f09022eb204ac6350c6e030a040c27d0466046c04084590a26066c0f44089801e2e6410a8b7480f30d6403c4087801e00e452a8087163a2d1c56c8021175a18b40718ba516c202245be925d018902260078039168e29540438b1d029e2b641498021175a038c5b081ab075a2e82043c00f15b200845d68b61174a07445be853320761c3201cc00f010e00e48e28089001e086c01080950166003c9658a7d13f6291c512862d018b17d404981a8812b003c0108095016703140078c9b087a0ee4077818315510256007809d0436008453e8a2508420e145354087a38a03c201cc00f0106025401c8087238a003c059902d0f861cbc0b383b08167003c50889fb001e0a240298c650772061c5124039816600e400780f101ea03bc2968afc81eb29e453a85bb141d00e60078083007202568e282ba8073021c059808300724714007902d01de1ef435187070f6e10f40718aff152a2c0c07a800f0e161754316821b04c630ec56583b90bea064c29384910c4a1d9c38b81f109720f7c04a8171026103d6231858904aa10142a881228073003c8e28a7b142229fc00789fb001e014c63287310f6e1c2c2998a47053a1d2401c85e914c20f7c2484087801e471404340b381064714044800f016603c653980ef15ed02ce007828b1bea1f2480182c1016648fc062c0ef160102ce0078a7d0e62014c6324089801e021e1988a368107003c8f5802080fb01f4005407f8a722b5203ec08902c2)) (q (ReplayFast.packedGroup 6 0x17473d803301563acc27b804a80c3017473d803301563acc1918eb109ee001c06d804b815a001c75b822d009641ac75e405d81563acc1e680df01563acc9a58eb1003e0f3405680071d6e033403080430d5a417402e8ebd21060502055c0071d6e0444183406180c200d475582010155037e0888eb306463ac400f84f7015a001c75b80df210204f475e8eab00ba00d41924111815a001c75b81111cf60eac15cc03705ca43240244111815a001c75b82b9019a3abc02481110c3e3af215cc003064200dc05680071d6e395400d80430d561ac4808876305ce0bd415c83a70c123b0433188571d750b9e01b80ad1caa006c02186ab2162001c75b8e7b07560b92088c321000e205c1738eb102221aac8589011006e0bd48c983a705c90bd60ef820105e90c86056800706423ada173c01f006e02b417383258e761ad402143219d7e0ea41cb874306171d8c15c42e7800e3adc02e8ebd003e00dc05680430d5642c41cb8ebf1d820b9c17284e9074e443a0bbc01f096e05dc03386ad06720c9217aced11d55001e1908eb10616378c00f80071d7212dc17a878720ba1e2217ac3271d66001c75c83211d6212dc001830b06be44dc75d84df05e90c9e190800705c60a92190c3270616378c1908007189a0e3c03380bd1ca90c9e1fd830b800e3ae46f180bb0005001e6f18003000e3acc01b8303064e3ac400f830b07fa0e1c24184f11d5604f4757839306261cec35a80c700850e4e19c80c700cd0e1e0038eb306060c9c6b98eb0864b4174189430b9d82001c7598303064e3ac400f80371b0a215c3558ebb004242c41858ebf09da0b9a003c003064a001c63d816b1bc61d5c1c38eb086ff0efc339437380421a4c760436788b60826076820886c3390c7e083031f5504162f4810486ab43c42a1435381e6019a168c0ef031a0b421a7c237035a10841684349848a37d4098433d81960e34152427384ea09cc047425784ae10aa196c3f300710cae01781f1205a023a17ac2f50a1d0ae617a82b885630bd415842cb85ea0b2a166c2f505990c4e17a90b280930bd402442e785ea0b9a172c2f505c9060617a818080170c4c005431b87ce002a164c2c9001500fe01f800a860f0c1c00543038606002a17fc2ff00150be617c800a862f0c5c005411588c6045218ccedd07950c362da885a8617198c1e04039854200e2180c3b32665057e139815e85fb0c2c00540fb81f6033a17bc02f24cd0b7e07a857b163d0b5e16e823b00e206b409a87650f821a9c16b8ffb04350b5e09a843d035a09cc0d183b083bb077413a843d01da088c095821b0e6201ec3db41dd851608ec0c1814d0e360672049c5f708ae024c6388c5b0e8907060ee81c0853f0d4c2cd83b50b3616642cf8f3685030a941af85c082d713dc0b2c07905e504ce0b2800a809f0354033821f0725011e027802108b6445402340839c6602f4737404780420ecc84d848f02660a0402386e105ee014c318808300ce05ac1bf914682d7002c01083b30502417c91b8053240e0a9430e88a10d76036416f80bd06ca0b5c1b385971c6504ce01083b30502011c59e86e0808f0c0432280210cee0c34029816d05fa020c033852f00aa05ac2ad82f7246e481c1d982810c62445c0ab800b002e0f4c03286dd228e0a7c02382a503be147c27c84dd1b5a04cc1b383648267000c26181331dda0d546f9413388ee04cc8098e0e861b00841d9911907660bdc322830d002d0bf600b82fd05ee0ecc1808645061b0de41d14301a466008217ec55b02da008491b8053240e0ecc84d80d900ce1e7406983da85ef0a040108053222e40bc1a782e08143028416242df817a0d82023c04705be38641818f84808f3e7c0238f7685bf0bdc17e8e34838f00b40e3416586e6059470183031e910b5e6fc8dfb05ee37da15fc349205d0a96195830d00150a0e1be825884d70fe403342098942019a0ead2370041071656b80ed14a505fe80382e08197032c94c4167a2be04f4196800b027a032a07dc17f014302840ea82cf005e0b5c0e282a5041201c42b787b71ec603ec168870b08c214cc0b3420981420754167867d1ec5071605081d5059e071496e41d585a203b40be41c588c603ea050c17d05be05fc08d817d205a1edc7fe81c5054a0a64115915104860b4447c873f0142059a0e2d1f905a105fe0be814782b203bc16840fb8cfa01c414d817d0cf20b1401782d70eca1edc385843d1ff60b4406785d501f60a940a3853323e2059c036816187de1f9a07dc679058a0a6c7fd80cf0baa08d433e807102fa00bc16b87650f7e1a943de86a30a6e02741c2817f0d7a01b43f392ad07ae03ec286850703a901ee03d82d0814302846f8414d851617cc0ce4147854a0854067409f80420cdc010809f037609f411a813501ca051c0ec802f036209ac159839f08ae270c0a782c4828f218c7fc839f050604d422b85f30cba1f3c36881470fe609020a3d1310269027e0108135004203b415d4071860201c411a809e80e3027c0388161028e0a6c5c282bf029a09d47fc80f5032640b42ea821524261ef403687070d46149c08787e71146052a038c09f035601c400a41ab80421a220b0c209067a053418c809f053240e40d58161052603b40e2831b01ea0ad41d681548637461404f4319813e08ac180c1c5041203b40a6427b84f6) (q (ReplayFast.packedGroup 6 0x1fe1b28539011e03e4076807e830737341c88dc88303399c0dc8f9e82fb34743ab8f9c82f338f41818fa682ef3474749417182e248d41818e1c82e338ac3ab8f7a80bb01747cf8e351a3a3e120b3cfbd0eae39020afc0e11ab638c203fca8d00fe2b6a0a9c00b1a3a3e9a0a8c75724363e320a6c003214e0094707405d80ba3ddc1818e1880bb1d5c02e4143838203bc04d404380861e0a07fcf591c160c0c7a8409b81fe023c29c81fc804f02cc013809b163d048609080bd015e3772090c3d91ca1026e29b809b02a9047e7da8f9b083a3a7208ac1151f1e3eec3ab8e3e822b04547c4921b1c39045617e800b1c7104463f5901681f7065c090825681cb039403840df81f60b12043c087202e0084157803901be008480b802f010e042e03a82c1066e0b4402f410380e21a4c072c3050ace069479e40878206039480b8d77010d040e01080e5202e047c04340f78042080c90c83ad03fd039680b80df202e05640ff82270042080c14e802f0e92499c0a7819f021e0504290823881bb008410187df0f7e1bbc017841f24cd02460768074811b03bc03ac075011e00bc0484075811a060c03a828b012205f406e819b01bf0d441e3822701a9037603780210342063415d409180de405a046c075051601bc11d9017072a068c03781a1007203cc0e14075822a01bc80b806f0342085c31c81df00ea00e411981c702fa10840b1819a80eb0fbc415812f00de068411d819b0bde08cc0c1406f81ca425406e828b01ee060c06f81c30426039415b82bb04de064c0be828d00e208ec0468143011e1754048815302a2042c85187b70f7a1efc38587070d4a07bc23f81bf02e205e42f6807500de16a428581028123037414580f70306037c0e180e500e205f415b82bb0baa024412e831f04de064c316828d0e421f0c946811082870c7c07282b7057603dc0c1826f01ba0a2c0c9862d02fa0a340a787210f8615ba06fc0f70306039415b817d005e023c0a1823501bd050e84a80e481ef44e4072c0dd051605f4146819d0c5e039410c81c3004200bc15d808f04e60c7c11d814f23f21f243e786950da2078c31e40e58476037414580e50326060c07b8143011a1fcc0e1414381ba0a2c0ce84570efe3f2a07bc0dd0516067422b8fcb0f9e1b44898825c81cb04540ce845701ca18bc06e828b02fa0a340a68fcb0f921f2c38781f3011a070c017808f04e603da08ac02105750446097819a812317d404887b103cd0376010817d053208a406e9039011d042e29a80530335037611482bb01ba0a6406f8ffb0305037e0388185057614dc0ab823b05260c7c0d1815f1e061df4085887c81bb05f441c808f230a03740c1819b04520acc33e819d0baa04bc12e83ad0286070a06ec29904760c7c0be9095033a0a540a780210576055c139862d24321edc8008ffd0e2e06441148e46811b0a2c046823a81b704bc13140cf9c7234747d140c98192033602980668193032416d82cf004206ec0e180cd015642540508092819b032401081bb00ce070c16e81d10cae17c447c91e503d21f24801928b0a5e46141618329015218241ff87f51d490326033845b222a0004096845b08f241da049c06700e2024c05584a71191024e038845b119201c40338657240a0f5c06680f5230a26b476980c913b218243e5905712de02a46378092819b01c446482ad13ca255c81687b71ffa03260388ed313b236744c840ab92e602ac45d89be815726540e5845b12b6019c0ea83c913d21a1c4f38053130a02860a781850ce10206040903680fb386c91a8e2880c33e1c7d08d1d1c6d017671392351c69012e05080ce808717d42f88b9a8037006c90d82fd1bed006e6fd800b1e1d001e0038eb71bc6036c0218de3000e3adc064801a8087378c0038033006a39ec755804302ce3aba021cde3006a3aac01b8eb30a0a00cc73d80071d6e187c30c8ebd1e523afa00dcde300363acc02582b88037006c75c8de306463ac400f804b000e010c75b401b800e3adc30d8ebd0a12012c6f1807d0732395400d804380860c2c358404b874e001c0258ec11d6e3ae430a8ebf0c363af487e83e10fea037c03382d506723ac425b82cb0e6e1d4c00183190301012e02e80071d6e1fd41d380ab019a378c030804b1d5e187c75e90d708f6021432140cd8156001c75b87f51d7e43941d486191cf63acc75780cd064645e2055c0071d6e0f8487d806680bb04440038eb707c21fd41d3805d00ce0b5422280ab09ea045473d80dd1d5e187c75e906b0402050208ac05d000e3adc1f0806706721fd416a8eb11bc6007c166873b0d6a00cc02140dda10207ec2e5839a8157001c75b83e100ce1fd463d8ebf21ca17d42f886190c2239ec0e681cb1d5e3b0475e81f509920b0c08a82e90fa619143be405d8222378c0038eb707c21fd40558eb306463ac4001801f00ba3afc87286191cf63abc76081671d5600d402186af00421d4c1af835d0562164486f405d800e04446f183a700ba012c06e41119bc6001c75b83e10fea0e9c75c86150c36188475f8ebd1d5e1cd4755803501be019c0bb82d51d61037e0038eb701be39ec1d58eb30a023ae41d3861b0c423af4757822d20d5037e06f85011d6602ac6f140df874e3ae40038eb70c36188475e90811d5d012e0558eb3000e3adc0258eb10646036e90d80028097) (ReplayFast.packedGroup 6 0xe408b403f899a00f4265814d0006001c09e84c70a3612c4068803f1c62044c36d8739018500fe068803f00163bc47da81130da640448e7835f1f6d034601f8f811c1e3bb408986d32022473c1af8f82807f00fc7be8e0f060e3db201fc03f001634747cb403f9c3e0be4716401b899a00f4265814d0006001c09e84c70a3612c4069801b037e019c05381130db61ce406883ff074e030c05381130da642c47078f6d007e065a068c01b099a00f400180070996053428d84c7014e044c3699011000204f40688d2f1c1e3bb48e7807908b60d6c36f40d1899a00f400180070996053428d84c7014e031608986db0e7212c4061c03905a5029e0628f80814b3bb468e8eee80f305f47c1401b8716132c26391b50a36034c1c1800100ce006c01e80a51805006e28d816a800f00f426684cb098e132428d80071e1e3c8c00d8f1b1bf6016c1c18e810162396c06980b519ce3394033825300df096483b405b9bf6347478b403980b60ce401c823300ce08bc26380a70a3600f403785350992131c18080c280b7146401c822f0992131c18080a7007a1a4c7e68f270a6a0cba01cc0a70a360b2401e84cd0996131c26485190072000c079802100f204041d090610826016c06280d10a6a076202dc021077e0e0c02d835f21bd04067918fc90202017203cc0f3007a029c26384c90a36054c03c8f231f9204062cb835f1f9d01e628d84c7007a029c266800301e601b40a98021007201e429a81d9036e040203cc001181e38c40058fb5071601e2080c0210a320ce403a843b01d21b243e1928d02020d020a9c0210672031429a813500ea04060778203046a0f12079c1c3007103460c081b91a3a372a01cc0a7027a00f4263851b00720084068806f9c620314005806e81a3124c24b84c9098e00840cd8605099614e429880d11db20182068c4c9098e00840cd9121099a132c068859701e6000c27784930962040404c86d30b021714179805c81e70c3477940d1800e040404c86d31dce12c427785810b8a3c8a01cc039007a131c28d8ed9018b220c7cd4039818a00e4053833900ce02ce29a80c28073029c062851b007a133426584c709923b640688535007202ca068c15301a2034c0798e6d000605cc02e415382a6389417c8e3c81f314d419b40c5867200f428d82350452019c05480c507fe12241948e98818b08d405382290152125c249860b0672019c28d813d007a133426584c70992146426c8ed9092e124c30584950962163c062805c81e7377468e8e96818b000c0d481010b8a031429c853101321b4c2c084ef09ce3bca062ce9d016a38c2053c03d0996132428c851b092e01c405380c5087e1b1406b40c58a3201c428d820f098e132428481a1044a08b407a8093018a066c0c680f901e62c120c6cbb101f30c6c21c85d50f65031628c822d0126083c28481c5018a2e9c5d9818d15b5031607c80c4838b01c40e1c4cb09921b120d0c0a70a3201c428d803d099613240d087c500c21b1402141a1814e1324265851b007a14640388493092e117436284a10c16024c03080c501f22e9c2fa8b7e833719dc89040d780e208a4562914500860182053c5190a36132c264819a80df303c0008fcd014e3ed201ec4cb098e146428d800100de01c40df8155007a0bf419d8757181e067471e8e49014f11d40b5403d80de146428d84cd0996131c26481a100ba00f4049819d014e070c1818ec71e1a035c7a440a7846603d40538de51c1a06e417f8dc701a63842053d21b06063b1c7b781b901a6398a01ec51b0992131c265806f0a32068402e8001099a071409e819d02e200f418180bd016a398c1e98e8c807b02b40388bfb1bca38346fb8def02b60bfc01e915b1c22385c23a847306b610bc36283790dbe371c05781b91baa03d411280a6838b146c26484c7099601bc28c81a100ba13340ce81c30606031c7a441c39bca37dc70180d78546056c0d982df01ae03d20d0c51b0a321324265806f033701c43628ed8831b0a5c3a3406f8996131c867851b085a01bc02f806f0a3610b422d84a1034101be0c6851b085a132c26384c90a32066c362806e81af4cc47fd406f8a1208dc0378c6501ae0c2401783c481af18e494587b71ffa035c121827703d6005407685d50d120aa40338f61169e085414340d7956a0a1c8fc81230536035c155831b046a019a06bcffb055607ac10785d501ad066e28d842d0386066c0e1851b085a131c249849715d6181481081c514e217c453441c38a3610b40e1825506ce2bb20e1c18d0c72146c21684cb098e14640e18237078a00bc1828ed90339070e26584c70a32146c249849715d618140e18f63046a202c7fa830d033d070e575842d00ce40840e181c5861a06a20e1c5f101da2bd20c6c51b085a06fc0c68021057906360df818d0a36000426584c70a32125424981c300ce3d8c11a867f24ca20ac2c7847502d6067a0e1c18d09920e940df851b085a2bcc0768a6e837f132c26390ce831b06340d1c021066d063626384cb049a116c28d842d031a29441048ad4831b131c265824d08b6146c21681a3031a2bca0d1c4c70996093421684c908860c0484d832d03430d94033419f833a168c2ca8f130eae37fa0cec19d246a0c0c70a419d9ee61d5c712419785d613c46f98d1d1dd906362508352811f071407980f913f1)))) (q (q (ReplayFast.packedGroup 6 0x66411f40c380ba021c3e086a70f7e1d3c3de86a30f6e3ff403a83390b22027c21e804d0186019c01880ed0a7a04ac111878b1f9615fc10c85f30182101c131908b0c520d141a185d1058e03841f683a0818708c438983ef050a0352043c33900ea01740268591013e40b475692190ba2021c01883c304ee02761188b88810f164402e809f00ea40b421e804d005e019c455839c80bb032c8c280870042032c02582ef013a01d418f80d301a203cc02e8135020e0af421d83c5004204d413682ef06e208ac1ca824101861f2436192b901d201b40d781a7255a1fd409c405d80ba019c1ca80f7247e098a07bc0f7056a23e412a40f791f2099202ec07301da0172079c2ef0042047408682b50245034603a808701a204ac07683ad015503460698075010e0084065804b05de034409a923f01b5034603a80d10195034e01080cb009602740f8808703a6086c0ec807505de034c0f580ed024a019c1ca81e481a7086c068c12f075a03b406440cba02e027402c9267010e04c41088297072a0d243e4900301ed021e84a8086813b20e40178059040a0164048821080b3097c0178058811b0fbc04291be80b3016404e808d025502760b182a10042042a02cc2a1202e0a8401086570d1a01642e185c106be0a0406583fb0b8d016612f80d10542008432b868d009a027428e8ed900b20e1404040d18542195c0268395202d033e21c81bd00e1013680b8021005e1a3402680cf00e204bc2b3830501a23cf40c48194819f01340d1802f047a033c2f480d100be065490c87b70f863ff439780d30e7e099c08d821709d5034e198834e81a3068c13f8131042207fc9649266819f0084346804d047a180c0178021019e0cfc2e085250ad2134c27f40cf88be0fbc2e9811500564692026c0210d1a00b4304804d0b223f540568e4d019e02ec1818fe31db23ec2067c2b1233e0122026c02d00421a34304802f019e159c182804c819f01c401686091e8e3f5406785a5037e3f8a067c02d0c123d1c03880210b3a168c1a3904b0099030e8f2811c817348d46eb40b1816e381a053c21d04320a2204bc4410666116c1f881c90709024e03780fd0a3d01be003904480b305c406740058d32001402c4061800e201a02ec237035a175435e403f800e1aea01ec19d014d00d62de829f00e100ce01980351f5248d47de403581c249c47cd40339f223dcc1c88f80800f001c0199020800f00d4266803d000600cc00384c7099214647e68fd31eb600840ad803f202e00bc06181b0807f4d1c00a4035806600f47934033800e00f426684cb098e132428c851b0926024c019803508ea000c000880b007e41bc053805b01a2017406281df0da61b640d987910e2a018470f80c70441018632b806f00f2198c309806080df148c274916a807f118c0b58ed906be093c1bf40358992132c0f68033800e14640448093053600cc01e84cb098e132481c8035004200fa01acf531f92187c7da40338a32022404984cd007a000c00384cb0992146c0198d131eae381c06283831d0e02c473081410536118c0008ff5077e0e2c1ab86728067133401e84cb029a025c001851b099200d471a805d07063a7c01980b900363c8a01ac4cd007a000c8cc86db0e7200d201fd0cf060900d6266803d000606cc04b80930cf2146403884630a36000400384cb098e12c401f8535018600d424c8d2f00de07aa01fc03f03b1025e04984cd007a000c1eb8463000e132c26384c90a32146c24984b11ea63e047e4802523321b6c39c80350672202c71880a71a3a3fd41c181cf023e44b405c80668127131c01e80930926146c0038f5309963e04266800309923f2401291990db6082c30f8e311a3a025c08f40938996131c28c809301e603ec12680d30d160c3c03f826a81a7146426384cd000e03cc28d803d01f6132c264824d074a045c13b80d3048e11d4001809300020c340b5810102a7165c02d41178a32131c264851b01f61b84345800709262ad441141019f9e06cc7aa40fb8992131c07d40f381e6131c264851901f71a2413d869081a71a2c3cb80408127034c28c80710a36001c01e84cb01f6381c06283831d0e02d41fc809281f7146403880f3899613240f640d38a32132426384cb099a00f4003800301e603d40d98f851e46034c0ad82a30df903ce18093311ff61a2a03cc0791c6502960528df280b7016c78740cf819e3e22069c02501320c548cc8f2302b63f22068c003029a01748cc80c59e963d3c68e8e06807f001c26684c90a3212542498c930376405c10c934704ee00fc13e40c38a3201c400384cd0992125424985370baa07c464982db202e08649a38277036a00fe07d8688807317540834035804a0b4a011c025237a1e3200dc01d23be044a003c007027a00f426684cb098e146c001814d018a029c08986d3202242c401a80c30a36132c01e813d000e1334001803f00360314264805d029a131c05381130da6404485880350db61ce468e8e670072008a01ace0f1dda3db401a8ed103be065c1d38c370bea0182062c03f0036133401e8003099613241c180c51c1e3e1473280b11d1d031601f82e300360f5c266803d0006131c264851b0926030c0628fc9023e02c473640c5807a1334265814d0006031400340c3807e006c266803d0006001c26384c91c6238d46e5815b0372) (ReplayFast.packedGroup 6 0xde40b790dc801b003409b4011891e01b404280010022005c034914701aa016403784f921c2036c936836d0f8e0464054802f0d3e45c206dd04307450356042829f054a032404580a900ce20e406c40cf817e372a042c0d1019e02142db80cd00da0004152852f00aa451c0b28379026e48b2067c0d101aa033c15240d5809a0334036852f000201540b240d381e20d92068c02b205d033e2db804d00b103360438090804f050c013405d81120172007c19b001d032e135800e819305fc00740c38712003a060c745001d02be1ba800e815b0da400740aba22a003a053cb3f001d0286256800e813f4084007409d8d36003a04cc795001d025e769800e8123426c007408d88e6003a045c3f9001d022622d800e810f10fc00740858d02003a03dc67b001d01de343800e80eb19fc007407188fa003a036c475001d017e220800e80bb1284007404d893a011c40e404ba4363f5a024c0c912a626dc077896a8073003c033869b012e0e1406480e70a7e0de43a2403587220bec71b403180560a92017c22f0d1500b61fb800e80434464007401587d6003e007802f006200b400a400f806a003c05690171072008201ac00f015a405c14d8075001e00c40538039006a027201cd039004100c6017822f009a0086007807505b201d40078021076e00b40388031014201d2018c00f015a00c2007c00f005e03240978066805f405c007c02d00420174996807500ba003c01680710042012c02f823500923d8c0a581290d12043c14d82ab04c200bc0a78185120e04d413e81d90326085466c86a8805f00bc01081b1036a07c4195819300720854823405f80ba45441218021072a0a64115804b005e017c0d881ad04ca07c4195829308aa00e43db87bd20021a8c036808b01d501b601680712032081c1eb83fb0209017e02e800f0456052c0878049025245441308075005a01c40108907029e061409a829302f61bd482d815c80bb00bc0168089001e01c401080e5034a3cd421392d6809320b4007c05f00ee01740248021001e01ec0648075014e03b401a8134801f017c007813d00d901ee007805f00ba0a6c3d2407780be003c09e807a80bb01748c2805d0092021c088405d80ba017e024901680bb20e402e8021005a0a6402482d70042037c0248075005a01c404880a105b501760108075077a012600784f9005a012402cc0070a3d012602c8077005a01c4024802f03490126007813d005a022409d80ad09f20dcc7008f0b003a0124356905d20e646647a2805d1e2a1dac796805f0c323d1a02fc00700b2003c01082010a9e442a02ec02d0042131418980990672055c0724059a2b2003a00ac0850029003e007805d00b208a41178075013a083c01a802f0199016603a805900be023404ec021026a08d41dc408d805a0284038405f846a06b407682da80b3008411780de801f0174107802d00e2003c0d281a300ea405c160843d028e08b4119853704d2053c13f805903c1003e010833700ba083c0298075005a01c4046800f00be051c0c380ce811b01d4016807102b207fc06e9016810f00b40444085805a06aa02ec14100ba05b4043802d00e200840a0810f010a01d2043c14100ba01ec1a6406d804200b481a405d82820174029806d00f6043c03a802d00e20084042c3370582241c0a3407b805a008443282b280db0174266827080bb1334016802100ba01b4159868905360aac13b8029024d01b602e802d0042040a02ec4cd009a017c016808900e200848fe805d04b60bc407c8f6480bb017c016808900e200840d184390a6a037c77b8f3d030e05d410881e106ee04c2026c02d00424ca481c403580ea10f4076839d2356088a016c035212a00b201ad01700ea013401a405984ea038c3168108809b058c0164035805a425401a859100ba027c02c821104fe07fc0f0828f02b20ad417b4035805e016401690e303fe017413f82110b22027c93392190f6e40040469131048900b62c8805d013e013403a802d006a01b40768311010a048c033845700f50216097805d00da0c4403a80ed009a00d42c8809f0292032403dcff9049608c413b808503ae03542e8808b1d5a47ec3db406d80ba013401a8277005a164404f8075087a09d40958223046e17cc03d8ead25161744297806d0f921b0c124812f0c12098c3fa809d065202a41ff8ea480f700b411b805d044604ac3db8ffd00db1b5406d40358b22017404f807504ea00d40958223043601ec92340358b22017404f807503ba00d40368087015e02ac90e81cc815f01d42c8805d013e00d40368087205a1edc3858ffd005a032c133828711f204bc17640878b22017404f807503ba00b40f581d303d20a248fc87c90f9e400c3688ead0ba20f4489881e4806b164404f843d006a074c14491f90f921b0c3c54035887a40b43e086a70f1500b619c859100ba027c03a843d04ea013404387b70f7a1f047fe870b0d461a9c016802f00ce0774076812b044617cc148865b0ada123c074821904f201b406080af0c4e18a40f985d10a12064401a85c103ae076c1538168805b021c3e086a70f6e164402e809f00ea10f413a878b00da030c016812b044601ec10d402d8672164402e809f00ea013421e80870f821a9c3db8ffd0f1601b406181dd00ce1c2c06582670e7e058401640cb80ba01348fc81d30a66)) (q (ReplayFast.packedGroup 6 0x16440078f6d1e2e3e6c7ce8015000604fc09d8e1f0266029400f801322ad00560078f6d097a3c5c02e80250046062c19c817500ce0054777401980360c0c91a8de4802b04f40998013818e02dc05f809107a637240498060801f004c00a800f019a00bc1c7805d00ce00b401580c905c2124c1e7804f011a107485240138026003c017802d005603441709103053d00560178e57005a052c009800f019a0e3c01580110192027c34582290085004e017802d01120334009806d010a000401585bd05c20df41ad8da5085d004e0178080801f00b400985c7005e395c066802d002a05140078ff5014e0062007c0cd002a00bc1c6800f1cae0e3c02e8067005a05140a5800b1fea026c0188073008208bc00c402f81120004017812d0a5500be1be80cc805b023c055802e8037379c3ab8ec68033015c00082a506fa00ac00c8055057e002a00cc08b0072036496b82a5071e0c7401880bd0095005e06c807f008e005a004c33b0045001606682e300320a941be8057000a00b400480330722300c00d800280670024605801b1bd500b600282e300320174087814b028a00b41c88033045207e40fb8e45007a0ebc02440338066454c2e0403380ba01dc03d860900663912016c2e300320cf4037810f028a052c0028e2f0c1e00d471c81f900f61822002c2e300320334152838f00620df419e806f00ae0c0c17d8d711ade006c00180630009006e2958e5680330174066808705c6001c047805b005a00ec01b809f0b6e002c01f801900ce006c0298283066a23ac0288044807f023c01d82e300ba0f4c04880b5007e019a01dc08f05c6016c016803b00ca027c00cc2e30b2216d42db80830032002c09f813d000602940ad934c80cb00ec0168c03011e383c171805b00ba03340038513012a021c02b80670672014c04f85b700160a0c19a834b00a212f4011804586f617740938002807700b4601805d019a001c289809500ae0e0401d907700cd00ee047802d013e0b8c02d85910b6a16dc03c800b07a60244058803b027e04f40018045014900b6171808f00b601740668591246a0c0c05180a91c2e019c03291050122027c01680b70a4604cc25d813d1bdd019605180a905c6023c18192351b8e385c02d923505c6164403280bf001604cc291813d097601d2051c0cd00ae0b8c054873c811f001c81b80cd000e144c04a8057025a1392019c0a306a900b602e8067005a02140194049811e0122050c027014102ae246803e815316d404f409d811202aa037c36100de0bec1c88e3480df389c05d8f9e80cb0214037403f813a00fc050403d80ca00f2049d2351b8d00f601e8dd680cb019474a80bb1d2502460488e8f02ee3762048c09106061d5c74640619cca372c68e8e66807b376c1c88dd8806301840188e69060639aa00cc019007900c603080310176399a048c0b91ba9019618182fb1d35016e032805a80530e140738028811b0df40168001010e451a03ec5bd001901d66f783031dd5004e03d801280df16c4057401d803a056c08986fb0dae3bac37f818f027a1e3a032c065246a1d5c6fc40659bee0c0c7864063817a39aa025c5a10b4638ba01ec0cf1c0d006605e80c71cc1002e005803d0032303c06680631aba012a031c019019a002c01e8063181e0c0c6ba804a80c70064005803d181e38946088e3105fe05e4025c09f011a00ac1be852b21c1006600580191c4a38c41c88e408033006405d83031f5100667de82fb1f35002e005801902be059a005c01900c6012c0058e3105fa38f40368e4880170064031804b00161d5c7da806d1f99018e60887571ae9012e0488c0f02d50066607801900de01d4032805f0666018c0258f1f1db1018e03190ce80cb006403280759b2e34f4265836e80cb01d40378f8102a200647c8838300ca01bc7c080cb02a101d6044806f0032303c1ac80c3181e3b640438fbd085e486c1be8fd68097012c7de406f80323904035c0871db200540484019803238540358e3d062e38c2035cc11181e021c1be9146803301ac00c808706fa02ec6078d75228d006605d80191f6901ae05d8f80806704841c0838f005a021c607800100d6451c019406b805a04841c780151db200f2032ce91016a3852031c37d018101860c18dca809f013c01ac0351c5202ec7d0404f86363f647d68e451a3a3e4c05e804e80af023404f404f871e39ca018c2fb0722372a014c3790181009e2798058802f0d9405980d8802300540238057006200a47fa8144801b003400b808b00ce0044013802b00ad0046008802f80564382008c00d0116019c0088017010a00f2013c085005d005e027800d00da000400b914700aa0184013823524c901861b58066802f013c006806d000210a403483bb010a005c045806716f20044090404f801a325a017c03300230704076809a801b01b4000848f001a005c008802f00ca451c0458085071e01ac0aa808d00ca0a9403783d500b2127c27c803d00c601b40339323009e04fc34f8061041a1a2c02180d700fa0cec05a83031d1901ae0cf80a900f1013e03382a500b2124c037808504a2024c027807500d602a601e819f02a501ae07a8043043a03fa027c067043e034c062402f810a00340088017091e02340368001005e02b40348363054a1094863806b023204fc1259039009d01a61bc9146805f) (q (ReplayFast.packedGroup 2 0x1402c8007009a002404c805d0072005c0054009800e03340018005004e022487c800d00e1001e00180a1000b003c1524003801e0a940018097000a027c2db85b50b22001c007805b001612fc0048e0d003a3dd2003c00300ba144c0038095001e006409f8133002600a40334003812e001404f85b70b6a) (ReplayFast.packedGroup 1 0x9d00060004002805f025a01a41c24005800a000c1af80cd0022021c010808500f9001603580038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33599 : (runProg 6 (evenMask 217) (s33599,get4 s33599 0) p33599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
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
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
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
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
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
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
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
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h64 h68 h72 h78 h79 h80 h84 h88 h103 h104 h106 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R (R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88) u104 104)
  have u70 := (R (R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88) u104 104)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u69 := (R u71 (R u70 (R u65 Z221 65) 70) 71)
  have u6 := (R u70 Z247 70)
  have u7 := (R u71 Z300 71)
  have u67 := (R u103 (R u72 (R u71 Z333 71) 72) 103)
  have u87 := (R u103 (R u72 (R u71 Z336 71) 72) 103)
  have good : Claims4 f s33599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4118,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1406,(R (R Z5072 u78 78) u79 79),Z1406,Z1406⟩,⟨(R u45 Z2297 45),(R Z5996 u68 68),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3044,(R (R (R Z6828 u64 64) u68 68) u88 88),Z3044,Z3044⟩⟩,⟨⟨Z499,(R Z4239 u79 79),Z499,Z499⟩,⟨(R u93 Z1535 93),(R Z5188 u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6362,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3304,(R (R Z7335 u88 88) u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4550,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1824,(R Z5305 u79 79),Z1824,Z1824⟩,⟨(R u113 Z2615 113),(R Z6486 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3550,(R Z7637 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R Z1174 u7 7),Z4962,(R Z1174 u7 7),(R Z1174 u7 7)⟩,⟨(R u106 Z2166 106),Z5662,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2815,Z6630,Z2815,Z2815⟩,⟨Z3773,(R Z7743 u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4145 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1434 u20 20),(R (R Z5106 u78 78) u87 87),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2320 109),(R (R Z6028 u64 64) u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3072 60),(R Z6849 u68 68),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z548,Z4350,Z548,Z548⟩,⟨Z1606,(R (R Z5224 u79 79) u87 87),Z1606,Z1606⟩,⟨(R u113 Z2513 113),Z6392,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3331,(R Z7375 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u84 Z924 84),Z4675,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1846,Z5464,Z1846,Z1846⟩,⟨Z2681,Z6518,Z2681,Z2681⟩,⟨Z3596,(R (R Z7663 u88 88) u104 104),Z3596,Z3596⟩⟩,⟨⟨Z1304,Z4987,Z1304,Z1304⟩,⟨(R u106 Z2186 106),Z5720,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2853,Z6668,Z2853,Z2853⟩,⟨Z3831,(R Z7774 u104 104),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4176 u78 78),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u93 Z1484 93),(R Z5128 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),Z6212,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3182 u64 64),(R Z6869 u68 68),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4406 u87 87),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5246 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z6428,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3451,(R (R Z7511 u64 64) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),Z4730,(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨(R Z1947 u6 6),(R Z5527 u87 87),(R Z1947 u6 6),(R Z1947 u6 6)⟩,⟨Z2762,Z6556,Z2762,Z2762⟩,⟨Z3645,(R (R Z7684 u64 64) u88 88),Z3645,Z3645⟩⟩,⟨⟨Z1331,Z5012,Z1331,Z1331⟩,⟨Z2224,Z5782,Z2224,Z2224⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6708 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩,⟨Z3878,(R Z7805 u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z4207 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1500,(R Z5152 u78 78),Z1500,Z1500⟩,⟨(R u109 Z2420 109),(R Z6262 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3237,(R Z7240 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z618,Z4476,Z618,Z618⟩,⟨Z1761,(R Z5268 u79 79),Z1761,Z1761⟩,⟨(R u49 Z2577 49),(R Z6458 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3500,(R Z7560 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R Z1119 u6 6),(R Z4924 u79 79),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z5603,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨Z2781,Z6588,Z2781,Z2781⟩,⟨Z3724,Z7724,Z3724,Z3724⟩⟩,⟨⟨Z1362,Z5049,Z1362,Z1362⟩,⟨(R u60 Z2252 60),(R Z5923 u104 104),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z2990,(R Z6776 u68 68),Z2990,Z2990⟩,⟨(R Z4066 u87 87),Z7835,(R Z4066 u87 87),(R Z4066 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4123 u78 78) u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1410,(R Z5091 u78 78),Z1410,Z1410⟩,⟨(R u45 Z2304 45),(R Z6004 u68 68),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3048 u124 124),(R Z6835 u68 68),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4248 u79 79),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1556 29),(R Z5209 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2494 49),(R Z6370 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3311 u124 124),Z7349,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4568,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,(R Z5312 u79 79),Z1828,Z1828⟩,⟨Z2628,(R (R Z6492 u64 64) u88 88),Z2628,Z2628⟩,⟨Z3570,(R Z7641 u88 88),Z3570,Z3570⟩⟩,⟨⟨Z1216,(R Z4968 u87 87),Z1216,Z1216⟩,⟨(R u106 Z2174 106),Z5670,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u103 Z2821 103),Z6638,(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3795,(R (R Z7747 u64 64) u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4151 u78 78),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z1444 84),(R (R Z5113 u78 78) u87 87),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2324 109),Z6182,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6854 u68 68),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R Z563 u67 67) u79 79),Z4362,(R (R Z563 u67 67) u79 79),(R (R Z563 u67 67) u79 79)⟩,⟨Z1645,(R (R Z5230 u79 79) u87 87),Z1645,Z1645⟩,⟨(R u113 Z2517 113),(R Z6402 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3339,(R Z7397 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z936,Z4694,Z936,Z936⟩,⟨(R (R Z1866 u68 68) u104 104),Z5472,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2719 113),(R Z6532 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3616,(R Z7667 u88 88),Z3616,Z3616⟩⟩,⟨⟨Z1311,Z4996,Z1311,Z1311⟩,⟨Z2197,Z5742,Z2197,Z2197⟩,⟨(R Z2862 u64 64),Z6680,(R Z2862 u64 64),(R Z2862 u64 64)⟩,⟨Z3859,Z7782,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z4186 u78 78),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u93 Z1488 93),(R Z5134 u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),Z6228,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3198,(R (R Z6877 u64 64) u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u16 Z583 16),Z4426,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1725,(R Z5252 u79 79),Z1725,Z1725⟩,⟨(R u113 Z2550 113),Z6436,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3458,(R Z7523 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R Z4908 u78 78),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1956,(R Z5545 u87 87),Z1956,Z1956⟩,⟨Z2769,Z6564,Z2769,Z2769⟩,⟨Z3654,Z7688,Z3654,Z3654⟩⟩,⟨⟨Z1347,Z5019,Z1347,Z1347⟩,⟨Z2232,Z5802,Z2232,Z2232⟩,⟨(R u113 Z2921 113),(R Z6755 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3882,(R Z7809 u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z4212 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1504 29),(R Z5159 u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u16 Z2444 16),Z6274,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3245,Z7259,Z3245,Z3245⟩⟩,⟨⟨(R Z696 u6 6),Z4495,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1789,(R Z5275 u79 79),Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R Z6466 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3506,(R Z7575 u88 88),Z3506,Z3506⟩⟩,⟨⟨Z1128,(R Z4928 u79 79),Z1128,Z1128⟩,⟨Z2044,Z5620,Z2044,Z2044⟩,⟨Z2785,(R Z6602 u104 104),Z2785,Z2785⟩,⟨Z3737,(R Z7731 u64 64),Z3737,Z3737⟩⟩,⟨⟨Z1370,Z5056,Z1370,Z1370⟩,⟨(R Z2264 u42 42),(R Z5968 u68 68),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z2999,(R (R Z6798 u68 68) u104 104),Z2999,Z2999⟩,⟨Z4079,(R Z7847 u64 64),Z4079,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4134 u78 78) u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1414,(R Z5097 u78 78),Z1414,Z1414⟩,⟨(R u45 Z2312 45),(R Z6012 u68 68),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3055 60),(R Z6841 u68 68),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z522,(R Z4314 u87 87),Z522,Z522⟩,⟨(R u29 Z1566 29),(R Z5213 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),Z6376,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3315 u124 124),Z7357,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R Z905 u20 20),Z4583,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1832,Z5434,Z1832,Z1832⟩,⟨Z2660,Z6500,Z2660,Z2660⟩,⟨Z3578,(R Z7646 u88 88),Z3578,Z3578⟩⟩,⟨⟨Z1254,(R Z4975 u87 87),Z1254,Z1254⟩,⟨(R u106 Z2178 106),Z5694,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2840,(R Z6651 u64 64),Z2840,Z2840⟩,⟨Z3818,Z7754,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4166 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1451,(R Z5117 u78 78),Z1451,Z1451⟩,⟨Z2329,Z6192,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6858 u68 68) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z567,(R Z4374 u87 87),Z567,Z567⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5235 u79 79),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2522,Z6412,Z2522,Z2522⟩,⟨Z3355,(R Z7502 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R Z959 u20 20),Z4703,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u45 Z1880 45),Z5480,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2737,(R Z6540 u104 104),Z2737,Z2737⟩,⟨Z3620,(R Z7674 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z1321,Z5001,Z1321,Z1321⟩,⟨Z2210,Z5748,Z2210,Z2210⟩,⟨Z2867,(R Z6685 u64 64),Z2867,Z2867⟩,⟨Z3864,(R Z7796 u64 64),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z286 70) 72),(R Z4196 u79 79),(R u72 (R u70 Z286 70) 72),(R u72 (R u70 Z286 70) 72)⟩,⟨(R u93 Z1492 93),(R Z5139 u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2386 45),Z6242,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3207,Z7183,Z3207,Z3207⟩⟩,⟨⟨Z601,Z4451,Z601,Z601⟩,⟨(R Z1736 u42 42),(R Z5257 u79 79),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2554 113),Z6444,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3465,(R Z7541 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4912 u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u70 Z1969 70),(R Z5550 u87 87),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2773,(R Z6572 u104 104),Z2773,Z2773⟩,⟨Z3677,Z7703,Z3677,Z3677⟩⟩,⟨⟨Z1353,Z5025,Z1353,Z1353⟩,⟨Z2237,Z5855,Z2237,Z2237⟩,⟨Z2946,(R Z6766 u68 68),Z2946,Z2946⟩,⟨Z3886,(R Z7813 u104 104),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z465,(R Z4220 u79 79),Z465,Z465⟩,⟨(R u29 Z1508 29),(R Z5164 u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2456 u64 64),Z6288,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3261,(R (R Z7271 u64 64) u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u16 Z781 16),Z4512,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u103 Z1808 103),(R Z5281 u79 79),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2591 49),(R Z6474 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3533,(R Z7605 u104 104),Z3533,Z3533⟩⟩,⟨⟨Z1149,(R Z4935 u79 79),Z1149,Z1149⟩,⟨(R (R Z2055 u8 8) u39 39),Z5643,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2791,(R Z6608 u104 104),Z2791,Z2791⟩,⟨Z3759,Z7735,Z3759,Z3759⟩⟩,⟨⟨Z1382,(R (R Z5061 u78 78) u79 79),Z1382,Z1382⟩,⟨Z2273,(R Z5980 u68 68),Z2273,Z2273⟩,⟨(R u60 Z3005 60),(R Z6809 u68 68),(R u60 Z3005 60),(R u60 Z3005 60)⟩,⟨Z4098,(R Z7852 u64 64),Z4098,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4139 u78 78),Z35,Z35⟩,⟨(R u60 Z1423 60),(R (R Z5102 u78 78) u87 87),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2316 109),(R Z6020 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3062 60),(R Z6845 u68 68),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z536,Z4330,Z536,Z536⟩,⟨(R u93 Z1580 93),(R Z5220 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),Z6384,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3319,(R Z7370 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u84 Z920 84),Z4603,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1836,Z5449,Z1836,Z1836⟩,⟨(R u84 Z2667 84),Z6510,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3591,(R Z7654 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u93 Z1286 93),Z4980,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2182 106),Z5701,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2846,Z6658,Z2846,Z2846⟩,⟨Z3826,(R Z7770 u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4171 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1470 29),(R Z5123 u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2337 45),Z6200,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,(R (R (R Z6862 u64 64) u68 68) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z573,(R Z4382 u87 87),Z573,Z573⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5241 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6420 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3413,(R Z7506 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u84 Z1017 84),Z4708,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1924,Z5502,Z1924,Z1924⟩,⟨Z2750,Z6548,Z2750,Z2750⟩,⟨Z3639,(R Z7679 u88 88),Z3639,Z3639⟩⟩,⟨⟨Z1327,Z5007,Z1327,Z1327⟩,⟨Z2215,Z5774,Z2215,Z2215⟩,⟨(R Z2887 u104 104),Z6694,(R Z2887 u104 104),(R Z2887 u104 104)⟩,⟨Z3874,(R Z7801 u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z406,(R Z4202 u79 79),Z406,Z406⟩,⟨(R u93 Z1496 93),(R Z5146 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),Z6252,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3232 u64 64),(R Z7214 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4466,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u106 Z1752 106),(R Z5263 u79 79),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2558 113),(R Z6451 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3493,(R (R Z7545 u64 64) u104 104),Z3493,Z3493⟩⟩,⟨⟨Z1096,(R Z4919 u78 78),Z1096,Z1096⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z5579 u87 87),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨Z2777,Z6580,Z2777,Z2777⟩,⟨Z3716,(R Z7710 u104 104),Z3716,Z3716⟩⟩,⟨⟨Z1357,Z5043,Z1357,Z1357⟩,⟨Z2247,Z5865,Z2247,Z2247⟩,⟨(R u106 Z2978 106),(R (R Z6771 u68 68) u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩,⟨(R Z4054 u79 79),Z7821,(R Z4054 u79 79),(R Z4054 u79 79)⟩⟩⟩,⟨⟨⟨(R Z483 u42 42),(R Z4234 u79 79),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u93 Z1528 93),(R Z5182 u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6352,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3294,(R Z7291 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u16 Z789 16),Z4534,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1820,(R Z5299 u79 79),Z1820,Z1820⟩,⟨(R u113 Z2605 113),(R Z6480 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3542,Z7630,Z3542,Z3542⟩⟩,⟨⟨Z1161,Z4956,Z1161,Z1161⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5653,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2805,(R Z6616 u104 104),Z2805,Z2805⟩,⟨Z3763,Z7739,Z3763,Z3763⟩⟩,⟨⟨Z1395,(R (R Z5067 u78 78) u79 79),Z1395,Z1395⟩,⟨(R u106 Z2281 106),(R Z5988 u68 68),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3037,(R (R Z6820 u68 68) u88 88),Z3037,Z3037⟩,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4119,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1407,(R (R Z5088 u78 78) u87 87),Z1407,Z1407⟩,⟨(R u45 Z2298 45),(R (R Z5998 u68 68) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3045,(R Z6829 u68 68),Z3045,Z3045⟩⟩,⟨⟨(R u106 Z500 106),(R Z4240 u79 79),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1553,(R Z5189 u78 78),Z1553,Z1553⟩,⟨(R u49 Z2490 49),Z6364,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3305,(R Z7340 u88 88),Z3305,Z3305⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4554,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1825,(R Z5306 u79 79),Z1825,Z1825⟩,⟨(R u113 Z2616 113),(R Z6488 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3563,(R Z7638 u88 88),Z3563,Z3563⟩⟩,⟨⟨Z1203,Z4964,Z1203,Z1203⟩,⟨(R u106 Z2171 106),Z5666,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u103 Z2816 103),Z6632,(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3774,(R Z7744 u104 104),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4146 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1440,(R (R Z5109 u78 78) u87 87),Z1440,Z1440⟩,⟨(R u109 Z2321 109),Z6170,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6850 u68 68),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R Z559 u67 67) u79 79),Z4352,(R (R Z559 u67 67) u79 79),(R (R Z559 u67 67) u79 79)⟩,⟨(R u16 Z1623 16),(R (R Z5225 u79 79) u87 87),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2514 113),Z6394,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3333,(R (R Z7376 u64 64) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z926,Z4676,Z926,Z926⟩,⟨Z1847,Z5468,Z1847,Z1847⟩,⟨(R u49 Z2682 49),Z6520,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3613,(R (R Z7664 u88 88) u104 104),Z3613,Z3613⟩⟩,⟨⟨Z1307,Z4990,Z1307,Z1307⟩,⟨(R u106 Z2187 106),Z5723,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2856,(R Z6672 u64 64),Z2856,Z2856⟩,⟨Z3835,(R (R Z7775 u64 64) u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4182 u78 78),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 Z1485 93),(R Z5129 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),Z6214,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3183,(R Z6871 u68 68),Z3183,Z3183⟩⟩,⟨⟨Z579,(R Z4414 u87 87),Z579,Z579⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5247 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z6430,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3452,(R Z7514 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z4904 u78 78) u79 79),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1948 u6 6),(R Z5528 u87 87),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2763,Z6558,Z2763,Z2763⟩,⟨Z3647,(R Z7685 u88 88),Z3647,Z3647⟩⟩,⟨⟨Z1333,Z5015,Z1333,Z1333⟩,⟨Z2225,Z5784,Z2225,Z2225⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6712 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩,⟨Z3879,(R Z7806 u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z4208 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1501 29),(R Z5153 u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6264 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3242,Z7248,Z3242,Z3242⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4490,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1765,(R Z5271 u79 79),Z1765,Z1765⟩,⟨(R u49 Z2578 49),(R Z6460 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3501,(R Z7565 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R Z1120 u6 6),(R Z4925 u79 79),(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5608,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2782,Z6592,Z2782,Z2782⟩,⟨Z3729,Z7725,Z3729,Z3729⟩⟩,⟨⟨Z1363,Z5050,Z1363,Z1363⟩,⟨(R u60 Z2259 60),(R Z5962 u68 68),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u106 Z2991 106),(R (R Z6794 u68 68) u88 88),(R u106 Z2991 106),(R u106 Z2991 106)⟩,⟨Z4070,(R Z7842 u64 64),Z4070,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4124 u78 78) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1411,(R Z5092 u78 78),Z1411,Z1411⟩,⟨(R u45 Z2305 45),(R Z6006 u68 68),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3049 u124 124),(R Z6837 u68 68),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z512,(R Z4250 u79 79),Z512,Z512⟩,⟨(R u29 Z1557 29),(R Z5210 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2495 49),(R Z6371 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3312 u124 124),Z7351,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4570,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1829,(R Z5426 u87 87),Z1829,Z1829⟩,⟨(R u60 Z2639 60),Z6494,(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3572,(R (R Z7642 u64 64) u88 88),Z3572,Z3572⟩⟩,⟨⟨(R (R Z1224 u8 8) u20 20),(R Z4969 u87 87),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u106 Z2175 106),Z5671,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u103 Z2827 103),Z6640,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3799,Z7748,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4154 u78 78),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1445,(R (R Z5114 u78 78) u87 87),Z1445,Z1445⟩,⟨(R u109 Z2325 109),Z6184,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z6855 u64 64) u68 68),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R Z564 u67 67) u79 79),Z4364,(R (R Z564 u67 67) u79 79),(R (R Z564 u67 67) u79 79)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5231 u79 79) u87 87),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R Z6404 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3351,(R Z7489 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z953,Z4695,Z953,Z953⟩,⟨(R (R Z1867 u68 68) u104 104),Z5475,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u113 Z2726 113),Z6534,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3617,(R Z7671 u88 88),Z3617,Z3617⟩⟩,⟨⟨Z1315,Z4997,Z1315,Z1315⟩,⟨Z2198,Z5743,Z2198,Z2198⟩,⟨(R Z2864 u64 64),Z6681,(R Z2864 u64 64),(R Z2864 u64 64)⟩,⟨Z3860,Z7784,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R Z4187 u78 78),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u93 Z1489 93),(R Z5136 u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,(R Z6232 u64 64),Z2382,Z2382⟩,⟨Z3202,(R (R Z6882 u64 64) u68 68),Z3202,Z3202⟩⟩,⟨⟨Z585,Z4434,Z585,Z585⟩,⟨(R Z1733 u42 42),(R Z5253 u79 79),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2551 113),Z6438,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3460,(R Z7531 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R Z4909 u78 78),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨(R u70 Z1957 70),(R Z5546 u87 87),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2770,(R Z6566 u64 64),Z2770,Z2770⟩,⟨Z3656,(R Z7689 u104 104),Z3656,Z3656⟩⟩,⟨⟨Z1348,Z5020,Z1348,Z1348⟩,⟨Z2233,Z5807,Z2233,Z2233⟩,⟨(R u113 Z2933 113),(R (R Z6756 u68 68) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3883,(R Z7810 u104 104),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z455,(R Z4213 u79 79),Z455,Z455⟩,⟨(R u29 Z1505 29),(R Z5160 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u16 Z2448 16),Z6280,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3258,(R Z7266 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R Z750 u7 7),Z4496,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R Z1791 u39 39),(R Z5276 u79 79),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2588 49),(R Z6468 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3527,Z7588,Z3527,Z3527⟩⟩,⟨⟨(R u70 Z1131 70),(R Z4931 u79 79),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2047,Z5621,Z2047,Z2047⟩,⟨Z2786,(R Z6603 u104 104),Z2786,Z2786⟩,⟨Z3739,(R Z7732 u64 64),Z3739,Z3739⟩⟩,⟨⟨Z1375,(R (R Z5058 u78 78) u79 79),Z1375,Z1375⟩,⟨(R u106 Z2269 106),(R Z5974 u68 68),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u60 Z3000 60),(R Z6800 u68 68),(R u60 Z3000 60),(R u60 Z3000 60)⟩,⟨Z4080,Z7849,Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4135 u78 78) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1416,(R Z5098 u78 78),Z1416,Z1416⟩,⟨(R u109 Z2313 109),(R Z6014 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3056 60),(R Z6842 u68 68),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z531,Z4318,Z531,Z531⟩,⟨(R u29 Z1567 29),(R Z5216 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),Z6378,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3316 u124 124),(R Z7362 u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z906 u20 20),Z4586,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1833,Z5438,Z1833,Z1833⟩,⟨(R u84 Z2661 84),(R Z6502 u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3579,(R Z7648 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u29 Z1255 29),(R Z4977 u87 87),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2179 106),Z5697,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2841,(R Z6652 u64 64),Z2841,Z2841⟩,⟨Z3821,Z7757,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4167 u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1453 84),(R Z5118 u78 78),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2331 45),Z6194,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6859 u68 68) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z569,(R Z4375 u87 87),Z569,Z569⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5236 u79 79),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),Z6414,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3357,(R Z7503 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z960 u20 20),Z4704,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5494,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2742,Z6542,Z2742,Z2742⟩,⟨Z3632,(R Z7676 u88 88),Z3632,Z3632⟩⟩,⟨⟨Z1322,Z5002,Z1322,Z1322⟩,⟨Z2211,Z5749,Z2211,Z2211⟩,⟨Z2868,(R Z6687 u64 64),Z2868,Z2868⟩,⟨Z3866,(R Z7797 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z289 70) 72),(R (R Z4198 u79 79) u87 87),(R u72 (R u70 Z289 70) 72),(R u72 (R u70 Z289 70) 72)⟩,⟨(R u93 Z1493 93),(R Z5142 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),Z6244,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3208,Z7185,Z3208,Z3208⟩⟩,⟨⟨Z607,Z4452,Z607,Z607⟩,⟨(R Z1737 u42 42),(R Z5258 u79 79),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2555 113),(R Z6448 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3488,(R Z7542 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4915 u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u70 Z1970 70),(R Z5554 u87 87),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2774,Z6574,Z2774,Z2774⟩,⟨Z3691,(R Z7707 u104 104),Z3691,Z3691⟩⟩,⟨⟨Z1354,Z5027,Z1354,Z1354⟩,⟨Z2238,Z5856,Z2238,Z2238⟩,⟨(R u60 Z2950 60),(R Z6768 u68 68),(R u60 Z2950 60),(R u60 Z2950 60)⟩,⟨(R Z4050 u78 78),(R (R Z7816 u64 64) u104 104),(R Z4050 u78 78),(R Z4050 u78 78)⟩⟩⟩,⟨⟨⟨Z471,(R Z4230 u79 79),Z471,Z471⟩,⟨(R u29 Z1509 29),(R Z5178 u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2467,(R Z6291 u64 64),Z2467,Z2467⟩,⟨Z3263,Z7281,Z3263,Z3263⟩⟩,⟨⟨(R u16 Z783 16),Z4515,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1815 u67 67),(R Z5283 u79 79),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u113 Z2602 113),(R Z6475 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3536,(R Z7608 u104 104),Z3536,Z3536⟩⟩,⟨⟨Z1152,(R Z4936 u79 79),Z1152,Z1152⟩,⟨Z2083,Z5645,Z2083,Z2083⟩,⟨Z2794,(R Z6610 u104 104),Z2794,Z2794⟩,⟨Z3760,Z7736,Z3760,Z3760⟩⟩,⟨⟨Z1383,(R (R Z5062 u78 78) u79 79),Z1383,Z1383⟩,⟨Z2275,(R (R Z5982 u68 68) u88 88),Z2275,Z2275⟩,⟨(R u60 Z3006 60),(R (R Z6810 u68 68) u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4142 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u60 Z1426 60),(R (R Z5103 u78 78) u87 87),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2317 109),(R Z6022 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3066 60),(R Z6846 u68 68),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z537,Z4331,Z537,Z537⟩,⟨(R u93 Z1583 93),(R Z5221 u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2510 113),Z6386,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3320,(R Z7371 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u84 Z921 84),Z4604,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1837,Z5455,Z1837,Z1837⟩,⟨(R u84 Z2670 84),Z6512,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3593,(R (R Z7660 u88 88) u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u93 Z1287 93),Z4982,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2183 106),Z5704,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2847,Z6660,Z2847,Z2847⟩,⟨Z3827,(R Z7771 u104 104),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4172 u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1473 29),(R Z5125 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2338 45),(R Z6202 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3179 u64 64),(R Z6863 u68 68),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z574,(R Z4402 u87 87),Z574,Z574⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5242 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),Z6422,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3417,(R Z7508 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u84 Z1019 84),Z4714,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1936,(R Z5516 u87 87),Z1936,Z1936⟩,⟨Z2753,Z6550,Z2753,Z2753⟩,⟨Z3641,(R Z7680 u88 88),Z3641,Z3641⟩⟩,⟨⟨Z1328,Z5008,Z1328,Z1328⟩,⟨Z2217,Z5777,Z2217,Z2217⟩,⟨(R Z2888 u88 88),Z6696,(R Z2888 u88 88),(R Z2888 u88 88)⟩,⟨Z3875,(R (R Z7802 u64 64) u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z4203 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1497 93),(R Z5147 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6254,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3233 u64 64),(R (R Z7230 u88 88) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z615 u68 68),Z4470,(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u106 Z1753 106),(R Z5264 u79 79),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2574,(R Z6452 u88 88),Z2574,Z2574⟩,⟨Z3495,Z7552,Z3495,Z3495⟩⟩,⟨⟨Z1108,(R Z4920 u78 78),Z1108,Z1108⟩,⟨(R u103 (R u71 Z2019 71) 103),(R Z5580 u87 87),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨Z2778,Z6582,Z2778,Z2778⟩,⟨Z3718,(R (R Z7711 u64 64) u104 104),Z3718,Z3718⟩⟩,⟨⟨Z1358,Z5045,Z1358,Z1358⟩,⟨(R u60 Z2248 60),Z5868,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2979,(R Z6773 u68 68),Z2979,Z2979⟩,⟨(R Z4055 u79 79),Z7825,(R Z4055 u79 79),(R Z4055 u79 79)⟩⟩⟩,⟨⟨⟨Z488,(R Z4235 u79 79),Z488,Z488⟩,⟨(R u93 Z1530 93),(R Z5183 u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2484 u80 80),(R Z6354 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3298,(R Z7308 u88 88),Z3298,Z3298⟩⟩,⟨⟨(R u16 Z790 16),Z4535,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1821,(R Z5301 u79 79),Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R Z6482 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3545,(R Z7631 u64 64),Z3545,Z3545⟩⟩,⟨⟨(R Z1169 u7 7),Z4957,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨(R u109 Z2122 109),Z5657,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2808 u39 39),(R Z6620 u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩,⟨Z3764,(R Z7740 u64 64),Z3764,Z3764⟩⟩,⟨⟨Z1396,(R (R Z5068 u78 78) u79 79),Z1396,Z1396⟩,⟨(R u106 Z2283 106),(R Z5990 u68 68),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3038,(R (R (R Z6821 u68 68) u88 88) u104 104),Z3038,Z3038⟩,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4120,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1408,(R Z5089 u78 78),Z1408,Z1408⟩,⟨(R u45 Z2299 45),(R (R Z6000 u68 68) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3046 u124 124),(R Z6830 u68 68),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4246 u79 79),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u29 Z1554 29),(R Z5192 u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2491 49),Z6366,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3306,(R Z7341 u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4555,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1826,(R Z5308 u79 79),Z1826,Z1826⟩,⟨(R u113 Z2617 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3564,(R Z7639 u88 88),Z3564,Z3564⟩⟩,⟨⟨Z1205,Z4965,Z1205,Z1205⟩,⟨(R u106 Z2172 106),Z5667,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2818,Z6634,Z2818,Z2818⟩,⟨Z3793,(R Z7745 u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4147 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1441 84),(R (R Z5110 u78 78) u87 87),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2322 109),Z6172,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6851 u68 68),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R Z560 u67 67) u79 79),Z4354,(R (R Z560 u67 67) u79 79),(R (R Z560 u67 67) u79 79)⟩,⟨(R Z1628 u64 64),(R (R Z5226 u79 79) u87 87),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2515 113),Z6396,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3335,Z7381,Z3335,Z3335⟩⟩,⟨⟨Z927,Z4686,Z927,Z927⟩,⟨Z1852,Z5469,Z1852,Z1852⟩,⟨(R u113 Z2708 113),Z6524,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3614,(R (R Z7665 u88 88) u104 104),Z3614,Z3614⟩⟩,⟨⟨Z1309,Z4991,Z1309,Z1309⟩,⟨(R u106 Z2188 106),Z5738,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2859,Z6674,Z2859,Z2859⟩,⟨Z3854,Z7776,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4183 u78 78),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1486 93),(R Z5132 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6218,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3195,(R Z6872 u68 68),Z3195,Z3195⟩⟩,⟨⟨Z580,(R Z4418 u87 87),Z580,Z580⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5248 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z6432,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3455,Z7515,Z3455,Z3455⟩⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R Z4906 u78 78),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨(R Z1949 u6 6),(R Z5531 u87 87),(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨Z2764,Z6560,Z2764,Z2764⟩,⟨Z3649,(R (R Z7686 u64 64) u88 88),Z3649,Z3649⟩⟩,⟨⟨Z1335,Z5016,Z1335,Z1335⟩,⟨Z2229,Z5785,Z2229,Z2229⟩,⟨(R u49 Z2895 49),(R Z6753 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3880,(R (R Z7807 u64 64) u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z4210 u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1502 29),(R Z5155 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z6270,Z2435,Z2435⟩,⟨Z3243,(R Z7249 u104 104),Z3243,Z3243⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4492,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1787 u39 39),(R Z5272 u79 79),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2579 49),(R (R Z6462 u88 88) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3503,(R Z7566 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R Z1121 u6 6),(R Z4926 u79 79),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z2041,Z5612,Z2041,Z2041⟩,⟨Z2783,Z6596,Z2783,Z2783⟩,⟨Z3733,(R Z7726 u64 64),Z3733,Z3733⟩⟩,⟨⟨Z1368,Z5052,Z1368,Z1368⟩,⟨(R u60 Z2261 60),(R Z5964 u68 68),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u106 Z2992 106),(R Z6796 u68 68),(R u106 Z2992 106),(R u106 Z2992 106)⟩,⟨Z4074,Z7844,Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4130 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1412,(R Z5093 u78 78),Z1412,Z1412⟩,⟨(R u45 Z2307 45),(R Z6008 u68 68),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3050 u124 124),(R Z6839 u68 68),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z518,(R Z4251 u79 79),Z518,Z518⟩,⟨(R u29 Z1564 29),(R Z5211 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2497 49),(R Z6372 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3313 u124 124),Z7353,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4572,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1830,(R Z5427 u87 87),Z1830,Z1830⟩,⟨(R u60 Z2645 60),Z6496,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3574,(R Z7643 u88 88),Z3574,Z3574⟩⟩,⟨⟨(R (R Z1226 u8 8) u20 20),(R Z4973 u87 87),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u106 Z2176 106),Z5675,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u103 Z2830 103),Z6644,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3800,Z7749,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4155 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1447 84),(R Z5115 u78 78),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2326 109),(R Z6186 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6856 u68 68) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z565,Z4366,Z565,Z565⟩,⟨(R Z1654 u88 88),(R (R Z5233 u79 79) u87 87),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2519 113),Z6408,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3352,(R Z7493 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z954,Z4696,Z954,Z954⟩,⟨(R (R Z1869 u68 68) u104 104),Z5476,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2731,Z6536,Z2731,Z2731⟩,⟨Z3618,(R (R Z7672 u64 64) u88 88),Z3618,Z3618⟩⟩,⟨⟨Z1316,Z4998,Z1316,Z1316⟩,⟨Z2199,Z5745,Z2199,Z2199⟩,⟨(R Z2865 u64 64),Z6682,(R Z2865 u64 64),(R Z2865 u64 64)⟩,⟨Z3861,Z7785,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z218 u6 6) u7 7),(R Z4188 u78 78),(R (R Z218 u6 6) u7 7),(R (R Z218 u6 6) u7 7)⟩,⟨(R u93 Z1490 93),(R Z5137 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),Z6238,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3205,(R (R Z6883 u64 64) u68 68),Z3205,Z3205⟩⟩,⟨⟨Z594,Z4446,Z594,Z594⟩,⟨(R Z1734 u42 42),(R Z5254 u79 79),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2552 113),Z6440,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3462,(R Z7539 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z1042,(R Z4910 u78 78),Z1042,Z1042⟩,⟨Z1967,(R Z5547 u87 87),Z1967,Z1967⟩,⟨Z2771,(R Z6568 u64 64),Z2771,Z2771⟩,⟨Z3672,Z7695,Z3672,Z3672⟩⟩,⟨⟨Z1349,Z5023,Z1349,Z1349⟩,⟨Z2235,Z5809,Z2235,Z2235⟩,⟨(R u113 Z2934 113),(R Z6758 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3884,(R (R Z7811 u64 64) u104 104),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z459,(R Z4215 u79 79),Z459,Z459⟩,⟨(R u29 Z1506 29),(R Z5161 u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u16 Z2450 16),Z6284,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3259,(R Z7267 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u16 Z778 16),Z4506,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u103 Z1796 103),(R Z5279 u79 79),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2589 49),(R Z6470 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3528,(R Z7589 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u70 Z1140 70),(R Z4932 u79 79),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z2051 u39 39),Z5623,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2787,(R Z6604 u104 104),Z2787,Z2787⟩,⟨Z3756,(R Z7733 u104 104),Z3756,Z3756⟩⟩,⟨⟨Z1380,(R (R (R Z5059 u78 78) u79 79) u87 87),Z1380,Z1380⟩,⟨(R u106 Z2270 106),(R Z5976 u68 68),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u60 Z3003 60),(R (R Z6805 u64 64) u68 68),(R u60 Z3003 60),(R u60 Z3003 60)⟩,⟨Z4082,(R Z7850 u64 64),Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4136 u78 78) u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u60 Z1417 60),(R Z5100 u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2314 109),(R Z6016 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3060 60),(R Z6843 u68 68),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z532,Z4322,Z532,Z532⟩,⟨(R u29 Z1568 29),(R Z5217 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),Z6380,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3317,Z7364,Z3317,Z3317⟩⟩,⟨⟨(R Z907 u20 20),Z4588,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1834,Z5439,Z1834,Z1834⟩,⟨(R u84 Z2664 84),(R Z6504 u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3585,(R (R Z7651 u64 64) u88 88),Z3585,Z3585⟩⟩,⟨⟨(R u29 Z1267 29),(R Z4978 u87 87),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u106 Z2180 106),Z5698,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2843,Z6654,Z2843,Z2843⟩,⟨Z3823,Z7761,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4168 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1456 84),(R Z5121 u78 78),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2332 45),Z6196,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6860 u68 68) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4376 u87 87),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5237 u79 79),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),Z6416,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R (R Z7504 u88 88) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u84 Z971 84),Z4706,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u109 Z1905 109),Z5499,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2748,Z6544,Z2748,Z2748⟩,⟨Z3633,(R (R Z7677 u64 64) u88 88),Z3633,Z3633⟩⟩,⟨⟨Z1323,Z5003,Z1323,Z1323⟩,⟨Z2212,Z5756,Z2212,Z2212⟩,⟨Z2871,(R Z6688 u64 64),Z2871,Z2871⟩,⟨Z3868,(R Z7798 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u70 Z292 70),(R (R Z4199 u79 79) u87 87),(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R u93 Z1494 93),(R Z5143 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2395 45),(R Z6246 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3209,(R Z7203 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4454,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u106 Z1749 106),(R Z5259 u79 79),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2556 113),(R Z6449 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3489,(R Z7543 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4916 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1971 u104 104),(R Z5572 u87 87),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2775,Z6576,Z2775,Z2775⟩,⟨Z3694,(R Z7708 u104 104),Z3694,Z3694⟩⟩,⟨⟨Z1355,Z5028,Z1355,Z1355⟩,⟨Z2241,Z5859,Z2241,Z2241⟩,⟨(R u60 Z2959 60),(R Z6769 u68 68),(R u60 Z2959 60),(R u60 Z2959 60)⟩,⟨(R Z4051 u78 78),(R (R Z7817 u64 64) u104 104),(R Z4051 u78 78),(R Z4051 u78 78)⟩⟩⟩,⟨⟨⟨Z473,(R Z4231 u79 79),Z473,Z473⟩,⟨(R u29 Z1510 29),(R Z5179 u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2473,(R Z6292 u64 64),Z2473,Z2473⟩,⟨Z3292,Z7284,Z3292,Z3292⟩⟩,⟨⟨(R u16 Z784 16),Z4530,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1818,(R Z5284 u79 79),Z1818,Z1818⟩,⟨(R u113 Z2603 113),(R Z6476 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3538,Z7625,Z3538,Z3538⟩⟩,⟨⟨Z1155,Z4953,Z1155,Z1155⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5646,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2796,(R Z6612 u104 104),Z2796,Z2796⟩,⟨Z3761,Z7737,Z3761,Z3761⟩⟩,⟨⟨Z1392,(R (R Z5063 u78 78) u79 79),Z1392,Z1392⟩,⟨Z2277,(R (R Z5984 u68 68) u88 88),Z2277,Z2277⟩,⟨(R u60 Z3009 60),(R (R Z6818 u68 68) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4143 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u60 Z1429 60),(R (R Z5104 u78 78) u87 87),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2318 109),(R Z6024 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3067 60),(R (R Z6847 u64 64) u68 68),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z541,Z4334,Z541,Z541⟩,⟨(R u93 Z1592 93),(R (R Z5222 u79 79) u87 87),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2511 113),Z6388,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3325,(R Z7372 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u84 Z922 84),Z4608,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1838,Z5459,Z1838,Z1838⟩,⟨(R u84 Z2673 84),Z6514,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3594,(R (R Z7661 u88 88) u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u93 Z1292 93),Z4985,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2184 106),Z5712,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2850,Z6662,Z2850,Z2850⟩,⟨Z3829,(R Z7772 u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4174 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1477 29),(R Z5126 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2339 45),Z6208,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3180 u64 64),(R Z6864 u68 68),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4403 u87 87),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5243 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z6424,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3422,(R Z7509 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u84 Z1024 84),Z4716,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1945,(R Z5522 u87 87),Z1945,Z1945⟩,⟨Z2754,Z6552,Z2754,Z2754⟩,⟨Z3642,(R (R Z7681 u64 64) u88 88),Z3642,Z3642⟩⟩,⟨⟨Z1329,Z5010,Z1329,Z1329⟩,⟨Z2220,Z5779,Z2220,Z2220⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6700 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,⟨Z3876,(R Z7803 u104 104),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z420 1),(R Z4204 u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1498 93),(R Z5148 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2411 109),Z6256,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3234 u64 64),(R Z7232 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z4474,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u106 Z1755 106),(R Z5266 u79 79),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2575,(R Z6454 u88 88),Z2575,Z2575⟩,⟨Z3496,Z7553,Z3496,Z3496⟩⟩,⟨⟨(R Z1116 u6 6),(R Z4922 u79 79),(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z5587,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨Z2779,Z6584,Z2779,Z2779⟩,⟨Z3719,Z7712,Z3719,Z3719⟩⟩,⟨⟨Z1359,Z5046,Z1359,Z1359⟩,⟨Z2249,Z5871,Z2249,Z2249⟩,⟨(R u106 Z2982 106),(R Z6774 u68 68),(R u106 Z2982 106),(R u106 Z2982 106)⟩,⟨(R Z4056 u79 79),(R Z7832 u64 64),(R Z4056 u79 79),(R Z4056 u79 79)⟩⟩⟩,⟨⟨⟨(R u106 Z489 106),(R Z4236 u79 79),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u93 Z1531 93),(R Z5185 u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6356 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3299,(R Z7312 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u16 Z793 16),Z4536,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1822,(R Z5302 u79 79),Z1822,Z1822⟩,⟨(R u113 Z2613 113),(R Z6484 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3546,(R (R Z7635 u88 88) u104 104),Z3546,Z3546⟩⟩,⟨⟨Z1170,Z4960,Z1170,Z1170⟩,⟨(R u106 Z2164 106),Z5658,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2810 u39 39),(R Z6624 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3765,(R Z7741 u104 104),Z3765,Z3765⟩⟩,⟨⟨Z1401,(R (R Z5069 u78 78) u79 79),Z1401,Z1401⟩,⟨Z2286,(R Z5992 u68 68),Z2286,Z2286⟩,⟨Z3042,(R (R Z6823 u68 68) u88 88),Z3042,Z3042⟩,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4122 u78 78) u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1409,(R Z5090 u78 78),Z1409,Z1409⟩,⟨(R u45 Z2303 45),(R Z6002 u68 68),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3047 u124 124),(R (R Z6831 u68 68) u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4247 u79 79),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1555 29),(R (R Z5208 u79 79) u87 87),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2493 49),Z6368,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3310,(R Z7345 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4556,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1827,(R Z5309 u79 79),Z1827,Z1827⟩,⟨Z2626,(R (R Z6491 u64 64) u88 88),Z2626,Z2626⟩,⟨Z3566,(R Z7640 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z1210,(R Z4966 u87 87),Z1210,Z1210⟩,⟨(R u106 Z2173 106),Z5668,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u103 Z2819 103),Z6636,(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3794,(R Z7746 u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4148 u78 78),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1442,(R (R Z5111 u78 78) u87 87),Z1442,Z1442⟩,⟨(R u109 Z2323 109),Z6178,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6853 u68 68),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z562 u67 67),Z4356,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1639,(R (R Z5229 u79 79) u87 87),Z1639,Z1639⟩,⟨(R u113 Z2516 113),(R Z6400 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3337,Z7390,Z3337,Z3337⟩⟩,⟨⟨Z934,Z4692,Z934,Z934⟩,⟨Z1858,Z5471,Z1858,Z1858⟩,⟨(R u113 Z2714 113),Z6528,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3615,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3615,Z3615⟩⟩,⟨⟨Z1310,Z4992,Z1310,Z1310⟩,⟨Z2189,Z5739,Z2189,Z2189⟩,⟨(R Z2861 u64 64),Z6676,(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨Z3858,Z7777,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4184 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1487 93),(R Z5133 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6220,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3197,(R Z6876 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u16 Z582 16),Z4422,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1712,(R Z5249 u79 79),Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z6434,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3456,Z7522,Z3456,Z3456⟩⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),(R (R Z4907 u78 78) u87 87),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R Z1950 u6 6),(R Z5537 u87 87),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2768,Z6562,Z2768,Z2768⟩,⟨Z3651,(R (R Z7687 u64 64) u88 88),Z3651,Z3651⟩⟩,⟨⟨Z1342,Z5017,Z1342,Z1342⟩,⟨Z2230,Z5788,Z2230,Z2230⟩,⟨Z2916,(R Z6754 u68 68),Z2916,Z2916⟩,⟨Z3881,(R Z7808 u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z4211 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1503 29),(R Z5156 u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u16 Z2442 16),Z6272,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3244,(R Z7257 u104 104),Z3244,Z3244⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4494,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1788 u39 39),(R Z5273 u79 79),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2586 49),(R (R Z6464 u88 88) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3505,(R (R Z7570 u88 88) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u70 Z1127 70),(R Z4927 u79 79),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2042,Z5613,Z2042,Z2042⟩,⟨Z2784,(R Z6600 u64 64),Z2784,Z2784⟩,⟨Z3735,Z7730,Z3735,Z3735⟩⟩,⟨⟨Z1369,Z5053,Z1369,Z1369⟩,⟨(R u60 Z2262 60),(R Z5966 u68 68),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R Z2994 u124 124),(R Z6797 u68 68),(R Z2994 u124 124),(R Z2994 u124 124)⟩,⟨Z4078,Z7846,Z4078,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4132 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1413,(R Z5096 u78 78),Z1413,Z1413⟩,⟨(R u45 Z2309 45),(R Z6010 u68 68),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u60 Z3054 60),(R (R Z6840 u68 68) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z519,(R Z4252 u79 79),Z519,Z519⟩,⟨(R u29 Z1565 29),(R Z5212 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2501 49),Z6374,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3314,(R Z7354 u104 104),Z3314,Z3314⟩⟩,⟨⟨Z883,Z4576,Z883,Z883⟩,⟨Z1831,Z5433,Z1831,Z1831⟩,⟨(R Z2651 u20 20),Z6498,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3575,(R (R Z7644 u88 88) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R (R Z1227 u8 8) u20 20),(R Z4974 u87 87),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u106 Z2177 106),Z5693,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2835 u87 87),Z6648,(R Z2835 u87 87),(R Z2835 u87 87)⟩,⟨Z3811,(R Z7753 u64 64),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4156 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1450 84),(R Z5116 u78 78),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2328 109),(R Z6188 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6857 u68 68) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4370 u87 87),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R Z1655 u80 80),(R (R Z5234 u79 79) u87 87),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2521 113),Z6410,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3353,(R Z7501 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z958 u20 20),Z4702,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5477,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2734,(R Z6538 u104 104),Z2734,Z2734⟩,⟨Z3619,(R Z7673 u88 88),Z3619,Z3619⟩⟩,⟨⟨Z1317,Z5000,Z1317,Z1317⟩,⟨Z2209,Z5746,Z2209,Z2209⟩,⟨(R Z2866 u64 64),Z6684,(R Z2866 u64 64),(R Z2866 u64 64)⟩,⟨Z3863,Z7789,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z285 70) 72),(R Z4194 u79 79),(R u72 (R u70 Z285 70) 72),(R u72 (R u70 Z285 70) 72)⟩,⟨(R u93 Z1491 93),(R Z5138 u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2385 45),Z6240,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3206,Z7177,Z3206,Z3206⟩⟩,⟨⟨Z595,Z4450,Z595,Z595⟩,⟨Z1735,(R Z5256 u79 79),Z1735,Z1735⟩,⟨(R u113 Z2553 113),Z6442,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3463,(R Z7540 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4911 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u70 Z1968 70),(R Z5549 u87 87),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2772,(R Z6570 u104 104),Z2772,Z2772⟩,⟨Z3675,(R Z7697 u104 104),Z3675,Z3675⟩⟩,⟨⟨Z1352,Z5024,Z1352,Z1352⟩,⟨Z2236,Z5810,Z2236,Z2236⟩,⟨Z2942,(R Z6759 u68 68),Z2942,Z2942⟩,⟨Z3885,(R Z7812 u104 104),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z462,(R Z4219 u79 79),Z462,Z462⟩,⟨(R u29 Z1507 29),(R Z5163 u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u16 Z2453 16),Z6286,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3260,(R Z7268 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u16 Z780 16),Z4510,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u103 Z1797 103),(R Z5280 u79 79),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2590 49),(R Z6472 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3531,(R Z7597 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R Z1143 u88 88),(R Z4933 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5638,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2789,(R Z6606 u104 104),Z2789,Z2789⟩,⟨Z3758,Z7734,Z3758,Z3758⟩⟩,⟨⟨Z1381,(R (R Z5060 u78 78) u79 79),Z1381,Z1381⟩,⟨(R u106 Z2272 106),(R Z5978 u68 68),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u60 Z3004 60),(R Z6808 u68 68),(R u60 Z3004 60),(R u60 Z3004 60)⟩,⟨Z4084,(R Z7851 u64 64),Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4138 u78 78),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u60 Z1420 60),(R Z5101 u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2315 109),(R Z6018 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3061 60),(R Z6844 u68 68),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z533,Z4326,Z533,Z533⟩,⟨(R u29 Z1569 29),(R Z5218 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2508 113),Z6382,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3318,Z7365,Z3318,Z3318⟩⟩,⟨⟨Z908,Z4599,Z908,Z908⟩,⟨Z1835,Z5441,Z1835,Z1835⟩,⟨Z2666,Z6508,Z2666,Z2666⟩,⟨Z3589,(R (R Z7652 u88 88) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u93 Z1281 93),Z4979,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2181 106),Z5700,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2844,Z6656,Z2844,Z2844⟩,⟨Z3825,(R Z7769 u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4170 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1469 29),(R Z5122 u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2333 45),Z6198,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6861 u68 68) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4378 u87 87),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5238 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6418 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3370,(R Z7505 u88 88),Z3370,Z3370⟩⟩,⟨⟨(R (R Z988 u67 67) u87 87),Z4707,(R (R Z988 u67 67) u87 87),(R (R Z988 u67 67) u87 87)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5501,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2749,Z6546,Z2749,Z2749⟩,⟨Z3635,(R Z7678 u88 88),Z3635,Z3635⟩⟩,⟨⟨Z1325,Z5006,Z1325,Z1325⟩,⟨Z2214,Z5757,Z2214,Z2214⟩,⟨Z2877,Z6692,Z2877,Z2877⟩,⟨Z3873,(R Z7799 u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u78 78),(R (R Z4200 u79 79) u87 87),(R (R u70 (R Z298 u69 69) 70) u78 78),(R (R u70 (R Z298 u69 69) 70) u78 78)⟩,⟨(R u93 Z1495 93),(R Z5144 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2398 45),(R Z6248 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3211,(R Z7207 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z4462,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨Z1751,(R Z5262 u79 79),Z1751,Z1751⟩,⟨(R u113 Z2557 113),(R Z6450 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3491,(R Z7544 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z1095,(R Z4917 u78 78),Z1095,Z1095⟩,⟨(R u103 Z2015 103),(R Z5577 u87 87),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2776,Z6578,Z2776,Z2776⟩,⟨Z3696,(R Z7709 u104 104),Z3696,Z3696⟩⟩,⟨⟨Z1356,Z5042,Z1356,Z1356⟩,⟨Z2242,Z5864,Z2242,Z2242⟩,⟨(R u60 Z2961 60),(R Z6770 u68 68),(R u60 Z2961 60),(R u60 Z2961 60)⟩,⟨(R Z4052 u78 78),Z7818,(R Z4052 u78 78),(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨(R Z481 u42 42),(R Z4232 u79 79),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u93 Z1527 93),(R Z5181 u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2482 u104 104),Z6350,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3293,Z7285,Z3293,Z3293⟩⟩,⟨⟨(R u16 Z787 16),Z4531,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1819,(R Z5298 u79 79),Z1819,Z1819⟩,⟨(R u113 Z2604 113),(R Z6478 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3540,(R Z7626 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z1157,Z4955,Z1157,Z1157⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5648,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2802,(R Z6614 u104 104),Z2802,Z2802⟩,⟨Z3762,Z7738,Z3762,Z3762⟩⟩,⟨⟨Z1394,(R (R Z5064 u78 78) u79 79),Z1394,Z1394⟩,⟨(R u106 Z2279 106),(R Z5986 u68 68),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3018,(R (R Z6819 u68 68) u88 88),Z3018,Z3018⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4144 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u60 Z1432 60),(R (R Z5105 u78 78) u87 87),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2319 109),(R (R Z6026 u64 64) u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3068 60),(R (R Z6848 u68 68) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z542,Z4336,Z542,Z542⟩,⟨(R (R Z1604 u79 79) u87 87),(R (R Z5223 u79 79) u87 87),(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨(R u113 Z2512 113),Z6390,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3328,(R Z7374 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u84 Z923 84),Z4616,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1839,Z5460,Z1839,Z1839⟩,⟨(R Z2675 u124 124),Z6516,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3595,(R (R Z7662 u88 88) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u93 Z1293 93),Z4986,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2185 106),Z5716,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2852,Z6664,Z2852,Z2852⟩,⟨Z3830,(R Z7773 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z150,(R Z4175 u78 78),Z150,Z150⟩,⟨(R u29 Z1483 29),(R Z5127 u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6210,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3181 u64 64),(R (R Z6868 u64 64) u68 68),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4404 u87 87),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5245 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),Z6426,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3427,(R Z7510 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u84 Z1030 84),Z4718,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1946 u6 6),(R Z5526 u87 87),(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨Z2756,Z6554,Z2756,Z2756⟩,⟨Z3644,(R Z7683 u88 88),Z3644,Z3644⟩⟩,⟨⟨Z1330,Z5011,Z1330,Z1330⟩,⟨Z2223,Z5781,Z2223,Z2223⟩,⟨(R (R Z2890 u88 88) u104 104),Z6704,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,⟨Z3877,(R Z7804 u104 104),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z421 1),(R Z4206 u79 79),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1499 93),(R Z5151 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6258,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3235 u64 64),(R (R Z7237 u64 64) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4475,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u106 Z1756 106),(R Z5267 u79 79),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2576 49),(R Z6456 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3498,Z7559,Z3498,Z3498⟩⟩,⟨⟨Z1117,(R (R Z4923 u79 79) u87 87),Z1117,Z1117⟩,⟨(R u103 (R u71 Z2022 71) 103),Z5593,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨Z2780,Z6586,Z2780,Z2780⟩,⟨Z3722,Z7713,Z3722,Z3722⟩⟩,⟨⟨Z1360,Z5047,Z1360,Z1360⟩,⟨(R u60 Z2250 60),(R Z5907 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u106 Z2989 106),(R Z6775 u68 68),(R u106 Z2989 106),(R u106 Z2989 106)⟩,⟨Z4062,Z7833,Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u106 Z495 106),(R Z4238 u79 79),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1533 93),(R Z5186 u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6358,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3300,Z7323,Z3300,Z3300⟩⟩,⟨⟨(R u16 Z796 16),Z4546,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1823,(R Z5303 u79 79),Z1823,Z1823⟩,⟨(R u113 Z2614 113),(R Z6485 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3547,(R Z7636 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R Z1172 u7 7),Z4961,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨(R u106 Z2165 106),Z5659,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z2811 u39 39),(R (R Z6628 u64 64) u104 104),(R Z2811 u39 39),(R Z2811 u39 39)⟩,⟨Z3767,(R Z7742 u104 104),Z3767,Z3767⟩⟩,⟨⟨Z1404,(R (R Z5071 u78 78) u79 79),Z1404,Z1404⟩,⟨(R Z2293 u124 124),(R Z5994 u68 68),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3043,(R (R Z6825 u68 68) u88 88),Z3043,Z3043⟩,Z4114⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33599 ok33599)
