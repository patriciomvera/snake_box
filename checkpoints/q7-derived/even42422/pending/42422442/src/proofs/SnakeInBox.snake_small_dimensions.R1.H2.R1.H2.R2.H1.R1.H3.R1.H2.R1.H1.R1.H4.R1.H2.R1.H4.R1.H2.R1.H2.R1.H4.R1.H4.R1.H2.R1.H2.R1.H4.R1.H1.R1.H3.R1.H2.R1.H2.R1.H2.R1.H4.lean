import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s13207 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153051260267364422) (lf 57349) (lf 57349)) (lf 1679437) (lf 1024123) (lf 1144037459110920244)) (node (lf 10182981059645083369476) (lf 118211661586583) (lf 3318163) (lf 936823494652559368)) (node (lf 1044936279962468516) (lf 1990887) (lf 963857187447603230) (lf 118760409694220)) (node (lf 8523341879) (lf 131957302001868) (lf 112155286831148) (lf 8781587017975575740452))) (node (node (node (lf 11074084997) (lf 140753327816812) (lf 11074084997) (lf 11074084997)) (lf 16040681615) (lf 3350935) (lf 918844280247222336)) (node (lf 963870386419851398) (lf 761939) (lf 3252619) (lf 1071931485487005704)) (node (lf 130853629116558) (lf 15906676933) (lf 1080950779504230430) (lf 1153029266276384782)) (node (lf 112713432342661) (lf 62129856946257) (lf 117656066375724) (lf 1153035864956862502))) (node (node (lf 13355835527) (lf 7584096337) (lf 3309861) (lf 1008923970718318656)) (node (lf 1835166) (lf 6510338079) (lf 107212987269150) (lf 972885280778911752)) (node (lf 11363716797751741530132) (lf 16040911047) (lf 963862685005742120) (lf 140751447654420)) (node (lf 15503909063) (lf 1153054011597586640) (lf 963865983540789294) (lf 140751985377336))) (node (node (lf 3154370575) (lf 64327135043605) (lf 3178821) (lf 963882478765523020)) (node (lf 1384489) (lf 1585320401457348688) (lf 13086916672) (lf 1071975467697684488)) (node (lf 466999) (lf 7449976939) (lf 95661806960684) (lf 140751985098774)) (node (lf 110514274869385) (lf 140204310421719) (lf 100059853537332) (lf 1098997069488488516)))) (node (node (node (node (lf 1204357) (lf 1071975472529522768) (lf 1204357) (lf 1204357)) (lf 100344827939109294114897932) (lf 14093884496544902529118) (lf 918834384642506806)) (node (lf 5838921751) (lf 9076798002144061571270) (lf 3490145) (lf 6124958618387998687240)) (node (lf 3020201997) (lf 8929278100447367282850) (lf 783713200876404766) (lf 140751447654412)) (node (lf 175926223028280) (lf 16175194347) (lf 131948912050220) (lf 140751985213476))) (node (node (node (lf 2617319431) (lf 1153055660595642472) (lf 2617319431) (lf 2617319431)) (lf 999913480043151502) (lf 3277077) (lf 109959484866624)) (node (lf 153935386165268) (lf 1827027) (lf 3219847) (lf 7674584199774221926408)) (node (lf 532527) (lf 7449944167) (lf 8855355976573503766558) (lf 1153035863346249742)) (node (lf 8412634141899923931268) (lf 62129722695761) (lf 1144046255204073516) (lf 1153051258119880742))) (node (node (lf 1122313) (lf 15101206729) (lf 3227943) (lf 1080987063388209216)) (node (lf 1368227) (lf 15101321431) (lf 95668450738220) (lf 972886380290555912)) (node (lf 65424767508519) (lf 15503777959) (lf 1144006672784916520) (lf 7674584207470803320854)) (node (lf 44535120453701) (lf 8389566549) (lf 1144009971319963694) (lf 1153051259327840312))) (node (node (lf 11745222791) (lf 1761367) (lf 3162439) (lf 1080976069077368908)) (node (lf 2751782921) (lf 15101321425) (lf 139651063988288) (lf 1153051256106614792)) (node (lf 466997) (lf 62129722712141) (lf 95665833492524) (lf 7674593222366639472676)) (node (lf 119310502109321) (lf 1144050111280365782) (lf 123151745286196) (lf 1153052359644790852)))) (node (node (node (node (lf 1204363) (lf 1153049061915164752) (lf 1204363) (lf 1204363)) (lf 129756332400842) (lf 140754603131102) (lf 100063880151094)) (node (lf 118209782145171) (lf 9076798002144061472918) (lf 3178857) (lf 8781289765007005958152)) (node (lf 3154436111) (lf 7315693605) (lf 86867056164894) (lf 140753058463756)) (node (lf 1630403) (lf 16175194287) (lf 1144024264971190316) (lf 1153055656032239652))) (node (node (node (lf 4764917767) (lf 1153056760509939822) (lf 4764917767) (lf 4764917767)) (lf 1071978770662473870) (lf 3490073) (lf 1080976068271767616)) (node (lf 1302559) (lf 6510321749) (lf 3441021) (lf 1153011673687425032)) (node (lf 925741) (lf 7986798663) (lf 963857189998084126) (lf 1153052356020912142)) (node (lf 56630687899719) (lf 141303419363565) (lf 95665833541678) (lf 1153030368606601272))) (node (node (lf 110512261111941) (lf 132506252353737) (lf 3424565) (lf 139646433460288)) (node (lf 88858040197222780681601030) (lf 17114587351) (lf 13087244332) (lf 9076689871766028861448)) (node (lf 135802102669463) (lf 132506789388489) (lf 92364614402088) (lf 7674728322658879438870)) (node (lf 44535120453641) (lf 16443654372) (lf 963865983540953134) (lf 7674737355146901635140))) (node (node (lf 122889) (lf 119311441748119) (lf 3342663) (lf 117656066375764)) (node (lf 7046897705) (lf 17248821457) (lf 1144026468625399884) (lf 140747017928716)) (node (lf 12416630952) (lf 68726792233005) (lf 131948911951916) (lf 7674728330355460833316)) (node (lf 8560262142083443769540) (lf 1144050110474928310) (lf 1008916274136809524) (lf 9002947965552190685254)))) (node (node (node (node (lf 2483134469) (lf 1153056758496673872) (lf 2483134469) (lf 2483134469)) (lf 16040845521) (lf 17249059056) (lf 900819989354315830)) (node (lf 819742003734659206) (lf 14564376776) (lf 3244399) (lf 747672307484491784)) (node (lf 131403384938639) (lf 16443580645) (lf 8855256897381701435422) (lf 7674584203072756809742)) (node (lf 46734412161093) (lf 17114718383) (lf 1144026463994478636) (lf 1153029267886997542))) (node (node (lf 11208302727) (lf 6510223437) (lf 3490079) (lf 123151745450048)) (node (lf 10551960982613777399822) (lf 8389369933) (lf 3359103) (lf 9002758780282980319240)) (node (lf 3691421747) (lf 16577798375) (lf 92363272060968) (lf 936856480001851412)) (node (lf 12027736550504384708614) (lf 9445818464107210014928) (lf 9371765740242601426990) (lf 8781587028970692018232))) (node (node (lf 109962438189188) (lf 16309215443) (lf 3408193) (lf 1080976068271833164)) (node (lf 88859811120685952352403462) (lf 17114587295) (lf 918841538044854318) (lf 9002947931467330224136)) (node (lf 135252212498582) (lf 1080992019110461640) (lf 92367298756648) (lf 972891878788300822)) (node (lf 57729259970569) (lf 8523800663) (lf 1144009971320127534) (lf 8707800059272789360708))) (node (node (lf 663561) (lf 135804250415303) (lf 3424597) (lf 1144046255204073556)) (node (lf 128104447402121) (lf 1925349) (lf 783713199668428830) (lf 936838887815544844)) (node (lf 4362592303) (lf 131957302051044) (lf 963870381587218476) (lf 1153030367264423972)) (node (lf 8560262142083443753096) (lf 7852597305) (lf 123151745450036) (lf 1071975471858434118))))) (node (node (node (node (node (lf 286727) (lf 1153055658313941062) (lf 286727) (lf 286727)) (lf 59928551661581) (lf 1040507) (lf 131949717749812)) (node (lf 1237015) (lf 135804116164759) (lf 3375457) (lf 118756382703624)) (node (lf 1044928033423917192) (lf 1892547) (lf 86869740453918) (lf 140750642249740)) (node (lf 4228243487) (lf 1957999) (lf 5637668908) (lf 9002947946860493013028))) (node (node (node (lf 13221568645) (lf 1099009165458571374) (lf 13221568645) (lf 13221568645)) (lf 14966907023) (lf 3449251) (lf 109956800512064)) (node (lf 1543675913) (lf 761931) (lf 3424633) (lf 7674521149379438624776)) (node (lf 4362461229) (lf 15906676901) (lf 86869740617758) (lf 972886380693209102)) (node (lf 125907571875973) (lf 7584211053) (lf 1144031961552699436) (lf 1098997067475222566))) (node (node (lf 11208417415) (lf 14027432137) (lf 3326245) (lf 1080981565829988416)) (node (lf 303139) (lf 8523604055) (lf 900827138461597726) (lf 9002893888271801679880)) (node (lf 11363716797751741415444) (lf 16040911015) (lf 1008898681950535720) (lf 17181638676)) (node (lf 14430036103) (lf 1990771) (lf 1008901980485582894) (lf 8707908139066776682552))) (node (node (lf 10671480971) (lf 12544308438262509879316) (lf 3195205) (lf 9371909871923351961676)) (node (lf 2751782949) (lf 193520556818512) (lf 123158389325888) (lf 140751984984072)) (node (lf 4362543157) (lf 16040960235) (lf 900815587817930796) (lf 1153049058022850582)) (node (lf 128107668906183) (lf 140204310323415) (lf 1008906378532012084) (lf 140751985475652)))) (node (node (node (node (lf 1597573) (lf 1098997070293794896) (lf 1597573) (lf 1597573)) (lf 130305886871749) (lf 14093884496544902398014) (lf 963870381587300406)) (node (lf 47832447049751) (lf 8191327264458147414166) (lf 3514795) (lf 7305550239107557474312)) (node (lf 7315234853) (lf 1876069) (lf 7527055295275178770462) (lf 127557845188620)) (node (lf 565315) (lf 16175194343) (lf 8322023468) (lf 1153049058962374692))) (node (node (node (lf 2617368583) (lf 1153052362329145452) (lf 2617368583) (lf 2617368583)) (lf 1071971074081079438) (lf 3277079) (lf 1144024264971190336)) (node (lf 153935386165256) (lf 1827019) (lf 3375485) (lf 972867688592605192)) (node (lf 925743) (lf 7047274567) (lf 918821193724297246) (lf 140751985033230)) (node (lf 1026930679425286276) (lf 7584194665) (lf 95661807009838) (lf 1153052357631524902))) (node (node (lf 335881) (lf 16174948553) (lf 3309863) (lf 123153624596544)) (node (lf 88255274378863047984037892) (lf 1843423) (lf 10939269164) (lf 8707754990291166740488)) (node (lf 65424633159703) (lf 1908841) (lf 783718698434543656) (lf 972867689532129302)) (node (lf 57729259987013) (lf 8389566517) (lf 7527172397661583638574) (lf 9003083065844430651448))) (node (node (lf 11745353871) (lf 65426780905495) (lf 3211591) (lf 9372026965513663807564)) (node (lf 7046766631) (lf 17248821471) (lf 1144024269602144328) (lf 9003083039456151584776)) (node (lf 532537) (lf 68727060930637) (lf 1144009971319816236) (lf 1153012775078117412)) (node (lf 128106595131529) (lf 1144050111280365750) (lf 131948912050228) (lf 1153055658179723332)))) (node (node (node (node (lf 1597579) (lf 1153051260938453072) (lf 1597579) (lf 1597579)) (lf 14027415751) (lf 140754603065566) (lf 900819986669961270)) (node (lf 118208171532423) (lf 9076798001593970114710) (lf 3211625) (lf 9002650693891923230728)) (node (lf 7449468967) (lf 7852564517) (lf 86869740519454) (lf 140753461166092)) (node (lf 1663171) (lf 17114718443) (lf 112155823800364) (lf 9002839861568947552294))) (node (node (lf 4765048839) (lf 1712209) (lf 3359007) (lf 112158508154944)) (node (lf 10551816850382935736334) (lf 6510321741) (lf 3473789) (lf 7305658325498614562824)) (node (lf 532521) (lf 7986798631) (lf 1080950780309930014) (lf 1153055654555844622)) (node (lf 12027736550504451858498) (lf 141303419363561) (lf 819750793988456494) (lf 972891881070002232))) (node (node (lf 92368171745412) (lf 1080987069898653896) (lf 3506485) (lf 918844283468480584)) (node (lf 88859811120685952419553314) (lf 14967038111) (lf 139651063988268) (lf 1153030365385375752)) (node (lf 135801968320663) (lf 132506789388457) (lf 963862685005905960) (lf 972885281718435862)) (node (lf 57729259986953) (lf 2007282) (lf 1008901980485746734) (lf 972886384317087812))) (node (node (lf 663567) (lf 122610110881991) (lf 3457357) (lf 123153624596564)) (node (lf 101716168335525) (lf 1153045214564909264) (lf 139651063988348) (lf 14495678476)) (node (lf 1515688) (lf 132507057873101) (lf 8321925164) (lf 7674737337554715590692)) (node (lf 7969930299079227113608) (lf 7986913385) (lf 1008918473160097844) (lf 1153035867104346182)))) (node (node (node (node (lf 2483200005) (lf 1099005866923688040) (lf 2483200005) (lf 2483200005)) (lf 16040730767) (lf 17249059040) (lf 9371846809433940754486)) (node (lf 963857191810515078) (lf 123159866687688) (lf 3285391) (lf 891787497707831304)) (node (lf 11745411214) (lf 15638241477) (lf 900806791725056030) (lf 1153011674090078222)) (node (lf 42336097181701) (lf 9372026984762366017710) (lf 131948912214060) (lf 972886382303821862))) (node (node (lf 13355786375) (lf 7583965261) (lf 3178789) (lf 131948912214080)) (node (lf 10671546511) (lf 1826911) (lf 3383707) (lf 1153012773199069192)) (node (lf 31339638464533) (lf 15638257863) (lf 900812289283031080) (lf 140750642249748)) (node (lf 14430052551) (lf 1085498367919587536) (lf 900815587818078254) (lf 1153035866164822072))) (node (node (lf 13624270987) (lf 14430134419) (lf 3440961) (lf 112158508220492)) (node (lf 100617059377319) (lf 1843297) (lf 1144021519413788718) (lf 1153035862943596552)) (node (lf 1515577) (lf 1080992019110232232) (lf 1144006672785080360) (lf 1153035863883120662)) (node (lf 57729796874249) (lf 8523800631) (lf 9371909855430677545006) (lf 9002947964452679057476))) (node (node (lf 1543675923) (lf 119311441649815) (lf 3490133) (lf 139646433460308)) (node (lf 101716168319113) (lf 1990885) (lf 86865713922078) (lf 140748494503948)) (node (lf 4362592287) (lf 1080994218402152652) (lf 1080963973643681836) (lf 972891879727824932)) (node (lf 1679563) (lf 206716105818168) (lf 139646433132596) (lf 1108004268877463622))))) (node (node (node (node (node (lf 1106053) (lf 1044953874765250640) (lf 1106053) (lf 1106053)) (lf 100344827885064449117683724) (lf 1711436586065756252) (lf 139646433460276)) (node (lf 3691241495) (lf 122609976533143) (lf 3408225) (lf 639585915219591176)) (node (lf 1044936279962468488) (lf 1990891) (lf 1144001175226777630) (lf 140750776483852)) (node (lf 8523341871) (lf 69826572574767) (lf 117653516058668) (lf 9076734923155465437220))) (node (node (node (lf 13221798021) (lf 140753462034542) (lf 13221798021) (lf 13221798021)) (lf 16040648847) (lf 3547567) (lf 1008916274136809536)) (node (lf 3825393685) (lf 778323) (lf 3449251) (lf 6125057697579801018376)) (node (lf 385069) (lf 16443547845) (lf 1144001175226941470) (lf 1153030365788028942)) (node (lf 1026932878649893058) (lf 62129856913489) (lf 1080987063388209196) (lf 140751985229862))) (node (node (lf 13355901063) (lf 15101206733) (lf 3162407) (lf 117656066375744)) (node (lf 319523) (lf 6376054815) (lf 918841536971112478) (lf 1153029265873731592)) (node (lf 1499191) (lf 16577781959) (lf 1080956277062205480) (lf 140753058463764)) (node (lf 8486466154191170060422) (lf 16577896691) (lf 1080959575597252654) (lf 8781695115361749106744))) (node (node (lf 11745222795) (lf 12544308434414017740820) (lf 3293509) (lf 8855446073854818779212)) (node (lf 31338833174565) (lf 193520556802128) (lf 131952334995520) (lf 1153049057083326472)) (node (lf 4362543157) (lf 15906726091) (lf 918829986595848236) (lf 1153052356557783062)) (node (lf 119310502125705) (lf 140204310323383) (lf 112155286831156) (lf 1153049061109858372)))) (node (node (node (node (lf 1204359) (lf 1108004269548552272) (lf 1204359) (lf 1204359)) (lf 1062963875027697860) (lf 14093884496544365527102) (lf 1008906378532094006)) (node (lf 84023517546408279781031942) (lf 9076798002144061571222) (lf 3539297) (lf 972855593964519432)) (node (lf 59926403915789) (lf 7047258181) (lf 7895990176750040891422) (lf 135254426697740)) (node (lf 581699) (lf 17114734831) (lf 139646432968748) (lf 1153051257985663012))) (node (node (node (lf 4764852231) (lf 1153055660864077932) (lf 4764852231) (lf 4764852231)) (lf 1071978771065159822) (lf 3408153) (lf 112155823800384)) (node (lf 153935386148872) (lf 1728715) (lf 3391869) (lf 8781388844198808289288)) (node (lf 368681) (lf 7047274535) (lf 86869740781598) (lf 1153049057485979662)) (node (lf 1026932878448541828) (lf 7584194641) (lf 963865983540690990) (lf 1153055656166457382))) (node (node (lf 598025) (lf 16175079633) (lf 3326247) (lf 131949717749824)) (node (lf 88255274414891845003001860) (lf 17114603743) (lf 123158389325868) (lf 8781541966586139164680)) (node (lf 101717107859607) (lf 7584161865) (lf 900812289283194920) (lf 972868789043773462)) (node (lf 40136939708425) (lf 7852433461) (lf 918829987132964910) (lf 1153052358839484472))) (node (node (lf 783713206178758790) (lf 12618104422856248672278) (lf 3260743) (lf 1144026463994871884)) (node (lf 3825541157) (lf 15101272273) (lf 112163272949836) (lf 1153052355618258952)) (node (lf 466985) (lf 68727060930605) (lf 4295393324) (lf 7674674287159932289060)) (node (lf 119311039013001) (lf 1144050111280234678) (lf 8322023476) (lf 972891882009526342)))) (node (node (node (node (lf 7158066364012550996100) (lf 1153052360450097232) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 16040730823) (lf 140204243271902) (lf 8265042165009354391606)) (node (lf 118209782210711) (lf 123709622509769) (lf 3309929) (lf 1152999579059339272)) (node (lf 7449468943) (lf 6778560549) (lf 1144001175226843166) (lf 972859992413749262)) (node (lf 1728707) (lf 16040943791) (lf 1008918473160097836) (lf 1153022670817132582))) (node (node (lf 9597689991) (lf 5436448841) (lf 3408159) (lf 1144026463994478656)) (node (lf 10551960965571011592206) (lf 8389402717) (lf 3506557) (lf 7674593206973476683784)) (node (lf 925737) (lf 6912794663) (lf 1144001175227432990) (lf 1153056754067488782)) (node (lf 12027736542807803314182) (lf 141303419347177) (lf 7379517380278345973806) (lf 8560226100085774745656))) (node (node (lf 109960357789828) (lf 1728595) (lf 3350935) (lf 1008916274136907848)) (node (lf 88859811084653856798556166) (lf 2089183) (lf 95668450885678) (lf 972891877848776712)) (node (lf 101167352037526) (lf 128108474212521) (lf 1008898681950699560) (lf 972886381230080022)) (node (lf 57729796874309) (lf 2007268) (lf 1080959575597416494) (lf 1153030369411907652))) (node (node (lf 106505) (lf 135804653084887) (lf 3490125) (lf 1144037459110920276)) (node (lf 101716168335497) (lf 106994141370981130044981282) (lf 756691601769955358) (lf 118757322309644)) (node (lf 516147) (lf 132507057823949) (lf 139646432870444) (lf 972886382169604132)) (node (lf 8560262138234951729288) (lf 7986913337) (lf 1080976068271767604) (lf 1044953874094161990)))) (node (node (node (node (lf 4630683653) (lf 140753059381352) (lf 4630683653) (lf 4630683653)) (lf 16040681671) (lf 141304291786976) (lf 8855355989767643299894)) (node (lf 963870386419851410) (lf 15034163400) (lf 3342703) (lf 936823494652624904)) (node (lf 15973343398) (lf 15638241445) (lf 86867056263198) (lf 1153012773601722382)) (node (lf 97926681079912863791333380) (lf 1974385) (lf 8322187308) (lf 1153030367398641702))) (node (node (lf 10134610055) (lf 6510223433) (lf 3195173) (lf 8322187328)) (node (lf 122056462221454) (lf 6510338135) (lf 3506559) (lf 1153022668803866632)) (node (lf 64325255864357) (lf 15638257831) (lf 918826688060948520) (lf 140750776483860)) (node (lf 15503794375) (lf 1153054011731837136) (lf 918829986595995694) (lf 1044953873154637880))) (node (node (lf 5167751181) (lf 16309182611) (lf 3506497) (lf 1144026463994544204)) (node (lf 8486322021408760414342) (lf 1585320401457348688) (lf 109964249595968) (lf 1044953869933412360)) (node (lf 3825655861) (lf 1080992018976014504) (lf 95661001654316) (lf 1062968269382451222)) (node (lf 114912455614661) (lf 7986667575) (lf 1008901982364893230) (lf 1153035866970128452))) (node (node (lf 14161207443) (lf 135804250415255) (lf 3359063) (lf 1008923972597448790)) (node (lf 128104447385737) (lf 1876163) (lf 900806791724892190) (lf 140748628738060)) (node (lf 8523358271) (lf 131957302051020) (lf 1144014369366392876) (lf 8560226089090658467876)) (node (lf 1925323) (lf 206716105719864) (lf 1008923970718318644) (lf 140751985492038))))) (node (node (node (node (node (lf 1138821) (lf 1062968273274765392) (lf 1138821) (lf 1138821)) (lf 100344827939109294114947084) (lf 1711436586065690716) (lf 900819985864589366)) (node (lf 5838725143) (lf 135804116066455) (lf 3440993) (lf 6051171642093026263048)) (node (lf 1044936279962452104) (lf 1925315) (lf 783713200071098398) (lf 118761215098892)) (node (lf 8523341855) (lf 13503521126143666995246) (lf 123151745286188) (lf 1153035864822644772))) (node (node (node (lf 1105927) (lf 140753864687732) (lf 1105927) (lf 1105927)) (lf 1071978771065159878) (lf 3383707) (lf 1080973869248479296)) (node (lf 3825377289) (lf 778315) (lf 3187075) (lf 7305649318299359805448)) (node (lf 385065) (lf 15369543845) (lf 918821191039942686) (lf 972891878251429902)) (node (lf 918844288368394372) (lf 7584211049) (lf 123153624596524) (lf 1153049059096592422))) (node (node (lf 13356032135) (lf 16174948557) (lf 3211559) (lf 1144031961552699456)) (node (lf 1351843) (lf 8523603999) (lf 107212987924510) (lf 7674737322161552801800)) (node (lf 31339772698647) (lf 16577781927) (lf 92367298592808) (lf 140753863868436)) (node (lf 1646665) (lf 16577880275) (lf 95665833639982) (lf 8781713129760258621496))) (node (node (lf 10671480967) (lf 12544308438262509764628) (lf 3342661) (lf 1008918475039309900)) (node (lf 22542605918217) (lf 15101321433) (lf 13087244352) (lf 9003074032256896827400)) (node (lf 3825639465) (lf 130857723322570) (lf 1080959575597105196) (lf 1153055655092715542)) (node (lf 128106595147913) (lf 140204310192311) (lf 5637668916) (lf 1153051260133146692)))) (node (node (node (node (lf 1597575) (lf 140751985573968) (lf 1597575) (lf 1597575)) (lf 114362968260804) (lf 141304358953199) (lf 1080963973643763766)) (node (lf 118208171532435) (lf 9076770979996205891734) (lf 3195235) (lf 8707502788712033533960)) (node (lf 1433647) (lf 7047258149) (lf 86865713987614) (lf 17181638668)) (node (lf 1614019) (lf 140203907735727) (lf 1080973869248479276) (lf 1153052357497307172))) (node (node (node (lf 2617434119) (lf 1153055660998295662) (lf 2617434119) (lf 2617434119)) (lf 1071978771065127054) (lf 3424537) (lf 963882476215304256)) (node (lf 253979) (lf 14899888330) (lf 3416479) (lf 9002749773083725561864)) (node (lf 532525) (lf 7449927719) (lf 8855401012569777553438) (lf 1153051256509267982)) (node (lf 1630279) (lf 132507192107241) (lf 1008901980485484590) (lf 1153029269094957112))) (node (node (lf 110512261111943) (lf 123709085556937) (lf 3391797) (lf 1144046255204073536)) (node (lf 125355399856260) (lf 1827031) (lf 131952334995500) (lf 9002902895471056437256)) (node (lf 135802102669479) (lf 108807456308923179341512744) (lf 918826688061112360) (lf 972878684648570902)) (node (lf 57729796874311) (lf 68727329169461) (lf 9371864819434403758126) (lf 1153055657374416952))) (node (node (lf 122893) (lf 119311441748167) (lf 3293511) (lf 1008923970718318676)) (node (lf 7046766629) (lf 17248821465) (lf 1080976073842098252) (lf 118756785373196)) (node (lf 1515702) (lf 62129722466349) (lf 112155286732844) (lf 1153022670682914852)) (node (lf 128107668906121) (lf 1112522164304265398) (lf 139646432968756) (lf 8707800060372300988486)))) (node (node (node (node (lf 2483101701) (lf 1153055658985029712) (lf 2483101701) (lf 2483101701)) (lf 14027382927) (lf 141304358904033) (lf 8855337975369133785142)) (node (lf 118209782145159) (lf 15034163414) (lf 3162479) (lf 738665108095533064)) (node (lf 61026049777679) (lf 15906709733) (lf 819741997895434270) (lf 1153003977508569102)) (node (lf 1613893) (lf 17114718439) (lf 112158508154924) (lf 7674728331454972461094))) (node (node (lf 10134560903) (lf 62128917192781) (lf 3440927) (lf 117653516222528)) (node (lf 10551960982613777399830) (lf 8389369941) (lf 3539325) (lf 972868788104249352)) (node (lf 925761) (lf 16040927463) (lf 783718697226567720) (lf 936838887815544852)) (node (lf 98531217821732469624815622) (lf 141303419314385) (lf 8264961095818015064110) (lf 8707800052675719594040))) (node (node (lf 109962438189190) (lf 5839167571) (lf 3375425) (lf 1008916276016054344)) (node (lf 88859811120682653817520134) (lf 1826975) (lf 107214061174830) (lf 8707800026287440527368)) (node (lf 1107986675685179542) (lf 132506789159081) (lf 1080956277062369320) (lf 1153030366324899862)) (node (lf 44535120437257) (lf 2023543) (lf 95665833803822) (lf 972891881875308612))) (node (node (lf 663565) (lf 122610110881943) (lf 3391829) (lf 131949717749844)) (node (lf 128105521160359) (lf 1892581) (lf 756691603112132638) (lf 140747554865164)) (node (lf 4362592311) (lf 1080994218402152652) (lf 100059853537324) (lf 9002902910864219226148)) (node (lf 8560262142083443769480) (lf 7986815033) (lf 112158508154932) (lf 1062968272603676742)))) (node (node (node (node (lf 4630814725) (lf 1099008065946943596) (lf 4630814725) (lf 4630814725)) (lf 13624729743) (lf 17248944352) (lf 8855401025763917086774)) (node (lf 963870385950048390) (lf 778333) (lf 3482023) (lf 1062924286098046984)) (node (lf 15973343374) (lf 16443613413) (lf 963857187447767070) (lf 1153022669206519822)) (node (lf 97926681115943859833552900) (lf 62129856946281) (lf 1080981565829988396) (lf 972891879862042662))) (node (node (lf 11208351879) (lf 7583965257) (lf 3260709) (lf 139646433132608)) (node (lf 1843359) (lf 8523620447) (lf 3539327) (lf 7674728314962298044424)) (node (lf 64324987297813) (lf 16577847527) (lf 92364614238248) (lf 118761215098900)) (node (lf 118210990497927) (lf 1153054011731804368) (lf 95663149285422) (lf 1098997068683182136))) (node (node (lf 1171471) (lf 1089988771729391762) (lf 3522881) (lf 8855401037858544992332)) (node (lf 8486322024707295297670) (lf 193520556818524) (lf 112163272884288) (lf 1062968268442927112)) (node (lf 4362543159) (lf 1925227) (lf 819750793317302316) (lf 1098997066401480726)) (node (lf 119310502125765) (lf 69826975031351) (lf 1144009971320455214) (lf 1044953873959944260))) (node (node (lf 5704687637) (lf 135804116164807) (lf 3424599) (lf 1144046255204171888)) (node (lf 128105521160329) (lf 1925351) (lf 86867056099358) (lf 936856480001851404)) (node (lf 4228309023) (lf 130307833233612) (lf 109955995140140) (lf 8707800041680603316260)) (node (lf 1663115) (lf 206715971502136) (lf 123153624596532) (lf 1153049061244076102))))))
set_option maxRecDepth 524288 in
private def p13207 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2343c381e51135023635480270ee6023406e81c703961dec3b8888b0f060fcc42540dd8ef61cdc44480270ee60cac0c686a901ba1e141f9878311161dc400e826b0ed203ac1e183dd0f02129c2308491033a078c1a782010efe0e743be426b811a0f143b686a901ea05c60a6817081bb22241e2876d011a009c3b9832b0d52037413e81510ed20fb407583c3088906d601383470ef5023601387730d521dec04681c703961dc4011888b0f060fcc3c2878705de0a6c13a8055018200d405e408d8e921cdc3bd8889014a1db403d87730d5206d43b4833101ba03d42368785093609ac215878705de05c40a2808d016203020dac773004e03ac195818d036a115422688a3011206dc2378481092a0cfc3c343c5804e1dcc195877b078a224c444802707f20fdc1ea87830f0a11c43bf43c5878a1dca198c6a901ba1e1407a8039004e1dcc195818d036e0cc41348749029a213206ec03901ea037219fc027065603ac1e1834f0f020e7442c833e83c703ac0f143d581e2078a1e2c027065606340db826907a90d1e1fb8785068e09f40a983c491131aa4013830b061a22ba438c1fb04210f4601a80548787031408983a710e10bd63bf82f5063e0f0c1e8436386c620ca42cc02706562232426c6a9013e002402944af8192054c42c447783f6089a06ec0c901b90da6242835f895e11da08bc0c5022e035217ac02703160c340ce82f5069e08041af839d06d21dfc18f837681af031406b40df808603240a980de878b009c1fc83c488e30c7c42641b588e2009c19581b480cb019400a4865818a224206ec34701b91aa645886a8909722643c2477d863e12861b1837687570e6420a41e387560d3a022c04503c5088e11182ae893b0644022828703890aae15f8864845f07ec157422b84560aac117449989421262013c0270ef5036622684550939029e16a883e804f009c0e3889c804f212c01380410e3200ec03886a8804f212c3be8773014e22243bd80390ed200d438c8111004e0cd406280ff03de229c06c814502e122be0f487709113212c3548889007a22ba444c74911121aa243cc2cb05e5029e43c80a6916f038402b4879806e22da053c6a90eda029c39b484b8efa22c4354887903ce22ec42588b78e92225645f876c90f322c4354877d117a1dcc45c876d117e1d2407c876910f222dc02a4879866a00cc062800700121be40378719017601b404c8879021e051444a846e8143032405048bf814a1cda45ec8b7117703fc02b41ab831e06aa45cc057116f07bc3bd48a7866a00cc0c688a70899225644a80d8916b0ab41558288916707ec116487b818a21ea458c0750df1212e3bd81e3867606440f1884a915f01c438c48ad912a11ba455c2e705352236446844c91530b5420a48a788aa11c40db88a584d20a6243dc33310f503760a780dc911f223c1bb48a3818a0cd406b4445888a1e02450c14504d20fba1eac3d5052d227e3bd889d8f0e226e177829c913309f444bc3d505350f161e28782912b120422543d585de1e1a19fc0c501ae0f5406a81450f0a043c19f840f11020c141cd427784ee09c4157489390d21242448c11301a9223e18283d0911b115423881b4888b103c3c3429183220784222428f851e0aa4148488b864a07a2444c0a30e6d0f560a583d486630cc413581b6910f0d1401d81c487ab03141ea484b84f607123dcc009000a02623dbc00501350f56196802f01ad0f4e16781bb05110286023884a813b0284006809c870307ec114437d87aa0bec1e942f987020be41be47b587960f3431e405b845e089c02d806c87e30fc4402439f8f6a1ee41cf87b6910b0c8442243f190160fe43d943ed87da0c041f848838192037e1a380de91030cfc20783ea90ff063c17d81ac90fb063c19381ac90f7052406b4879866a06d60c681b490ef063401981b690eb00a401986ce8f7b0fd43de4873859608a2438c34f01aa117c248486f896211e6252847888d30e64036822883d3063c0f48445804606aa1eec18d018a111423480d707ba06da436c16102d6181a251c4b107f6108e21184a290d7062c0ce4869894e11a2065c0c30195219e01b805488ff0b6420942d185a20f9c2084409815e05fc04280b68547100c1ec840884db0dc420342098912122c22e4205840a0a8c104405984da11fc21b405780b2001402b486585c21034431c2e3090510be252842e90c30c6c0d24011817601b4008809a90bf063c06380250029125e253849690bb0c9c01281a888cb1204232444381760264008806c887b12a421e43c5878a0fba210c421088512ee0fd8245041d10ce25d8432823f0e0c08f44278866109c24182e090b7037c1a18347082921661a380dc90af032406f485580d6047a25dc4bb0905214e42482e090a30b541cc8412909f03241a480de8a5302fc29446678cce105c3344429893610a2426c3c507a1212e1a480dc909320dc242447d88fa12ec255447f884611fa249c4630952124a423c3cb080921161b183789087114425284b086bb0ce41ac435b86b60bdc1ae484190760622227c4af089d20fe0c98195055d20f612b8262895b095c136442d895a12bc216483b906e116241cc43b08bf129c2224425884a117a41bc4af095920d622b84b9897610ca21cc4bd05cb122c21c42e3897612e214fc2e5053e0b8a419c1fd044d) (ReplayFast.packedGroup 6 0x127a460c8c1086d126e116822b03fa126a149c3d70525215e08081070072215a467c49d097a0b9443f48cd85b220fa19cc3370671016612b82c500b1232e041840c91930e0c3b4489b913610da463c3d906fd22660c382c711321da2462c225051d230e02680aa918310bc054409983f608c201bc03701310ce619c8414917f06ec45ec2cf044d010e16780429177001c03648b9830a127221cc84d08721da2458c04d015922be1638408914f0f5414548a382ee057c0c4403f85b200fa42ac38d08290fbe1c8885480870fbc145403f807e010c44a4891871a212a06ac02f01a912fe44884be913f06ec1154899887202da446c2d7072201ac3bf411f8ed2047c4264889858e2262425c2d5082502f603380bc893f1dfc0fd80671111060e0c180b880cb01a403243458792127a0cfc0610306223208cc2d503f60d1411340df82f605ac425887e817b018c00a403f81be067c01f83f8808704640cf80430179227616a841086cf07f41b34555825a155244dc42f01550fbe1568226868b10541578345078e09fc1f74543826604bc2a1489980c202e244bc2fb05ee0fba249c1930925169609b812f0b49225616c8414912711fc0604891884a0622446c2c50171022e04582c5016d0e261c4838b06110efe12583be88570b3c116440383760a3a155c403055510061588262862707ec20040c38626030a05ac2c501690f7e015842a87570b1c1d5418183020f7a445c2cb111911d6019847489530adc25443f781d60fda206c2d711150d260f5840c808f011c1a4428d830e12e417182c7075602dc1eb80830519223e17882528757061c1d5415581b605521efc2c307bd22360fd82450459222e03580bc9113089c1578887868a09fc0ca4883857e0b7a200c401041d016602c80b690ff0b1404380b690fb0b7c435c8630755219616c841088ff0e3423f421183f609141084861807e220a42ec24710e1216e10582ae863f0c7c44740c3827e030a1c0c2430701216600f83150195214e4298330909f20e4065484d858e02e2425c83503111226163848908721022423c3350371124e0c88226823b0e4408e4473804612921bfc2c70925035641c80d4860b0c141bf444b81de11ca17fc2ff06fd071622581c50371210e0bd8188816b021c05a47bd86e60dd41844407849606ec03584068f0f0a741474785857e120443182de8f070af415f864689030604240443388660b7a3c0c2e30972061c3b480b90706017c118477f848e22ca3bec0db02411dee17b82ff06fe0eea3b9c39902410336159885301991dc620b838f08251db615a83468df31be42584385870a1da60c382c705e9047e02f811e8e930174103473781b6047216ec2b105b9120615f84808e330ae406646f988f2098a354c37d104d1276161849c895f05f41d544a9879e0cfa253c37d0f7d129619081aa89130b1c244449f856e11ee1fd847b067d123e247833e893b0f641d5449b83820c2224ac27505b9124e0c383ab092310e405c448f90860502245c2b707920cfa1efc3df075512260c0848187b60eaa23dc4230961097e12f84b4854712c421183fe823712cc0da820681db036c08d401981da00620f3c1e7054511d619a80d4823300fc08c4473861e0062012c327004a06aa238c27304de0aba111c21f044511be197886488db04f418980c288d700ac41c842a821321ac249834e8033006408480ca88c700bc0a380d688ab00cc19a88648687008402a418d912606320f6c1ed00ad046608c834310ad114615482ad0459113616d80c0888b07ec1064443878e05c2218c2d7017910ae08880d4881b008c205c31b01e1101e1c8822a880b008c01d805488030c8443842a380760a8a1fcc2d901790fde0158111065a03521a0c34103290fb645681a887bb0c8407843d585520ab411443c5863606aa1e1c2cb07010d261a4819485470cec0ca426d801221fa0dbc02510f900f601e8442802300f4008419f8192216a0c5c3f30f790336200826c81670b0c15140af815e02ca05cc0af0171030e06180cc81a3062c0cf40b7815e02da05ac0af0169031606280d0831b06340db40d5818a0352069c0c501a50eae201840a868f1004423433f880210120dcc18d03710cc6200840685eb100c206427589161222135c48b08f5097e245847483cb122c21841c5890211ba0dac49f08e506ce2528450835b0c141bc41a98066228a0d3c191110d033e0c78860818f031c06741a5831e069a0cec18f035906560c881c482e3065412f40f1831e06a206ec18f0349026e02184ae811b0b541d5402d868a1272013c047109d000e0c7885c800307943b9808d00661da406e800101c2009c07881710ed9000635480dd006e026c0298027113e071c0f28773031a0cac0168269036611bc2408495011a00cc3b486a901ba00dc04d84af0f0a0fcc3c1846b0952118c24780010006008c3b886f9061a067410182f4813707943b9808d00661da406e86a901ea06d43b6402d83ca1dcc046802d0e321aa406e803704d602ec04d805284d707943b9808d00661da401687190d52037401b80bb0022036c04e409b8012026a0f2c6a901ba1dec0f2827b112d03763a480dd1129078e1c883ba81bb1aa406e80f50ef609ac0f1808c84d71aa43bd80dd01ea1d24018877303c7079402b40dd8e921da4017877b0d52)) (q (ReplayFast.packedGroup 6 0xb040c143098376240a183c24910f1039e01a871480b3021c02c40d7872e0e4c1554017802e039c014884f01ad0c0e1ea83d281d303a423742fd85620b7a17ac2c705e9083e0d0820e85eb061c25c82e304be0bd402f838311150b9e245883b1145002e005849a85af002c1c440658016019205ec00b01790aee00587bc8557002c184401580160052061c2b70185094601181a4845308a4128856f06d615c2128c37106da17d2114c5f70ae60dbc301421982be2352106c24503f60b2c1cc84150232222c11383e507ce01a40ca419382c611a20c8c38d093d063e17c8321041d029e00487b68017002c11484cc8017029c27382b50016121441b848b09c1029e0c880a7031d0646431812f09a1063e09784d28017002c0c8819305be0a7c15d8233044d014e15f8052830b1254240400f830e21fa005c83f001e1334173800a80270adc12b807f0185003e0c2800f0566083426f400f801e063c15f801305c10836007818f030a0e0c27682aa801f061400782390722136409484de831f029c274800f0722029c09484da8027003c1c1848305c6004a075c78b01d61daa063c0c7020d06160c9818f041e091c0074109861a007c077810880270bd40be81850722135a007c013069e107c00780c100260d3c16b843110c9003e009800f119a004e0098219060e0bf40c9818f06f20832114c2cb107d004e16b825104320c0c183839b070613341148013053e120c24282e3106e13043b4849309e5086610c883e85af13bc16b883e89df002c06042298322064c16b806b0451004e120801288d3241441a8842802708e4277400f85aa06440078193002611a411344eb884e2412219c087086508261048188881301fc20444dd815a10bc22d8188898705f446d88dc887305f443e405384720b82005c00b00a60b2c21c824905e60d3c20c4439921e10e2249c4f10e32134a21cc191031e002c174c24903e1002e00584dd05d2002c0c881930596124c114838300be02fc1a784c309d605ec21c431185920a2a065c3110195216608588588b9b042c429400b8016071c00780551226063c0c888f50b9a21dc0c7819111ea24442e64877876e21da47ac91311ee24541db88f4922b063c0c8887691eb06440c788f491ef063c0c888f712221b72489c191031e244c36086c903921b52489c191031e244c0e881d70fa5244e0c8818f0fae07343f644938596124a488c1c7121f0c0c17e835884a30b9c41f40538322003c005818f04a207cc02981f0921b0a9c170490b85de1f72029c35700a50d3e166883e85d30ba441f430f861e0d3a25fc36d056a0cc21f6c3ed097d214e19a80e307be20e442c40fb81f6015a065c10b019508de11b836b10a5218e0be82b510c523061b6885288130214204815d118121de3fe86e3039a1f8a25fc33510ed12be25f84ae91cf0afc24a84ae85530aa4179486b857e21aa09ec001102e04f43dd4863910621f4242848d106e109419f83f503110b761e482b9057a0b742428837067d1be60c488e708b91276431829e872b061c24e40c389520f3c37c401b8036030a1b3c39506cd242600b80008f030b1c3c04853856a214a2dcc17d02f205dc2dc49078d82075436e490582f621fa0c1c0610305240e167828a9203026c14448f58d8223d436e4495892a12f2435c86b05c123fe092858c91fb04a447dc12f0ad50aae0be82aa91f307643eb45cd8b9a1f7c0e687f48e7f1b543ac80a30e7d23de2e686c111eb072c36445cd83a607643e944f585660ac42e644c5898a04cc27a48f38ca60eea03ac8f30daa01d438348f380f201dc34148f1856a0ac431e426b84d61172276c2b3056213b243ec2bf10f90c1617d8304899304bc09484c885ff0bdc17f48ef800e001403648ed84721882475c321077521063f6880503a61b52329c32101b910ce1608433016d142615e82de898f131c2844301832a0c040b8422384fe088a27ac12f09e914de09285c0824f14dc09345cb856a0acc319454b847a194a284c4fb024a1422093c54b024e049429c454b8ac204b42a544f99082122a27bc1290b95131e097812909f1131627b812d09f5130626284c10e32131a2e5c23d0472172a474c2b505660ac432d48e784ea0a7a29bc12f025204cc29b48e3824a162a45dc087118221fa339c161015517fe45d86730bfd22ee1e588e2806b00d445d805482a305440b74437844a086c0f840af886e02ba444c1851111239604a840c90af0964157414180fe050241ec07f10790c8e17b832310ad07960f28140919f061c4674231859e08c42154431852e09f421848e3879217e246ac18711a9138e0be84e291c31ca403886da823f12e4171811e891f0f3c15b807f091d19ce1e6867291bf06ec0fb4431843610c246ec17d02cb05940c448db88ae0b8c24e415981b60562229c0db0b0d07960f2845291b305dc0c4411f830e047a045c17f0115235e004800d00a508c611881bb04a521361638187016d097e0c3884c840b081412f871882330e6408c48d5831220d4457477f87221dfa04cc2d900d610340fd8399011a08b404c82430059229e0dd8649859e229a2c3c06b0c9115562aa85868c930e440904437885e10da2d2c5a50b0e04c432444e3897e0bd2266c4e3025e1332248c769030e0b1c24848d385b21054468c3f9050e08aa24fc89505b2) (q (ReplayFast.packedGroup 6 0x47211ec6110e3215da08ec23d054e047447d817d04110dc60978568854f04a411ec5cb076616f42e38561047a046e066871906e20a9c08d43b38b9604740e182bf05c2121441b81250b161db42b6411d85b60f9c08e4351825a1532198c1250b0108260b586f8830b0afc0c2411d8686009c104811d06620acc09285b30f0a22440e1424b8496227a198c2090686009c3048351066218d208ec5770b021584159811d0f0a13ec23f858c841308241a1802706a30b6c449434380ce091c2e281310ac1091e09581250b1108f62b0805d0b7908262dc812f025215ac2b2855f07b60acc43541c391fe1722033c137025204bc2b3402785b603040b7802705b6132c20d824b03760b3c1c6889510660c341a883bb0412049a013c2db0182132c01383b3076e0d0c16d841b00ce0a74021406782de109c123823d0f65009e0e1806706860b6c01383eb10c21e1a0e1c34305b60fe420d4027804e070c1f54343807a132c16d841b02de024c167838d007e105446883b70685132e16d841e87d705bc1a1c127020b04041a18104847b13dc11e428986760a220cec0230339005e1998016865322b423a428f87d60a3a06ac8150eb61c2440887a10002112c194811301a906de0db810289831d043ad80a30db50fee470807900e61a52103c3fb040e13020c1c161030513261e6852c87d709641f544c187f61ca225fc2410cd110ae0e0833711790d961b2842a89671b8c038872a894707c401181f6886f06ec0214243871a090a0a0c1690281091e13c8436844f07ec123822687bb008c1ee421d843a11c2064c1fb0192089a24ec1f703e60c6c0ce442782d6109a24dc401104d124e04b80910029109e0b081690bc110063da85ed0792179a152c241047218c20b8c459054a0d7c0b843fb80e601bc38443c78c6a19b41e2865c84c70f24131433f8e821d6c05287ba818701fc061423d847a23b209cc15d027108ae125822a86631274240426b814a1d82106c70700de1c9a0dac3cd07fd06b60b1807f04d5060e03f80a882e30f3403f840080fb0f1c03e817082b70bec0d6411d8582109c0c141198946046408e815b036a083405f8331026e04bc09984b30a820e4439b4331825e15e410c8500841b04bc2d141b5859a06d20d5c4930355056e08e8119017e056c094816b09f217420dac1370965056e0bd81790a19056610884a5097504660da811d0232056424d82cd0c8e147c165877f00be097c21a883702b5081e03b86f082b7122c31b4159823206d408e815b0a3e0b34323862f0b0a1c6425584b905c6213445783ab0106182c1eb8159025a154a0adc11d036a046431785c10a3e0ae40aa8647111210d441b833f079218da0aac2cb071a105c2094119823a06d410384bf0c86147c26081fb048a0b2c31b8331079212ac25882f50846191c1068399011a0464157820f11160f5c03283fb00fa056c0b681550aa513061b68584866318dc15b8330897f190c317836b0476047410384bf098218dc1e482ef10260c7c40b44c1823a081c25f86430c5e08ec321862f06d618dc1e48807063e202a25fc2ed0c8618bc1b584bf08320be441044bf85e2214225ac2ed0dc50c8e17882ed0fc5081e321812b0b8106d605f811d836a19f432085fd02c6047433741b5894603040da820707de0c8c09488630bb50c8e1e183d7025216b40b58322896704bc2cf4207836a04bc0da81370b3d06d625182b50182126c25f888d0c5e161411c871906e2017425984b5036a09d44868206897f0ad432182410b0a0f5425f836d054e1e0c2598099036a1d24317449b8936161225bc2b10ce1128e322812f0b41127e0b48322893704bc29b44958f821af40f687ba892700240b8434f80fe0d3a247c48b10920bf223bc16b022910de44a822507f10f9e1f38402848706ec0fd82431179100e16a8402817b0b4c12181fb07020abc107825b017910c60b1811c872f0e5c1fc441183f6090c45f80c986260322135c3cd04d60622201c411082a0e3420f4393856a0e4c1a343e580fe058c26e43e380fe0f8a135c26b02950f8e1e6814a86730ce41ac422b8376240c021864904b2096c1d9843705ae068c05e40b98456017c05c837f05ca0f5c25e88c9049206ec45a88be87c305ac42143c582d613e2115c1bb04550a8623c84b10915099602581670159052e13282a104cd005e0a5801687870b5442a41eb848a0f0a061c4a9018612d4152827505f90396072887a8223008c0f583c480a70acc02940d78596091423b40c5822200ac06240c98192035a186c0c90619002e064800a85af032416b40658192019205ec0c901790aee06482ba855703241554015819200521eac24111810a4e041829281430284480420586e20812191c2b50796128c1a3409f8012001404f40e9805203a20c8c2470321002e167800a84130c5c191411584120b7a077c1150e6204443d540e381c603bc3d3439b852a100a181c1bb06050e5e4628894859b0b343b843939092142208ec39302ea123a064c11d09960e5c064812509a9047626483970193032408e4397872e139409884ca822b0454089871c872f04bc09b84ce827304e42474393895212dc2128164871f0f9c0464389871e10521c0c2cf03760e021bcc60f025e15ea115c64904560dbe041838311310d3e1e68262861b0f8c1f082aa8307) (ReplayFast.packedGroup 6 0x4bc2b8412b83460e2c02140b9858e02e2091c1a500461a0208dc21f08e1045608a85110792144a08ac3cb09910426013854281db054c076880503ae1f7a076c1db11f1030e01385e9079a18e205ec02706fa03b204cc0270aa9024e16582ae80d70db41b5858080a71694013c09300d6009c226888d013204bc029822e8133014c04c82bf0bd609042f688c10ad9026604985ee80a7024c03580530132009a029c0bd057e014c46e845d04ea0bf40be8163053e0edc1208676817b014c04980bd026e030c33f40bd812604dc33c40b3872205b2029c0530236009a04cc88d0899014e05e82bf00a6030c31d83d50b05014e013809300d602640298123111a148a029c027012602641ce80bd057e014c16d863d00fe0bf42428487089e0d7c217842304ca156406d841b08020df43d6814b02d206d4458832d0212050a04cc099017a0afc013864d0c2223c431e812304820b8405985228133009c226809901260b6c134841d047102f605e80c3012618fa05ec0930ca102ce243842f1196060a04cc8e50231009e22680b3004e04ac04c8163022a02cc2268027012602f2059c0b3057e05c416f8125040905c6059844d004e123421288dd11c6030c0928582816702cc22680270186024c094863e8167113401380930ca219ec0c281710165061604986510cf605e4158833083030e0c0b6c1fb059e215c0c240bd8bbe030c2ec409982da171c06185be812702f422680270132024a075c08d02a2103205ec0bd093e0f5c16d8402817b024c0b480eb089a0b6c1f380bd02de064414e824a81d7024c075809904ae046411881290bad03ae12b80eb030208dc2984181832605ec0c0847684af095c131852302d2024c16d837d08020f9c05e816f04cf0a743df426385b60f9c09142578c8a08c431e424b883e1f020abc33d02ad090e1c8824a847b0e441df422184420aba091c611024618f211cc37d052e126a11bc52d04630af417e82b1079a0da441e4209856e08220dac1690369028615b80a0838723f40e140e382da16ba06ac0e301a9032616a80c8822b0afc08a422f826e15c208ac17d022908261e784a910de099a102c2b5056216720fec391117d03ae15e811881c7038c07541f583a21fd20e0c12f0a89068e147828a83130b5411740538402014a0c2c2cf044e070415d885c83030ad425b416d804e141c2d5817b05820f6c2d8412b856a05b2013c027030216aa013c181031204ac2f6802702320af40c24189830217bc2f682bf030b123c2f3412b825604942b84181825204bc2ae416d8562175a013c027048606420a9c9070da903b62ff87ce80b3061c1ec8058819b12e412f805f01d9031e16183d9095a11f424540a184ae098a04dc05d0409024e02980270232024c04d812f0b2d026e1c9812f0add024e04985e480d723a4029802700d6198c3368509090a20dc245865c80d7026c029802700d5027e094812f0ac901ae03588630cc1026e02985e500a6009c08c8093872618ca029c05305b602840498053089a0b6c20183d70566009c08c82bd05be121c211842f02d60ff423b834b02f2033420685870106054c04d80ab112e05bc04f8049018d03360138119025e0dc41c9855c816705e40b24093804e024c08c40a1883e21441a1409384720a7c242883706be0af415980cd01261db431e4093879a20f2029c053012608e414f848d084a02840b6815f016505b609788d90af902ce097857c8143014c049802702320acc11c82c5016602840998137025e152422985a8816704bc28240a180a623f4049c0530566009c11c811907b2239a035c3d90871014e013811900a601aa047c1310b1901ae11c865105ba18fa029c06b004e04643c1823900a608dc0668483090e19341718423011d01ae013811900a6120c1718181090a20dc11c82b300d61e0c16d8189083608f404980a1016603362b680cd0bd902ce1c984530ab1028645c85ab11720e4c2e3409381c205b402581730929023e1ec80b302d20e9c1fe406b830e10ca013c44d004e0b6c04980a100d61134013808f080e06140be8863097e0822047c08f030b04bc2cc408f82fa218c2a5820880d7028401382db011e0a9414f848305c611341518609090201ac31a411b87de1132050c44d004e0b6c08d809380d6023e22683ef004d01ae169840d071e02341cc806b11a608c40478093050e09f4141825303fa07fc00a830d030a02843b94185834601441aa81f4823708e408d8293030a04bc09b85a8830b0a8c08d82b3052604dc0c283788527046c097811b05460a4c2be815f089a009c14f8487085e1034203808311861642149c2b30526046e11c82a307560a9c328805d02350eae2c682a785660afc1708485106e061411e42a3889a23940134293857e05f423b4237819a08dc2c441898a46033427d41238582102208ec2a3068d046e159811a80cf0b8c25c82cf0f0221341d582ad0525009e08e82a7004e0ecc0b5818900ce0ad427a81230b2d019e22e827511060f1a013c2a7023a009c1f588e902d6062408a8459058220dc295848b0a4d009e153802700cd0476100811c848f04a412341e183c21012162c2c509d50a3602f845105190fae0bc817b0a150f6e15a8476876f0ad408a43b382f205f42e7433182c60452013c2db07ce009c23f42a7823a0cc42de411d8472)))) (q (q (ReplayFast.packedGroup 6 0x3dc07f831d062e0bec07086a70d661b2c00d843b08be125c04086cd04361a2c06283df028a0ccc36888810da502061d1836102260cbc1c3407b84c2007401480f701fe0c7418580e100f60344230846708be108400d86a500660cd41ef846f0d0e086c356407b86aa00a41a9820104a601ec01480ff063a0bb4355407b84020d4c014835504a603dc07f831d062e038400d843b08be01ec09986b7021600cc23781c504361b8203dc2ed005101e60198846805303dc07f8171063a0c6c18b831906aa03840008131024e01ec03c81c1019610ec434802901021a74130819a80531afc3cb87d1005222940b3407b824e05c407f831b008a01ec35f873901461d4203dc127008a01ec040c355009901ee18e817101fe0c6c0988001062e0c6407086d70db21a7435180cb027e098403d843f08520202093c31d02e203fc18d8131000203dc18b835505f6038436a82190f3e201c065843b08be03a440482250e4e03141ef814506662034440812684331f5c36a81cd0fd9066e18e81710002038407f831b02620d5418b81c101961104232830b033603420e0c1c10fb1081613988aa838b1a3435b86ab10a61b220cdc31d02e200041aa819b01ee03fc18b835301c20704065843b08be013436386b5048e11d20e0c7ef039a1b5a099c1330dbd04761e5811c83471ddc0e686ae82e305c41a98355034606e60fa816c83470c5c18d82330889027e04f858082e30d540ee416783720cd435a81cd0f2d05760ae81c903a21b120aec6d303ae1f5209ac6e9100207343f34133839a1fda098c0011212007c35f412d884e0a4a093c7e3101e075c37140ab809a02aa079c15305e21b8c07981d31039047e36d81cd0fe503ce3f982ed0ff900fe01f824102ba068a04cc2c909720a3412f404b826607042628131013204d4093811f025a012c2c680f30166046404380b702ce15b2079c11f025a04cc2c181c1098a026409a858d030e012c0988127038a09341c880f302e202e408c40f380ae07d40a580f30d7d047e09985510132070426281350266156c10281270916047c2554133840a0704262812f026605ec0b584f90a7d0816102812f0266151a102c559025a162a0e0c0bf0131055603b870c80df01cc037870680f305540e08079039a1fc20e0c6cf03921b6209ac131059a049a084c109026e1002098c131026604d409685888263070409881370a7107060e0855683330cd40cc41ed85520c420c1c0ff03d9027e0c182050b3204dc04f82cd02d908162c9817d02d613e42cb41f991de002a0fbc51d03b304bc27f4191834606441618264819b076406641f5846a03320eec23f0199075e0eb80cc83ab0754066419b833603320e9c1d3019907460e880cc839f073c06641cd839a03320e5c1cb019907260e480cc836306c406641db83b6033205ec34d019900ae01580bc80fb0a0c03e404d809a0332050c2a1014101d6140828510b5009601281dd064e0a440ef807483df046c0ca41c5838a14f4097854e838b04b40998580833300cc0e240ed81da07e4066418583de06120bbc17b09b905ce1e483cb0bf505c627d858d00b2160a0aac6c300f21f6a0a9c1f702e603320a5c199019b052c2bf80cd0262189a034c1fb048a0b2c1cc808d01ae08b40348886819b052c10280cd017e146c0aa86290c560bd4255848b0c4503360a580cd0b7604942bf40cd82e202fc0b881530296189c310814b059a18ac28d857f0c521c640bb84ab019a0d420b8c14b0409054e10f814b83ea04bc0a9814b0b220b3409b858e82a704bc0a5815302e207d609481f482e304bc10c8171026e163c1c881330e6e14ea0a9c0bf09f9052e11c814b0862054a10fc1310afd07d60978562838f0b0c14541718c0e18640e3817110da13e430941c7826e185c12582cd025216d20bbc6070912146a0b8c17702fa186a0a6c14d02dd058e0b88431046104260b181428133042404c418d82d2050a0c2c0ff06b505ce42081f5051e1b220b1c3cb079a19da049c1fb0125057e10f812f030904e60188118822f0cec3bd40f3819e23ca05ec32f022d02563e0826b0e85010e17782f1008500fe0af816304ad00c6143803107ce014c013837d02de0e341338407007e0a9409c403180a60a1c20d802706fa02f40b78173028a02543b38031053a0ac2018c0e1073a09a40e381bb06ae200c414803107da0cac0c687ad01e61e42158c41b004e1aa209cc13904610a9e1aa829c854b1e4c08987ca817b106c05e42a3834604640098236853f1d8c37280a30e890a4e1cf82930f8e0ea43e24293873e0a4c1d287c285270e841cf428f839e1b720fac1db03e909d60b488ba82db18c40b682750cbe037c29442758cb205ac13a866b02fa13e43344275851e187432c82d104ea10c40a1428f8cb20b9c334428b82d609961ec817d095d02e614a8249017102de1638187113602da131c0870112146209cc26504c604e4071428782d605a40d1418d831a0c3a013c0270bfd09d6013866684cb009c2ee4263804e16da12bc0270bc5092e01386148483009c3064239804e195211bc0270c7108c601385d2845f009c33a421f804e192a102c0270c4906d601385f2834b009c2fc41a3804e17a20c8c0270c01061601385a68307009c2ca4171804e170a0b6c0270cc9054e01386568297009c2f841438bd6) (ReplayFast.packedGroup 6 0x4ee0e780ca8273044c3ea81cf0fc904c60e587f2822f00ec10e8340822b088420941079072006a082c26f0125032e3ff81db0da5020640e87e303aa203a037c33700a5010602484c103b60a7a01ac04103dd002e0058081062e0ed406580d106c60dea005c37d00160bdc060813901a20c84076803b032a01bc111813b00ee00d2037c06f041a01dc37740358e020754385400b827a03a409c80d10182002c09f83dd020e015c07a8401020e02fc08a813100de04bc0c5837f0ae9002e06080d1027204f41d8813f0076045c02b8105017e05bc1828737006a002a08bc0d10076045c0ca413d82720344060813d027f194c076413d803a034409e81a704460ddc2508364827b04e406880c103c204ee083880d07e6201209cc33b076a014a040c0d1018201a41ee8080821b0f440864135843204d436081c90d9104d610c81d103ae1f4a099c1cb1039011e0238053055a10aa023c0f300a6011c144409985c61da41c180988263041c1e683f1079607d432d41079016206c0ea87e0804b0094083406980d21f5c3e981cf0fbd01a603487ed03962012034c1c903aa1fd2013c069004d00ae0158026824f07b401340998132009a090c4b5004d010e0218026823f21cc01340938126009a05cc0b9004d044e485802681af035c013410d83d6009a085c39b004d042617a802681ef084401340f38592009a077c295004d03ae165802681d3105c01340bf817e009a072c24f004d038e126802681b3091401340d385e6009a068c2f1004d032e1758026818b009c0dd82e88187092401340c185de009a051c2ed004d027e25d80268103009c177802702a608cc079405386b6005c1ac4027804e014a03dc2370596093417984170c7e01ec2df8391013e12ac040862d0efe017c46380b30c6d027e11b82e301320e5431b407b80c2222421a82e500f620dc25e863b0c7a0e5404084910c6e0604316408185720d1c2f3407b85ca12f41c240698422062412281fb097605640ad818f00d222140fc81aa80e3011c0ab8358808f0d6c00b835c808b0574065403f807e0134369403f8f621ff439e80a50eae219c01087050ef204ec01187d5007e0bb403b87f2807f06d40a581a480670ce400b835a8063028c37a402d810a19ca015c295060d009e060802b004e0a1c0188191023100ae01580c3046e01fc013837d08361d1a015c15f018210c409c8027098608ba013c0c10062057c16c82870546009c0d284f9068a05e41eb838901c5009e015837d004e0a1c14b87bf07860e34075814f1046058c08987a2805700c401f816f052e009c253401f869223ac0ce401d83ba06e200bc01706aa034403d831d06360c5c18c80e1003a1f9c416878d003e11b421d845f00561cbc10b821b026a200441580f908aa1ea2015c0e1005604d440080f90f520cd41ef402b81c20854109882b00561ea4023847110410076068835300f6005c143831906aa0c6c18e802d003a00cc03880d106a601ec00b828706320d5418d831d005a03e402280e90b9a0424401403380e203441a9807b002e0a1c122835506320c6c18e802d01c2027c0b68203018a10ec22f84970066086c06980f90dfa020438940d386aa01ec068835306320c6c18e8017005a007414340c590b21bea04fc07b01a20c7403880e10746027c223843d10b21c6c10d878e813f01c4068835300f6005c143824506aa0c6418d831d005a0e8c019821b0f1e027c389403380f60c741aa80e10e4a1c6c0e688590d2a10ec07c88690e3a00cc07280f70e6901c60688017050e0c6c191402d842e085401680f9008e084c23884b2805b038409080ef01b200b43b587ab02160e8c2b3402d821a0314197802b00e2034c01681490e690316417873107ea03144188147005a1d92086c447089210f424c885901021e3a06cc7990e421fa404080d9005503de17b82fb0352228403c40e985da1e22038c32f0056118c38b401786aa034403d8017063a0c6c18b87af0f921dbc07088590876125c03880f90d7a07343d887c1042611c402340718f2a02043e68215043601c2068c31d002e05c403d8319027a0c6c18b881306a61114114407b80f60bbc03d82f1062e05c418e831b088a000440387d70e0e027e101810d013d032e08f87dc80e31ec43ca876f0b9a1c7a022c2ed0f490076176801c8053029c433401d896a0c8c0e687fc802f0c5c1a980ff0052005c00e807101961ba200ec02906a6032c022801701a200a400e80f701fe0c7407086bb0d62216421d845f00560854376404580e2005e014801d042e0d4c00b80cb0e55005e1aa83530052007409380e901ee011410b831d0616032c176829b0e361c7438b82790216005c39a4127842e0c5c065872e81d30344014801d042e03dc07f831d062e038434486870d1e216421d8497042a020434840d180520d4c00e821701960c6c07f86c500e21c82065c2f1083d01ee1a98052803b0d4c029831b00520c8c00e802905da0a9c00ec355003a073401480f701fe0c7418b82fb01c204cc3cd877510b210ec22f80e90ff21ff410d8723018a0f7c0a2833311021fea00ec02901ee03fc18e831706320d5407080d1003a01ec0d186cf0d721b9c06585cd10ea10ec349845f08de086c37540d18d361a6434b869f0066007c06585cd08761a1422f846f04361a8203dc07b0052)) (q (ReplayFast.packedGroup 6 0x2fc00486510a4a067c21a8837091618fa004c0bf000e04644678523014207da001c003000e046409f858d119e02fc27d4003800601dc00480410022002c06080e3000e046409f800f0ca218d438c805d017e12ac3838525097201cc05a401181d6000c03b804107221dfc0fd822706ea0dcc0de82ab003a0354032400f8016001c08c83d9018204fc071814502aa01e2004c007023204fc2e485c7014216fa003c0eb000e002400580c1000604fc07181bb025600f40a7839103f60042003c007001e000c09f84c7005e070a007c009000e018c007401180160304001807701c607c400f8152801f003c00580c1000601b405d8038800f000c003825b01220392003c04b01b6002400780650016030400180770096038c003805101da217c081400f8016030400180770096038c0df8146801300241218002801302fc00580c1000601dc02580e30376015400480c5006a039c08f8381094607fc00a849304da2202005c00f01c6000c079800b0022081a005c00b001e046405f804f098d003e07880028017000c07181bb02ad000e026813f00160d2c00180bf03ee008c0bd800f02d617ec0b2845b08460ffc0b9867a801f000c05f81f7001600c401280c1001e115c1f04031800602fc0fb83b50002020c0b580b6804703ac0058003017e07dc071863f119e046401183b501a60004041827b04ee09c413e80b70272024c1be81308047000c05f81f700460096000836f0195008e0608024801703ac00180bf03ee038c02c80d301d2002c05c8023004b01ec31e4023870605ac01182c709c5008e001839102521762005c059017e038c00584a5004a008c01d400b81d6038c02c80d3013e002a012c04b01c61294011802500610166060829900b2019c19080a880cf038c000827b00d101660608299000209ec07a4003827e0274033800300b2122c25584b910fe046408480b30385016604c8003014a02743288059023202cc09285c6813302942c580a5009a02642b640038006029431a8651029607d404d858c8007029404e80590232000c25580f90916162a07cc0a5009a038c245863300ba052c0fa81230dfd03d6051813c803f038c00f40c981b20322002c1a1000903c603b823c81cf030c181400d84fe0032062c0ef0189039607783088013030c00440d581ca083a068c0d90625033e07783d28197038c1de40b981c60eea054c0e3078102960978067009a0f941e28572813b019c05f81f7013a04bc1e28502813b02fc0fb804d0a46143c04cc2b702d201fc1a3842d0159019e05f817500ce07dc04c85230792122c25881b30282143a04cc0bf02fa14d4218851480cf061c0bd863f0ca205d41e4848b096206cc0a085ee8007038c04c80670182000a04bc0450816032a04ac43103260762049c1f5012618b2040c16904ea021c054407987b2203203bc357009501d6068812080b7030436a4057900a034440e40558186237a027c0870111010607181e28077029c018403981c606ec1158126806b03ac07181bb086e227c02d80970079002607788a6800b00240028300802b01440278014805f061c05c401d84ba024a00dc32900f1000e13d80018036000c000801d0112015c070803501f603d40518133042a20743878789089610ec22f88250f4a00bc23740358006028c04a401b8006028c00e805701fe0252001c01d00ae000c07f800101120cfc04a801b0042029439e81c90e7500863d881c90f5d006e0f3811b040d000e00e8057000201a401d805500420204001833f022e03d406a4003800205240ea80770e050006001801d006a22dc011805703c201541e8803900ea03fc000801d00460784192804101e1000600087790e7a1e743928803013a1ffa000c01b039e1ca43a087a1102e000404ec10707ed006e414872d0f4e1e2c3a2801b066a11aa03ac01d0046015401c8057000604440804041821a0072001c01d0006008c0f0810c806b007406c8250803b0274051809d006a0d2c06580410db6075436280750532194c10e83b9003901d61a58075019501061a5804080eb041414c4035813a0a6402686e5006a1b6c04e80750da6046c1fd4075835e033c0ae4035809a1b9404e86db006a057418d8074806b027402686e50676039c1028035116501d606b809300de01d416b40e7829a0ebc438409d809a1b8a044c09d01121d6a04ec0770ded0226051876080e316a4097864e803300a402b8113002e03fc038811900ae044c07c80fd01fe027404487550ea61d3c3a5874d03620c540738447087a006437a40e780ae038423a83df021e039a044c0890231044e03480a30225022604380890a2e04dc09d411380d203440994069822601a2063c199035102861ec80c7014202941a2400f8972038c0078099023104d60f9813482af03bc093414f83fa00f2018c73f00ee00c2006c887001a110a0a6c33b00a502a6054817503c901d612c8298804b03b40a98025029a01d40db414980ee1c420a3c04f02a5051617f830507d104fe1c680e9109500c637980310d0504ce3fe81330fc504c609883f5103104f606581e9022504c63f588030392205a089c131022504ee131861f010a14ba089c0c1022503ce07980ef01a504e610586528263030409c81c903aa1ffa089c11302622042065c13d019604ec0e886e4827b20443f981d30db5) (q (ReplayFast.packedGroup 5 0x65c00640018012000400281fb000604dc467808701a2027c07b806f001610041be805d01ae22a40ef807d0ebd001600180c3000a04dc467800b06fa100400880c1000e01a4428800e8023013c405881f047601ac319400f902e1ccc11d80610b79002e31f85ef00fe0f340404005826e021c04480c10eb208ec316863307921d7c03183ad0eb9000e08c80b1005e0014001800f0056013c00880ef0376030c0468399071e0d9c18687b90016127446b801702a204b2008c1bb0086042a005c7b9006e1272002c1190056001400e400180120774058804d002201b403380d7001609a400080150692030400c40018002029c0148121012d005603a805a801700240088053067a01b403380d70096038400b804d03ba046406e8015003600cc00e800b01461e9200dc04d018e006c042817f005a0184057401580da019c06b8015007e1fcc3fe81830da50056036806701ae030402c80468017014c19e804b01c201b413480470fe61e840058161018d00460ee80bd00ae03040084009802a007c0bd816b01be0f14421811908b610bc004804d005a02ac0228083000200741c78129006900260b5884308b220dc06f811902f60f140048051000a008438c803a803f005401e82b707920094258801f085e11e408c802300ca11ec03f83e3069e047405683d704aa033c0664025802a122c01e401f81be233c02a84ab0972022c05a819f0082017c012804b07321df200ac0710072007c0bd8015023201241f28022809303bc0dd80c3009204d40cb8039035a008a038c04d003e05ac0bb802300fe00e200ac0df003d000e0018137011d002601788cf0231001600a80090009010e20780428007000c038406f81d60aba00cc003003101b6001814c808f000c023406981d60452033c00300dd014e00180528067000c075803280cb000c0c6406380060c7a02ec00310890166001888e80ab000c3274051800619e2027c00305f1011600183788083000c307403d800618ea01dc0030b3500e60018676806b000c2ea4031800614ca013c0030a41009600185c48047000c0a14021800605b200fc0030c9900760018418802b062412c84108023028c408400d8696031405e400581ee0014239809e800b000c06c800501ae01bc0a94005800603640a680ed094a06240028281001a0e5c013400f80060d0a005c00301460304022818500421eea004c29903f6062423882590191001e03e889c8007000c0038119038e000c0048007023204fc0058469017e025428a400b82d6000a004c13f0012001c08c86050006064c05f85348013000c00381190986233c05f85128007001c08c8003027e) (ReplayFast.packedGroup 1 0x80bf03ee000c0008137006210c40114003800202fc0fb85230a1e009c15b801302d201fc104811d0232)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13207 : (runProg 6 (evenMask 217) (s13207,get4 s13207 0) p13207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h44 h60 h64 h72 h76 h78 h80 h94 h103 h106 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u74 := (R u94 (R u80 (R u78 Z709 78) 80) 94)
  have u70 := (R u94 (R u80 (R u78 Z711 78) 80) 94)
  have u110 := (R u94 (R u80 (R u78 Z713 78) 80) 94)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u94 (R u93 (R u78 Z1529 78) 93) 94)
  have u90 := (R u94 (R u93 (R u78 Z1532 78) 93) 94)
  have u86 := (R u94 (R u93 (R u78 Z1534 78) 93) 94)
  have u126 := (R u94 (R u93 (R u78 Z1536 78) 93) 94)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s13207 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7790 u64 64),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1924,(R u45 (R u29 Z3115 29) 45),(R Z5646 u90 90)⟩,⟨(R Z484 u14 14),Z2230,Z3756,(R Z6723 u70 70)⟩,⟨(R Z1037 u88 88),(R u113 Z2512 113),(R Z5216 u86 86),(R (R Z6994 u44 44) u70 70)⟩,⟨(R u29 Z1566 29),(R (R Z2786 u86 86) u126 126),(R (R Z5455 u86 86) u96 96),Z7542⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7826 u44 44) u64 64),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u103 Z2019 103),Z3328,(R Z5708 u96 96)⟩,⟨(R Z563 u76 76),(R u45 Z2298 45),Z3854,(R Z6760 u74 74)⟩,⟨(R (R Z1199 u88 88) u95 95),(R u113 Z2554 113),(R Z5264 u96 96),(R Z7136 u64 64)⟩,⟨Z1751,Z2843,(R (R Z5497 u86 86) u126 126),(R Z7611 u64 64)⟩⟩,⟨⟨(R u65 Z127 65),(R u8 Z2050 8),Z3495,(R Z5738 u96 96)⟩,⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R u45 Z2386 45),(R Z4196 u86 86),(R Z6841 u44 44)⟩,⟨(R Z1330 u30 30),(R u113 Z2613 113),(R Z5321 u86 86),(R (R Z7271 u64 64) u74 74)⟩,⟨(R u103 Z1808 103),(R Z2892 u88 88),(R Z5536 u96 96),(R (R Z7717 u44 44) u64 64)⟩⟩,⟨⟨(R u8 Z308 8),Z2156,Z3632,(R Z5805 u126 126)⟩,⟨Z989,(R (R Z2459 u16 16) u64 64),(R (R Z4528 u96 96) u106 106),(R Z6865 u44 44)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R u49 Z2682 49),(R (R Z5420 u86 86) u96 96),(R (R Z7382 u44 44) u64 64)⟩,⟨Z1848,Z3037,(R (R Z5587 u90 90) u96 96),(R Z7751 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7799 u44 44),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1950,(R Z3232 u64 64),(R Z5654 u96 96)⟩,⟨(R u12 Z522 12),Z2236,Z3762,Z6735⟩,⟨(R u24 Z1107 24),(R u113 Z2521 113),(R Z5224 u96 96),(R (R Z7015 u64 64) u70 70)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R u103 Z2816 103),(R (R Z5460 u86 86) u96 96),(R (R Z7551 u44 44) u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7841 u64 64),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u103 Z2025 103),Z3417,(R (R Z5715 u96 96) u126 126)⟩,⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R u109 Z2318 109),Z3868,Z6798⟩,⟨(R u24 (R u8 Z1209 8) 24),(R u49 Z2576 49),Z5281,(R Z7151 u64 64)⟩,⟨Z1761,Z2852,(R Z5505 u86 86),(R Z7626 u64 64)⟩⟩,⟨⟨Z141,(R u103 Z2061 103),Z3501,(R Z5743 u96 96)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u109 Z2409 109),(R Z4314 u86 86),(R Z6849 u44 44)⟩,⟨Z1369,(R u113 Z2617 113),(R Z5326 u86 86),Z7312⟩,⟨Z1819,(R u60 Z2958 60),(R Z5541 u96 96),(R Z7726 u64 64)⟩⟩,⟨⟨(R u103 Z345 103),Z2189,Z3642,(R Z5812 u126 126)⟩,⟨(R u24 Z995 24),(R u80 Z2470 80),(R Z4552 u96 96),(R Z6877 u64 64)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z2737,(R (R Z5429 u86 86) u126 126),Z7493⟩,⟨Z1859,(R Z3046 u124 124),(R (R Z5603 u90 90) u96 96),(R Z7765 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7807 u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1974 u70 70) u110 110),(R (R Z3260 u95 95) u125 125),(R (R Z5661 u96 96) u126 126)⟩,⟨Z554,Z2240,Z3793,Z6744⟩,⟨(R u24 Z1154 24),(R u49 Z2529 49),(R (R Z5240 u90 90) u106 106),(R (R Z7026 u64 64) u70 70)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R u103 Z2823 103),(R Z5472 u86 86),(R Z7565 u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z7851 u64 64),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u103 Z2029 103),Z3437,(R Z5721 u96 96)⟩,⟨Z724,(R u45 Z2330 45),Z3876,(R Z6805 u64 64)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R u49 Z2589 49),(R Z5301 u126 126),(R Z7169 u64 64)⟩,⟨Z1773,Z2868,(R (R Z5519 u90 90) u126 126),(R Z7704 u64 64)⟩⟩,⟨⟨Z183,Z2073,Z3566,(R (R Z5752 u96 96) u126 126)⟩,⟨Z957,(R u109 Z2420 109),(R (R Z4364 u86 86) u126 126),Z6854⟩,⟨Z1396,Z2666,(R (R Z5366 u96 96) u106 106),Z7354⟩,⟨Z1825,(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z5566 u106 106),Z7733⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z2219,Z3651,(R (R Z5841 u106 106) u126 126)⟩,⟨(R u24 Z1007 24),(R u80 Z2481 80),Z4620,(R (R Z6900 u64 64) u70 70)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),Z2754,(R (R Z5439 u86 86) u90 90),Z7523⟩,⟨Z1865,(R Z3050 u124 124),(R Z5612 u90 90),Z7773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7817 u64 64),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u103 Z2011 103),(R (R (R Z3312 u96 96) u124 124) u126 126),(R Z5670 u126 126)⟩,⟨(R Z559 u76 76),(R (R (R Z2292 u76 76) u106 106) u124 124),Z3821,(R Z6751 u74 74)⟩,⟨Z1193,(R u113 Z2550 113),Z5254,Z7087⟩,⟨Z1723,(R u103 Z2833 103),(R Z5480 u86 86),(R Z7596 u64 64)⟩⟩,⟨⟨(R u65 Z117 65),(R u8 Z2045 8),Z3465,(R (R Z5733 u96 96) u106 106)⟩,⟨(R Z748 u16 16),(R u45 Z2337 45),Z3880,Z6815⟩,⟨(R u29 Z1255 29),(R u113 Z2603 113),(R (R Z5316 u86 86) u96 96),(R Z7249 u74 74)⟩,⟨(R Z1791 u39 39),Z2887,Z5531,Z7708⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R u109 Z2121 109),Z3615,(R Z5798 u106 106)⟩,⟨Z962,(R u109 Z2424 109),Z4388,Z6860⟩,⟨(R (R Z1412 u89 89) u95 95),(R Z2675 u124 124),(R (R Z5371 u96 96) u126 126),(R Z7370 u44 44)⟩,⟨Z1834,(R u60 Z3005 60),(R Z5571 u106 106),Z7743⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z2223,Z3710,(R Z5849 u106 106)⟩,⟨Z1025,(R u113 Z2507 113),(R Z5208 u86 86),(R Z6951 u70 70)⟩,⟨(R u29 Z1555 29),(R (R Z2782 u86 86) u126 126),(R Z5448 u86 86),(R Z7538 u64 64)⟩,⟨Z1870,(R u60 Z3067 60),(R (R Z5633 u90 90) u106 106),(R Z7778 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z7795 u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1943,(R u45 (R u29 Z3121 29) 45),(R (R Z5648 u90 90) u126 126)⟩,⟨Z512,Z2231,Z3758,(R (R Z6724 u44 44) u70 70)⟩,⟨(R Z1038 u88 88),(R u113 Z2513 113),(R (R Z5220 u86 86) u126 126),(R (R Z7000 u64 64) u70 70)⟩,⟨(R u29 Z1567 29),Z2787,(R (R (R Z5457 u86 86) u96 96) u106 106),Z7543⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7827 u44 44),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u103 Z2021 103),Z3333,(R (R Z5710 u96 96) u106 106)⟩,⟨(R u12 Z567 12),(R u45 Z2299 45),Z3860,Z6771⟩,⟨(R u24 Z1203 24),(R u113 Z2555 113),(R (R Z5266 u96 96) u126 126),(R Z7138 u44 44)⟩,⟨Z1754,(R u24 Z2844 24),(R Z5498 u86 86),(R Z7615 u44 44)⟩⟩,⟨⟨(R u65 Z128 65),(R u103 Z2057 103),Z3496,(R Z5739 u96 96)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u45 Z2394 45),Z4216,Z6845⟩,⟨(R Z1333 u30 30),(R u113 Z2614 113),(R Z5322 u86 86),(R (R (R Z7277 u44 44) u64 64) u74 74)⟩,⟨(R u103 Z1809 103),Z2893,(R Z5537 u96 96),Z7718⟩⟩,⟨⟨(R u103 Z341 103),(R Z2159 u44 44),Z3633,Z5806⟩,⟨(R u24 Z990 24),(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z4536 u96 96),(R (R Z6868 u44 44) u64 64)⟩,⟨(R u12 Z1425 12),(R u113 Z2708 113),(R Z5421 u86 86),(R Z7387 u64 64)⟩,⟨Z1852,Z3042,(R Z5593 u90 90),(R (R Z7753 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7800 u44 44),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1956,(R Z3234 u64 64),(R Z5657 u96 96)⟩,⟨Z531,Z2237,Z3763,Z6739⟩,⟨(R u24 Z1108 24),Z2522,Z5226,(R (R Z7016 u44 44) u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R u103 Z2819 103),(R (R (R Z5462 u86 86) u96 96) u126 126),(R Z7556 u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7845 u64 64),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u103 Z2026 103),Z3427,(R Z5716 u96 96)⟩,⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R u109 Z2319 109),Z3873,(R Z6799 u44 44)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R u49 Z2578 49),(R Z5283 u126 126),(R (R Z7157 u44 44) u64 64)⟩,⟨(R Z1762 u106 106),(R u24 Z2853 24),(R (R Z5510 u90 90) u96 96),(R Z7629 u64 64)⟩⟩,⟨⟨(R u12 (R u8 Z158 8) 12),(R u103 Z2062 103),Z3505,(R (R Z5745 u96 96) u126 126)⟩,⟨Z906,(R u109 (R u103 Z2410 103) 109),(R (R Z4326 u86 86) u96 96),Z6851⟩,⟨Z1380,Z2628,(R Z5329 u96 96),(R Z7313 u44 44)⟩,⟨Z1821,(R u60 Z2959 60),Z5542,Z7727⟩⟩,⟨⟨(R u103 Z346 103),Z2209,Z3644,Z5813⟩,⟨(R u24 Z996 24),(R u80 Z2471 80),Z4588,Z6878⟩,⟨(R u60 (R u12 Z1432 12) 60),Z2748,(R Z5430 u86 86),(R Z7500 u64 64)⟩,⟨Z1860,(R Z3047 u124 124),(R (R Z5604 u90 90) u96 96),(R Z7767 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7811 u64 64),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u103 Z2004 103),(R (R Z3261 u95 95) u125 125),(R Z5665 u106 106)⟩,⟨Z556,Z2241,Z3794,Z6745⟩,⟨(R u24 Z1155 24),(R u49 Z2531 49),(R (R Z5245 u90 90) u126 126),(R (R Z7033 u64 64) u70 70)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R u103 Z2827 103),(R (R Z5474 u86 86) u106 106),Z7585⟩⟩,⟨⟨(R u1 Z104 1),Z2030,Z3460,(R (R Z5723 u96 96) u126 126)⟩,⟨(R Z745 u16 16),(R u45 Z2331 45),Z3877,Z6809⟩,⟨(R u24 (R u8 Z1218 8) 24),(R u49 Z2590 49),(R Z5308 u126 126),(R Z7171 u64 64)⟩,⟨(R Z1786 u39 39),Z2871,(R Z5521 u96 96),(R Z7705 u44 44)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z2082 u72 72),Z3569,(R Z5759 u126 126)⟩,⟨Z958,(R u109 Z2421 109),(R Z4368 u86 86),(R Z6855 u64 64)⟩,⟨Z1406,Z2667,(R Z5367 u96 96),(R Z7355 u44 44)⟩,⟨Z1828,(R (R (R (R Z2995 u90 90) u106 106) u124 124) u126 126),(R Z5567 u106 106),(R Z7734 u44 44)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z2220,Z3675,(R (R Z5845 u106 106) u126 126)⟩,⟨Z1017,(R Z2482 u110 110),(R Z4732 u126 126),(R (R (R Z6910 u44 44) u70 70) u74 74)⟩,⟨(R (R (R (R Z1465 u76 76) u90 90) u96 96) u124 124),Z2763,(R (R (R Z5441 u86 86) u90 90) u126 126),Z7531⟩,⟨Z1866,(R u60 Z3054 60),(R Z5620 u90 90),(R Z7775 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z7820 u44 44),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u103 Z2013 103),(R (R (R Z3313 u96 96) u124 124) u126 126),Z5671⟩,⟨(R Z560 u76 76),(R (R Z2293 u76 76) u124 124),Z3823,(R Z6755 u74 74)⟩,⟨(R (R (R Z1195 u85 85) u88 88) u95 95),(R u113 Z2551 113),(R Z5258 u96 96),(R Z7094 u64 64)⟩,⟨Z1725,Z2835,(R (R Z5490 u86 86) u106 106),(R Z7598 u44 44)⟩⟩,⟨⟨(R u65 Z118 65),(R u8 Z2046 8),Z3488,(R (R Z5734 u96 96) u106 106)⟩,⟨(R u80 Z755 80),Z2382,Z3881,(R Z6817 u64 64)⟩,⟨Z1321,(R u113 Z2604 113),(R Z5317 u86 86),(R (R Z7256 u64 64) u74 74)⟩,⟨(R u103 Z1796 103),(R Z2889 u88 88),(R Z5532 u96 96),(R Z7711 u64 64)⟩⟩,⟨⟨(R u65 Z233 65),(R u109 Z2122 109),Z3616,(R (R Z5800 u106 106) u126 126)⟩,⟨Z967,Z2435,Z4420,(R Z6862 u64 64)⟩,⟨Z1413,(R Z2679 u124 124),(R Z5372 u96 96),(R Z7376 u64 64)⟩,⟨Z1837,(R u60 Z3006 60),Z5576,Z7745⟩⟩,⟨⟨(R u1 Z408 1),Z2224,Z3713,(R (R Z5852 u106 106) u126 126)⟩,⟨Z1029,(R u113 Z2508 113),(R (R Z5211 u86 86) u96 96),(R (R Z6958 u64 64) u70 70)⟩,⟨(R u29 Z1556 29),(R Z2783 u86 86),(R Z5450 u86 86),(R Z7539 u44 44)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z5637 u90 90) u106 106),(R Z7780 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7797 u44 44),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1947,(R (R Z3181 u30 30) u64 64),(R (R Z5652 u90 90) u126 126)⟩,⟨(R u12 Z518 12),Z2233,Z3759,(R Z6731 u74 74)⟩,⟨(R Z1040 u88 88),(R u113 Z2515 113),(R Z5221 u86 86),(R (R Z7008 u64 64) u70 70)⟩,⟨(R u29 Z1568 29),Z2796,(R (R Z5458 u86 86) u96 96),Z7544⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7829 u44 44) u64 64),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u103 Z2022 103),Z3339,(R Z5712 u96 96)⟩,⟨(R u12 Z568 12),(R u45 Z2302 45),Z3861,Z6793⟩,⟨(R u24 (R u8 Z1204 8) 24),(R u113 Z2556 113),(R Z5267 u96 96),(R Z7144 u64 64)⟩,⟨(R Z1759 u106 106),Z2846,(R Z5499 u86 86),(R (R Z7617 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z129 65),(R u103 Z2058 103),Z3498,(R (R Z5741 u96 96) u126 126)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 Z2395 45),Z4220,(R Z6847 u64 64)⟩,⟨Z1360,(R u113 Z2615 113),(R Z5323 u86 86),(R (R Z7282 u64 64) u74 74)⟩,⟨Z1815,(R u113 Z2921 113),(R Z5538 u96 96),Z7719⟩⟩,⟨⟨(R u103 Z342 103),(R Z2160 u44 44),Z3639,Z5807⟩,⟨Z991,(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z4538 u96 96),(R Z6873 u64 64)⟩,⟨(R u60 Z1426 60),(R u113 Z2713 113),(R Z5422 u86 86),(R Z7394 u64 64)⟩,⟨Z1853,Z3043,(R (R Z5599 u90 90) u96 96),(R Z7758 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7801 u44 44),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1971 u110 110),(R Z3235 u64 64),(R Z5658 u96 96)⟩,⟨Z538,Z2238,Z3764,(R Z6741 u44 44)⟩,⟨Z1114,(R u49 Z2525 49),Z5229,(R (R Z7020 u44 44) u70 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u103 Z2821 103),(R (R Z5463 u86 86) u96 96),(R Z7560 u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7847 u64 64),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u103 Z2027 103),Z3433,(R (R Z5718 u96 96) u106 106)⟩,⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R u109 Z2322 109),Z3874,Z6802⟩,⟨(R u24 (R u8 Z1213 8) 24),(R u49 Z2579 49),(R (R Z5296 u106 106) u126 126),(R Z7162 u64 64)⟩,⟨(R Z1763 u106 106),(R u24 Z2856 24),(R Z5515 u90 90),(R Z7631 u64 64)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),(R u103 Z2064 103),Z3506,(R (R Z5748 u96 96) u126 126)⟩,⟨Z907,(R u109 Z2411 109),(R Z4352 u86 86),Z6852⟩,⟨Z1394,(R u60 Z2645 60),(R Z5363 u96 96),(R Z7325 u44 44)⟩,⟨Z1822,(R u60 Z2962 60),(R Z5552 u106 106),(R Z7729 u64 64)⟩⟩,⟨⟨(R Z347 u72 72),(R Z2212 u44 44),Z3647,(R Z5816 u126 126)⟩,⟨(R u24 Z1000 24),(R u80 Z2479 80),(R Z4596 u106 106),(R Z6880 u64 64)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z2749,(R (R (R Z5432 u86 86) u90 90) u96 96),Z7514⟩,⟨Z1862,(R Z3048 u124 124),(R (R (R Z5606 u90 90) u96 96) u126 126),(R Z7769 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7814 u64 64),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u103 Z2009 103),(R (R Z3263 u95 95) u125 125),Z5667⟩,⟨Z557,Z2273,Z3799,(R Z6747 u64 64)⟩,⟨(R u24 Z1158 24),(R u49 Z2532 49),(R Z5246 u90 90),(R Z7061 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R u103 Z2829 103),(R Z5476 u86 86),(R Z7587 u64 64)⟩⟩,⟨⟨(R u65 Z115 65),(R u8 Z2043 8),Z3462,(R Z5724 u96 96)⟩,⟨(R Z746 u16 16),(R u45 Z2332 45),Z3878,Z6810⟩,⟨(R u24 (R u8 Z1220 8) 24),(R u49 Z2591 49),(R Z5312 u126 126),(R Z7172 u64 64)⟩,⟨(R Z1788 u39 39),Z2877,Z5522,Z7706⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z2083,Z3613,(R Z5769 u106 106)⟩,⟨Z959,(R u109 (R u103 Z2422 103) 109),(R Z4378 u96 96),(R Z6856 u44 44)⟩,⟨(R (R Z1407 u89 89) u95 95),Z2670,(R Z5368 u96 96),(R Z7363 u44 44)⟩,⟨Z1830,(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),(R Z5568 u106 106),(R Z7740 u64 64)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z2221,Z3677,(R Z5846 u106 106)⟩,⟨Z1023,(R u49 Z2505 49),(R Z5193 u86 86),(R (R Z6925 u44 44) u70 70)⟩,⟨(R u29 Z1473 29),Z2772,(R (R Z5442 u86 86) u90 90),(R Z7532 u44 44)⟩,⟨Z1868,(R u60 Z3056 60),(R Z5621 u90 90),(R Z7776 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z7822 u44 44) u64 64),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u103 Z2015 103),(R (R Z3314 u96 96) u126 126),Z5676⟩,⟨(R Z561 u76 76),(R (R (R Z2294 u76 76) u106 106) u124 124),Z3825,(R Z6756 u74 74)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u95 95),(R u113 Z2552 113),(R (R Z5261 u96 96) u106 106),(R Z7106 u64 64)⟩,⟨Z1735,Z2840,(R (R (R Z5492 u86 86) u106 106) u126 126),(R Z7604 u64 64)⟩⟩,⟨⟨(R u65 Z125 65),(R u8 Z2048 8),Z3489,(R (R (R Z5736 u96 96) u106 106) u126 126)⟩,⟨(R (R Z776 u77 77) u95 95),(R u45 Z2383 45),Z3885,(R Z6838 u64 64)⟩,⟨Z1322,(R u113 Z2605 113),(R Z5318 u86 86),(R (R Z7264 u64 64) u74 74)⟩,⟨(R u103 Z1797 103),(R Z2890 u88 88),(R Z5533 u96 96),(R Z7712 u44 44)⟩⟩,⟨⟨(R u8 Z263 8),(R u109 Z2128 109),Z3618,(R Z5801 u106 106)⟩,⟨Z986,(R (R Z2456 u44 44) u64 64),(R Z4516 u96 96),(R Z6863 u44 44)⟩,⟨(R u12 Z1416 12),(R Z2680 u124 124),(R (R Z5418 u86 86) u90 90),(R Z7378 u44 44)⟩,⟨Z1845,(R u60 Z3009 60),(R Z5579 u126 126),(R Z7747 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z2225,Z3716,(R Z5855 u126 126)⟩,⟨Z1031,(R u113 Z2509 113),(R Z5212 u86 86),(R (R Z6970 u64 64) u70 70)⟩,⟨(R u29 Z1557 29),(R (R Z2784 u86 86) u126 126),(R Z5453 u86 86),Z7540⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z5638 u90 90),(R (R Z7781 u44 44) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7798 u44 44),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1948,(R (R Z3182 u30 30) u64 64),(R Z5653 u96 96)⟩,⟨(R u12 Z519 12),Z2235,Z3760,Z6734⟩,⟨(R Z1041 u88 88),(R u113 Z2516 113),(R Z5222 u90 90),(R (R Z7009 u44 44) u70 70)⟩,⟨(R u29 Z1569 29),(R Z2810 u39 39),(R (R Z5459 u86 86) u96 96),(R Z7545 u64 64)⟩⟩,⟨⟨⟨Z88,(R (R Z7831 u44 44) u64 64),Z88,Z88⟩,(R u103 Z2024 103),Z3341,(R Z5713 u96 96)⟩,⟨(R u12 Z579 12),(R u45 Z2303 45),Z3866,Z6797⟩,⟨(R u24 (R u8 Z1207 8) 24),(R u113 Z2558 113),(R Z5278 u106 106),(R Z7145 u44 44)⟩,⟨(R Z1760 u106 106),(R u24 Z2847 24),(R (R Z5501 u86 86) u126 126),(R Z7622 u64 64)⟩⟩,⟨⟨(R u65 Z130 65),(R u103 Z2059 103),Z3500,(R Z5742 u96 96)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 Z2398 45),(R Z4248 u126 126),Z6848⟩,⟨Z1368,(R u113 Z2616 113),(R (R Z5325 u86 86) u126 126),(R (R Z7291 u64 64) u74 74)⟩,⟨Z1818,(R u113 Z2933 113),(R (R Z5540 u96 96) u126 126),Z7723⟩⟩,⟨⟨(R u103 Z344 103),(R Z2162 u44 44),Z3641,(R Z5809 u126 126)⟩,⟨Z992,(R u80 Z2468 80),(R (R Z4548 u96 96) u126 126),Z6875⟩,⟨(R u12 Z1427 12),(R (R Z2731 u85 85) u125 125),(R Z5427 u86 86),(R Z7396 u64 64)⟩,⟨Z1854,Z3044,(R (R (R Z5601 u90 90) u96 96) u106 106),(R Z7762 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7802 u44 44) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1972 u70 70) u110 110),Z3242,(R Z5659 u96 96)⟩,⟨Z551,Z2239,Z3767,Z6743⟩,⟨Z1148,(R u49 Z2526 49),(R (R Z5236 u90 90) u96 96),(R (R (R Z7021 u44 44) u64 64) u70 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z2822,(R Z5469 u86 86),(R Z7563 u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z7850 u64 64),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u103 Z2028 103),Z3434,(R Z5719 u96 96)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3875,Z6803⟩,⟨(R u24 (R u8 Z1215 8) 24),(R u49 Z2588 49),Z5299,(R Z7166 u64 64)⟩,⟨Z1765,Z2867,(R Z5516 u90 90),(R Z7696 u64 64)⟩⟩,⟨⟨Z177,Z2067,Z3564,(R Z5749 u96 96)⟩,⟨(R (R Z934 u86 86) u90 90),(R u109 (R u103 Z2419 103) 109),(R Z4354 u86 86),Z6853⟩,⟨Z1395,Z2651,(R Z5364 u96 96),(R Z7346 u44 44)⟩,⟨Z1824,Z2965,Z5558,(R Z7731 u64 64)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z2217,Z3649,(R Z5838 u106 106)⟩,⟨(R u24 Z1002 24),(R u80 Z2480 80),Z4608,(R (R Z6894 u44 44) u70 70)⟩,⟨(R (R (R (R Z1462 u76 76) u90 90) u96 96) u124 124),Z2750,(R (R Z5434 u86 86) u90 90),(R Z7521 u64 64)⟩,⟨Z1864,(R Z3049 u124 124),(R (R Z5607 u90 90) u96 96),Z7771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7816 u64 64),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u103 Z2010 103),Z3298,Z5668⟩,⟨Z558,(R (R (R Z2291 u76 76) u106 106) u124 124),Z3818,(R Z6750 u74 74)⟩,⟨Z1167,(R u113 Z2549 113),(R Z5247 u96 96),(R Z7067 u64 64)⟩,⟨Z1712,(R u103 Z2830 103),(R (R Z5479 u86 86) u126 126),Z7589⟩⟩,⟨⟨(R u65 Z116 65),Z2044,Z3463,(R (R Z5732 u96 96) u106 106)⟩,⟨(R Z747 u16 16),(R u45 Z2335 45),Z3879,(R Z6811 u44 44)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R u113 Z2602 113),(R Z5313 u86 86),(R Z7207 u74 74)⟩,⟨Z1789,Z2883,Z5527,Z7707⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R u45 Z2084 45),Z3614,(R Z5781 u126 126)⟩,⟨Z960,(R u109 (R u103 Z2423 103) 109),(R Z4380 u96 96),Z6858⟩,⟨(R Z1410 u89 89),Z2673,(R Z5369 u96 96),(R Z7369 u64 64)⟩,⟨Z1831,Z2999,(R (R Z5570 u106 106) u126 126),(R Z7741 u44 44)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z2222,Z3708,(R (R Z5848 u106 106) u126 126)⟩,⟨Z1024,(R u113 Z2506 113),(R Z5197 u96 96),(R (R Z6931 u64 64) u70 70)⟩,⟨(R u29 Z1554 29),(R Z2781 u126 126),(R (R Z5443 u86 86) u96 96),Z7536⟩,⟨Z1869,(R u60 Z3061 60),(R (R Z5623 u90 90) u126 126),(R Z7777 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z7824 u44 44),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u103 Z2016 103),(R (R (R Z3316 u96 96) u124 124) u126 126),Z5694⟩,⟨(R Z562 u76 76),(R u45 Z2297 45),Z3830,(R Z6759 u74 74)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u95 95),(R u113 Z2553 113),(R Z5262 u96 96),(R Z7127 u64 64)⟩,⟨Z1737,Z2841,(R Z5495 u86 86),(R Z7605 u44 44)⟩⟩,⟨⟨(R u65 Z126 65),(R u8 Z2049 8),Z3493,(R (R Z5737 u96 96) u106 106)⟩,⟨(R u80 (R u78 Z807 78) 80),(R u45 Z2385 45),Z3886,Z6840⟩,⟨Z1327,(R u113 Z2612 113),(R (R Z5320 u86 86) u106 106),(R (R Z7265 u44 44) u74 74)⟩,⟨Z1800,(R Z2891 u88 88),(R (R Z5535 u96 96) u106 106),(R Z7715 u44 44)⟩⟩,⟨⟨Z300,(R Z2133 u106 106),Z3619,Z5803⟩,⟨Z988,(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z4520 u96 96),(R Z6864 u44 44)⟩,⟨(R u12 Z1419 12),Z2681,(R Z5419 u86 86),(R Z7380 u44 44)⟩,⟨Z1846,Z3018,(R Z5586 u126 126),(R Z7748 u44 44)⟩⟩,⟨⟨(R u12 Z475 12),Z2229,Z3719,(R Z5871 u126 126)⟩,⟨Z1035,(R u113 Z2511 113),(R (R Z5215 u86 86) u106 106),(R Z6993 u70 70)⟩,⟨(R u29 Z1565 29),(R (R Z2785 u86 86) u126 126),(R (R Z5454 u86 86) u96 96),Z7541⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z5645 u90 90) u126 126),(R Z7786 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13207 ok13207)
