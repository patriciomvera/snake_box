import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s30645 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 7379454313390888255504) (lf 1368227) (lf 1368227)) (node (lf 1414164371881738282) (lf 7527136373262611120182) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8389402717) (lf 114358605185036) (lf 8389402717) (lf 8389402717))) (node (node (lf 22541666230281) (lf 3440993) (lf 22541666230281) (lf 22541666230281)) (node (lf 15637749925) (lf 7895990173451506008088) (lf 15637749925) (lf 15637749925)) (node (lf 581699) (lf 1130538755527983112) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1153051256911921172) (lf 7852564549) (lf 7852564549))) (node (node (lf 9961448981879765196810) (lf 878307490654584856) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12953428137) (lf 7896107270340352737310) (lf 12953428137) (lf 12953428137)) (node (lf 44535388921869) (lf 2097403) (lf 44535388921869) (lf 44535388921869)) (node (lf 1135037413930598572) (lf 17181491270) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 30238650327047) (lf 900827139937992756) (lf 30238650327047) (lf 30238650327047)) (node (lf 93696104703966975552176150) (lf 7896071249239915102252) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728709) (lf 78074452492296) (lf 1728709) (lf 1728709)) (node (lf 139104664527037) (lf 1153035866164822072) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1335435) (lf 3359023) (lf 1335435) (lf 1335435)) (node (lf 125906229502117) (lf 6715425569931664982032) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575925) (lf 7896107289032050409536) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 81373390077966) (lf 6376054815) (lf 6376054815))) (node (node (lf 110512261177481) (lf 3162479) (lf 110512261177481) (lf 110512261177481)) (node (lf 15772016811) (lf 9297978751853001097240) (lf 15772016811) (lf 15772016811)) (node (lf 8412634141899923931268) (lf 140754333827084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 9076536757075279380502) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745353871) (lf 918821190502998046) (lf 11745353871) (lf 11745353871)) (node (lf 12282405043) (lf 6715425583125804515368) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 1130533259983028262) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056519836713138) (lf 17181818990) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782210711) (lf 1008911880586788928) (lf 118209782210711) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 7084360467899201519662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003847) (lf 17180983304) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248813248) (lf 1153049061109858372) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 100616656707719) (lf 109960827043856) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564735) (lf 138551887888456) (lf 1564735) (lf 1564735)) (node (lf 17248821471) (lf 7231862345302922264590) (lf 17248821471) (lf 17248821471))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 138548666662936) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453641) (lf 10403102742) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 134151425392676) (lf 15503777959) (lf 15503777959))) (node (node (lf 14026940557) (lf 1008913530189774888) (lf 14026940557) (lf 14026940557)) (node (lf 93089501971846011145191444) (lf 7896107275837910876200) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040648847) (lf 1130531062973005892) (lf 16040648847) (lf 16040648847)) (node (lf 1135041812513980596) (lf 1153029267752779812) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1261038683667202056) (lf 13691543628) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 3825655833) (lf 7527172397661583638574) (lf 3825655833) (lf 3825655833)) (node (lf 9076798001593970114710) (lf 7305793433487435923464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293449) (lf 1153051262549065832) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3342663) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999397) (lf 7379454317788934766616) (lf 57728185999397) (lf 57728185999397)) (node (lf 12819226783) (lf 16845438984) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 135249863294996) (lf 1990887) (lf 1990887))) (node (node (lf 112711552868493) (lf 878300893047848976) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 7527055295275178770462) (lf 11745452199) (lf 11745452199)) (node (lf 114912455598217) (lf 16845930564) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 134152767569976) (lf 16040960235) (lf 16040960235))) (node (node (lf 3556941829) (lf 1008913530458210348) (lf 3556941829) (lf 3556941829)) (node (lf 9002839869819446395028) (lf 9297942734051098345516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1513262256791027728) (lf 1130533264412213352) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 7986913385) (lf 7674737338654227218470) (lf 7986913385) (lf 7986913385))) (node (node (lf 1279072875734794252) (lf 6198790635077291409424) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 106115288719513) (lf 8265006135112823734324) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810643) (lf 1153049057083326472) (lf 1810643) (lf 1810643)) (lf 3375385)))) (node (node (node (node (lf 155655) (lf 3326245) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 6715389541134645952528) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548443) (lf 9298023804341949300790) (lf 1548443) (lf 1548443)) (node (lf 1024093) (lf 134149814779916) (lf 1024093) (lf 1024093))) (node (node (lf 79790579942186610048679940) (lf 3539297) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15637881001) (lf 6715425574329711493144) (lf 15637881001) (lf 15637881001)) (node (lf 1630403) (lf 1130484879725854732) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 108861718052886) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731956875) (lf 918841536568459288) (lf 9731956875) (lf 9731956875)) (node (lf 864786797510852752) (lf 8265060166213724373022) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 59928551661581) (lf 1130504672546062372) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413527748780) (lf 134154378182736) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 84023517546404981246148614) (lf 12080930868) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669491) (lf 7527172396562072010796) (lf 135802102669491) (lf 135802102669491)) (node (lf 14161584277) (lf 7305586267904576503816) (lf 14161584277) (lf 14161584277)) (node (lf 9445872513899808129212) (lf 1153052358839484472) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 98965710602256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094074925) (lf 112163071557696) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 1153003977508569102) (lf 15101321375) (lf 15101321375))) (node (node (lf 7379454313395251101828) (lf 3309935) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403964965) (lf 105563317338136) (lf 59926403964965) (lf 59926403964965)) (node (lf 12027736550504384708614) (lf 1130531059349127182) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798663) (lf 7674737329858134196246) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361898509) (lf 10940039198) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308953267) (lf 8264952085320225423400) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 1130511270958104632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329415221) (lf 6789149506826970382372) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7896026205551489900690) (lf 12886237248) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651826838) (lf 98967723868206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672278) (lf 1153011673687425032) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195139) (lf 8560226107782356140102) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707362447522) (lf 123154966773776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 532543) (lf 138552156323916) (lf 532543) (lf 532543)) (node (lf 1153045214564942032) (lf 1153011674090078222) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 5167489035) (lf 3359103) (lf 5167489035) (lf 5167489035)) (node (lf 12684992653) (lf 92369580261406) (lf 12684992653) (lf 12684992653)) (node (lf 57729259970569) (lf 1130511268676403222) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047028777) (lf 108862791794726) (lf 7047028777) (lf 7047028777))) (node (node (lf 1543675923) (lf 783720904101576748) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 8265060171711282511912) (lf 101716973740181) (lf 101716973740181)) (node (lf 1071971074081079438) (lf 1130517868967493702) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7986667575) (lf 8781695104366632828964) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393367) (lf 14362632278) (lf 12416393367) (lf 12416393367)) (node (lf 31339638497305) (lf 112161863598126) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101255881) (lf 9076680864566774104072) (lf 15101255881) (lf 15101255881)) (lf 3293453))) (node (node (node (lf 4765048839) (lf 3178833) (lf 4765048839) (lf 4765048839)) (node (lf 11342766245) (lf 6420241640352802766872) (lf 11342766245) (lf 11342766245)) (node (lf 1441187619047702584) (lf 1130494775062216712) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 8560027921910960783380) (lf 1925315) (lf 1925315))) (node (node (lf 7527046280383705464964) (lf 9663963152) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 7379508364282998194206) (lf 16040452263) (lf 16040452263)) (node (lf 15638077641) (lf 16846028880) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 114362363281476) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190661) (lf 1135014320024813612) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772796967) (lf 7896017206044386557996) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101206729) (lf 140753058881640) (lf 15101206729) (lf 15101206729)) (node (lf 206716105818168) (lf 1153035864956862502) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1288081174635470862) (lf 6715299469142098378768) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 101716973658265) (lf 7896107282434980642868) (lf 101716973658265) (lf 101716973658265)) (node (lf 1827027) (lf 1153056753664835592) (lf 1827027) (lf 1827027)) (lf 3391773)))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 9297933711458680799248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564827) (lf 7896125297933001785398) (lf 1564827) (lf 1564827)) (node (lf 1810637) (lf 7231862344203410636812) (lf 1810637) (lf 1810637))) (node (node (lf 79791760605869320014209030) (lf 3309923) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1400875) (lf 7896017195049270280216) (lf 1400875) (lf 1400875)) (node (lf 11953940561512800755778) (lf 1130494775330652172) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906676933) (lf 130851950936086) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671497359) (lf 1135014318682636312) (lf 10671497359) (lf 10671497359)) (node (lf 105564794585232) (lf 123155906297886) (lf 105564794585232) (lf 105564794585232)) (node (lf 130305886871749) (lf 1130537657895387172) (lf 130305886871749) (lf 130305886871749)) (node (lf 1648378493627318318) (lf 130857453863016) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 100615985504407) (lf 963877534855512118) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 7896125292435443646508) (lf 101717107859607) (lf 101717107859607)) (node (lf 2007237) (lf 101164197019656) (lf 2007237) (lf 2007237)) (node (lf 210014640521278) (lf 8560181070686570725444) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 2483101701) (lf 2483101701)) (node (lf 30239321546759) (lf 100065222246416) (lf 30239321546759) (lf 30239321546759)) (node (lf 8389107757) (lf 9298167925027583557696) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 108861181181966) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 11068316684945203691532) (lf 9298059816646293913624) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14430036103) (lf 1130493676355878932) (lf 14430036103) (lf 14430036103)) (node (lf 16577798375) (lf 91270471270436) (lf 16577798375) (lf 16577798375))) (node (node (lf 1225023080250851340) (lf 783718705078321192) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 31339638579221) (lf 7896026211044618059816) (lf 31339638579221) (lf 31339638579221)) (node (lf 14966988999) (lf 1130531062167699512) (lf 14966988999) (lf 14966988999)) (node (lf 68727329300533) (lf 1153012775078117412) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1253401) (lf 918844286085726280) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 100067235512366) (lf 31339772813353) (lf 31339772813353)) (node (lf 14967038151) (lf 8560036922513145774088) (lf 14967038151) (lf 14967038151)) (node (lf 3326211) (lf 1153035867104346182) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 13221666949) (lf 13221666949)) (node (lf 1384489) (lf 7084261376612771282968) (lf 1384489) (lf 1384489)) (node (lf 4228243487) (lf 138553498501216) (lf 4228243487) (lf 4228243487)) (node (lf 843843) (lf 90169885884436) (lf 843843) (lf 843843))) (node (node (lf 3020005381) (lf 3473791) (lf 3020005381) (lf 3020005381)) (node (lf 130303739076749) (lf 7527046288075924013086) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 1130538756467507222) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541542568) (lf 135251071254566) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 12013723795) (lf 864785697394393132) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 123156577386536) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712209) (lf 1130537660177088582) (lf 1712209) (lf 1712209)) (node (lf 135805995245751) (lf 1153056755543883812) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 828746454143238280) (lf 15033172003) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543145) (lf 9298167915131978907694) (lf 4362543145) (lf 4362543145)) (node (lf 1843353) (lf 9002902895471056437256) (lf 1843353) (lf 1843353)) (lf 3293455))) (node (node (node (lf 13355786375) (lf 3424599) (lf 13355786375) (lf 13355786375)) (node (lf 12416524455) (lf 7379472332187444281368) (lf 12416524455) (lf 12416524455)) (node (lf 12953575609) (lf 1130512367248523272) (lf 12953575609) (lf 12953575609)) (node (lf 8929278100447367282850) (lf 8560172037099036901396) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 774702701744513048) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 7527091324072197799966) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560226109437932765320) (lf 16846258284) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429788191944845590604) (lf 134153572876356) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1237015) (lf 963865983540641827) (lf 1237015) (lf 1237015)) (node (lf 65424767508503) (lf 7084369473998944649260) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709085556881) (lf 140754334613612) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056427) (lf 1153056755678101542) (lf 2056427) (lf 2056427))) (node (node (lf 999903581552459918) (lf 9297843639466133225488) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864792845495992472) (lf 7896125296833490157620) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728715) (lf 7231790286609372577804) (lf 1728715) (lf 1728715)) (lf 3522845)))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 7379481334988652527632) (lf 125905692598437) (lf 125905692598437)) (node (lf 2056371) (lf 117659958689846) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 7674674273965792755724) (lf 6510338135) (lf 6510338135))) (node (node (lf 110512261111943) (lf 3309929) (lf 110512261111943) (lf 110512261111943)) (node (lf 90068884478223274941366282) (lf 7527091320773662916632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 11953940561512599404548) (lf 936833944040112140) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369543845) (lf 6789140491931134230550) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745222795) (lf 810737553727979550) (lf 11745222795) (lf 11745222795)) (node (lf 3557187603) (lf 7084324435803647606824) (lf 3557187603) (lf 3557187603)) (node (lf 114912724033677) (lf 1130511269750145062) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986913395) (lf 135255768875116) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488019) (lf 1135007172595253302) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 117659287601196) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832672917) (lf 127552476479496) (lf 14832672917) (lf 14832672917)) (node (lf 17249042656) (lf 9002947964452679057476) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 105562780467216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16980123837) (lf 117661166649416) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348688) (lf 135249460641806) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 11068532865973856010252) (lf 8265105198911463276568) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535120453701) (lf 1130531059751780372) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 114360215797796) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956873) (lf 900812295390167080) (lf 9731956873) (lf 9731956873)) (node (lf 31339638464533) (lf 7379562412976084877352) (lf 31339638464533) (lf 31339638464533)) (node (lf 14966988943) (lf 140754334187576) (lf 14966988943) (lf 14966988943)) (node (lf 16443662517) (lf 9076626836764408348708) (lf 16443662517) (lf 16443662517))) (node (node (lf 31337759285257) (lf 963882481382768716) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558553) (lf 7896071250339426730030) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430036119) (lf 8560117987306438590472) (lf 14430036119) (lf 14430036119)) (node (lf 3547567) (lf 9076843033735778336848) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 1543577607) (lf 1543577607)) (node (lf 31338833174537) (lf 8264852997332330070040) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575599) (lf 1130481580922486792) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 114359142055956) (lf 1990885) (lf 1990885))) (node (node (lf 95117487743115) (lf 1335363) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049810471) (lf 9297933719155262193694) (lf 61026049810471) (lf 61026049810471)) (node (lf 13490512009) (lf 16845684774) (lf 13490512009) (lf 13490512009)) (node (lf 128108407095464) (lf 114361557975096) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1677893651) (lf 963864889196724268) (lf 1677893651) (lf 1677893651)) (node (lf 134702322458773) (lf 6715398563727063498796) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750363153) (lf 1130537660848177232) (lf 53331750363153) (lf 53331750363153)) (node (lf 135805928128694) (lf 9076626837863919976486) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 156134677839884) (lf 16912769148) (lf 156134677839884) (lf 156134677839884)) (node (lf 106115288719541) (lf 100067638165556) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 9076734907762302648328) (lf 761939) (lf 761939)) (lf 3277077))) (node (node (node (lf 11208417415) (lf 3440987) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160359) (lf 6641611576436974796824) (lf 128105521160359) (lf 128105521160359)) (node (lf 17248559289) (lf 1130531058946473992) (lf 17248559289) (lf 17248559289)) (node (lf 7047258181) (lf 8560226080294565445652) (lf 7047258181) (lf 7047258181))) (node (node (lf 25840603750411) (lf 810737553325326360) (lf 25840603750411) (lf 25840603750411)) (node (lf 11745468561) (lf 7527136360068471586846) (lf 11745468561) (lf 11745468561)) (node (lf 13758980235) (lf 16846323828) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590605) (lf 127556637229126) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47830836387863) (lf 13087653934) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633159703) (lf 100067101294636) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990867) (lf 140754334695542) (lf 1990867) (lf 1990867)) (node (lf 141304224719085) (lf 7674737348549831868472) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 319523) (lf 7084261372214724771856) (lf 319523) (lf 319523)) (node (lf 499755) (lf 117659824472116) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 91268860657676) (lf 1663131) (lf 1663131)) (lf 3473695))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 92368640737296) (lf 1400995) (lf 1400995)) (node (lf 1564861) (lf 7896071254737473241142) (lf 1564861) (lf 1564861)) (node (lf 794717) (lf 127552744914956) (lf 794717) (lf 794717))) (node (node (lf 40133852274697) (lf 3473761) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521160357) (lf 8264925054926368129048) (lf 128105521160357) (lf 128105521160357)) (node (lf 614467) (lf 140747891343368) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 90170020102166) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961448981879765196806) (lf 900803493190197272) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11611218065) (lf 109961766567966) (lf 11611218065) (lf 11611218065)) (node (lf 59928820162629) (lf 747687708499165220) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 127557308317776) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47832447049751) (lf 918841538447507508) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 8265006130714777223212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2007251) (lf 1152999579059339272) (lf 2007251) (lf 2007251)) (node (lf 9445872513900345131228) (lf 8707908139066776682552) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597579) (lf 3457327) (lf 1597579) (lf 1597579)) (node (lf 6641602578041397330052) (lf 7084360451406527102992) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575917) (lf 8265042170506912530496) (lf 4362575917) (lf 4362575917)) (node (lf 778271) (lf 82472901722126) (lf 778271) (lf 778271))) (node (node (lf 110512261243017) (lf 3211631) (lf 110512261243017) (lf 110512261243017)) (node (lf 8633859947400709554314) (lf 7527136356769936703512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 10403037198) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 7305658333195195957270) (lf 7986864231) (lf 7986864231))) (node (node (lf 6420178585566483398790) (lf 918841536971112478) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12148170899) (lf 7084360464600666636328) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132676) (lf 1130537658029604902) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007157) (lf 135256305746036) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145159) (lf 1008911876090257472) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925158) (lf 7379508373079091216430) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003799) (lf 6125057697579801018376) (lf 65426781003799) (lf 65426781003799)) (node (lf 141304157438144) (lf 1153052359644790852) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360903) (lf 9298059812248247402512) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592311) (lf 8265105227498765598796) (lf 4362592311) (lf 4362592311)) (node (lf 15101305041) (lf 7305649321597894688782) (lf 15101305041) (lf 15101305041))) (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 12684992677) (lf 6715371534432717832222) (lf 12684992677) (lf 12684992677)) (node (lf 57729259986953) (lf 16845553686) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 135250937036836) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14026940553) (lf 11275624488) (lf 14026940553) (lf 14026940553)) (node (lf 93091568025198314593337380) (lf 8265042157312772997160) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040845455) (lf 1130533261996294212) (lf 16040845455) (lf 16040845455)) (node (lf 2023543) (lf 8560181053094384680996) (lf 2023543) (lf 2023543))) (node (node (lf 84122774184073) (lf 13691805772) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542185) (lf 7896107279136445759534) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843415) (lf 7674728314962298044424) (lf 1843415) (lf 1843415)) (node (lf 3326217) (lf 1153052362060709992) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3244363) (lf 4764852231) (lf 4764852231)) (node (lf 57727112224777) (lf 7895963151853741735960) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581121) (lf 738675560167014408) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 17181081620) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835717) (lf 864770297587589136) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452175) (lf 8264925058224903012382) (lf 11745452175) (lf 11745452175)) (node (lf 15638012101) (lf 13288824902) (lf 15638012101) (lf 15638012101)) (node (lf 15906726091) (lf 135252279214136) (lf 15906726091) (lf 15906726091))) (node (node (lf 10182836929063844724740) (lf 11544059948) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857884217955877012) (lf 7084360466799689891884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432137) (lf 1130534363923857512) (lf 14027432137) (lf 14027432137)) (node (lf 7986913337) (lf 1153030367398641702) (lf 7986913337) (lf 7986913337))) (node (node (lf 1302559) (lf 6346364587667236257808) (lf 1302559) (lf 1302559)) (node (lf 101717107875993) (lf 105565196386356) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810635) (lf 1153051256106614792) (lf 1810635) (lf 1810635)) (lf 3408153)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 7084324422609508073488) (lf 29140078338053) (lf 29140078338053)) (node (lf 2056381) (lf 7527172402059630149686) (lf 2056381) (lf 2056381)) (node (lf 1843421) (lf 135249326424076) (lf 1843421) (lf 1843421))) (node (node (lf 79791760533807327459983364) (lf 3162467) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637749897) (lf 7084360455804573614104) (lf 15637749897) (lf 15637749897)) (node (lf 1663171) (lf 10403020812) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 114359276273686) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365063) (lf 1008913529116033048) (lf 87420906365063) (lf 87420906365063)) (node (lf 105564794618024) (lf 112160789856286) (lf 105564794618024) (lf 105564794618024)) (node (lf 100344827939109294114947084) (lf 1044925283906158628) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 135253889826896) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546408279848181766) (lf 13087703092) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015777091751) (lf 7896107278036934131756) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810629) (lf 7674521149379438624776) (lf 1810629) (lf 1810629)) (node (lf 9335178535360133824700) (lf 1153055657374416952) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1089541) (lf 3359031) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 7084369458605781860368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 499765) (lf 8265105220901695832128) (lf 499765) (lf 499765)) (node (lf 1827031) (lf 90169483231246) (lf 1827031) (lf 1827031))) (node (node (lf 7379454317793297612932) (lf 3342703) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538124849165) (lf 9298023787849274884120) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430052551) (lf 1130533258372415502) (lf 14430052551) (lf 14430052551)) (node (lf 7986798631) (lf 1153035863883120662) (lf 7986798631) (lf 7986798631))) (node (node (lf 44531361898505) (lf 13087522846) (lf 44531361898505) (lf 44531361898505)) (node (lf 8929043885775664726162) (lf 98967321215016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898083468) (lf 1130512370469748792) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389566565) (lf 7231871364596804927524) (lf 8389566565) (lf 8389566565))) (node (node (lf 7896026202252887867526) (lf 12885450816) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 7084369475098456277038) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038389123694614) (lf 6789149491433807593480) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3219847) (lf 8781587036667273412678) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 138548129792016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228309039) (lf 123159664394326) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 1153022669206519822) (lf 843877) (lf 843877))) (node (node (lf 3020038157) (lf 3383707) (lf 3020038157) (lf 3020038157)) (node (lf 15906349229) (lf 9297915704756752678942) (lf 15906349229) (lf 15906349229)) (node (lf 57729796874249) (lf 1130512368188047382) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 114360350015526) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3422740499) (lf 810742501865848876) (lf 3422740499) (lf 3422740499)) (node (lf 99517816152213) (lf 112161460944936) (lf 99517816152213) (lf 99517816152213)) (node (lf 1071978771065159822) (lf 1130531063107223622) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7986896983) (lf 9076843009546522525732) (lf 7986896983) (lf 7986896983))) (node (node (lf 10268876937) (lf 14362001475) (lf 10268876937) (lf 10268876937)) (node (lf 3825639465) (lf 8265105211006091182126) (lf 3825639465) (lf 3825639465)) (node (lf 15101255833) (lf 1153029265873731592) (lf 15101255833) (lf 15101255833)) (lf 3162383))) (node (node (node (lf 9597689991) (lf 3211601) (lf 9597689991) (lf 9597689991)) (node (lf 101716168335525) (lf 6641602569237720039448) (lf 101716168335525) (lf 101716168335525)) (node (lf 175926223028284) (lf 828747552714588168) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925283) (lf 8560036929110215540756) (lf 1925283) (lf 1925283))) (node (node (lf 918828891648401546) (lf 10939924496) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819226767) (lf 8264952079822667284510) (lf 12819226767) (lf 12819226767)) (node (lf 14027399305) (lf 15570526312) (lf 14027399305) (lf 14027399305)) (node (lf 68726792478765) (lf 127556503011396) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12147957909) (lf 819750793317302307) (lf 12147957909) (lf 12147957909)) (node (lf 34638441930791) (lf 8264952087519248678956) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027399313) (lf 140754334580840) (lf 14027399313) (lf 14027399313)) (node (lf 206716105719864) (lf 8707908129171172032550) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 855771350710796430) (lf 7084234350616960499728) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288604825) (lf 8265042163909842763828) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827019) (lf 78074720927756) (lf 1827019) (lf 1827019)) (lf 3440925)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 6641611572038928285712) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 2056383) (lf 8265060179407863906358) (lf 2056383) (lf 2056383)) (node (lf 2072797) (lf 7305649320498383061004) (lf 2072797) (lf 2072797))) (node (node (lf 79791760605869320014209028) (lf 3342691) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 3154485291) (lf 8264952076524132401176) (lf 3154485291) (lf 3154485291)) (node (lf 11953832472922519257092) (lf 1130504670935449612) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906676901) (lf 135249997512726) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745239183) (lf 756694358199435294) (lf 11745239183) (lf 11745239183)) (node (lf 105564660367504) (lf 9298167906335885885470) (lf 105564660367504) (lf 105564660367504)) (node (lf 112713566560397) (lf 140754334023716) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 135255500439656) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171548823) (lf 1008913531129298998) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669479) (lf 8265060173910305767468) (lf 135802102669479) (lf 135802102669479)) (node (lf 1613973) (lf 107761266884616) (lf 1613973) (lf 1613973)) (node (lf 210014103650366) (lf 9002902928456405270596) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 4630585349) (lf 4630585349)) (node (lf 56628540153895) (lf 9297978747454954586128) (lf 56628540153895) (lf 56628540153895)) (node (lf 1024061) (lf 138551351017536) (lf 1024061) (lf 1024061)) (node (lf 1585320401457348688) (lf 114358739402766) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 2885787659) (lf 3424633) (lf 2885787659) (lf 2885787659)) (node (lf 11068532865973856059428) (lf 7896125281440327368728) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15503777927) (lf 1130494775867523092) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 101166076067876) (lf 15638257863) (lf 15638257863))) (node (node (lf 1225023080250834952) (lf 810740302842593320) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 29140480991253) (lf 8264961092519480180776) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040730823) (lf 1130533261190987832) (lf 16040730823) (lf 16040730823)) (node (lf 13724936101522781798452) (lf 7231952429390097743908) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13745439023113) (lf 963880277192015939) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813337) (lf 9297978763947629002798) (lf 31339772813337) (lf 31339772813337)) (node (lf 16577716439) (lf 8707610875103090622472) (lf 16577716439) (lf 16577716439)) (node (lf 3350935) (lf 1153049061244076102) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174565) (lf 7379409281792660979736) (lf 31338833174565) (lf 31338833174565)) (node (lf 516143) (lf 698134917183275016) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 91269397528596) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5167489029) (lf 3506559) (lf 5167489029) (lf 5167489029)) (node (lf 8707709974640019669132) (lf 7895981169550786134046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399367) (lf 11007123492) (lf 14027399367) (lf 14027399367)) (node (lf 1049465172316979368) (lf 17181229094) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161207443) (lf 918828892922937388) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 9298167911833444024360) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395977) (lf 1130538759688732742) (lf 53331750395977) (lf 53331750395977)) (node (lf 135805189939383) (lf 7674674288259443916838) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1302683) (lf 15033720928) (lf 1302683) (lf 1302683)) (node (lf 4362543129) (lf 138550143057966) (lf 4362543129) (lf 4362543129)) (node (lf 1646745) (lf 1153030365385375752) (lf 1646745) (lf 1646745)) (lf 3408145))) (node (node (node (lf 10134610055) (lf 3490135) (lf 10134610055) (lf 10134610055)) (node (lf 11342766217) (lf 8264916047727113371672) (lf 11342766217) (lf 11342766217)) (node (lf 17248559295) (lf 936833943771676680) (lf 17248559295) (lf 17248559295)) (node (lf 1876069) (lf 9002893894868871446548) (lf 1876069) (lf 1876069))) (node (node (lf 17043571204107) (lf 774708756306296856) (lf 17043571204107) (lf 17043571204107)) (node (lf 8781505959233624260750) (lf 7896026205547059920926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12175328511995280900106) (lf 15973179502) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 13429720636300764741676) (lf 135253084520516) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 17044108140563) (lf 1008913530592428078) (lf 17044108140563) (lf 17044108140563)) (node (lf 30239992635415) (lf 7527091331768779194412) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008921229187940496) (lf 1130537662861443182) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2072701) (lf 7674728341350577111096) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140077751713934) (lf 6346391609265000529936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864792845495894168) (lf 8265060178308352278580) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2056403) (lf 8559955859918876213260) (lf 2056403) (lf 2056403)) (lf 3359007)))) (node (node (node (node (lf 1335431) (lf 3375405) (lf 1335431) (lf 1335431)) (node (lf 99517145063557) (lf 7527055287578597376016) (lf 99517145063557) (lf 99517145063557)) (node (lf 2056363) (lf 123157516910646) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 8707691942095406694412) (lf 794719) (lf 794719))) (node (node (lf 84122371432581) (lf 3342697) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745468587) (lf 7896026202248525037592) (lf 11745468587) (lf 11745468587)) (node (lf 13758963909) (lf 1130531059214909452) (lf 13758963909) (lf 13758963909)) (node (lf 1892455) (lf 7305649325995941199894) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911367) (lf 900806791724818462) (lf 96217938911367) (lf 96217938911367)) (node (lf 7717953587) (lf 8264916056523206393896) (lf 7717953587) (lf 7717953587)) (node (lf 130306155323533) (lf 1130512369261789222) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852679219) (lf 17181802604) (lf 7852679219) (lf 7852679219))) (node (node (lf 118208171532435) (lf 1135014320695902262) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642742935) (lf 123156845821996) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443285653) (lf 129751499767816) (lf 16443285653) (lf 16443285653)) (node (lf 17249042624) (lf 9076734940747651481668) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 9298023783451228373008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12685058221) (lf 9298122893429356281928) (lf 12685058221) (lf 12685058221)) (node (lf 193520556818512) (lf 17181032462) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 11611234469) (lf 117657945423896) (lf 11611234469) (lf 11611234469)) (node (lf 57729259987013) (lf 1130533258775068692) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 127554355527716) (lf 16040911015) (lf 16040911015))) (node (node (lf 14026940559) (lf 918841537642201128) (lf 14026940559) (lf 14026940559)) (node (lf 64325255864357) (lf 7527136365566029725736) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040730767) (lf 1130512371275055172) (lf 16040730767) (lf 16040730767)) (node (lf 16980549861) (lf 1153022670682914852) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330428896601853558792) (lf 963882483530252364) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543159) (lf 8265006131814288850990) (lf 4362543159) (lf 4362543159)) (node (lf 16577650839) (lf 8707691939896383438856) (lf 16577650839) (lf 16577650839)) (node (lf 3178761) (lf 1153049061915164752) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999399) (lf 86871619387416) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575583) (lf 1130484879457419272) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 127553281785876) (lf 1876163) (lf 1876163))) (node (node (lf 112709673787531) (lf 878285499884830736) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026049777679) (lf 6641611579735509680158) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147913) (lf 12349300792) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 127555697705016) (lf 7449976939) (lf 7449976939))) (node (node (lf 3556941843) (lf 1008900880973791267) (lf 3556941843) (lf 3556941843)) (node (lf 6936804533563976614036) (lf 7084333445201925619756) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1513262256791060552) (lf 1130538760359821392) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1112522164304265398) (lf 1153022670817132582) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 156136825323532) (lf 16912449603) (lf 156136825323532) (lf 156136825323532)) (node (lf 101717107974313) (lf 7379562419573154644020) (lf 101717107974313) (lf 101717107974313)) (node (lf 778315) (lf 1153035862943596552) (lf 778315) (lf 778315)) (lf 3162391))) (node (node (node (lf 13355901063) (lf 3318163) (lf 13355901063) (lf 13355901063)) (node (lf 128104447402121) (lf 6715398552731947221016) (lf 128104447402121) (lf 128104447402121)) (node (lf 1153027620231151800) (lf 1130533257969762312) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 1153035863748902932) (lf 7047258149) (lf 7047258149))) (node (node (lf 25840603750407) (lf 878300893584719896) (lf 25840603750407) (lf 25840603750407)) (node (lf 12953444521) (lf 8265006123018195828766) (lf 12953444521) (lf 12953444521)) (node (lf 1925323) (lf 16510050422) (lf 1925323) (lf 1925323)) (node (lf 139104127590573) (lf 130855172161606) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47830433718279) (lf 819754099167117364) (lf 47830433718279) (lf 47830433718279)) (node (lf 93694038668630720082395158) (lf 9297978762848117375020) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728659) (lf 76974940848136) (lf 1728659) (lf 1728659)) (node (lf 141304224719037) (lf 1153030368606601272) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 352291) (lf 7526983229984559317008) (lf 352291) (lf 352291)) (node (lf 516147) (lf 123157382692916) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 101164465455116) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490079))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 155653) (lf 155653)) (node (lf 1466531) (lf 6420241635954756255760) (lf 1466531) (lf 1466531)) (node (lf 1548467) (lf 8265006136212335362102) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 129751768203276) (lf 8389369933) (lf 8389369933))) (node (node (lf 40134926016521) (lf 3490145) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447385737) (lf 95667712540696) (lf 128104447385737) (lf 128104447385737)) (node (lf 680003) (lf 140754333794312) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 91269531746326) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961448981879698046982) (lf 900827138058944536) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12953428113) (lf 9298059819944828796958) (lf 12953428113) (lf 12953428113)) (node (lf 44535388872717) (lf 1130494776941264932) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930401964) (lf 129756331606096) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 84022336846697872777953286) (lf 963869287243235380) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 105564659515436) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728661) (lf 82472499068936) (lf 1728661) (lf 1728661)) (node (lf 9445872513900345131196) (lf 1153049060304551992) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855906) (lf 7379508356586416799760) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 532541) (lf 109964048269376) (lf 532541) (lf 532541)) (node (lf 15101321431) (lf 6789077437138304417806) (lf 15101321431) (lf 15101321431))) (node (node (lf 6198790635083801870468) (lf 3244399) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1417261) (lf 7896071238244798824472) (lf 1417261) (lf 1417261)) (node (lf 12027736542807803314182) (lf 16845488142) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927751) (lf 7674674279463350894614) (lf 7449927751) (lf 7449927751))) (node (node (lf 1187857) (lf 1008913529518686238) (lf 1187857) (lf 1187857)) (node (lf 16308936883) (lf 7379508369780556333096) (lf 16308936883) (lf 16308936883)) (node (lf 8117504253868195217548) (lf 1130538757541249062) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389566579) (lf 17181868148) (lf 8389566579) (lf 8389566579))) (node (node (lf 6715326495144419672198) (lf 1008913531800387648) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 7896017207143898185774) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 6789140484234552836104) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162371) (lf 1153055658179723332) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3473729) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 112159850332176) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592303) (lf 117661435084876) (lf 4362592303) (lf 4362592303)) (node (lf 17248821469) (lf 8560027918612425900046) (lf 17248821469) (lf 17248821469))) (node (node (lf 1140957195) (lf 3506557) (lf 1140957195) (lf 1140957195)) (node (lf 11611185293) (lf 7379454321087469649950) (lf 11611185293) (lf 11611185293)) (node (lf 57729796874309) (lf 1130494776001740822) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 17181212708) (lf 1908841) (lf 1908841))) (node (node (lf 936828446616682632) (lf 13087604776) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93091568025198314593337364) (lf 109962437656616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071978771065159878) (lf 1130537660042870852) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 974935) (lf 9002902910864219226148) (lf 974935) (lf 974935))) (node (node (lf 101715094462601) (lf 1135019269370642508) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953542169) (lf 109962840309806) (lf 35737953542169) (lf 35737953542169)) (node (lf 1761481) (lf 8560172030501967134728) (lf 1761481) (lf 1761481)) (node (lf 3195149) (lf 1153056760912593012) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617434119) (lf 3293515) (lf 2617434119) (lf 2617434119)) (node (lf 57728185999369) (lf 8264898033328603856920) (lf 57728185999369) (lf 57728185999369)) (node (lf 1441187619047702584) (lf 1130493675550572552) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 7231862348601457147924) (lf 1892515) (lf 1892515))) (node (node (lf 774698310208405636) (lf 918841536031588368) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819226791) (lf 95668115193886) (lf 12819226791) (lf 12819226791)) (node (lf 13490495625) (lf 16845946950) (lf 13490495625) (lf 13490495625)) (node (lf 15906726059) (lf 17181376568) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516071190675) (lf 13087637548) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 7379508371979579588652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206733) (lf 1130537662458789992) (lf 15101206733) (lf 15101206733)) (node (lf 7986815033) (lf 9002947947960004640806) (lf 7986815033) (lf 7986815033))) (node (node (lf 1288081172555022350) (lf 6420151563962208682000) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 106115288703145) (lf 9298023803242437673012) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056413) (lf 1153052355618258952) (lf 2056413) (lf 2056413)) (lf 3424537)))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 1106053) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 7379472327789397770256) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564851) (lf 7896107283534492270646) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 17181016076) (lf 15101305037) (lf 15101305037))) (node (node (lf 79791760605864921497911300) (lf 3195235) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521160329) (lf 7379508360984463310872) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728707) (lf 16845471756) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 127553416003606) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956871) (lf 10200834072) (lf 9731956871) (lf 9731956871)) (node (lf 95669055717520) (lf 117658348077086) (lf 95669055717520) (lf 95669055717520)) (node (lf 114912724082885) (lf 1130531060825522212) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960495) (lf 17181573200) (lf 7449960495) (lf 7449960495))) (node (node (lf 87421443301523) (lf 864791194952532022) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015777091735) (lf 109962706092076) (lf 105015777091735) (lf 105015777091735)) (node (lf 2007261) (lf 90169080578056) (lf 2007261) (lf 2007261)) (node (lf 210014640652382) (lf 1153056756886061112) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 7379517363785671557136) (lf 1368103) (lf 1368103)) (node (lf 8389107765) (lf 117660629778496) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 91268994875406) (lf 14967038111) (lf 14967038111))) (node (node (lf 7379454317793767399558) (lf 3482023) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59927477723173) (lf 7896107267041817853976) (lf 59927477723173) (lf 59927477723173)) (node (lf 127008023060679) (lf 10403086356) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 1153049058022850582) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361882121) (lf 1134993975838007326) (lf 44531361882121) (lf 44531361882121)) (node (lf 1482805) (lf 7379517376979811090472) (lf 1482805) (lf 1482805)) (node (lf 14027415751) (lf 1130517868027969592) (lf 14027415751) (lf 14027415751)) (node (lf 8389566517) (lf 7305658340891777351716) (lf 8389566517) (lf 8389566517))) (node (node (lf 7896026205551489900678) (lf 13087801408) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1515577) (lf 7896026214343152943150) (lf 1515577) (lf 1515577)) (node (lf 14430134471) (lf 7305658325498614562824) (lf 14430134471) (lf 14430134471)) (node (lf 3227907) (lf 9002947965552190685254) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 6420178589958019465240) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4228309023) (lf 9298167937122211463254) (lf 4228309023) (lf 4228309023)) (node (lf 876645) (lf 1153035863346249742) (lf 876645) (lf 876645))) (node (node (lf 5167521805) (lf 3408255) (lf 5167521805) (lf 5167521805)) (node (lf 15906218125) (lf 6715389548831227346974) (lf 15906218125) (lf 15906218125)) (node (lf 13490512069) (lf 1130531059885998102) (lf 13490512069) (lf 13490512069)) (node (lf 128108474212521) (lf 127554489745446) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10134659219) (lf 878300894926897196) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 8265105207707556298792) (lf 134702322573477) (lf 134702322573477)) (node (lf 1071978771065127054) (lf 1130533262130511942) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7986798679) (lf 1153049058962374692) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393365) (lf 14362894422) (lf 12416393365) (lf 12416393365)) (node (lf 3825639449) (lf 117659421818926) (lf 3825639449) (lf 3825639449)) (node (lf 14430052505) (lf 7674737322161552801800) (lf 14430052505) (lf 14430052505)) (lf 3211535))) (node (node (node (lf 10134560903) (lf 3244369) (lf 10134560903) (lf 10134560903)) (node (lf 92919941079177) (lf 6715389545532692463640) (lf 92919941079177) (lf 92919941079177)) (node (lf 175926223028280) (lf 1130504670667014152) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990851) (lf 8560117993903508357140) (lf 1990851) (lf 1990851))) (node (node (lf 918828891447050372) (lf 13087408144) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040583343) (lf 98966650126366) (lf 16040583343) (lf 16040583343)) (node (lf 128107132035209) (lf 16846225512) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792429613) (lf 129755526299716) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12147925125) (lf 864786796906020910) (lf 12147925125) (lf 12147925125)) (node (lf 31339772698647) (lf 98967589650476) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206673) (lf 1130534364192292972) (lf 15101206673) (lf 15101206673)) (node (lf 2072827) (lf 1153049059096592422) (lf 2072827) (lf 2072827))) (node (node (lf 999886538786652302) (lf 7526956208386795044880) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 7084382990303170461848) (lf 109963242962996) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 2056415) (lf 81373255860236) (lf 2056415) (lf 2056415)) (lf 3473693)))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 6715398548333900709904) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1466539) (lf 112162400469046) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 8560027917512914272268) (lf 16980353229) (lf 16980353229))) (node (node (lf 84122371432583) (lf 3178857) (lf 84122371432583) (lf 84122371432583)) (node (lf 3020251147) (lf 98966247473176) (lf 3020251147) (lf 3020251147)) (node (lf 97926681079912863791333380) (lf 882790748511567884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 17181098006) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911371) (lf 774708756708950046) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466419) (lf 138549069316126) (lf 1466419) (lf 1466419)) (node (lf 121510062301381) (lf 828753601303609382) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 17181769832) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615582834823) (lf 12215148598) (lf 100615582834823) (lf 100615582834823)) (node (lf 100617327796375) (lf 112161729380396) (lf 100617327796375) (lf 100617327796375)) (node (lf 2007189) (lf 108860778528776) (lf 2007189) (lf 2007189)) (node (lf 1720439936224313406) (lf 1153030369411907652) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 1409392645) (lf 3440955) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 7379562399781945344016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559221) (lf 7896125307828606435400) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 127552879132686) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 5033287691) (lf 3449251) (lf 5033287691) (lf 5033287691)) (node (lf 11068532857727317475340) (lf 112160387203096) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8486466154191170060422) (lf 1130504671472320532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 107763145932836) (lf 15638257831) (lf 15638257831))) (node (node (lf 79724190736521) (lf 819747502097350696) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412517) (lf 100066832859176) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027382927) (lf 1130537659237564472) (lf 14027382927) (lf 14027382927)) (node (lf 16980549875) (lf 7305739405685070168100) (lf 16980549875) (lf 16980549875))) (node (node (lf 31337759301653) (lf 13422362659) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655861) (lf 7379562416274619760686) (lf 3825655861) (lf 3825655861)) (node (lf 14967038103) (lf 1153012773199069192) (lf 14967038103) (lf 14967038103)) (node (lf 3449251) (lf 1153055658313941062) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 7526983234382605828120) (lf 22542605918217) (lf 22542605918217)) (node (lf 516127) (lf 1130480481410842632) (lf 516127) (lf 516127)) (node (lf 1892581) (lf 101165002326036) (lf 1892581) (lf 1892581))) (node (node (lf 5167751181) (lf 3539327) (lf 5167751181) (lf 5167751181)) (node (lf 1433647) (lf 8264916051025648255006) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 16845668388) (lf 114912455614601) (lf 114912455614601)) (node (lf 1049465172316979368) (lf 107764488110136) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7748434236364146507923) (lf 918841537910636588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 138549740404776) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535388905489) (lf 140754334302278) (lf 44535388905489) (lf 44535388905489)) (node (lf 135805928259798) (lf 8560118003799113007142) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1269907) (lf 15033172035) (lf 1269907) (lf 1269907)) (node (lf 3825541145) (lf 7084369478396991160372) (lf 3825541145) (lf 3825541145)) (node (lf 123159665246360) (lf 8560226073697495678984) (lf 123159665246360) (lf 123159665246360)) (lf 3457297))) (node (node (node (lf 11208351879) (lf 3359067) (lf 11208351879) (lf 11208351879)) (node (lf 15637749927) (lf 94568200896536) (lf 15637749927) (lf 15637749927)) (node (lf 12953559225) (lf 1130517864806744072) (lf 12953559225) (lf 12953559225)) (node (lf 7315726437) (lf 8560181044298291658772) (lf 7315726437) (lf 7315726437))) (node (node (lf 17043571204103) (lf 878296495538143256) (lf 17043571204103) (lf 17043571204103)) (node (lf 11745468585) (lf 8264961087021922041886) (lf 11745468585) (lf 11745468585)) (node (lf 1679563) (lf 16846274670) (lf 1679563) (lf 1679563)) (node (lf 139104127639725) (lf 17181474884) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47830433718291) (lf 11677319203) (lf 47830433718291) (lf 47830433718291)) (node (lf 65424633258023) (lf 7896026213243641315372) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728595) (lf 1130538762775740532) (lf 1728595) (lf 1728595)) (node (lf 1711436585662906428) (lf 8707746009480191049784) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1335331) (lf 6641539514444890226704) (lf 1335331) (lf 1335331)) (node (lf 864792845361676440) (lf 112162266251316) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1728667) (lf 8707538819708075819020) (lf 1728667) (lf 1728667)) (lf 3408159)))) (node (node (node (node (lf 1597575) (lf 3391789) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 95667175669776) (lf 125906229469349) (lf 125906229469349)) (node (lf 2056347) (lf 9298167919530025418806) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 9002947933666353479692) (lf 6510338079) (lf 6510338079))) (node (node (lf 92919001391241) (lf 3244397) (lf 92919001391241) (lf 92919001391241)) (node (lf 11611234443) (lf 8264961083723387158552) (lf 11611234443) (lf 11611234443)) (node (lf 112713432342661) (lf 1130533258238197772) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449944167) (lf 8560027923010472411158) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671480967) (lf 900806791725080606) (lf 10671480967) (lf 10671480967)) (node (lf 7717969971) (lf 94569274638376) (lf 7717969971) (lf 7717969971)) (node (lf 130306960629957) (lf 1044926383417786406) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577896691) (lf 134156391448686) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488007) (lf 900825489529700416) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505322663) (lf 9298167914032467279916) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269451923604) (lf 130851011411976) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 141304157438144) (lf 1153035866970128452) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 7527172381168909221904) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16980091061) (lf 123158724870216) (lf 16980091061) (lf 16980091061)) (node (lf 193520556802128) (lf 6125057700878335901710) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 11611234445) (lf 123155503644696) (lf 11611234445) (lf 11611234445)) (node (lf 40136939708425) (lf 1130537656821645332) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 129753378816036) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731940489) (lf 963862690173468712) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864341) (lf 8265006128515753967656) (lf 64325255864341) (lf 64325255864341)) (node (lf 13624729743) (lf 936856485035114564) (lf 13624729743) (lf 13624729743)) (node (lf 139104664461493) (lf 7305793448880598712356) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1261038683667218452) (lf 1008918477656555596) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 31339772715033) (lf 105564793733166) (lf 31339772715033) (lf 31339772715033)) (node (lf 118211661586583) (lf 9002839845076273135624) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211529) (lf 1153051260938453072) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241161) (lf 6641584554839210524696) (lf 57727112241161) (lf 57727112241161)) (node (lf 12819292335) (lf 1130485978969063432) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 129752305074196) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743109) (lf 878288798419763216) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142112669538808283150) (lf 7084333437505344225310) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14027399365) (lf 16845832248) (lf 14027399365) (lf 14027399365)) (node (lf 7315742763) (lf 129754720993336) (lf 7315742763) (lf 7315742763))) (node (node (lf 1677893637) (lf 1008900885470511148) (lf 1677893637) (lf 1677893637)) (node (lf 9002857885867424759972) (lf 7895990184446622285868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396644407632368042000) (lf 140751448268880) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 135805122822326) (lf 7674728331454972461094) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 156136825651220) (lf 16913031292) (lf 156136825651220) (lf 156136825651220)) (node (lf 101717107974297) (lf 7527136372163099492404) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558297154291384394) (lf 8707908112678497615880) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3211543))) (node (node (node (lf 13356032135) (lf 3375457) (lf 13356032135) (lf 13356032135)) (node (lf 12416524453) (lf 7084333434206809341976) (lf 12416524453) (lf 12416524453)) (node (lf 1597507) (lf 1130534357481406472) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 9003056024455457079316) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961376916589078724614) (lf 819744752580083736) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11745435793) (lf 105563719991326) (lf 11745435793) (lf 11745435793)) (node (lf 1663115) (lf 16846340214) (lf 1663115) (lf 1663115)) (node (lf 139104127393965) (lf 134153707094086) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832447000599) (lf 864790095440904244) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855654) (lf 7379562415175108132908) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309215443) (lf 8707493781512778776584) (lf 16309215443) (lf 16309215443)) (node (lf 141304224653501) (lf 8707800052675719594040) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 417827) (lf 86871082516496) (lf 417827) (lf 417827)) (node (lf 516139) (lf 9298167918430513791028) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 107761535320076) (lf 1810525) (lf 1810525)) (lf 3522847))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 6641602564839673528336) (lf 1351717) (lf 1351717)) (node (lf 1548459) (lf 105565330604086) (lf 1548459) (lf 1548459)) (node (lf 761933) (lf 130851279847436) (lf 761933) (lf 761933))) (node (node (lf 40134926082057) (lf 3514795) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416524425) (lf 9297942723055982067736) (lf 12416524425) (lf 12416524425)) (node (lf 1614019) (lf 698136016963354636) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 101165136543766) (lf 15906709733) (lf 15906709733))) (node (node (lf 87420906365067) (lf 918823944382414872) (lf 87420906365067) (lf 87420906365067)) (node (lf 12953395345) (lf 7896125284738862252062) (lf 12953395345) (lf 12953395345)) (node (lf 59928820162573) (lf 828752501791981604) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 130855843250256) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 84023517546408279848181778) (lf 1008913530995081268) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 101717107957911) (lf 9298023798844391161900) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443400389) (lf 6124994647185017716744) (lf 16443400389) (lf 16443400389)) (node (lf 9445872513900345000124) (lf 1153051259327840312) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597587) (lf 3391797) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 7527082309176361648144) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8389140541) (lf 8265060184905422045248) (lf 8389140541) (lf 8389140541)) (node (lf 1843423) (lf 8559964868217642598414) (lf 1843423) (lf 1843423))) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 24741897609229) (lf 8265006119719660945432) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217821732469624815622) (lf 936833944174329870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 7674728322658879438870) (lf 7449927719) (lf 7449927719))) (node (node (lf 9346855575561) (lf 10603487262) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388627) (lf 7896017203845363302440) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 140754334040102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852679221) (lf 17181884534) (lf 7852679221) (lf 7852679221))) (node (node (lf 7895918115861830975622) (lf 12885426211) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076626847213796245654) (lf 8264952088618760306734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672326) (lf 8560027915313891016712) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3187075) (lf 1153056757691367492) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 13221568645) (lf 13221568645)) (node (lf 6715398561535624495238) (lf 117657408552976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362592287) (lf 123158993305676) (lf 4362592287) (lf 4362592287)) (node (lf 17248821457) (lf 9002749776382260445198) (lf 17248821457) (lf 17248821457))) (node (node (lf 3020005387) (lf 3539325) (lf 3020005387) (lf 3020005387)) (node (lf 15906218149) (lf 8264898036627138740254) (lf 15906218149) (lf 15906218149)) (node (lf 44535120437257) (lf 1130504671606538262) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274537) (lf 101166210285606) (lf 7047274537) (lf 7047274537))) (node (node (lf 1204243) (lf 1134999476013858856) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 9298059825442386935848) (lf 101716973740197) (lf 101716973740197)) (node (lf 999913480043151502) (lf 1130538759554515012) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 974903) (lf 9076689887159191650340) (lf 974903) (lf 974903))) (node (node (lf 10268893321) (lf 1008923977362178134) (lf 10268893321) (lf 10268893321)) (node (lf 4362543157) (lf 8265060175009817395246) (lf 4362543157) (lf 4362543157)) (node (lf 1761433) (lf 9002893888271801679880) (lf 1761433) (lf 1761433)) (lf 3244301))) (node (node (node (lf 4764917767) (lf 3457357) (lf 4764917767) (lf 4764917767)) (node (lf 10920724715757726105608) (lf 92369177608216) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1441187619047702584) (lf 747682759421771784) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 7305649324896429572116) (lf 1990891) (lf 1990891))) (node (node (lf 918813498284261508) (lf 1008913528579162128) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11745419407) (lf 7084360459103108497438) (lf 11745419407) (lf 11745419407)) (node (lf 128106595131529) (lf 13959913552) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 108864805060676) (lf 16040943819) (lf 16040943819))) (node (node (lf 12147925139) (lf 1135001675037114412) (lf 12147925139) (lf 12147925139)) (node (lf 1499191) (lf 7527082324569524437036) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 1130538761970434152) (lf 14027432081) (lf 14027432081)) (node (lf 7852597305) (lf 9076734924254977064998) (lf 7852597305) (lf 7852597305))) (node (node (lf 1288081174635470870) (lf 6641512492847125954576) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 106115288703129) (lf 7527172400960118521908) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810587) (lf 1153055654153191432) (lf 1810587) (lf 1810587)) (lf 3375389)))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 1138821) (lf 1138821)) (node (lf 88255274414894044227608610) (lf 94567664025616) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564843) (lf 109963377180726) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 6125057699778824273932) (lf 16980386013) (lf 16980386013))) (node (node (lf 79791760605869319544422404) (lf 3228003) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8560118005452542083208) (lf 7527082313574408159256) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1613893) (lf 738675560435449868) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 129752439291926) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938927759) (lf 13087473688) (lf 96217938927759) (lf 96217938927759)) (node (lf 105564794618000) (lf 9298122870339612098590) (lf 105564794618000) (lf 105564794618000)) (node (lf 114912724082829) (lf 1130533259848810532) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 129757942218856) (lf 7449927727) (lf 7449927727))) (node (node (lf 87421443301511) (lf 963870386754863158) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802505339063) (lf 9298059827641410191404) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810581) (lf 91268592222216) (lf 1810581) (lf 1810581)) (node (lf 210014640652350) (lf 7674737355146901635140) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1409359877) (lf 3277113) (lf 1409359877) (lf 1409359877)) (node (lf 30239724216359) (lf 7527091316375616405520) (lf 30239724216359) (lf 30239724216359)) (node (lf 499757) (lf 123158187999296) (lf 499757) (lf 499757)) (node (lf 1826975) (lf 101164599672846) (lf 1826975) (lf 1826975))) (node (node (lf 7379454317793767399556) (lf 3277173) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926403915789) (lf 109961363914776) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503909063) (lf 16845537300) (lf 15503909063) (lf 15503909063)) (node (lf 16040927463) (lf 1153051257046138902) (lf 16040927463) (lf 16040927463))) (node (node (lf 1224988445433233416) (lf 774711505823563816) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339638579237) (lf 7527091329569755938856) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027415695) (lf 1044936279022436408) (lf 14027415695) (lf 14027415695)) (node (lf 7852564533) (lf 8560036937906308562980) (lf 7852564533) (lf 7852564533))) (node (node (lf 7896026205551422750854) (lf 1135014321366990912) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 8264961095818015064110) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134423) (lf 7674593206973476683784) (lf 14430134423) (lf 14430134423)) (node (lf 3260675) (lf 9076734941847163109446) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 6641539518842936737816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 516151) (lf 138552827412566) (lf 516151) (lf 516151)) (node (lf 827427) (lf 8559964871516177481748) (lf 827427) (lf 827427))) (node (node (lf 42334217707533) (lf 3441023) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304812884133) (lf 7084324430306089467934) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147973) (lf 1130537656955863062) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108541542600) (lf 130853024677926) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12013707411) (lf 864785690750451747) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 117659019165736) (lf 103916265447589) (lf 103916265447589)) (node (lf 1071978770662473870) (lf 1130534361642156102) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7986667575) (lf 1153051257985663012) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393353) (lf 1135024764781297750) (lf 12416393353) (lf 12416393353)) (node (lf 35737953443865) (lf 123156980039726) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843401) (lf 8560181037701221892104) (lf 1843401) (lf 1843401)) (lf 3244303))) (node (node (node (lf 11208302727) (lf 3408215) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402149) (lf 7084324427007554584600) (lf 128104447402149) (lf 128104447402149)) (node (lf 175926223011896) (lf 1130511267736879112) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990819) (lf 7305793440084505690132) (lf 1990819) (lf 1990819))) (node (node (lf 918828891648401540) (lf 1135014318145765392) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040452239) (lf 7084369466302363254814) (lf 16040452239) (lf 16040452239)) (node (lf 15638012041) (lf 15838961772) (lf 15638012041) (lf 15638012041)) (node (lf 68726792233005) (lf 130855037943876) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 810731505810817156) (lf 918829992434565166) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424767508519) (lf 9297969755648862617644) (lf 65424767508519) (lf 65424767508519)) (node (lf 114912724066449) (lf 1130537662727225452) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056435) (lf 1153051258119880742) (lf 2056435) (lf 2056435))) (node (node (lf 999903581552459926) (lf 83572547584016) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864792845495992488) (lf 9298059832039456702516) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1826971) (lf 6051198665889813790732) (lf 1826971) (lf 1826971)) (lf 3490077)))) (node (node (node (node (lf 1138823) (lf 3457321) (lf 1138823) (lf 1138823)) (node (lf 99517413531813) (lf 7084333429808762830864) (lf 99517413531813) (lf 99517413531813)) (node (lf 1466523) (lf 8265105215404137693238) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 7231952416195958210572) (lf 1826911) (lf 1826911))) (node (node (lf 92918464454791) (lf 3211625) (lf 92918464454791) (lf 92918464454791)) (node (lf 7181017131) (lf 7084369463003828371480) (lf 7181017131) (lf 7181017131)) (node (lf 11953940559313576148996) (lf 1130512367516958732) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547813) (lf 6125057705276382412822) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671480971) (lf 783715955963707422) (lf 10671480971) (lf 10671480971)) (node (lf 3691421747) (lf 6715389554328785485864) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 1130504672680280102) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877742) (lf 130857722298476) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782161559) (lf 13087719478) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968418983) (lf 8265105209906579554348) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443482309) (lf 114358336749576) (lf 16443482309) (lf 16443482309)) (node (lf 141304224555201) (lf 8560226106682844512324) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2483134469) (lf 3473723) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952419553314) (lf 7527136352371890192400) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953559213) (lf 112163608428616) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818524) (lf 130851414065166) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 11068532865973856059404) (lf 9298077831044803428376) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1646665) (lf 1130512368053829652) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 108862657576996) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731956877) (lf 864783498371137576) (lf 9731956877) (lf 9731956877)) (node (lf 64324987412501) (lf 9297978760649094119464) (lf 64324987412501) (lf 64324987412501)) (node (lf 16040845521) (lf 1130538758749208632) (lf 16040845521) (lf 16040845521)) (node (lf 139104664576181) (lf 8560118002699601379364) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759301641) (lf 13423370312) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558569) (lf 7527136368864564609070) (lf 35737953558569) (lf 35737953558569)) (node (lf 16577650887) (lf 7674674271766769500168) (lf 16577650887) (lf 16577650887)) (node (lf 3514795) (lf 1153056757825585222) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241189) (lf 7895918115857467949080) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575607) (lf 698136016694919176) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 107762072190996) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017446539126980612) (lf 112163272884259) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 94568603549726) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638012103) (lf 11141341222) (lf 15638012103) (lf 15638012103)) (node (lf 128108541313192) (lf 108863999754296) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1220629) (lf 963864884028997667) (lf 1220629) (lf 1220629)) (node (lf 134702859460773) (lf 6641611587432091074604) (lf 134702859460773) (lf 134702859460773)) (node (lf 53331750395921) (lf 1130531063778312272) (lf 53331750395921) (lf 53331750395921)) (node (lf 135805928259766) (lf 8707691956389057855526) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1269899) (lf 15033983072) (lf 1269899) (lf 1269899)) (node (lf 94298575369917379513745432) (lf 8264961099116549947444) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 778333) (lf 9002947931467330224136) (lf 778333) (lf 778333)) (lf 3178773))) (node (node (node (lf 13355835527) (lf 3391835) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335497) (lf 9297933715856727310360) (lf 101716168335497) (lf 101716168335497)) (node (lf 17248559293) (lf 1044920334828765192) (lf 17248559293) (lf 17248559293)) (node (lf 7852597349) (lf 1153030366190682132) (lf 7852597349) (lf 7852597349))) (node (node (lf 25840603766799) (lf 783709901133471768) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953444525) (lf 100066161770526) (lf 12953444525) (lf 12953444525)) (node (lf 15772262603) (lf 16375832692) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 114362497499206) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 30238650343447) (lf 11678277678) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633258007) (lf 8264961094718503436332) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761491) (lf 140754334679156) (lf 1761491) (lf 1761491)) (node (lf 1711436585126035516) (lf 1153029269094957112) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 303139) (lf 6715326490739862650896) (lf 303139) (lf 303139)) (node (lf 516157) (lf 8265105214304626065460) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 90169349013516) (lf 2056395) (lf 2056395)) (lf 3440927)))) (node (node (node (node (lf 1204363) (lf 3457325) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 9297942718657935556624) (lf 99517413499013) (lf 99517413499013)) (node (lf 9224227824150015983770) (lf 7527172407557188288576) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778327) (lf 1153035863212032012) (lf 778327) (lf 778327))) (node (node (lf 110511187435657) (lf 3309933) (lf 110511187435657) (lf 110511187435657)) (node (lf 11745452171) (lf 100065759117336) (lf 11745452171) (lf 11745452171)) (node (lf 13758931077) (lf 1130538755796418572) (lf 13758931077) (lf 13758931077)) (node (lf 7047274567) (lf 8781388851895389683734) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222791) (lf 918823944785068062) (lf 11745222791) (lf 11745222791)) (node (lf 7717937171) (lf 9297933724652820332584) (lf 7717937171) (lf 7717937171)) (node (lf 121509793800333) (lf 1130531060959739942) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880275) (lf 135255903092846) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532423) (lf 918839888039215168) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968320663) (lf 138550008840236) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 135249057988616) (lf 1761367) (lf 1761367)) (node (lf 141304157438144) (lf 9076843027138708570180) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 4630814725) (lf 4630814725)) (node (lf 100617059377319) (lf 8265042144118633463824) (lf 100617059377319) (lf 100617059377319)) (node (lf 16980091053) (lf 9298167929425630068808) (lf 16980091053) (lf 16980091053)) (node (lf 15101321425) (lf 6789140487533087719438) (lf 15101321425) (lf 15101321425))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 15906218155) (lf 9298167903037351002136) (lf 15906218155) (lf 15906218155)) (node (lf 57729796874311) (lf 1130538756333289492) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 130852890460196) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697043081) (lf 1008898686447255592) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987297813) (lf 7527172394363048755240) (lf 64324987297813) (lf 64324987297813)) (node (lf 14966907023) (lf 1130517868833275972) (lf 14966907023) (lf 14966907023)) (node (lf 16980549813) (lf 9076680879959936892964) (lf 16980549813) (lf 16980549813))) (node (node (lf 1261038683667218440) (lf 1008918479804039244) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 3825655849) (lf 9298023799943902789678) (lf 3825655849) (lf 3825655849)) (node (lf 135804116066455) (lf 1153022668803866632) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227913) (lf 1153056758496673872) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543626759) (lf 3293511) (lf 1543626759) (lf 1543626759)) (node (lf 31338833158153) (lf 7084306412609045069848) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819292319) (lf 10402988040) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 130851816718356) (lf 1925351) (lf 1925351))) (node (node (lf 112709673787525) (lf 878296495001272336) (lf 112709673787525) (lf 112709673787525)) (node (lf 11142328850567594852366) (lf 7379481342685233922078) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107132035269) (lf 13154607172) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960523) (lf 130854232637496) (lf 7449960523) (lf 7449960523))) (node (node (lf 3556974613) (lf 1008900880973979692) (lf 3556974613) (lf 3556974613)) (node (lf 9002857885867424759956) (lf 95669054717996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1513254010118275088) (lf 140754334384208) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1112522164304265398) (lf 1153029267886997542) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 156136825651212) (lf 5829855753602429288464) (lf 156136825651212) (lf 156136825651212)) (node (lf 106115288719529) (lf 7896071253637961613364) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827037) (lf 9076842994153359736840) (lf 1827037) (lf 1827037)) (lf 3277079))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 11342749833) (lf 7527055291976643887128) (lf 11342749833) (lf 11342749833)) (node (lf 565315) (lf 1130537656016338952) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1153049057888632852) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961448974183116652550) (lf 864780748853870616) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12953444497) (lf 9298023791147809767454) (lf 12953444497) (lf 12953444497)) (node (lf 1679437) (lf 2097307) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 135253218738246) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 30238650327059) (lf 878307492533633076) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730989123407855638) (lf 7527136367765052981292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 5534662808028219293704) (lf 14430134419) (lf 14430134419)) (node (lf 141304224522429) (lf 9076734934150581715000) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1351843) (lf 9297870661063897497616) (lf 1351843) (lf 1351843)) (node (lf 417835) (lf 138550545711156) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 108861046964236) (lf 6510321741) (lf 6510321741)) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p30645 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x125a882c1f90d560de411d51038d6a440613a86d0a1ff07e4356823a84f31ad413c50fd86ce167c3ad50138d5a07e424090130eb2199c2cf8717094e0b5487dc85f21e208e287cc7c321ef20f443090a0a1eb073c14380ac859315dc2e042bd85920af420f50f3a05a216a878c87b10251e9e3d3884ca1df1adc80990ed8cce1c5a2dac2cd0a4203a22d7c5b50b5e17ea875d07d112943a623f8681092d001602c8189000a023a86ac37921a9439e35485a5094d0d26024801f01720d2420f50e5811e1f0643d87c0a1c7071c03680aa87531af403884b4874f0e9c20683a8a1c31a2436a506383ee418a86ac1f921a9437e0d581a90022044405350dd901e1f3e45887cea1b716e425a50d9802200340d250d7801a069a86ac6a100ca08ea453c1f9029206d41b6823b031220443efc8a70fbd0a3614684ef01590d9610d816d06c30d942028360a1a71e44868cfd303cd40ae03e902a96df189c3244b6396de2f942188b6296df109c210842316dd06b602080a5002e03a20d4c1ad003206a2867d0cf21a23aec12f8edaa1a3098c1328eb2a19f36646c882611b1943360ff804b0445432e223861d1d9143261ea83d11515431e27a85468e1305340b747058e12195c38250c58c0a033c82c86ef056e230c40fc8ad103d430e34c822a8b1316242fd50c1816e03920f8c409080618a40f850bf822e00a285ec38f0712107a85dc45d074142e60a681a6a16f195432b8716a16b17b42a3489b907a226a859c691119142c63d38894842307dc01b82af042142be05b8122a15b18ac2fd50ab816e03a23aec76d0f391d663ac86610eb93ff60e98ffd0bf542a62ef85e30a8907be31781ee90772354200884b1075429e1bf88cf105b22d4416503388c240ca1a4c34902dd422e02e908a90b30dbc11d47a78f4e216484f50a58af21c82851c01b0ce14286356909f89021292176c2ed0e2d42762408069094d426e3998805115f229c45750998642107a84bc36307e942567f387ba90032004849c8b90f7942467f38894a11f16042fd508da0fa21a2845c481094a0234844c859116e1eea843c4cb097e31c2842cd35067232f2841c6710ede1c7c2fd50818d5e1b42810c1f72042085283fc87f0c6d22ce46087690f6b1ed4459449588fe12526f8c037007e37c283ec8b710b141ee2f385f90a4941e61b78b2ca0ef07dc108507580da029a2c1c5830bf541ce0388546a0e301f42a3506f94821b24501506d88fe19e42628494a0d71f1c401506989ea1492833c2bf083d41962c385faa0c70ce433d803b0425418614d80bd0245417e39f878681df064c31681f281d703ac00780ee9fd7117c7f54ec99d9218da82ec6110936149282dc44d02ee079a826c44520991e363a2878ca0b310c43778776a0af18e4764c46b1d13221444388468f13074c0f740af8c2a1e22056c0af001a02b23d5c06d01591ea600587ab0f51143e05d850f01d138c631c8e238f261f967e8887c873f22d43f2427984020e4413c824c849f016402d805d00ae01547118e311d123b24173820120a63be412786bf1dfe1d9476b82710722091a127d0531df2080482b824f1dae0e7c3b28efea09719ec1084e23825a016402b904b1d1614d4711504b825a016c02b8055209638cc76582e70d82414c81890571e060e7c76c87651e15412e02d805700aa412c360903ca0af080482b503d891240f282bc2710722093282ac5b70969165e2c385970bf5414e10086b504ea092a81fc39f207d0bc605e82f1024541463088526a09f0c841d1504d884e11aa417c8a7105d412e29a8e2ca093121c0ff80530051411e30885fa914322dc45050458a5a14c42de85faa0871a6402984a090ab21ec42a50419172200281fc71d0eb540f62dc84d3096920262db875a8f671ecc404503b805203060eb80c0a06b0b94170841e8ffb183427a85650a491ee63fe86390f7222223f9d0350fe540e63498702a06f05440d25035919621f2819c62f03a604840f8503184021b0412747c791621f1a429c16310a61f6645387d8913b22c444e502f8eda1e22816c8b9109d40ae360824ca05322744588850a04f1fa443f481d917e2072812c8bd10fd21ce4438872a0471ed4438502190aa21ec403501f8c2a14a280ec829116a1faa80dc84f1172225a80cc72d085a1dd2464c6e10e01209646488cb1049405e35886ce8db319543ab46d78dae195436c50158f6e2312809c6b70ead40467e888baa01f2334806c8bd200710ac801500b8756105417950098406081420f480b901622dc42650078eda10fc37e878aa00b095c76150038c121cb43ba500190821fa645f87e89fff3fc42334ffd82a607ba413c8bf104d3fee245848d0bf53fe6071821f05a53fde1908ff5853610ec20f4ff38c1207727f8c8bd10813fbe10b83109fdb18243ba4feb83a606440f74fe98ffe3f9e45b880a9fcb3f3c2364fe391aa3f8623388498f722122445c7a71116194a411c8ad1045208646588209fbf05340144fdd83a607c245ec8bf11793f6e223846b1fb307a47ebc83f1fab232c3f94fd391a61fee44387fa9fa3232c4644fcf9192232c41f4fcd888a3f2e212846b0196211c0ef87b78f6e1fba3e9c0cb03be04c4237c7e9117e1f4a236c46f07ee11b27e4c603084a077231ec61d088e079a31dc63d0bae18ea7e3c4fb0a89) (ReplayFast.packedGroup 6 0x46d627c80c0a017117480551b384b63aea8d8c62f03d946be1b6836f1d4146b68168492a357141424a5139a27212528d4c6870da5469e3d2884ca34b38ac0948df6a2eb45d4008806d038e417a8d1d01b233546868cd8679007a225c8cfd02d092d467631385d4a33719e436551998d7212d28cbd1811d71465675d84c51d6945d68ba806d232a02ac0e28eb2a32b0a1c75950f1a1e243fa8c8c50520d945d6871828b22e9463e2828492a1f743ec8505175a2ea01b40e380a7231e46428c9c691094146460368273027a38ac82f8eb71d6237dc0318147029a12040fc90a10162394442d80350f51463e2df91899d761d9476151838bd217c42a351759d7201b40e39175014d460675d84bf1d6d45d60e383ad00da0a2c13982fd1c563aec758905f097e13140a68eb71d6a394425a85910d720d847608ebf067a0b6c5d451378c523f72880c0ff21ba08e287dc861102a08e2873c54921bf0ba435d824aa18b189c86350678fb2002a82fc1a70356117c825c62f1fb9404e36084b491971acc25a48bf81f21ea245cc6b7202522de34790668693075c1a4424d84e2093245ac07321bd1f4e21787d28b331adc2cc48b18d4a43ea456c4312189224e2439188912301d48c1488f80824602443c06b22e9221635791448c9f0194327487b8d0e440243bc06921cd21d6034913690db07dc825484b8eda417a3c6c61f0f19083e0fb820e842b07dc10a420d83ee0832109c1f70425124623f8490892711fc249449988fe126211ec1f9047908d60fc8234894f1204253423983f208e211bc1f9046d12a624084a88fe3212c3f8483d910e22123d8c83d0f611f0e41e87c2906b21ec41a485f90f6217a3e8c87b0fa11f2643d87c890cf22b44334817915a205a3eac8ad0fa920a645a8828906f22fc41b47af917e1eba2eec8cb0bb920ae465882a89e722c42794865916221b23e2c8b90f891e9645b87a48ca7224c32948639122194a41cc88f0ca5177643a85dc906f21dc2ee44f390c613ca41ac86509e5100641c8400906720d42004819906e10023d7c83308010a6640c829880171ebc00547ad8f5a002a3d2c7a500151ec63d8800aa31b199c380511980c64462146c1cf051943fe03490fe875312241d450c383fe430a852c76f2149084633f8210a14301a48504df1807637c2077c1d301dd02be3b680aea0c70984831503d80f640f2178c07505e105560ea81548e431dbc39042a384060a8a125c201049509261008248845707fc115422983fe08a2112c1ff0449089e0ff8226848f080412347878eda1e1a3c2c76d0f091e0e3b68782896b122425a432b840a0caa111c1ff044507b60e981ec83e7074c0f941eb83a607aa3c5c76d0f153fb62198fec8943121c25045bf8d7a16fa13cc07904f10b8e10182e2a23f01d488f503180fa40c2821c4872085401e30a9006a317018c0348e3ca313146425051878052198c12547ab84e604e43d55185831a00a28c1c273027202a28c0c28722ff04f4052517d838a0a1c3d5517b8efa1e7a8bcc06f040209cc173824aa2ef178c2a55175850e04e40525173827243d28a5c03d229545c60b7916f803e03928b6c4d9091216dc1d4516b8bbe178c2a3516988ba3fda3f7c7ef0802221c41c427780de09dc8874815907a2052894c25b2251459e05880fca2cb0e1420f516389ea149a8b0c6b70ea9424684886caa2bf011c27290e29f8f1b847e3515d8d3e42c2718c61b1c6143ae87586caa2b717c42e0515984020e4c35f8248a2af13d42a2424d8402093412583852069443e100910ea05709c48155155a00211922ccd0ed0ea916262cc8588a2a707e416d8238892f11fc24b510788fe19e4883423b83f208ea894c1f90d4244a2171c6e505c512962408367094a43fa87dc1f922320b6c87d44a5902a20f42525151824e0232252c8610949453e34f909e8c9b1934365502b840240aa8a6c1190051452e23f8679092d21e62d388718bba21c445a8878a0570e44815510f8d7e443a44dc7c311361b2a8a4c89b0f85436e03d90da8b0b16142fd51478a7e17ea2dfc48900f616fc25a48a780ca229a8a2c28b0da517ae14586d68a9b13d42fd45498a9217ac2a6514383c6069a3e5c8b70f95229645888a4a28313d42d7513f8396010c0554831919620c4200452b8c2214aa888c6b3222144f632f86d0871f07e41b3838f07b208f416a8308a2771c743aa512ba256446289cc64b213d44de1b690fea26b072c02180a6a1ef01a487b90fea2670804815513180d2024c87bd0f7102944be3449080a25b427c895c0ff0f9e2172889c6b10da1213e42788b900d2444a3edc8b70fb5193e327864b22530db411d512785aa1c4287cc05d21f2023a892c4f50a95024e0fc8092a2471b6c379438f87120e3c15e50af8b3e1d620f7c1ef215d44860a48188a1b71acc24484d721b5447e1739052a23b198c3328028a1cf12041bc90e721fe43c6878885ea237147c28985faa2231a2c888505589121ac426b9054a2331a9484f42e385c60afc05e82a2873b0e5c1ce841e911b22e44468652a0cf1bfc381878120cd445e100824ca22b1acc267868b0da9444e42d90a090b307e402d80938d562162048c6e10e05000604880010125444626786cea21f0e4c126510d8d5a422a885c47f220d44263f487f4a127424c42751078066)) (q (ReplayFast.packedGroup 6 0x7140524e45808a088a721d041076a084a720c06f04e6029271fd041042538f603884db0151384631787889c1f011c27380a89a1b00fc24b49e18d42097411c486b8c621e82434c03d092520de83484f50bbe1512326d1a30ac116162c78584830b05240da81848bd31afc81f4099813238aa05cc6e501710a8601c850505410e3e31b883710fd0a862af886b10d240b483e913884ef0c841ad41738d7e092a081c2a10ce104062f485f10a95001e08180070201026604c81730c9a0e3c2778063096e09dc76186a9213e216c8168ebb0ec23b042728eb50cf2165424b803d1ca10e3e04c817309de3acc75d87650ece3b0c1c78ec0920717bc2fc8546916343cc88c47a78cbe1bfa1c7c6bf227502e605c82a2835b116c82540fd8d5e37ba04cce2b02e613bc04c817301fa19343d38eb11d7605cc27284b71d724284430881510b61ab40318481116204940948eb51d0606b4894838f1d6522c60b984e5096e3ae4850885b205a3ad42b088b1027a37da458c173096e3ae4850885b205a018c430881509ca3ad42b086ad090222c47598903071f16546698cd51bee3b043b08ec31d8a11e41c749039d7206b681691c31ca200f483684ff0a0606b245cc50320d922c612d90f7078227823d3ceb100c612dc8508861102a073c4588eba8c9b05cc26c8eb6828f472c2af40fd813205cc25b8eb900da071c48d91a50c9a018c45c80fd1e5e1e9c70740fd82e6123c0318eb9090201b448d91a5096e07e435690a110b62174430902d0f9e205468681470cf203f40018496917322e42728f2a9173018c240806d123612dc0fc86ad2142216c42e88610f9e205468684e51c22051c8b3464d917219340e3806d03f2018426c89031e85193626c864c9c2b4284846855c835b3af416681ac9bdf1a1c368438f87e60e3c1fa4147a05a01840fc81e3034e06a485c814706ce08f407c87a91c2a384401e8dee9c2b158401a8e649c2711e418949039206384a686c06d1236385405880fd03c6069c85c81471cd200d43d847838c1e1e0a516c387035524760329128920711fc05885610072240c426491b808245fa481c7cb0f4a03f40a3914291633acc8948e8281330a2c04c464d89ca3cf204cc17304a212dc14380990c9a3cbc79b91c709b23d0a326c099050e09440b984b70c9a38f471f836d21ee1364721464d813205cc32688b10d3e22e626c8f2c91631394795867900be094425b84d91e5a21de875909e8c9b0a1c12884b709ca193426c8f3510ee43dc79c83670eb11936350805f04a212dc89488131fce217c44a90a109b2466c79e409982e6094425b80991c7a391435084d91c86462c8588902814741f48504099850e09440b984b701323a7474b8e9900c21a8426c8e9b21ee19341b388b9235d026614381730132028c12884b71236390448e8d0d1a163d0c7978f3700c64284458919521ee21847a4836706de20540d581a91e9608e40a986b7145924761288e471e5a3cac031869f123a427a723c251232a391c79a8f331ccf428448ed07d1239391e03082511cce06ac1b3823b1026391c42f90a10ece16547a24e6780c209440a68e470476024c1b38e67214241f444a919b0eb23cfa733c7591e8d391e4068813205a217c8508f3d2296399a720c4e502e528b616a916b0c5e17ec373871693671834291491d912a466a48dc4d902e5240e365919b0cee39042c88e4682e705cc03789032026439a481c27302e51f360b381548ac300e48c841738bd605ca0bad01b092105ce7158eb9145a46040b98175015a049475b8eb1214221742ea88650c6215820bac173230245d414382511d063adc75891c71d6505ce8c08a2d22ea3ae403891991d3e02b405581250056011c020804323623a0c02f87cd02e62c0448e8175123602c46fb417380be3aec758817302f237dc75a81f9136602c48d347cd80be240c7588df71d7e470c05882db0f9a03fa74fc28707524622326ce9d1d2e3a7c03082db0472203c7f388a5112a193438847ad8f5a03fa8c0d1970dae46028e9c04723671a2c2505197851646028cac6a10d5a3d0a8c0ceb9230201c44659199096a195475c9195145a011c25084f5233a152a51ec6b10da928b68cb8a3d145a45d42f58041236604f48e8c06f04e602a28d9c1cf2365473e22d81eaa1d300f487451c988be07aa8e3c36d21ed465e03883a91196073c8c4d1891d6502ee05d80e6947b3ae451e91cf23a23ae2750ca310306291a51ecea10d1628f48db4ea1a32e28f603888cb238d28b66fb8eb922ea47240e791d3234a28b475a8ea10a0a3ae40e591a50a9245ac8c186af20d228f404e90e10b393a866fb8eb9239246948ba81cf23a628b475a85051d41469e8d391909d433ae48d2854922d641a451e809d012a3acc75d8b3f21be096c7584a2d80e20ea44659013074e3a847598ebb145a3ac248dc0fd12361eb28e9d1cf23a33adc25c8eb4a39f01c446591948f5b1f3c3d647a78072464434f87a6a39b09cc03790dea39721944284a2d86da096c596809d14593a8674e8e990eca3a828e4d1c70d1646f48db51c7839e164475d8eb30ece3b028e2c62903d9470e03081f91ca237dc7418149006a46fe05887a8a3673ac475991bf236643dc75b51c18d22458a8dfc36d1d0546f603888caa3771abc2a451b98d5e1b3a8dbc8850a91) (ReplayFast.packedGroup 6 0x4ae2962c25501194b0e35384c504ae1932960c071008e3254268865d09414afe16d86a722014af631181e8a57719d412e86caa57317e42f78c870a89464621286032195329e30484330eed32667eb8468990f01f481f4c73899619ec131919098af207c4224c5398ae314c093812918e5314e629812b1931315e62b8c87025a329a95bc623243a3f4c82d46a589821a92833d06702c54a8e32d865d00511386348804709c24a8a95ac4eb01594a6694c8cdea5671a7c031912ca56312242a24c9583aa075c24380470051323e0ea81d7191e412464a52af8bf217bc956c0fd0a8947de31191f6992b00b40198c94a557337c25e8ce2a5531a1c381865f0d9d41ae83580d6991f00c40168c8ea50b013c942512d816244b2953c7bd01110246348851701214a9634884dd2547145c250511d83aa075c88e52a1811a46b43de529fa1fe204c42f84a8a53b0dbc590529b8b220d8a94ccce3097633aa94bc5090992125294ac495212602321fcc61d07f144862cf836700b206cc89052938d6a092a948c5b707494a3e244854ea51b111c2344d3d9a7a141c2818c949a7b32642848d3c83cb05e40f2484b8c2610f44254e998d8201f474c528b86a60892944c0d503bd1b9e3b886e70bf54a1e30191f4833f066c0cf8028a50b0d649315283890e122c29152818e6e1cf4338527f8c3648b43f28636a4fb0204099527b88be18b40d08788a4f3117c0c881eaa4ef18b40c981eca4eb18b40c98788a4e7117c0ce81eaa4e3180c7d45065a0ca148a937c6031f52409c31b526d8c063ea4813863887f307a415cc7f30c6d0ad615c83f9056949ae7e88fd508aa493c0f4870b01e2153a8adc62b22b6153a7d4c42f0196077a7cbc4f50a5137567cb8dd5097a3ea2934c84108cd499e211923ea4cb159c83452638d2e08aa8fec077096941662ff91fd20b149867e78790a1db183c876525f8d7e092292ec6012031496e21c87971b11496621c902ea4af10d41f3847aa4ab01d4123525381aa0ada928c5bf20260e8a927c4550c461e4a27ec4fd018149363498226a40f055c90350ed8f2e40ba330c66121d920ee3a3831710761e42901c60f0f2e480a925c745249322cc7f652478b8630e27e2c72d1f89491603c8246a4871a4c1125241844a1a5c349878aa47f0a4c15b523d8c0a416291dc4f50a4548e63128648a44b13f49125237848642ea909c61f242548d63918feca4671d14918c4490f2148be7e8922d8c36479a915c1390181489e06e9226a453085c1ad522781b200a2912c1090181488e190835ea4433ffc3ba521f8e8605c41d3424184820e8290ec62323cd486e23392199fe21dda907c317085a483a90bc82d0fed485635d8248a4271d143c8521191764062907c345105223043ba520d886618243748776a417085c1ae5209895e19c2903c72306bd481618b8747045e0df441688cf23cd30363a38c0ca40715b45b7520182d60d7a333c6590ccd47fe313856d0c1619228fec8c523f720f431951f98c523faa56fc45308aa2b7a8f1c46123c547de22a87911fa607a28fac15f03b947ce46691f1917a40628f7d0110ee947b63b491eb8f6a233a8f4c74f0f21479e22787470f21479618b8830a3c7043c89b51e18d6a0922439c87311a5219e34b82248a17230c433850aa3bf1fa43f151dd8d1e1d04333c6670dfd476e0278222a3b305c43a183a49d471a341124dad844a088c32a800d0495362622b83e108f5361e7518d8900d2019c6c34d899d4636b40328d889d47016402d805d1d45475e34691bd808a089a400c4db237900060dc8f3f100200027efc0731fbd47563568238a39719ec01887bd0f7641047f3886d0426278421482931031471e3168788a387023c127800090331a8402d89e104760c5c22582df10462062840c125211522fe34690808fb7013428f84a08ca3012c11341858f761f6c7f387bd03f23cf41b681490ca208d445f8184a35f11cc20f517f809e45fa686c6851a1946ae3168fdca34f00341144e998d32014c74c51a5849645a488b51a3809e1a5c1ac8228a32f00cc0475151805a015c8a8519584fa0d4c1145191805a1a74096889b0119462e29885faa313162c29685ad8b6216b42fd4e9d9d3a084a8c0c2db13c1451e0d9808e8a73162c2c0852f0a7217ea43bc69d10ed137e34584df112701344494e9b84de3a6a29ec53d228d45fe141868d06a208a28a5c33b229545d634486cea2cf1a1424a514b8d06084a89cc68523551a963529138a287137c3695139805a04b4845512986420e9287bc6a704711f660b187d910211b5634584e30da92cb61b68b2ca1e701f412650eb8d4e016c09582db011a425684a8238a11b423404750e789d21b5a858c6b309ae1b52856c0b105b603fa846d19f0f79422683a824d0caa08a41138347057640d420f838b048d41d6161834f044540fe360824a9e970aec20f4f4980ae4464844808a9e8f01bc0554f45838e41d27a1c49520361b2a79fc03d0672084a79ec06506da08ea79cc69704513cd6190845d07493cce32a82269e5b1acc36a41c580da07140554f2b850a01140378e9a9d831a341134ebd8aee42b275bc8570f66084a75ac03f0d0a467a74fc0a30ffd3a7640287d902c53a6e35a868d1d33445c125822922d2089a74bc69904513a0e34c82269ccb0b141134e4780da))) (q (q (ReplayFast.packedGroup 6 0x21ea8eac06923a94a2e34b928a8bd316ec2f4507584fa41d2974c45b226d475e31792e89d07014c74150ed887243b2142c28523ad404e03e9012a187014c86152fb88b649d2944c60725114be6303846920024a2297bc603085618dc8139286a5eb11543c85207886618243f488bd03ba481c7f652f3887a05ac39f835ea5e308fc85d51e98c3e47a2977c61f08921d1493092dea5db13d42b2854aa5d7188c7ea8fd103ce0dc43c845118c0e1442974c461024207ca973c61b0c6d47068e08524a5cb1864971c6030c6d4b7e1e9846ca39306848e45067816200d483352dd8c4205e40f352cb8222051295cc62f256b04447ee52af8c6e4ab63f28790a547064422f83a0a3a718240ef49e189ea159429340af8dfa02ba28ec7b903d1144606681de8803110c149846508020da61b482dc87f7011413f92da8707144428e85fa87030e0c1fd83809003016c4f0454d900218ac26d91d30c2215dc2a652a18c224a0627a8ebca3bb01b40a681c30355467e3238798a25b322c0938ca2a23b0cfc109510f80d221da87dccef058e1a4c20484171a060d7c11250e584fa0d7a851c03f233d424684882389e7f01a479f509780664a82137c26f05a141c600e90a2a093158c37f503f9a5e06e487288069e7f1ab487d40018d0a0002697c6851e7d347633c849485a3012c1684d158ef2341e23c879a9a07013c96d4c6b80a64b6a633c91b19dd318e95c807518c517d603a85f498c704ec2fa491b805609442fc85e71a0e345448d869325b60b1c02580530a4a40fc63392b918c5319e88e8c7718ce096c6354c638bf2341c48d825125b600342f792ca92373454683802b04a217e42f78c632572246c63590971a0631da48dcd0704a200ac68a8c63257217e42f7891b1a06347248dcd0704a200ac68a8c63257217e42f7891b1a0721ec26b854698c7340c6318c6704a631aa68acd07005609442fc85ef1a2a412469786872259412612885f90812179c34992db058e012c94580530a4a384c3c387049a5f09442fc85ef1a164ae496585ef0bf241c46854d1584a2341c8879049059a094468a800d25b6341c0158d2f1a1541261288d15001a4b6c683802b0bde41248ee8d0b00fa01d486351dd84a2341c887c68721624aba824c2511a2a003496d8d070056075c0768d2f1a161a1c81f4d2f80ea051268acd07005609440ea84090bce075c68a910f25b60b1c0259049251634bc382878708f244f61858113028940fe89e903ea21f345468382510bf217bc887912da1624ab2887c2510056342c86f8d070bde17e495c854a9a2b00ac34386931a29342e685912d18ed34be2fc85e701be149268acd2f18bd341e8ee856b1a2a4a041288d070d260b1c873825119d609741328cd719b6443c9458cfb0ec233da683d2811a5e4a041288d069a2b4a04128800d25b63452683d2cf1a0d4a060158c5ea3bb00ac62f825123ba0b1c189928108f233fa940c25121ce46a666d826519d5447688e91a8a3bb094468acd2f259e13a4683c87b1a07341c12f82591a05341e68a82551a0d34be669826319d5347669782631a0d246e132891a9a17477468e82551a15477612e82631a0546a6697825d1a2944b6633825718c5447613282591a39425e130826518c5246e63b825f1a1521ee35a91a88beb075c0e982e702450b4634982d1044d00ae2fa802b19ae12b635a887a805700ac66d825104a612b237bc6f704c2096c68146f79a0e095c68a45f58056094466d8ceb04c212b2015c1cf005512b62568cd280570944256802b03aa074c660806d034a0e44669821525c112b602292da842b13bc36b402b84a2246c0158047008a010402184ad0cae197c2fa82a50dee1bd46458cd319be1a1488e8ce70a0a425c10a880710aa459c2b084b70da633aa84bccad065a0cfc8ee8cf68beb246c0208043008e094488e85f90bce149438285f519fe1de42ce44ad9236094425685f9008e179c0208043223a14940228409082e425c973511d82864ad284bc4790e0a0fd43bc8362a07f1a1c3814f2d8d0e3cb2256c91b001a01141289097095a40fc17b824b04a202b466984ef25c140fe05684b7001a010418882d51916136427784eb19c633ac9648ce700ce1a7c6518129225912b684b891b008a003488e8251015a075c0e982f702464a0426a84db207e12b4974528183a6075c0918251015a13ac481511d8caa0944056891b0082011c88e86ff09d641ea88ec91b008601141288409082e0fd439f8362a12f246c0208043008a011c12885f90bce050c1828525223a195437f90970ef2212c1fa50978812105c84b511d9236010c02282510812105c88e868f212d447620484170dfe425c009801525020fd248dc2510bf2179c96e92df25c602ac48d80a5223a4b94272852525461c0c17c86d104a2447412592e119a54a8e0ea81d725454ba69708098a5cf10242f387050e061a3c3c352e583aa075c334866b00514b8e038888725ba240a970ccd704ae33aa96fc25125b54b760a1825125694b6e163924ca32b1a5c8ca4e9d8d060cfc74e52d98d1a0a0436952d7910a153a513ca0701aa289a96acfe920ed4b4e25e909ea5a3012407252cf8512439a966c13f008202a2965d0df0a954b262fc85ef03ae074c09182ef0a894b1e2fc85e703ae03ac072804d0a454ae6173807521be) (ReplayFast.packedGroup 6 0x3dc04083d51c5e364403593c3014940de09283bf27423b1c1178a83010205dc6c88e8700da40dc9c853c78d621d5a9e2c06b01524f0e0078122a7434e8457150d9983604949e18a8315c602041de81771d0e364486c806d01494f0e9de8ec7077a2af29e0d1d308de04ba9dfc2551d654ef61178c1aa1a3188422a91e9030643429ddd3b90576107c630825919b14ee69dc825f04b23ac29dccd8f04a636329dbd3b704b609646cc53b79d9a09946c753b588a6484a3adc6b10eb6196436853b38696107a9d7c82b0fcd389e9d7843b1c4b1e6423d4d7f9afe38941328e26a74308bc9d05391887601b49c880a4a76306449d592a2a75f4e9c8ec537b8c5e1e249bd8fdca75b098475853ab874a1afc125807503d54ea621d8e412723087c9c853a794b20c0461745f58bea328a9d2c7471e4d4e8e38b8f208f2b1d0c3ca506199b638bc20f807320c14e861df8ec6a73f116c21d847a848306741204a5988c629629cec7fb11a648729cdc17706fd4e660b88788a62b485498a53978c46416a9cac6050a0e1dda9c9c07922b54c5681892550a913fbe6d482571bc1296609280ef0f3e33fc6808fef22d20c441ed939301de340467f91690892109c235883f1faa3f4498a8a589fdf03bc3cf8fef05ea4e341f98ee49fdf11249c388410f3e314409280ef0622085c7628251117a0a9419692351e4a1a0c1079041112e3fbc144828704e23c546d08ed30d422af404186ca9fdf109c7f74a5995064c949098a5924f62ae29c9d315157d4e46021835aa71f4e240d5538da71a0f3c1dc8b32a71b2a741db8a64a7171e8c7725389864605341ad5387884a11aa9c2c4270ee91d763ae8d00a70709a41795381824a0c4a077d37501dd4dfe2068323217e3f729bec6130f1544268849324a6b31e847725347884a4d1a3c7d3590f1d4cb603f932c81df03bc628537b831a42fa933c46d08d60eec2118b7698af315c9335379a68214429bbc3dd06424bca9bac7a110954dce10d835aa6df086c1b053699dba3acc1578dfaa5d7184c21e92eaa3c310ec8f0536585220b728f0c2d30ef20d8271ace3523c238b29b0c73f200d4d760b4835aa663109428852eb8e7e1e2a077c0ef07ba4bac99883ad084e1124234883f1fa2484c2e38c16a6630eb4213844908d220fc7e8921d265f40cc58852eb81de0fa48ecc125062140ee0e48788908b0a7c20f48178956152236ec54922660bca077c0ef26d2109c22486dd064211ac22e883f10823f547e887e9267e4d8c31187d1a5ea47640f346dd81de4da4224842708d620fc4208fd10fd24d848f493650dba188c9b893628dbb1124213846b10821fa441f8fd123ce4d8214cc20706c1099e1e8846c820b081499840ef8ee61e7c67f936926de4da417a8449084e11ac41f87730f3e4da40778ee5020a0edc60d410596664bac56340ef884e112423588410876481c21380ef03c611242358841117a48d49aa8845102e1fa414d843b054a0b5410283230c124d748e987770dba030c06286e905a60a6410387d104ce4cbc090810484cf030c0f182d5022a04141db934723ae13d40c7903a820b392c093810500c2099a077c461089211ac41f8fd1166647a45a6812101dd4dc60c991d6a6df34048b4536d8a123dca9b5d01523a54da6092830f024a109c224846b10823fbe45e92350fd23fbc7f953258c464c928c2c18f23094d9e03580a8a6734ce45e74fef82ae3fba9b2d2fd172d4d8e97e8ad4a6c34bf45bb50bf823a42fa9afc0c320a14d76420883f240e4d6e18a8830a6b30ffc16c837ca29b11440f4411f823e45329abc1d506463fd208dc60908664d340ee4115823604529aac21f02d20d829a9c0f708a24c3a9a8ce2f24aa3b1a9a7c22f1d8d4d3680a8feca697207c3f6534982d60d6a9a3c51118254d162888bc6a68701e41255341a00211aa99fc19123ad4c5e3089316a67b3f5c235533b82d60d8299cc0f716214cde148841e9fdf3fbc1b04115822a00a2947c48b251d3ff63c48ffd03554cd6192872092c30d741af804f044d25764ae89610ce14cce4e989d70ce14cc61918028a65f264c1db8940a65b03c4097532b8862182497e90150eed4ca642087e925f913e6308852289ef13dc27c82a282074024081841ea64f012c7604e359c5638d413182571b024c64716532581ee07a2991c6590caa1d6a969d2d306c5200e44e8802a563122c95853218a222d227a5c43b068e3d2a98fc01f03554c767f48212a6371c7c338531980de091a98bc49b0a454c0e3089302a62b0f4c77253138ac614aa988c2131fd208ea987c62103d14c36420930b8fd2144282ec56320b94c262b19162a60f2124235530588be107a732c04b1cc94c0e24d923aa603060c31081e6a5ff212496f52fd8c123ea2969c41505a549f6315854aa113033c93e418580ca0612150c4b9054109ae1359088a21f12fc88752bf80c24afa95dc6a1257543ce36090f2a257018c8954877897e21da326c4c50c99470627a91c0a23b1a0c88e520b80ba4b4a0f2c62103c947d621591f4a38700b48e151818876482a8a1c68b228544e602d9180945b00dc89c415182a228b22dac04d0b690a660fd829889e7120c2794835890620d2944c42f25114bd631192f4a3d3113c8f452ed8c4e4bb28e9c43323a5278630689e0a2cf00fc8b3487b84ea)) (q (ReplayFast.packedGroup 6 0x1141ad49a3886a0a6422c89a307b238924d1c95b1626307422693ef07ce2afc31193970e8e4f8a4add3f5263a4fd414c895b08ba0c8417893e715aa2bec9b1843113454f9e9fb87d127cd4fde5c18427088e11ac3e8883ea7eb10d44ad83d905321174712531d85320b54178832d024a1e7c189827105120a1c13e82511da63c546d08ec5100219ec018931ca6534ca4387495b98362c4495b895aa7e704940758b931bf54fc62348fd7272d4fbe14c843508b238929f6c25b1b694fae3778c46a7d3110c232495f957a02045a8495b85e20cb460d8b11089a1d1c311921d23ee23344698fd101ea1fa43fd81e702fe4f9c4af895b20cf10cc7f9906723a54f9e3f392fca7cb3f8c3c944fd853e13f29f1cfd30f2129964a08b33078229921bdd21706f54ede1ad93b7044d4f865398ad5256e2dda9efc6930e011c4e38987150ce14f7632f8700a7b706740cc802886ef113c31192f506ee079a9ecc04900960d829b9c415053e03940249372a7af477c5a9505d89ea41726c6cd991b1e095c6c64b93819603345c953d588f2383214cc2f1024a0c3c178829907ca04941864c5798ae4f02439c8730b4d15fe2bf85faa783108c23553bf907e4b7a904c7f7073e06f227dc54b0a9213ec90449bd937a26fc0144651a76e19441ad53bb9dc64bec3ac47d18c4611547ea8fd10fa14ede1ad869706bd4ea63a185c0a6ff117c1d1536f8c5e4dfa9aac07b0355090622f8240a60b0c84982496186ba1a4c4b041bb8fee0e7c0dd44f789ee107a415c0f723ed0c76092830e85330c7421e9351179e4d5421780cb05260a6441593a8a66f4cdc9d4536591a61fec96e534b9fa24bd215bd34b056d4d6e11683a2a09705a49b7431d85e2049418e8dab88c60c3a4d1c7e910821c3e224846a863b4d44178832d0e1e30c45dd8b830866032c14992fd0532268c9d48403063a03c407b904b15f51c3e9a882f1086a2f3c3878bcf086a4d449aa80cb05264d6c19093a8834b01cc0d2470f973a36ac217829327520c5414c9365173a0a4c3874299885e1f9c40d81d905320ac29d4c42f06ba0d7c1038157275120ae18a845310611e3e2258fd110561e3c418416782ce0d7a9adc293019610bc97e87e70fda207c158820718360d74225935aa75346a40ec429982ae0a627f8c04d2181268e18a83211062112c602470f889620c2386c61f0b5110067f8846a863b114c14987e70fda1fa43db882110621f5440f884105be0b740fe812f056e0ac4387870d00b6095433f803104261ffc7f3823b063a10044d1888aa73f3fc47f653518e7e4d429c8c50322cd4e3622d8fdca6cb0c8460e41bf87aa06fa9a8cc5126a24d561788b9aa6a31c8c8ef534d990e152291bc6bd0ead47863178fea9b632e6c2298db11621477e9a692fca3534d2c15843698fea1fe43d7882306d1442606593c09b63442497e4dab81962e726d1cdab1b4609846d8515981962b52889c1d10b8e06ba881d3b71b223b1c12e8eda8bc70f4c48542f18bc64dd417850d98ae63c32830c46f026540de8ef81c09c6b016c11d4d7f8f4202ba631d38d12822cf257ac2571d8d06560ca92368bc70c042f182f108f2212a2f1c2f70bc62d422fac45b08f5178e2fa82f10eda10ec09285e303a6116c57a8c631afe0c8481b841f27763b1c15d93bf1b2135fe4a08d9101022af2631ce11272201b420a91a9014a087c02191e095eb4e7c2f14941877e0f5454e45e38bea0bc43b6843b024a178c239894106422bd49d49103219e0aec162841f18c644b462f4af5864210ec09283a327924e4457a8cdb20c2364415e81271bf52bd69dc8e35276d250686c822d0492497c92a824726321ad403c8d7e8bc710ec23d82f10bea103422b8af52062485492a931922b2433c16385e324b117d617881250bea116c88989410eda10ec0e9900926f61cfc9aa5113a226306c19090372545444e93a83670eb21d1c1df8ee28beb4d449ea847318362c4419082f10eda10ec092845527a608b45e780f7264a17d43fc841f10464d92881d11322054f569a8843b1b12306a8acc6b522b14d46588836716a22f3c07b822f077e4d429e9c62308aa0c841d193c921a71d0c0b890d283b703340ed4a5988661442178ca5905e230ba9e7c4331fe50bc6178847105e2115c60d830116a211cc9e753d1845e3b4a178ca5905e230ba9e7c3bf1dc90bc617b82f0a79b1d1460b53cb897637329e4c32107414ef604181bea757020462f53a78c5e4e863c480731fb94ce645d8fd123d147660e981ef03d546a602080a48bc7177c2f1854ea2b31b44889c43b235138d611091129c4f12ac31585449b0b010405342f19c4e47641388c8722b2296421d812526722eec59e8e3506420f741c88aa701024e846cf8d9518be31846c285a5083e30ac93d8afb05e203dc6c053a1824a2eec7088afb275603dc3ce8e3a9c6b09c459e8bbb045a0494123925500f207ac57d80f7194a17d47a58e34a67309c41ec8479048e495403c81eb267238ea7f7cfef1b69476671393a107b60f648ec53a1a74e2d44713812527420c429d5c06b0246003c44353a188f23b4c9de8bcea3530884344835ca0a746a462f503786424eac0e98321087606440ce939120a6433c15d841f18c233741328cec9aff306c99c8d7f26a20dc471c4af5824a40dc5d78af5153a) (ReplayFast.packedGroup 6 0x171c53946dd847e1b727edd3d3107d2bd622493e08dbb2a0c5c14291a65a1e8414842f39faa3f445ce924f01e20bca148d32d27020a4406586dc85232bd4148932d26021db467f8fdb0892499c41f88411fa21fa47d485d7242648c43a391589fb72bec60290d1254230aa148d301048208fc217932d01de0a445f08aeb150711243118fdb08d603c441f8fd51fa2079c97a924f02e21d0c385900a85234cb409293010482117411f80cb01de38348ec935927b20a4419e83391e4a4eec762429188aa383421781d91cc61f9c54180491fa20a44860924f05e71c2c17953d9878e2bea8ecc3e322e2476473153bb8d2e012c115532d84820bec5a85301a06609061208b9aa3a3111c9e0424181de2fec1208bce8e4f1c9c397865297974bd43a285c717952a76359867084830a4c1208453153a1fd49928b10953b032c9f7424184820c72541c42923a109061208b9a91a3184c92c4349905220ca120cb5115ea09041a487ef88a6113c5d74349819610e422d876d024a1cf446883eb08f21fbc541815f1c1a0d2473147ef819610bc1498abd1836057c18b87ee91a3032c0778125153a2ebc4688747076a4eea54ec0cb01de049454e92fb05264fbc466921318952a76149842f153a47660af8abc953b076498087e7079a20c418b8a9c84830f7c06580ef024a09048ec8453174d476622991e111a32a0c0af83cd260109060778bfb24f60f7c065842f04822f2c90988cd11a21fa43ea81d902ae057c541819124f24cb40e8424187be116c149927b019610bc077812527de23341208fa90bae1e443a28c4a84831f9c3f68831103e0c549ec82b1048237ec19991d903224c029f7c42f0fd220743d781d9266f0ccc1585329847e402a57acaf518a136c66808cff25412bd657a932915aa03bc5b584331b62111c9f153299b624c7621993289b632bd499b8db1179e0bec6174af598a22bd40778433263a2f849948b6aa63b10cc98e93e788924f8e806884127c30f1c23452d196ee0ebc5c1434986924b42980cdfb1caa45c602491709fe710cc7f94af595ea31423f7c7ef03b147463f387ed1062207c9ec4af595ea474498053d987fe0cbc158530181de2dac3049019118a1edc8f0930095eb2bd48e8c0ef23a22fea57ac0ef16d62ddc39683b515ea4bec5cb87492491429e227874f214e47a23d8c15b02c21ec257ac0ef16ee2dac539842b2602057c18b872d15e94cde99b8b1aa7af1c2c3c653d58d1a08a29e9cfd517394f368018aeaa06f2af44af815f206e47d29dbc609157e2af29a8c7f1118e400a9a5c60915062afe55f90029fe71fa445e8ff3067a3fb2980c60926014cde5a980ef16521cb49eb531da3a22e0a980d1f525fa29ca90bc04302dd47ce2269300a3a31cb48ef5159a542305a8a0c60923e64872889c7e903b93a5e0298e96a03b060c310837f242e079a5c9c8290fed2c4e344874095eb40741a24abf918a1edc8fa484580220064052473d81de2fea178c04b1e710a6657a8eda81df03bc178812505320f641ed831285330a6442282fb0f421cf24adc76719d51cf64ad843d053203bc190812505e21db422e873d1c1a0bc414c80ef108a08fc22e93d320664562422c2f112b603bc19088450c2a299639f93d4908b256c21e829901de117409282f10eda0c8439e8b93191640cc81a93e28e7b1cf4072931d03ae211239ec04b00920d6a36ec12501d63832077c299206603ba28dc747279903be077937512b513ee9a5883e81df03bc9a8847905e2256c21e87870c2a2afa077c4fb053203bc17882fb14ca4f840658dfa89f70bc427d895b087a0494075861526a211e43c344fba6a20a6422c82fb01de29949ec895b087a1db466d900905320bc409280eb26ba21148608615082a0c943c586f90a361c4c36e40ef89f61cf407782f11706032c3d08e0c8e7b256c21e876d05320bc41f382fb26a21cf430a878b27aa105c191816b25420d8496d8045001a06bc0e8473d92b64bac9a883e705e2256c5c9843d0532116417d93f30eda474427d8c8b266e0c8c0b5836125b60114006911289f7256c178812501d6185458980ef15f630143d0895b087a1e1c81787370e7a13ea589c95b087a0a64178812507ce0bec58981d7082e4eda589c95b053211641f3843d05f6049417880eb0c2a1db4422832327ce2c4c0068169008207448a081aea7cf0494178829912b61db421e845907ce0bec4228325201203ac30a935d27ce1e2c37c8712a7cf0bc4092935d12b60a6439e8712962704944ad82f101ca005c86082990eda10f422c83e705f621141928415201203ac30a82f3222e19549a8878b0a362c4a422c845276d0ace21182b2a1cb43941b149a18a9e12ac2b944fb85e226844d28299024a1c4c3a390d123ee30ac078862b09f6146c2b9870309561b8c2a753e3a7a62c429eac43d12c21e2a9dfc35f009e0d729dbd2d10ca103a600b800d01d14dce3ac8f8ca6bb008c00a80e4a63b4dcc07281d7083d086e10d935ca57b188c22a81e6a3a32ddc1df8b1a983b01048e84b9d88aa4af2589d0c101ca1b74011871292b70a64819895a957f04940758b9327a9268e30885290be216724adc9a3263a0a645ce845d0642256c4d18c3101de2afc58987d1277d2e764ad89a3186203bc55f8b13088e0bc45ce8423183a0ee49f85363a76e)))) (q (q (q (ReplayFast.packedGroup 6 0x496622882b8a42307fc100828ea413032c4a95205a5122b3a8f5c0df00511f3619187cca37b1a4c8de50a5808e12827aacbb70a22285a39cc73921490a6614c8eb29e6f003c00681228b0716342c14c1f8aae307a797d36d1ef93ca63f492889a7b34f46774deb9c5e3b640948dfa9b4f369c6f58e01024e365a6f5c129025635ea6dcc071008a02a23f9c7f303cd369e7198deb025a360215cc61d0572079a6d2cb7124de28aa6d1cda71b72369412b82631b4536e66d3826504b6368a6d2cda504ba3ca26d3cda71b72094c12f8da29b733d5412a8db89b4f3cdc79782591b4d10062138401270941c630e84470a3940fe22883f8a0170eec56650018d4e229a7f1c017263d2e4e0889276916f044493c47ef89ea03842b390508f0b4a2480093c0876311247f1921286f7117c95c40b981722fea0ddc4550c460ec417f9205179d02e6805903f203a02e418282ff0fde2d445888b9b179e306c1d883170376476455e87f523e60d262e38c4a81732fec80580b907962d4205cd281207e0bfc1828457203a402c5889301157a2f3c5cd845502be0a4c1a48315265a1db421c87851ca2334c20f861324b21e1c05c86e5116e166c93241bb862e057c5c9837b04aa06ea5c9c3170856057c9cb8b9306810dee22a817706f540fe0048a48a06f05e490492dc8fef113c3fb501d8c5e116c95a437b86f64e5a805c009060e29227f5c31723b1390634b874095c700cc81f473d98621cf43384aa780d64f0c0534a83834a007c00c81228ed73fec98d85fa8e7b41c40118122885b0c5c226901c870b116c23d83eb07090fbe216921087873f8c8f44389a3d61daa1c3c3b108a648121c2d03306190026077800917f5061e2248c4280130f0c9338ae30e7a03bc0928aa706220a6c72080af087e061c77283ef1dca0b5468081b119fe0d9c22e841f070e0e241c28e951e4e3b4c03286ab047a20443ef8feb08422a0c3a280089fd72bec613842b05e6402a0c3c3cb030d39065718c2f269631421e1c12515c6499c39e831105362a9c1e1495f8c224c221e1c125062203bc0c383c31dca0fb422e8c2f157a257c588846d02be368441f8e6305e6010c7204aa795c60494933903306210f0e1e183c9154d2b8e81b873d268a02bc623842b0a221f9c7ea82f7179e114c9928b110c5e116c7f58ae3183540de933873d268a02bc81b53458e7a4cb49a282f7179d4d162298c51200622ec7ea8fd1264a4ed458892fb18954cb69db8c50a643116c708530d88a64c9281bcb510796311c3039036a6032d441048b9aa4eb219c92190cd2186476c4d1473d8e7a499c93a528187c23b923c2c86724861e1293ac18701de2e6c06582091c1a433476241bb889e188c0bb81bb03cd499e1288186a3cb06848eb478f8d0641da216c42d0f1d434e0748d84a1071af484147f7a72e1fdc41690d2a3b30a4c21487aea1a71d1c18b83b327352e5e22a93652425268631589a124f90d161d983449193117411f84550c464bc486983a29047115c1ef847a8ff323243708b9685bb1fd43fc87af10460c549ad82dca2ef31449f58b9a815f10fc0575159887e107a806c42b27c535fe34986fe9863008400d812286ff0ecc1bf4b53889647921a4c15f08560d241a04241875e4fa20c3cc31030e2d4c8068b3d20662b1c22a8241087e03bc594842b08d621043f48d7f2641403617b824096a703bc6188b290856061c1208b5305ee4f9c59e4c31830e0bd41204c2ba7d23f3c90e4c1788aa4fc25e8c32907452f2e18b8342975f177c8bb4ba788924f92584c4d5014d2bd6933879295c74e9436ed2750eb1061e0c38b508317108457a41878482062c21f80ef030e2e9c2158301177630ac57a418783160904229818706024c943fa87e9087e03bc3d080af188e30bc5fd84210a21061e0c38241031610fc0778aeb0856456457d8af510821fa42888d7f1611062e0c3824101de062c5d38bd115c6400c36e88bb1fa22f2a0c5c0ef08a61cf40c5842108d620fc4208fd5117a314499293cc83173144229830115f64c9480687f4830f476412081870316074c0778c3117f61fbc21f8421182e2ebc1d793e9185721043f48d7f2689305e210876d185611ac30a883f1fa210841e393b5182e1e3e18b878e982f4a0460b4c31887e03bc5dd8be1180a10ac18b83b50f1e1f9c2888d7f184d30ae210846b107e21043f49347062e0ebc3c7418b81de2fec0c387ef23b24c046188bba830f47643d08c2a8013062c00481869857476412080ef265a10fc0578c2b174e2eec5e3842b261a2bd2615d1d904824cb4229843f015e03bc6158be117e6310e21293789857114c21f80af085630ac235883f10823f443f48511276a49ec6214c2b885610fc0578c270a221f9c7e893b524f630aa996d1d901de4cb45d38bbb17a24d2e21293e6a65b30c422980ef084a11ac41f8fd1265a4ed493d8bf6a65b114c6189301884a11ac42088bd20063142618c0ef17c230c48018609117623147e887b7276a47d461585c7154d499e2199266a5a30f148aa91f4a4cf233446a8fe19fe63f828eccb5122b30c04120500b8fce1442020c04101cd2e5e32a8716970705f4853478f8e8e1e3a36ed34b17a10a463048abe84830a4458d8241265a40cc56a8b83089203bc5b5842b0dba2ddc96890d108d22e5c41f8fd5272e) (ReplayFast.packedGroup 6 0x1db420c81ff0dd21b0c8418593099a12842c890e521860c0416289e128951b0e66e8767287114ee016812d0119129e3b6919e84571af43aa400584fe09443b7841308320e84140800518da345c6988cc70d4208ac69b853b0d8634a48cd84a7246e34aa253c6a100b6225444c8fe720fa1f0487f84a702fa2022361c27f18da0a04698853b00b61dc42fb841d0bda17940ff84870d32420c695915d04fe31b41408d310a76094436185911a691b0e35086770d9514ee26484c31a5234ac35e9442845709fc0028c6d1a2e016c66382811a620944205841921aa204c3e0822b0a761324694859327e6430a29dc7611a6a4a1465a802f228d08ae14080051a62345c1288cc721aa2034816827f18da0b1c1628d33192608aca1e8d28845700b433a92968433142424a4005850209fc12887710ede07fc0028743193e32dc68f8ccd00b621640db880d10261f043618d4108fe00cc0478089286e131c2448d5719720cb4662822b043214ec338422b8d5607e4931822b1aca19cc34987191ac2223436d85331ac533160258c9b024e14d46544cb990b22044417836f0eda0f5c231879b1ad51b0e14087630b22359229dc2811a3e016c12882c5193600b40448127025a32a46ab85350a761b0a65bc76500091d7e3b8876d0ebd327e140827f0eca31e23afc2c727bd0016140841908260e8413f82510ede00143af923719011d7e3b7875f246e34923afc05b0ebe1af46b38cd1123a06dc40987c11012351c648c59128a5202626491968ebf12243b8876f03fe19c434b875f1012514a3afc76f1012359a002c2810832104c1d0827f04a21dbc6489443000a515ca2a94370ebe50fc2cf8c9f0986132469d4c9f84fe516c63840059b0e1dbc00287571901001665b8005193d32de3b7875719a100161b681b7000a21d448e8d4a800b1dbc40888130fbe1f04002808f0b3e00cc3af8d46993f1dbca224c9184fe361c140841908260e84128869b193e347c6348cc51a3634942618c910f7641f485784a6992306dc26191c3011e324401782c519664a14a204c9f84fe361c1408251196e1adc6b38c8119a2354c261891d036e204c3e091c3011e1d9c64f802f1aea0b149428cbe996f09fc6c382810832104c1d086c3196e0db462e8ccd0eb2332c261869b0b3e129c42d902d0ece333c2c89107199132de34d828104fe094411d881110261f7c3e0885f0eb2167c65c8d4b199631c445381b7196e001426485931a7532e613f8251094e516c2618ccd286e229c2c98cb8a8b709fc1288c7918ba12ec4538c6f0b26316aa2cc7451759515e6408d53097a351aa2acc691a3612f468c49918e8a26429e3c76f278d50eea1d8d3728a71d9c6ba543b8eca50eaa28cd5b289f1d94696544d8eca34a2a25c79f1a7334e43b28d78a893338425d8ce4a88f511c25f84c51a75511e6a484bb1a7d51163ab8d24916b13642dc81c71169510e3b8876f03fe121c34c8670a8831d9c691543f8d3e1a8468d543d8b2250ee3b08d34a87316446a854379a96350425e8c78a86b19e433b8d44a5a710e4969426d80de011413680a8a8670a0496d46f38db60abc37950918d424242a18cd8d04c60974758541188921804a08542f888e187482b542d8c3a180428e53e987764fa2a15c62908b61e22823c4f5208d4086342902085e30d4c178542980d6029a993c281264d4b1601892c4a84f0b147415327858a4c9a8a2c4ed22894276356909ca84b3acc76382551b21508e9a08fc8a4c3112430f92610e1d50863088528a83f47ec9185301a6022feaa0ec085155d506ea0d8a410aa62912a0dc5590aae30da9b3d3670a9d4ab630d92aca043408424c5419968a299c0418a02a82f05dc22682b8a5a71e5c3c342178876085c9695415862e2e0aa09cfdb08d9504621392e7255e21fc44488bd10924e143b18468916722cc9c2540fa49e1f9431d473b88420f1c1d846f98df21cec3c5540d88aa484a9f0c42127c1502e30c8636a81310ac0ee540780ea4a4a9e1d3c30a91501622992aea65b088c112800d0caa445a0edc60703b54a1e212932c983b04f460e504b87d2412a88ec03b223913f621592868233046427e540380623ae240cc25d1031472e12e91caa4d7188c935483b889e20ea928c07b24a150062278baaa2ab10948aa4e238c36388c31b53ff8b724f8a9fec4310ee94fee21781dea7f3110420f532d885e4cb2577d1e915dd4fde00b800d01d9461e1009186a7eb4a245b85155a2aa077a9f9c59106bd40fe07b903ea7e3405491e53ef8eee231441e92e6a7d7111c96e50b980f242e29f3c62b0a9d453607b914ca7cb17b42fb854aa7c701ec25a53d9802e003407247f38fe618e29e6c6c10ce14f0e93e84b4a7771ddc45e9269889249a29dbc61b08924e962129056a7374a840755379a0660c229b7c43d0f1547ee8fd88d2a55b4ab431c536d881a3f729b2c61b0892415a9adc63b26973a2423653478a1238029a2c48902cf17b42fb8544822f10ec08b835d06c208140b6936e822f10ec08e811703fe087c85f810502cd4cb62198b86a64b49fc56649f7a4fe27da3e6c57b0f991ce61928738a60b074c982531f8c3618e298dc42503bd1c3e213870ea613108c38752f98d121a341ae44018892100295ac42f25f14abe30d92aea5031854291527788aa0fe2933c4252519)) (q (ReplayFast.packedGroup 6 0x50c27580450e1600142fb85ed26cd34a600284d480ab134c02a4c919ade1d8465c8f188ebf1d7c56144d589aa34d2455cd430d2622ac6484cbf917e35241158d57197e22fc6a4822b1aae12243b885f7083a17b42f281ff0d2e420c1a99450997f35643b08cb91ab522fe65f80051a5622fc6708d290a06141435f80c1094617dc2f68d191aa23272694c6bf0182128c00f8005186e13c40228d2900d604e42e980a49aa3012c16284a50a8d352e0608d189a8b018c09482a09a7302c406b4d2d85de151a695c4a30d7e059a694c6bf094617dc85a4d1b8a0e04a42af4d198ee21db46bf4ccb80c6453a664c8b920361a7c8cd4cbf8d7e33a210cc0390431317634f920a98b7017401781b9011d1afe2538d008bd3099412d8cd9000a468c34b801f0ee21dbc0ff8cc91902316c2f486bf197e317433885c50b8e06d44824cc989d6050c1364b3784ba349a561c4a71ae124762538d6b0ec235da42cc25910b120462538d54803f007c25b80050dad194635786d2818300142fb85e50a4a0b44291401f99da030400f8ce5098631821ebc76d0f3107ce8438c750986352200fc0c1096e0014022801f03e64f5474b83d71a96511c417806f00da332c4088d1a87af030400281f31d2e01149ea8651003e01b4037814307ae12ec67643d7896e104c20c8d411a32332487a83d71a5107ce00f806b0bda03042fb81f30a8d223629390428ca3511c32841f3896e00140f9882f828602b20f9c01f00d617b400e80c10ee217dc3b781ff03e620bc6a5868d111a19c2417c01f00da0304665806f1a360014408c41308320f5c0e78d2a87af0eb412d836d07422cd20f9c01f03620cb4209806b0bda01b40f9806f000a1db420c8d2d097634e41d683a1105e0f5c205841910223322417c40b08323464408c1cb27e50f5e1b6825b123a2cdc56188110eca115441792f507ae235421393069a73102c20c81cf03964fcc6944d2d9a5a33b269bc5ed0bee153a696c01f00d6030425b85f70bda1a3496b488d8d5e153a00fc045018212dc00280ab0152007c243865b0cc608a40a184b708161064a238d3721c21c666a586519a8212e46ab401f800a12dc02280a90e32007c055840b083207fc89f81cf111a489c3288222911b001402284b70bee106c054922b0e33001402284b7083217cc0ff8d2c818312dc002841b0bee10642f981ff09121c6444680451b7201c409e8139018234b60148155a1c644fc0aa47198e3208ac25b8d2d1a82410c69c8527800a17dc2f28c6b284e149a69ccd2d04561db48cf8d6a9a5b1c64265876d193e34b43b28761287a0d4c6ac919f1aed34b62f6848903fe17943b885f7083a1a64841876d1ab6467c6bc4c9f8ede22ac64f8d4691571d943b08d2906a63512446c1ff0e3231bc34c85ed091217943b885f7083a420c640822b18f216443b08c7e8e3312243b8876f03fe34b433884b303fe1dbc3b884891a5a19c435c869b0bda17942fb841d2106333469284c5099219e423f84b71a7231d46348c8118fa14d462c82db00c207e43af8c7b0db61c4445188ab111a205438c823918fe096c1a98c6c9a7307fc2448005083610642f980451b72089c871913f02aa00a491392249a6f44fc0e7835e9a5b349426284c9096e001434b805518ea356402280710156073c3b38d2c80ab1a5c349867908fe14d469b805500f601f40388c5d18d231ec63f8c590d4214cc63e86db05b634e469fccb9190134e60fc871906f2194c40a823c9a6f195425a86971a6e31fc2db8761190134de0028d35828636e2692cced045707fc346822a9a4744cc9489012901301640db880899a333e43b38cdc999f00cc45c4ccd8ee21dbc24493cc800b09a40024cc78b7632fa662d02d191132fe3b786bf0ea932f61a98d2319721d846924cb98ede327a65bc76f246d001613e800499670d4c63f4c9f8d7a16dc3aa4c898cf23222649c4c91a7d3226264910a86a71dbc3b683531c811b0e3b787550eae167c1b386c2800b00141408cec953b016c09390ac8d8743c484e43598b761d52115c7710ede122454e400599ba001413f86c306b231a41158c6e90ef012c16284a5826e42aa115c27f094a31c42dc8c930ede08aa252c6a104a212ec73343598d86337400282510ede1db40ff87650ece21dc34b8e4106b232242528c910992442c42688571fce1f0c64f85bb0eb21d541b3869b0d7a38d468d4c9f9a4a32fc02d81b9101132463b885f7083a17b42f28d471a7612248414c898cf219d43af8d42894b130c02e8251000a1b0c66e87650ece21dc3b7876d1c820d642528cb31a3200bc0dc908c894b130c02e876504a2322434f8d390b7612943ac4c8984a21db43cc85c319120d9c3ac8cfc991343fc406902d2216338243bc76f0eda50d46ba8d771a4616ec8b0805b0eaa35cc35e8d5110ee467c6ac46c399ba1b0c3b385911a451b0e64f86c32886337464886b70b22094420584190b26439486182c5197232f466281b1037232dc3528c88998b130c87c4cbd805a00bc6444cb98ece35ca65bc4c30ece356465e84dd03722aba648c6c3193e337464884c304a244c264fccdd0b2209fc3b38c7e99271d9464046c38d86324c3af8d4c99271b0c66e8699090e1dc42fb841d0bda17940ff90830ebe1d9478c46c38d32014c24387710bee107420585ed0bca) (ReplayFast.packedGroup 6 0x22f48e98509194d05ee2808609263d0316280863b0ac626dc304887d10fe22047ea87e9117a0e7c9e791d31fda329c01e82190e461ba4442884d0ba6171480c89091376260c06288e5091215ac0f240c5a79e05648e980c302ae235c23e92fd018a25543d28217049e05ec0df893a8ac714042438ee9136e16342b585628b1b14042ef869723a5158e47680c30b1a033406585628b1b26dc3b986690cb641222b1c9b70ac614042ef8645136e121c4aa84eb0ba617142c7890913761864408858d25ee24ec10b8982902302046c946458c8a055c9e786978fd221fc31d46458c8a231441e863a8c8b121c24688771fd9177e28089b70ee6196c33685df0c8a15ac4738b3f01de1cb43a085d3004e0054243890b02be05bc73946458a02121c77445e38cc619b43aa45df890e1a5c7744501936e177c2e7878d0a02154440845a18c8a19047fd45018f1a24742e288410fea23342a884330c1219a4331865b091219b4243848d0ba6173c4e3890b137e22ec46287b7279e474c288928923ea055c28088e712ba261c45585dd181616743918c55134a178c9f4846927d622cc4c98441088a24942d0832112e6074c69d8ff498ab271c9da82f712e5302e60583051349302e2f385e518a926fe2a8860920322cfc4df8c0a98ab178c9f48469132611148b489729817242c4e38b97124926fe244848b0c5e26fa455c4890916185c31089bf12491e36304878d123a22aa4dfc1110a8d1e36304878d115721fc973478d8aa2182424484870fd222f48e98ca701861ba429592e710fa17144428fd113764f5c85441e583ca45aa2efc9b70aa21824244848b090e22ac2e7881125ce21f443f8fd51fa21fa445e91d31fda329c06182190d021ba4428852b113a174c2e288851212186c4dd85df0f1a23942a381e581e204440f289228f1b49bc891878c902326fc3088810967f239c0778986966f141c776491d886622fe3f488bd272a474a455c5050a061b72446d015194d2216243848d0fd222f49e78fed02ae21de391859c909f191c67f86470c7e190c6808ffa8d2f191c34b48118916121c94185250dd2030c36ed36b194d1a5e2438ef48cfb13b436b464d871645922aec6550cbe1c0a293c1270111139e02b812b0996023220dc059006206dc12f808e86a747e436e42198cfa0862168c6c915910a163b38efc845712e4427939082cf139c345888482ab2d443648c3c803f183c96940058d7e007c002876d111a173c3cc8d5e80ab10cc7ff8ca6800b001400f8c6b00aa33c2060c6310f31015600f8551111a173c00f855100aa22343b684e50f32321202ac551003e510c002876d00aa138c06086bb284e149c2e7879902aa2cdc6b541559696141c65040c1803e0154266855102cd01562a8888d003f001402a85511a56007c643807d1239007e1428d2b0456055402a801f05a2350468f80330cfa140c02d849510a2215c43287c30182023412c8d310eda15743188d6b08f21e7a060cd2b0456055402a8551018204ac0968ca910ee326a168c2d1193e34aa168c055050a34ac0aa801f199e40b444b92bb05a2099465e8d1685a30a1402a85030aa203040028b4a850b34ac115848902aa01542a880c1003e00143b8876f03fe0a143268d431ac200cc2828c9d00960b446b686b90ce21a5c6b783531a42097402d8877058a32ac111812b011a1ef481690e90ece32ec1a88d3286a7193469582d11ada001403e90de85a3193402a8d2b05a234840028c870e16154440842d18c9a01541428d430a0a3274695822b1ac2055401985510182007c12e90eb10ee32aa142c0550aa203041428d191a850a16695822b00aa1544060841b02aa00cc02a906d109a3f9c32682851a5605541688d210d42016c11d83670e8e32dc78c42d19a5607fc666869719210a16695815500aa154406082651a3234cc1a98c9082ab055445f822b18e20a141528d3b0d1a01542a880c1003e00140ff8d191cca353464b867d0a060864428889d0ee21dbc8918d4f0d5e270c3384155917e339402a85510182055459f82d11a3231ea326c0550aa2352a168c8bf03fe22ac02280550aa2030400f80050826106426c916d0c9a0b4487191330a0a330c6058cd906f233f2168c00519e20b446464b3f82aa01542a880c1083734646b0415582aa33b46708045000a104c20c841b0c9a44ca48ed0df10230b9c9f2464d80e213648b680ab21c6073c1d245f3839e02aa20dc0550a06336402a85510182007c002841b04b6136459f441b80e2011400284d90156073c66e415582aa12243b8876f03fe31e463e86b90ce21a5c63f87611a7d055602a801f000a1b6c0aa8c7918de19d434e8503083631543268561109a214444e88650de2346c62c85f318d20b9c64345f398de11fc0fc825b111631b43928cb2883701543858551018221dc9f2415580e201142448005083610642f981ff09b205546dc8029027a489202accbf00aa22fc408405580aa34923afc76d1a0d015602a8cbf1a5614cc67a45e984ba016c8484055997e24746958d290d3a007c002805509a633741328b4480ab1d7c33a801f18da015444b86cb0ece1d942f48c7e80ab31bc3af8675003e0014816821918aa0154732491d923a34aa65cd127190d247648e8cb91a6924761a986c5123934d62538d789a5722fc6724d299a52))) (q (q (ReplayFast.packedGroup 6 0x24143bc864492131a5c944806311ba24224b4c7070aa2213c98f89d68d2f180c334865b0e0203144b4869725124fec4e280c310b92b0e1ec912893bb115496e49c39fde09541318f6c916722cc762415182a2107a4b2c3e103220e9a495ce071d7e0abc78b48ed8cc619a4336865b0e7a204471d432b86561c1c2a8884f11da275a477c7070aa2180c29488ee91db180c47685298c3618e443f87e924e22592195c307003a009c00a802305fe461c38381430cb6089c29486630da22514013866d1b46342c1f083e70656270a3f9c61b24dd1c1e24480070a9203c424585450c5e213c4eb860324ee24aa294c707167e27742f2876d0916121c09d85290cd2196c3804529a6ba14a2383c9dd0cd21db432d87070fe62b0a59fc5ed000e4a3a4eec0072689270e238847505fe31524dbc4bf09963702427c84f000e04fa4c8d0112479260622483d322a9253608791c8924716541ad48dd8d2e13f22c7c10f0b1d221628285031c091fce3f989dc90bb122c24394208f1b111423545379dd24d1c782428581c21ff2003c70b0cd2198c24387170a6e270c003878d10ba22144eb87fd059a0a12442d40f125521763c686630cd21c5c29b89c312561c2c244848b10ba151c313940f13ad1e3633186690e2e14dc4e1892b08aa1c2c244848b0f1a21742a386270f9e275a42ec0070a6e198c33487170226248a3c6c6630cd21c5c29b800705de1224245848722d6151c29285230c4e038437e89d713ba1e3459f47cf8c06388a354c7471321190e22a8e22800f198c00384b70cb61b3c00385371109018e334865b0e064bac4a640078cd2198c321862713ae150c315871705aa1c2c244866d11ba049430189811c764b9c780887d00c63f443aa8f270d52427c42e87cf249e001a4c0c6690cc6190c31388dd0e2e0bfc3d048dd8c86189c46e89d68c87198c33487170a6e12242458d2c8a6f14dc63885690c8626dc4c08ffb0cc6196c3678489090e512467649818cc6196c2448487253245142448487130131c633186690e2e14dc2a889d70c7621f48198489091649ac49549c38912122c31781210a8d248e334865b0916121c9ae85250a56185438048dd938619a4331871720661c2c301861b1c6218e41fb845510fe23749858922938723b42ab89c2902320444764c6b888e4e1a31ac6030c6931669f58fd7251922164428489090e3ba477b84bb1e052446062891098ab19a4011841f060a0a8a605c603084a50ba322c4870c8a3bd2477c0c511dd2cfe4768559136d271e2618dc293073a242344981a556317a482c9050c6a26024a6c983251225324dfd1f110fd18d631a902709f926f61ec847a837b057c0de49bb9faa45324d2c45f032244a24cbc76d0c263fea4c9c1dd0fd249a2473c43511cd261e21e835e92e7121c246873f0c2616724aaced71b22130c76d493b8f420022492c745201e4bd2485c4272441239e19083d906bd239619083d908ae0e82322c4891e02191425d8f1491af1a5c94448b39b42095476948aba772509243bc5570c71214e1178996902324ac07b89788fe7270c37789648bc7116c8d545b3807e40822d0c61d089a1fca2c7c4611fb90a163069282827f189c95840c58912031409f82850b42163c67184b902f516862448ce509761914676458f8b4220440bd4285890e338477a8cdf0b4104fe06284b70912121c43b8645027e3b9c7748eeb0986364c142863b10fe22f47f6858f039e1d9c76a458f803a00542d94285827e121c2448ee7018a21dc3228eeb0986364c774828502862cfa142c13f090e122477380c50c8a3bac2618d930ee60cb42c78e5702be0a1448581cf1da9163e0138015039605ba142c32d0cb619b4243833d0e823bc209fc0c510ee191425b801d050a12f425d8f031b32178c76d858f018604fc8e991350fd21fc472d887f118e18ec7f6833d167d163e0628285097621dc32284b71e0612f46cc85e31db61dcc013801d002a008c70180391156235c89a8f45014e396c74681b10292214c43f863b167e26f4196858e90a73fcc42988b291af031443b8645050a12ec25e8d9902863c0a459c8bd1fda1a0424c48ab8cd2196c27f85090dfe3c3a2f1c01d002a178a142c0c510ee191425b8489003a005477b8ef9099236541428ed70bc7073c2d9c143014d0a1606284890c8a3be467284872532122c14285830eca3bfc2d985e2850b03142448645050a3be2446cfe9229521de0628877110b122424388851dce12fc77548858972131477c48778c8a0312408c489090e3bd425c8f008c8b12dc331865b0d9d177e26493ca8b1f1dcc32d866d0e82122c243848d0c22167429481570dd222349e7458d864210ec9144563a7e24a2210bc6170c7107960fd81fd0f5d05ee4278ce719d2168478640c5936e173c06289b702f62cfc2e98291121505ee2c68563002a009c011801d018a18444de81e5119a179c2f2817b136e174c2e291e71216271c4c993b5042e25ca2c6c0c502f626dc44288cd0b8a271c3a293b5246225cc17f89a48a0310d423ec32107b2481a10bc6090cd2198c32d866d08fa23143db928923ea085a23ec6690cc6196c336923d2032085e4ae9169130d05ee06289b70b8a173c30f89c6818b140431d817b018a26dc243887f0fd222f48e98ca701861ba4989417b8ac605ec43f81e58fd2) (ReplayFast.packedGroup 6 0x45a3afc00727b51c6600391848e27001c38946c3800e4dea08fc007023d1aa600390be822b001c08a4103800e040a0cfc007033d19c600386708053001c01444d5898e4e42253c059036e0222252c6a100b6097c01884a50476129c1e0808e894f19ec72187bc894b016c33d825f0062203440990410f82084c1e6808e88270b34252440b80b6472c47643d78f3200221d2c4f520850d66023807109a212d495084a086a704ac845433d809e3a6a0f9c2691d3105ce13f84d480db34043af835902e60d4c25389050d8a00142fb840b0bda104c20c806d03e616fc9ff85b907461ae42a588b5051e237c2c9835b0b220cf45908811164e132c3a78d5a83e701b42098419074232dc0f98591074a356c2628d46874b0e94262944e874b1644a2641f380da104c20c83a1196e50ea036c41903e61b1438c8591008e104c3b6806d074250ec3b683a50f3101b60e3806c874b170c3ac435382e60d64362875f1a0200141a9828f07ae2414002864719d2336466a8cdd0cf61d9467e916d19ca443c47086c286a70d4c3af835902e624142f684130832336466e8fdd074a2b1446984550c461fec0f3817111e90e963af835902e624141a985ed0826336466e8fdd0d524bd456243538ebe0d640b989050d8a00143b683a5051e2d1c1a98b430c0233646308cd519ba016c33d86a9280a42421a9c75f06b205cc48286c5000a0e9414780f1082633646308cdd0d5247dc67e8ac506a629843b381b919f2165465744018c024fba1d2c06b00fe03c43af835902e62414002840b0eda106409c913506b60e9466a8cdd195e0ce45f78bdb0c121d9c20043a5800a1064205835b0eda335466e8caf06722fbc5928a25060244245b24173921234043af83a508261064487806f04e647340b98d37038e1eaa487c75f1222243c6808359128a0cf44b48cc7287525a6002841908160d6c0e88cc3151a31840d98cae928b001420c840b06b60e94362876f0eda129c3a085910d1e433c4a249658b2a0d724a2c00519ca33546308ce119d233c40188cc8924701bc139913e92231d7c1ac859519a1243e4848d010ebe0d641d286c5121e129c0f9490f88261064037827302e6071c8af882f0e312426680875f074a0ba41738d36874b106480985b708261b049ff83a52062348c3b682fb0f3505ce0b983a5048d24160028909120a3422484c00504c2096c682490584c2095c68b490197fe2db43778bf4902332040028c6518da104c20c8c690746094c94e435999da1d7c36b827506b220449e38cf919fa1d8c66e48fb8772305a19ec00511f63424688833d196123ee842833b067e32d213dc06f04f644fa47ac3a1165923be51690930a7501b603680ab014e0c1c3cd48ed80b64b12470c6b719e91d7e3af8d0091bf237c26584c518dd237e6498c7491b704f487a4719a88e1c6243bc00519a905d60ba86ca90bb466c851889690a71ab4034929e909f0a1c41743598ede104c20c83a307421ac41ac4811800a1dbc205876d0832248c58947d3808601b40e180a68e3b19543aa46a9882610643a183a320f11a5e22384250c0619b69a081de8cd312bc8ad4663816244aa30bc76d0f350ad610482b481b7001c06d91ea8a533a1c6c881b31ca912362468a5f078e2972246c3cd07a62c8a00ec01121ad005638e8bd0800f00542e38006802b123442789d7002a112400e92ae891b1d144e6417b884a4fa209fc10f24f1031619087d0802b00544d64007818a275c0bd80c513ae001c09f4489907e4a32062c015091221fc3f480c50c2e24042a78fc90a52123230bc631002a13f432d937512fd031600a80c51222196c4d7448b8f4202ba244c603000e122424586168cb70f4c2a7c6030a9d185e31b863b0c2e15442a2458f8c5a163a09fc551027d153e9a592e6891b123400a83d3079a25fa246c01512020f1c47d406384be2b8a013c5e50bda192200ac063060a0052011d03b0be9005600a801d909e180c4eb4015909e275c00a8063280a0bdc4bc40158cc619a4246866d0cb6008c39e8743002a001c2448027003a122c34b854f0c561aa40d3821788ae2b0a011c015109e275c24680230e86116c0e986970e0e1aa410b862d132d1c1e1ec904e8d2f213c4eb890f1316173630d92f6891b0bdc031401580c60bdc24686970cc6007412587070cb61b443a189450fa61aa400a847911d900564a286630cb6007412586d1002a440c2e680a88fa70f841d381c722051c1e3a192fb12ca1aa234bc30100c51236246806305ee008e0318027003a00540118301230d123624686970cc619b497d87548d2f018c17b848d0cc619a4336865b0e7a001c244848b27ce1d52246c06305ee12344bc46459da23c7c16d8e38891b018c1808945091a25944298ed0891b018c17b86690cc6196c336873d102238e2243c61b10ed0cae8fd922c842f180c93f80c51335018e42789d70e0e15441958063042e121c301896910fe1fa427e848d11c2237c21781dd0a53055c4b9448d909e275c30187070aa214a210bc0070912122c47a88db0c063ea43e987e901e221fc10b854e890f213c4eb88ef00c7213c4eb87070aa20cac34b860312d221fc3f4848711ea13f42b38062890f213c4eb86030e0e1544195869712d221fc3f48613090e123421793fb03ba030c0ab859d12e6186c484856f10ba)) (q (ReplayFast.packedGroup 6 0x1c8c3968157130a0d841b183db080624f41d585cf038a1b4a4c7c44913252566212820503fe11244c7846d107e21047e887e9117a484c4e7805508d24f3c8e990030dd21c8c0ab80c3130a0d8c4f0843b137203544ac498f877626644c78bef8e8a49825e8d02528152d0e30e905a88d34e7c2344b3f8c3a2cb63008636931b186c3c9497b8196076247ec60324fd065e0cb897b131a0f1447e4b278b02446a590cb2112c52c961288b238cca19743684b2193b2259e37789c0929713147a1493393121cb44ec48f988b610e4804482b8c1a265a408c2010036009410281a726fe06aa369c6d3092f50c46c68ecd04aa3aea18ecec51dca0ce418e43af8fd222f440843a191d603dc4bb431d8676046a177c42b25a1065e0cb83b3075e23fa0cbc8f9077225f2052c125002600840cb80a510560c7417780e51bf60a2c3b38e0285df07fc052820110560a3c18e8251032e006c1b382ef1bee37e46fd8d7b0d060cec01882130ffe3f9c87f88591bfe4154705431d8742115c22e831c874324cc41580a504a2065c0928201002608140ff802106ce0e8c1d080e51bee37e46fd85950b2237b46fe8df10d0a34bc3ff88071fce215487f84971bfe12dc2df4933824a004c010819701ca3822479c7a1205d20ae092801300420d9c0cb80a507b60f8c07282011bf207fc6fb8251002600940b78ded007620ac19f8e0905120a1c7018d7b0d42016c11d880d205a32242c88dfc905708046fc81ff1bee094414482871c0635ec33d86a100b64c42244c94b02be23ca052c197024a0804009801b03fe0084244892f105603946fb8df904aa35ec59180a49057259c4974489832e080c1028b2105de3234645882b126e115c20f8439086a1222415c19710560bbc6fd8c8b191a2c8409286650cba19bc1028463061211740818933087a4c744a3470f90821c3a499c3c712652c864158197024a259e009802101ca244610081ff1bee37e41298dfa9057065c09282ef191a322c5928312891324cc4a3865d0cde1d043968e0885df0494009802101c9093e09281d31862336c896828718bd065e0658196846f241c4dc92ef133d065e0cb82ef125e08dc1ed83df12962544210824f105640cc48a84890402080c179482b832e0bbc497823707be25441ed894b084225242228465107e3f54415927b0e762562415c949261a2452127c45f08ba24544a480f7282508de0cb8125046e2524127845f122a30c407b8e2e849f08dc0cb8cdb19ba0494804830f08ee3b9211bc1ff032e3acc01b82011d8e336c66e82ef125e19ac332865d0cde08141b382d508ba4bc408183a3046e2034820821120ee3b743418ee10f021c0211bd0ff046e08d476b86a1049e16fc76d84db1b21065e177866b0cca1974337820503fe0eb4065892f1642065c22e82fb12a21c041e3876d129610f4081835d0ef233fa0cbc0cb075a08041028197122a49ec22f83a30cca19bc3aa41978196252409281e301ee30c40cb88f3122223cc6518ca50026009422b9009086a05bc4a5815f1c41065e0ff80cb129203dc09281e3186238ac6518ca5075a065c415895926a61fd43f48b2712a2115c8048439086a259c4a58339279d2c9e0928daa832f04940f18c31129203dc10083a71c72065c3a2895896430eb40928201040a2c841d1845708ba0c3a590c0cb075a2c84332866f0eaa20ae3a18201040a4a8c48a8197217620ac4a44b21819623cc1d6820503fe2c841e6894b086a0d6c1ae81570e46046c9758966964323cc488c3d312a120de66982af19dd0bbe41b80cb04a20494009801b12220bbc59180a511e602046308c5f164a2c844a84b2588ae11d48044b23824a0f84189491184a204941008013003608140ff8911284a4a8c052491188be49ec33282010cde081448881910eaa0eaa488c1d304a20494009801b014a23cc0408c61201211d49bc4837819603344a98251024a004c00d81ff04024ee405480c3122209440928013003607fc10093b90152030c1298261106e3b32488ceb104b63aec41bce3d1c1e13b42958911106d0bbe12880c3024a0804009801b03fe008414c94251c7a383c0548ed509da37ac76c81230a0a0bbc41b92089643118c12893809627032c497437f862e0dfa571c0ef147d0b8e00b800d01cd054622d8629274250ac97481d30eda10e4876879708f60b8c0a84ac59932079a561c607019a4552530c4450f09297e223933d229929762b3916293af156431d49cd82f20ae24e2c111236126be230810f03d526b60bc84550571266e1318f14932f189c2b2864893273f94909498b8c064b9a4bfd42b11ea4ba237cc61d2299161e213921908d515e630a86f90eda074c31790470af213d42a590c712fe1ae42c3878a92ff13d42a590c70d7213e24bcc4251325001e3149137000e1e224b9c449255d25a626388ee928b0e4498c42cf8062095402d92d504750b0616082cf083d244614580fc921f4b2448149098eda179437f8701059a41a2165c2cb2011241601984c700b64a5247ac0b70092001a470ce83237a14aa46fc3611d06268a35cc6e10d7219c2237cf0b1c7204ac6cf412f825e11bc0ef47ab8c461eaa45ac7e7117620468e98ca701861ba44f047ab88aa3f547e88b9d0f2603c438592ec8d771aec174864d0491001e0038fde820b001c0824117800e) (q (ReplayFast.packedGroup 6 0x1416041f3800a07ca495c61b24650cf6002833c893300f424c480984ca202248fc6752245177e26285de87670ecca0a4905887e247a46cc60b24711c1e22b870684f713bc13d467d851619f2457c4bf199520860028f2a900b001468747a5800a344a1b4c44b06d11cce9d08ffc8e4300f48d643ff888a315a1bac0051e95000612f800084d70014135421b87d2086a1b9c5672542240c0eb81d50962036c014849f20f50ca627a856724f90c7e1948720863315645a242eb8c760b7e43e82d79fa25032155c9830c6d0a9e3b691588277080476981ff1d8a0a9c11b82db1c7604e409b813b1b423834786825500b631cc4b486a51e2a3bd48888f00854f4ae449482011da60b5433586650e2e3c8416d8fdb209908de11b8f2108e607d43cd42378cd6199417641f58cd6199417681f504a22c8c49e41f593263c840c981f51b3a04f470381431e0e0a9c09c8e37016207fc75f803716260c6460b82370ee6110416b82df0ef23c7417582ab1062319438d833521350bae01b837285bf07fc4958962854f19ac32e82de83eb3c840ff8ebf1326064c5898237080619940098021054e0c7c6308993162607fc75f8f2103260a9c12a82d7182e11040fa42a783fe3afc0188b1304aa3c8418c8993032608dc335865d1c6e04ec09b8f071c0e0a9c05982df89fe141c3818f16854f38dc1758c171042265c22082df12da07d60fa8425106102ce15380b306e741ac83b41f596263c8460b88211326064c220840307fe07d471b82df05d625da0fac1ff1d7e3c844c982370cca004c01081f5063f381c07681411e0e00c412a831909fe185461889050f163c5c777831f1e22132c273914925750c7e8ba9111096e443477d41f59e4207fc75f81f5063319fc34183751e2d0b5e15382d7125e0bf44a441f5816207fc75f803104aa018479087730cca07d463287ff100a201c1b988af0f823c448a888d9096e1e948ba8319063e1ccc78e4c658422084c78b833506eb1de478e43738d4201843ff88071fce1f0411d915106ea0dcc25b84c31e3e3a442df8efa98c3265c4d44c3189fe04f42908d9d1dde09544824c1793263c840c98997088220fc60b8997084a10bc4a84c1788d626a2589c66b0cca08041768ece891307fc24483f126d12b0e3039154932f265c2398665132e197456182510da210e43b68201040608140ff841f08f21bdc6754ac39372264a4cbc4390eda080c102899719fe107a4cbc99305fe115c4bb8995132e08bc4dcc3071285265e1008ed2932708dc47548f9a00a3b4211bc237206623e248fc20303fe26e247cc8f9132e247c34b8928923f23e44cb820303fe030c06680cb1362264c48f49b1884a111c30e8c0b08d604a47ec48f991f226a24c9c915087e26e211bc237132e23e44c989a9133b180c9db4237824a23e411b80af061d08de11b88f90f41265e11b866b0cca1974337933291f323e43b682f705f60494009802101ca10e422c90090cca197410081ff19a6322c58986d125c123e647c892911f2265c4bb8125186203dc2398e3a932f23e40928c3108721db480483a1194525f666b8ca305b633ca4acc4252845241e938896287430e84494433f88561442127c3d1256908de19f85d1049e1e5c60b820303fe241c4ac843f05a61bf411b4959804a004c0b780a507e2065c6fd8e550196122211bc797046d241e3cb8907046f170c11b4907887a08140ff89e10ffa1de42c98362867f17441278797182e1db419f843d120e26a219fc013004a05bc19f83f1032e03346fd433f8eda080c0ff80a5087e0b4c3bc80cd120e37dc7048ded067e25f2483c203040a03346218c8b27f123fe2238c42849f1744332865d0c4e183c32485690d9e265c60b81250eda004c101801b040a029c4ac9211075a3184632843f05ea093c20f8441133a23fc5618906933b31a44ce8ac3136131a60418da098cb183c335865d0e060294817843d07e13186335865d21da0c04381495983fe080409280130036029c332865d0d9e256247cc1d30eda23e262ac42508d621043f493311381305e09280130042039407389cf8dfa401c27a85650b224a024dcc6fd05a5264e2ab89c08327100c10181ff0606064c169813d132526660e483f29327199432e86d1040207fc4acc497128524f610081ff1d9e3afc12b8f108327064c1818473127a15442b6814312b224dc4898c0b127d24f6166893d060619ac33282ed08e6264a4c7c20103fe394c72f898f1ca1264e3328549028a006c4c9809f096a172c3d04993828a1524009801b09b202aa4c7ce5b1bda39649618e56930b109430381dc8327117c166893d060619ac33282ed0326050c4ac8942832746c4332801b004a05142a481930356027c25a41938026006c0c984ab015524f61818473088204e4078811112792566332820103fe256249ec93d135125666f78496927b1094332865d040207fc368846b092e20fc9e9891287071ff43138581070524661008203040a335c7698cd9235d1b4e23c8ed288d305ec917883e838b170c0e243ab907e210441887e9054e4fea0e2c959089219bc3328755040208140e283ad078e0e9c1d181711022100c22f83ab123226149098fd325790eae10281ff2691071622481c51326273a0e2c4490cde19943aa84250cba0804009820503fe18244c7846912f2) (ReplayFast.packedGroup 6 0x131c114820d1dc600047618129007a447c9938e391c16015c282808b0e421ef2114d11f08dd083606b8d9f04f23a4c02c803b1de6131c094812b1cc200f404587bd205a43a4791820d1c160bc46868ec2841b00ec8c78ef28253035c6cf812b1cc206e40d98ee304f23a4a06bc03b1de604ac730803d19f620840378ec325260b541068e0b223e38e4058867d1e16141409491cd1e3e08a406b82af1e3221ec25b84db0cc63bfa114c5050d0a1f243e3889f10a21bcc5168f19096e21ea106c06f0452447c106422989da4b32106ce391e16083477f84db183908360958e610d6a083427790e11e45083601d8ef3097243a4426907d2232051e8e68f1e825704ac13d8d9e8257439c785803b1de633ec03f8033098e051c749805902563b0c8bf833d23463b8c03a8f23036e11bc340808b0f7a40b424a85030a0a3c641378e0a8257439c0954147828e07ce86d8efe828f33ec03c833d1d8609e477186b5268608a401d8ef321ce3c2c263803300fe080402e8b1308de023475a87bc82570834785812b00763bcc26381f30a06051c9c8422999f633f412f8ec3009e3b049ea82e506963fd2106d11f1c7107ce2568f1881530a2c6cf403b8b2602a4771803b18c23c4a054c03b1e2602a40f7c69f03de3bfa054c03b1e26398467d8cfd041a3b4413882ad1b3e08a40178ec300a61a6483a81f304d639941138eff00ea01e470582bb098638e474986bb024e06cc0544229841a3b44116803b1e2609c41568d9f04c6398411483530fb908b61068ed104e20ab46cf803b1e26098c1164353a082112a156c04709ca073c7a34229896e09c42618eff205644cc80991211d2508361068ec300763c4c12b8229045b19ec73085911e46447482088970d9508a61068ec300763c4c1168d9f008e0a1c114422d80763c4c12b822d00b6130c2658eff1e1614cc15687ff1fce0d4c11c444ba23a164479140e98caa03a4287858b074b16b425a43538a6a191213ec6550941083601d8f1319f633f4029827d041a12dc2c585810452367c26184cb1dfe0e948c58f0a845312dc0e780ab105e01c478584bf1dfd0836029827d25b61a64113803b1e26083412e8d9f09ca43d43f79042841b014c34c827d044e33ec114837508e2399470591951e4600ec7898e61041a367c2728b44841b19dc106889b238508360d881b307e60e3474941ef8d421a747688f1f00fa09c486f40919e1622bc71c4089a1423b4201dc03b0d16398467d8cfd09c602440448d9f0a9a46da044ce61007602447858e39011244548dd86d481533d2478f4089825600bc02b825105120a0413a8ee31d863b44225833901121ef40c290411d26084c86d864b1dfe13041a9409189c638e426f92cf1c163b8c01a867d1b3e112c0548251050209d47618339012102a626f8e0b0d16450c32891150d6a3c7c77f8ed104b22a72048ced11c72015c26f8e0b0a4e1ef43dd90411fce08341098211054a192c78c82390122191201dc03b00ea3b440f780a8894b138c36b403b807602a676184e30151070e313904681530a0436b403b9cc200ec88f8ed08077070c6cf825500763bfc26788cb0a8214d42cf8f1f1e161a9c05481371c1619fc78c8f2d05123b8c45385b91d2500ee01d8cfb19fa129429c8f0a894b1ab40e18d9f04aa02a4260908083df070c6cf8255006201cc74985930b22398479181b302923a72054c0a91e26070c6cf825503de0a2477184a5096e130477f88cb0a82164c2dc859f1e3e39848008e92894b02a478981ef05123b8c0e18d9f0062016c12a844b011e1eec88880a381463bfa225c1b90b2639820f7c0a91e26138c0548f130386367c12a81ef0d1633ec67e8a01127204b4705804d016e1f6c25080290a2615ec2fd862b11963bfc05187ff0b260ab62c88e61223a3c8a0f7c68b098242c477f41c380d604e41458e0e815331a4705804d026e07bc6cf806b015212dc63240a980d604dc02682570d4219ec3658897112a41047f380a31dfe134405480a7050e3b8c8318f3d038507be6348e0b026e02dc2da8f19009a095c350867b01e233ec67e805b0062132c25292bb0bd23b8c44b889511320b548208fe70f8221b4109823b011e0a9415682a9062e112c85588330f5e2064289851f105a2104887837f08ca3bfc0b8817d00ee07bc23884cd0b5a3082634c0f118d2367c02d84cb025a102e639840a98d301ac09c84e5008e319605482871dc631862c887678ece3c8a0e1ce6103863a4a62bc5411c7130c62998f0a929714cc78f48639a1a3bca2adc80710aa34321abc69d04a213148cd8897205a19e44a5916700663b0c13f8d9e869b09442ad88631e464a2c4338357069a3b8c9b1891f84ca367a431c69d0cf211fc392886303f232e4768455ba346476c79183510ece3b8a248c5030d3a131433c84910db6213442888a1113a219438886f10ab6114c30092ae9173473478f8ee304e60984761804507f63c6427284eb1de63c2c28187671e46468c79c8357069a39849b1803d054a22e4814891e982f01bc022826a962723bc0318e0b0a2b23d4730450d89421454286908e9007004400681aa86e305241b881b503111abe35792d88cff141c33f821110061bca54ec2db153a43748ea4af589fa409c97249838892186c57a496d8ebe475a4b4c4251d9124f638583288583)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec779800f0992367c2628f0b096e073c427400f80763bcc0008f13007a367c019804f1e160174771800f0f7a40b468e8ccf0ac213fc78c8e0b1e4e0b3438287790ecd003e02e8ee3000200ec01e8063009e13c47858ef31b3e00cc0078f130cf2139c4048e391d26019c02d8ed104021b041739343008a09a478f8ec30d3a0d5c28286cb1c16225c47a904120c63982033c00100c600ec01e804f09e2367c02e8ee31de63c4c4048e930b7200cc0078f0b09ce38e4047853b036206e470588110a2901760008063007600f402784f11e163bcc6cf8033001e3c4c05180fd00ba225c44c902d0f8234746678561011a13fc78c8e0b011211ba02ec0010076028c779800f23363c4a027c06309a600ec779803d1b3e00047898eff00ba453c025ccc510b5011602b8c56807b003c01d8ef300023c4c33c803d1e320114785850302ea000478986a10d3a051c768404589d6018a01ec3fb1d8600f478f91cd1da2013c03184d9041900f601d8ef307f63b0c00780011e2619e434e885c801f00f478c800f0096367a007c0451da209440008f1319f633f413282631dc6003c761404b807a3c640228ed100c609440008f1300763bcc037804b1d86098477184d909d6073c77f8f0b111e382c5168d45109a38e483e82e7229e25140338e92809700f4054404580023c4c12e82571b3e0fec761403d84a2018c01d8ef300023c4c33c803d1da2097412b825b1b3e3b0c7718045039e136427588871dfe3c2c71c8503115e351442d8e0b205a0b14866849906a2398201ec06300763bcc0008f13007a3b0c1318d9f239a13ac78f84911e1500f6031807504a200ec77980011e2619e467d803d21be3c7c34e86db182e09ac6cf804b1c160864284884d10a2215483e88a1113a448c37882a5069a035a03ac0011e263b8c45c891e807b09440008f1300763bcc67d8cfd002e003403a806f00fa38e46cf8eff04ca3b8c83a812b058a0aec70586bb007a0862095d0750446089c1a386550cae40d412482a30c99003e34982c725b60894007800d069e0d1c12690350cbe0a8c3268246811300ec77980011e26104c02491a11cc1018e0318d9f00763bcc0008f13198a0222094c0011e261a744a5408980c6367c0008f1300763bcc42d88a301120944132825d04c61b1c7718ed11d86035c67d8cfd190e43cc16a82e905860d3c78f92430e221b6c78c40fd80b60164768902b1d25035e9058efe814700040f78f128113225c3de803b1de6000478986790d961a7c34e8eff1e3e00ec77980631b3e00cc0008f130a8238e42738c3080c7022476880a31dfe035c761827300de44fc73080fd00c63b8a07ec0891da2473413980a3039e45cc417854881af09b4022803b1de6307444881431c1638e46a28f0a81470224048ced1007330741398c8702320b9416a913306ce1b048bc8e392026167c037820100023c4c49185b91cc23a4c0a4805f00723b8c69181b5064e062401487dd008a41048318ec28073307470580b100763bcc01c847f19f6305c87a8ec3024a07dc3d6408980023c4c0448ec3008a028c128825b1dc6024477f80710be5024601d8ef301123b0c0008f1301460fec78c80d71c160864426907d04b63b8c87a91730286024206bc0011e26028c12d88db1dc5028e0448ec3014602a61fd8f188147022476180011e261a8401d8ef30cf21b2c44b902d0432382c0518eff04fe04f46dc40a380763bcc0008f130d42399a044c0011e261a8401d8ef304ae04ac44b919a80c70004789803b1de6156c831404f80763bcc75a885a807b22c478f40018002367c27786d70152000601d8ef3007a3b8c00084c7259e3c2a000c03d1dc60004768805b00763bcc019804f1d86095414492cf1e1623bc70580631e3e43ac71c8137011242c477f8f3f04560b5478c82cd061902260008ed10d4e095401d8ef30d0a00cc0fc847f0d0e1a2478c8f2309aa140c36d884d10a2215c445889d0f661bc4394821280c700f477180011da2013c76192cf1e160a2401d8ef301fa3c6436b84d509ae028c426404f807a3b8c346828321623bfc01e8ee300023b4402d803b1de64c9c9678e0b1e1604b4150403d80023b4402d803b1de600cc12c804f007a204c3e0885f011e06dc74990db0419013e0318ec300763bcc25b84bd1dfe1acc96c403d80023b4412c805b00763bcc019803d109a215c3e1808f036e3a4c86d80a2807b00f477f80631d860004768825900b600ec779803300fe013c71c81290a663c2c237808d01123a4c3278185092a398428182811a063c62044c03d03e5013e01e8eff00c63b0c01d8ef30a6a3c2c14093271c16141410c88691e32340c730403d80c63b0c0ff80011da2096402d803b1de600cc43a91d521fe3a4c16a8367011221843e1803d011e023473081b1024a013c0a680d70d522a0a06bc0631d860004768825900b601fc237812909d21aba044c0010111018e06b80630f7a04ae816812a841b428477f412b8076218a094ced11e3e191487b406380023b4402d803b1de6035c0318e6104b200cc20d8e9321b63bfc0008ed11d3e452c2ca8f2281af0004768825900b600ec7798033096e12f42638eff1e161acc86d85351d2645d41b68f2322961ffc7f382350a661912000c275000100f625e8c5a8003439c0958e6100763bcc06b8d9f1e16) (ReplayFast.packedGroup 6 0x11040fa80130222118471d89a905b602a418189308027011403e8d0119fe40240fa81ff1d8a19ac332865d002619bc010870301da3c6c8178e0d0bfa183c05182af0cfe2574212942f1229006e00181ff1d8a039401580450cd619740098021080610fc95c870301da3c6c7068943055e0bf406b8952800703f44cb80fd00ba13d4022856709fe009401581250cd61994100801b014a04dc09482ed278612dc0fa812b0006363c6c086a700c20b6c11c80b3101d000e25b84ff040207fc0018eb11c5a00c402b81010119000e25b81031c5643ac00192be820712dc27f8102825708040ff8eb91b2e38cc76588ed00c21a9c16d90948253017402280a5026e03f43b68567004a049409490090efa4c0c02e84f5008a159c015866b0cca006c9e1871705fa250a094c4ff0cca006c4818129096a170c3d04129896e08040ff8cd719a6339c62f810391da04063df80b390ca157a052c9a9014a104407e804500ba185452e876d07061e82052c04502020bf407e805d0c2a29743bc877d0eda1dcc27f80250056402421281d318be029400d8c8f008a04940ff846b191633dc669883f0d0602cc41883350e36426c109410181fa011402e81010ace009489e410181c2241207ec79b01cb00ac4dc804480bb00ac02289b900ba1e6a06bc9a9014a1e144b1405d805601744d484251352112423588410fd2258c94489c080bb0174022866b0cca0804101820503fe064c17c8303054e10fc49882d3026e1c5c4be405d808a19ac32e807d0e050096022866b0cba009402e87030606028202ec045027a04e40a1802b024a19ac332820100ba17bc83d912519ae328c645816700c202c467586a10e2e0b54880405d804a0174022813d0272050c33586650cba039406b890920d218545d7870105da0b2a072c66b0cca152486382ed0bda189c8bd900881af199432e835909a201b2012c045027a04e40a186650cba00948b1852b0bca179c1ac916a804b011409e81390286080c0ff80250812240c96082d31a7a322c41b8952804b0114015802500fb0c0c4a1402580ba011409c81430cd6199432e807d0eda035c80482ed0a920d6405092eb004902860158942804b011409e81430cca0804009802501420a1c145809d02de263c8b693ff074e065c24440d7808a04e40a1802b0cd6199432e8013087a1dfc3bd894305fa028404e84a10e2e004c012816f0202167203ec79b00bb011409e8139028600ac33586650cba265c17f8307060a11dc23989470e0224bc03e8a5d12ce33bc804871727c900ae022866b0cba080406b80e5027a03f40158997060a11dc239870100fa29745908cef00ba4022015c0fd008a039409c814304a208040ff81030bce17bc20485f90dee00ac2a5812b0f1644bc675410384a2035c02280e501fa04f4332865d0cde0814094830b02561db409681030efe1df452e86d1040207fc488829907a2028a097c537110a2cda096c045027209440a1866b0cca0bb43d085490cca004c00d84d90156172c25a412b8f36035a094c045040608140c982a70f3503f606b8479008a039409c814304a219ac332801300361e6c3b681cf01560fd426c843d12061524176900881cb08040ff8b25092d035e128820103fe2c8c7628f1504ae3b4a054c9490f0a25ba052c445088e245a051c95101aa267a048c9c31fde3cc412e8f4c811f18bc89240898d420b3a03ec5e50bce402201ecfd11faa188c01e81e680eb1d1c00040678e8a0002027d1ef281901164c989d90866264c02289d3009e07144d4404f91d6264c32e80130cde00840278435086e24cc3a080e512c6032c704404f932619ac332865d0cde019c0e9841100ea0bdc39e83a1009d01d6335865d002607fc010870101ca258c41b8c8a80cf23ac1008067201221dc66c807d19ba01d4129899512860c04052407d88f2340203ac36704023364332866f19ba0dbc3ab8cfc80cf23ac33586650cba0804337847108ae116c22c8237132a1cf449483a112ee4c347168e2f05b20da2022c0671352264c4ec860111d60804101820503fe01d403e830105ee250c4bb808901860b4c374861b08a624643bb822f117626547ea8fd108ae1be43c889290e8601141d140898c0208048e987e71faa1be449481d308b618bc8048fdd10ee33640788255025d01f64758013004203944b180cb1916323480484731c1901d603389a9132623ac335865d0402004c0ff802108ea10d421b89890e0203940528963120e265406587e7062e38146fb8dfb1bf20aa41b5883080cf264c4ec86010c6223ac231844908d6211c41e87a319fe3404a0589c925423152031c1712751011623c804480bb201469082531a65013e6518ca520110116100801303a640242f68d270f4a1e2412a8e47190900f690f92f480771d141c4921280730e6c1ca841e801f017c05887ac800300ec77980011e26003c25b84bb098a132477f8f0b1b3e00f401c817311f100f60008f1300763bcc00784c91b3e131478584bb1dfe00f40b98ec2807b00f4771800f096e00ec77980011e26131478584bb1dfe04a42648d9f008a071c0e58e931cc2418c3ff8fe71e7a0242022c03d1dc6003c25b803b1de6000478984c51e1612ec77f81290992367c038803902863b4489a80a71cc2004483187ff1fce3cf474985b90a6a417a01ec0011e26)) (q (ReplayFast.packedGroup 6 0xdb20fac42b03bd008e0118c4e830319648c6417f81d6038e2088e0c8047008c2e880e2804705fc231802282ff05fc11a8a4682ff5044011c023185a312c52382f703ea038c0d88a47206605fc30e8b0c82ff1804586863910fe10cc93687e9117a1dd480c8957279e1c8c5b4815711ce2dd422685a102fe0604204942c889715649364023948e30b401183d70c022f3481f8b0c883709949f6402388b6038c523879924ae008c5cc91df0e5a2fe2011c45b0c5e10dc01144138e8e5162208c0cd01962e42205c61d0f721be20c2ca590fd221fc0c2437780da045a071c0e3189d0b2e1658a9a869f1c4445283a281c7095c071834f01c60ddc5238b0d088e310c6224377a066038c12b834f06ed07e63cd8b6e801f07e4007440983f2419a1d7c1f90e4d0eae0fc87b0801707e400543a383f220e21d0c1f90ca50e6e0fc87a886ef038c5238c4504da2f32071cabb01c630b20d3d16f034d045e2c0904681c7095c08b80e3116a0bc63d58b0c81c74ba4306856505e2030c36e86e92476013407190c085e313d431481d30c1a1ff484785cf00d9004e0098536822f291c08b9033161a0bdc1bb92b705221fa43f888c7194e24040ffc2ad1831045e5238257179a07fc58692e9188a29642b187f105e22e644638fed0e46045c1ec80758eb201d460c41ffa61a1fd40ff8c4481c7173c27a862903a6183403685fb0142160407187fc8713191c77a43818f3620aa12bca4704ae0e0411a43838c1247d21c0c257189e5044616436f8c360dba12bc257189a2ae4523860901de2afc5fb4377a5fa29645c842f185222fe20fac5510aae15645cc8c45187207d49954257989e291c1788c4f0c36180431b887d10fe3f443f488bd23ce4f3c80c8fed1536055c12b8a9085e3180430d83770aae15646228c390c6e0bc443f43778c3618043f98b99086e0ddc31c887f24fe11f460c437f8aae31121bbc6010c3618e443f87e906e713f45fc436f88923b221b6d3c110821fa4938436b93621a5a1b4c4791d650b961ec82e486b349fc57942dd88aa4c3407b829323ee1d0c16e43578e8e2bca1a9c3bf045e3d6492a824700f2473a1a8c21721721c1a0a8c62908b610e43cb802302a10d3e1d7870e869b0f4c9ad434ba5ce0d1e97f8888867b111482b42f18fd222f48e98ca701861ba44af42ed90fa2cb2173c4551faa3f441bb883085cb10d4190920705590b6619083db11910b4e21391e71f9e4fa208dd2bd02362e72165c75900e90b0e37e9302855f18c49ba411b83f21cb402f82912006046c462814902c21edc0c491d3237e1f72156c7f5119a4bd495e82a98e8605c410b42a388ae0a861ec80c483f307e430184850906186c1c7428381861ba452e427b8c5e04442b3912484f303544c041f983f22752138c42503061884562426f8afa4cd2136c4451885097e4df863684af1c8c4734201905a0802111d2a10206075c0ea8cdf021a088a126c1130205092681188810c75029622d80a48217042c939423988be384211bc60117a24062050c0a1208d08663a28218814315ec05042358f3e0022116c22f070108ae296858484330f343b44201919e4bd20fcc201135607e410c822d090208ac11a8167124108d610c81f9047208dc11a42398c1208aa11bc797105508d610c8481125a059c11541f98432170ca15817103f218242e8815113b508b62e186070456272a0fcc4850906187c43881f88457121424084830c3e1d1443c42298f2e02ba113c7ab116908961d787e28447127c014412989ea18340e9862723ae048497681290e2a4f8c2de806d0bf5080622482010433170c4e5420d8e5a0f1c302890a80370d9c00d42058eb20002101c04700e2029a00dc7590035080624284810e8a484c30f887283ff1fa452c41f9890a12043a285aa83eb13d40f9c6e9262d027e04f814483df109c9c287632519059e0b39023119e50320e5c7ab107d071621a9098833f3e146f082591ed9065e1908986832704ac813833e830b18142434175a3ea4ebc1bf41738aca43120b3c5d90bae1d142d3414787760f041da8a8a82773b5476d84bb1dad04be307878a802704bc009412d84a6024a022c03f008904ae2ff848682531594863411f95c62faa08ac6270aca455a001c00312d9040e00183728203000c2bc40fd80061ae2003c003000d0396001897e81b7000c06d40d780061d7a059c0030e3102a60018712814b000c36140a38006047a050c0030d510236001811480fb000c64a40658006067a02ec0030ce100a60018028808b34343428eb680570194882402580061b8435b85430ed50086210936480371d240004013910a37f2001c0030056080410181ff01ca004c4158021015e006c49b893f061624bc212860320663b14224891308d620fc1d58fd51fa20bcc1bb845d1269006e00180450cd6199410082fd1da6009400d8e3a804b000c02280130ace008478681ff1d8a0804769861509ea00ac09280f1027204dc6d08a5d1c1a41a402d80251dca0a2478a84cb081500966d081ff1d8a00943c38f25087a0cec4c4402599fe1db43c0900903ea1a94780853f0b2d0086001804501ca028417e80208037006c9d1402193b226a409d897680370b6c4bb4013800600ac022866b0cba004c37f8f1b00fa2c82009c20100063b4c6808cff01ca00ac022801b2012) (ReplayFast.packedGroup 6 0x43ec16042a985522a121aad0b723710aa631d887d1fa23f54572835511ba4af497a82a9175106f61e681bc80c73f447ea862b24d64af497a85f100c5143e9448a0e89a703347004131826203c49c6433d8016186c2b585ff0c7221f419e901d060a12262ff861b0c7221fc3f48473a5122b5a1b8c45314990d56572941717610d2e2ab89ee84e3113413840fd8cc203f21a2c42b06890c7e1aa84888037167c00d40c5838a0312101c4d10405002e18f865b156a002c18f85ff0695002e00585530b8a2aba155c603084a0aaa1a6c61d20fd0cf622a833c868f10cc45f887e867b12ac3158fd51fa207a40f380f102e2205c8c1870b0f2a170215dc3f91c4603c415d431f9852002c554833d09a6154c2ff8c2515fa28e45de8451256e0ae41fc8c0702e203c418f433d89a630a42ff8a3902224724239400b8c06167c1a68527067a111c005861d0c7221f443f88891faa1fa4424850f03cd002e223861d14fe23dc2ff85130c7241c443e887f11123f543f4884903ce3f2498d846d0292017c1b880350192002a19ec527069a0cf45708a4d0bfe186c1a386388a4f0d345de450f884a3f240da928c869b143c1a686030c3618e443e8fd50a4e114426d840b03ce03c40b885371c624ab438582db0e8619a48ad84ab00da12c4318879d0c3618e443f88bd186630a451c905924ba2e145f18cff1da60c0c8d24561946e157e9448a0a8a6f143c31887a1109623745f1431f895615ac481831e8a4f0cf457e450f95520cf46058a5a8a172a8c82d8c0089db15ac40b42c98a660b2220dd059247a1bbc2ed850a872f2a8c555905914dd0cf619e84ed072e04448e484490cb629ec301841a867b13b4301861b067913b61cb81112392180c239d27f180d0cae30d832a88371d1c956439da45a29b207ed0b701f90e5e18781c58a1e0bdc0e24395a4fe27a215dc70b102d066e2f8819a838b171c0e284ec848f115c4de41c5848e106c2af8a03072e18c4287841b0f3207142e286d6838b14fc93d862b08e611e43b68437219e0b1c15d90530a4e0e740e283950a6e3cdc2f08f390f15157e20d82470a1e280c23c85c50dae02b488144eb9bb63aac0d98e7a848f171412384ea8ab7368412e8ed289531ab425443978b8a02b21c9c39305910e5629f8c87072e0e542ad42478a1e0bdc123453b8eda14ea2adc53f22b644a486f90b7234d14ee3098ebc848f171412343398cb21b6218ccfd11319091e318850f048e15cc27f841b08f201b41528799200e0c642ca92a10b2232b466d8cd319be0ce42d943198dfa13d4162901f25d63a5a123c53b0836143c23c8473048e3cdc9e286d700da18c43cc855b28360c6437e9007219e4bac79c455b8dae339c76c8f031b2e09942bb86130a7a3bdc2618b44848f18ac36b850f25f64e843c4927b015a091c88183191db23c0c2dd8765000114ee20d850f0a76171c056454da39a4d3229dc6d708f210dc15286311b4e0b1416690cf06323c0c7828d971d7219d4a019077100e21543cc861319121e2c2c88ee888370c0428742998afa0a6218fc62b063e15248c185c10ea614ea18fc4ab22d50a663a8831e84a70a64129825b2759094e75d82531d99067e0cf841b1b7e09747ad45438caa1e9a171c2e31b09150630085ff156d14fe8189255242a091c92f93928a771b9c38b45398bee389c0364537a206433c6438005057600e42e0452b8aae2f22293c005086e0aec8d74345862e057c1a245158a2a3c5228fc43b1ff11476212878c8a2b12ec78045138c36507a287c86b09d91426023919289db340467f92a10b8a139e31884e689d718c40368cff2542139a274c44527c1139ea0d90d889c707542bf44df87e2051c9ac433d884a0cf226dc61d0a3913560a383f11db1051e26a814707a60f1c54444d5828e2a5c1e68bd489a7155c614449992e6501450b441b8836067a244c00527650dfe6ea85df138e3e3a193c3f306c10b0e224845328010a9e950905d00d909066ed8e4d024e387a0f6c559183d066e29e85c08313108412040f5864e0a9a079c071161101ae0538f4500d607b2046c62d08c23f743c4819b011903162408a4700ea008c05784d30912234203ac48100461e5c6258a4700ea1fcc5cc407589020bdc24080230f2e291c6258797018a01d4079855106fe0b0c24c40f38c36180c1b381b126ee18e407991e1161903163cb843900ea115c07a83d9018903d655d85cd17f1031607a9361018903d63b69305057e4baa079c60310fa21fc7ea87e9173a1be407a80f312e22e9495e9409029206240b0800a818b312c30d837f0c062c3431c8c4510fa21fc7ea8fd10fd21be419f8ba5245a03145d644d3819a31121b4c3cb04120da2267c7d110f912662ac8c3886ff0dfc62544959fe248ea240cc2d09322c34223849509021eac41f93868933125424084cf0046120424a830f09ea189c307876d03a6159424c44cf8b9e04a2256c4f50eda126680386fd20c9125e1e983c7152112566168a47030e3112248c6e30a9512261668e0c890f10943364481948e120449d4485903a10842228293266e4762240c023148e30b4240899d09160dfa241c18900171f7c0054481846a2e6223fc61b24d9054e0a9935488eb1bec37a805c88e31c2472a446f89f605ea22cc747180510463a38c1886db1d1c59842358892))) (q (q (ReplayFast.packedGroup 6 0x12c62e41ef86b207bc23d861b0bfe18dc43f87e90552155c28742a982fe11ec20582a90bfe186c31b887d1fa247a443f87e908721db430d86352512281c50483d906424c1439f92eb06ba1b9481c41ef86b211ec30d85ff0c6e21fc0f785570fd224749448a1083df0d640bf85ff0c3618dc43e8fd123d211ec0f782a98bfe186c20d863683df17fc31b887f0fd20aa446b81ef0a02284223dc17f08f6155c972887d1fa20bdc244447b82fe11ec2ff82f70c3618cc43e8fd10911065e0ee81570e7e065a244d3b5143911ee30d85ff08e718cc20dc87d1fa221fc3f4837282ff002c0bf440b801605fc2ff861b0c6e21fc3f4887d1fa226b44fe83738a220fdc909417f948e01d4062817e86b30dcc1ac901d0c3217fc31b887d1fa247a41c9c37b180d0dce0058c2d203a0d66005861b0bfe0d644d68afd0bfe18dc43f87e9135a0c142394359985a0dcc2ff83590bfe505c60c43738c362c342ff863710fe1fa443e8fd11faa4af497a81710e86085c1b943478eb2019a160c7452809044e22889cc8017002c1a34063907e4f02005c1130582018c00591912066180c0e289fb15a211247e5406380c60b040e28113001628dc5bf86031f521fa443f903308362be21a5d1f517b90b06005811300c60b0408791c907250b0603181130696115403186310f42186c00581130c06106c43e888908163f547e8884903d2079c97a879301e205c43a1870b26520b0479a83ad08da30a220dc61d0c6d102e444884910fa3f5403181130c3a142c21283d325190e4e301861b0c6e2224424927f25be30021a5c65b15f1018e031834782262ad2031c00b2066018a060c0c114890686522926f1729018e30d81a1038a044c0318ad124de27ea031c1a100c61714a0d406380160bec318863b10fa3f5403184d308f64af42558479015a106a164c1570e7e239a08dd00311763f5408d4113801640cc08941efa3ea281a089c1130592296a089c61d059217fc2448113038a0d2c20541138592002c1a3887d1fa2493c38581ef0aa6044c55741ef87260b241a3887d091218c43d081ef19fe3c34031852d0a750e5e9448a7483df0d1c44488490c3a17fc1cb91d103dd122616481a1069606842ff861d0c7221f47ea92bd10fe1fa47e8845509b60714164800b0c6212342ff82d525124bd43a1817111e20e7410b8a6b03ea50240b0815b001d102e31c887f0fd24a244f1836b14dd07be22a861d001618e4956887f111222f442482f9072e07bc53b433d95ae1bbc58a42db8ef23c22164c33d0816122416d81c50591102e00582db038a220c3ea84890816155c56b908905f62b22244c87d05b618c4257848889a7067c2b944af881621f416d81c5001618c4246c0eb1fa23f545ce924f01e21c2c03189a1095614b46d382fb015912263d0847b833e139a20dced9036e365a205c87f0fd20b6c0e2850e880b117484c42db83420e4c20282c905b60d1a202c39303421014164c33d10fe1fa490283d305911016005845d0726068431887a1068e0cac190884b10fa10141d687d0880b2224424887f0fd24a1c944928d17090e4e17c800a867b186c19e43478c3a0cf62ff863686570bf416042db90fe1fa495b93f507a618742ff94170c6e21fc44487e9109211b49fa42c98c3617fc31b887f0fd2153c90242c187ea3b9415dc48d07924322089c11309d90a8630e92f683430bfc005419b8aae2872098d28901aa0ada01ec4531fd5002e301803d0016071430d863710fe29143f480c19f522e52005c03d1792180c005901d007a2c2c01e8ab5007a002c229861b24fe4abc92c8c150e8605c410b92f717e900f601e80c10aae066c0988563149504c60cd803d001604c45e9923d203a2314572883d167d066e06085570aa615442ff82a1038a281450684530c5612ac0e28e23280a0aec93f870b0e8627cc5048539102e389c85481d30342066a150c00b02620c145af41318182154c2a8803d0bfe002c229901d0262310415d8b148263186c2ff83470c6d030601e8131054203040678bd30bfe106a060c2a10262030401e8563143d0a8609880c1038a2d7a098c00b007a03040e285ff0c3618e443f88bd0582102c150862d059217fc31c88830faa033c09842c9830a2e7a160ca4b247a283a154ca0920b228ca150cb15247a2b5a060c33d0181067e2558062818318ec43f87e905420cac36b800b018240742ff830509120b04228925909b605c40cf8f0d0c5614fc36982db05923c820cfcf0d1dca050c29f8da1033e0aa2160c5ff150a505c16042c9a1de0b22150c32b0dae002c060901d007a17fc31d887d060a1c1424482a124b205c420283d91e1a3c5478d8901028618ac6d083931da6097446e8a66880b115c202847a855306dc53342a18c7621f422b848905420aa21c9cc870725101620287d086570c1c00540c1807a0302160d28916b10aa654288dd175100f62e2803d283618c42b9863b10fe1fa40e280eb09a6143a01ec5c50bfe002c80e861b0c6e21f47ea803d0aa62b7c5578b03255e505c95e8743181e05c410b92f717d900f62ff861b0c6e21fc3f4887d1faa002c80e82a908a6388c1608063173a12bc25882db060a0c1c12586d3007a0cac9448b78858317fc30d863710fe1fa421c8a5b08e60cac46e8af715da115c975873f07b20c848c0835d0dd2) (ReplayFast.packedGroup 6 0x3243cf81b102a63e1c1f6825b1e9e08245fe8bf317c22d8c30293ba84b709448ed8ea31c8a3a047e08de30366097475783911edd0966008800d035d08b6116825904b609946d942599ed609646ee422d9f0636ec12e8f5682a708b40a98b3c85672b541958aea845b0f241e78be081f303e410580f9060a1e84425822c85071d84000422d845a0c1407c4279801a05ba116c22d04f206c426f4279850609e41bd8afa84f308b42248278850708b4617845504f3311c1d08bfa845b03e418280f909160322105c0e10dfa082a100c0e10dfa2972059c09b016502760e8809d26c506ee27d846c82eb181c0ba4153878a2ca207cc1bb01f230bc0a9820105060bfc1f38c1b16a20efc5e7822f068614fc763420181f230bc14181bb065e09e460d874716a22af41de8177040208b20ddc0f9185e054c1ec82830339054e5fd828316a20f2c98080f9185e054c21c82b31d660f8460d834325f606ec588432f85fe2f3a159c6132481054e55e8bfb079a0a0c07c8c2f157a02e45a88bfb02a62e6a141c0f9060e30ba13cd01d1621082e30a8a5c833b0c841ac416986420f641ac415388f20eaa0a5c32107b20c1c1ac40f981f24cbc0a58c1b07762e6c0a58c1b084630aa0a5c0f904f2311c30a800301f211742248b9b08462c440a5815306420f743e882d9107e119c5a8415382962fec39d8348829703e4231937505662af207cc279188e03e42878b1081f303e460d8b9b179e0a4c21180fb89a64c2207cc279188e185407c81eb162103e65cd8bcf088a09e4623815327822e6c13c8c47157a0a4c22284230c2a20fc4208fd510622e7495e814b01f203ec9bb8b9b08460a4c40e82830ace2af44e8812517f64c04242833506660824105832f013a0f8c061816920d239542cd8dbc82a72f3c22286150eda13d49e0883f1faa2e744ee80f10a02312a08cc461049a054a087c1110c5e159c89280fd218d000e08791c90c5e475c27a85670a9606740cc90c701b6466408c9069093a000a0f5c45f022218bc0f584f50ace152c0ce8199218e036c07e8a5c8757057c10483ab1ca90cae1048ac6856706c423187a106550ac621e88f285070acc14182b08a1f4ae4088856708060402194c4f50651054e31781d309ea04440f585670bf6054c8c1450b81e224f2280c62b0653138c19444b18c2a1db427a85670c56138c19481098212043401480db093e1492194c62b0ace0ca486380fd09620bba242c7e9090a0762137c73704dd0eae8ed8eb285df036c8b1427988c613fc06482ef0c0e09e2177c4630f4213fc06484490c0e0bbc4258b6a8743181c177439b8e8a47b49da43438eb2146c0004107820e02740b281d081930324623431b87560e841d7831b06850a760868028819330bc067829d16a20e6c1e88425179e03242808b108193274406443c388920f0a280c37b18360eec1d88b9318950a7617e829c890f181c243429d86060a721cdcb510892093c17c8b9a853b14045cd416987364a9a0b2c16502d200a204fc56b013d09c614e922483fb0eec13841fb83f607f44184501979e298461741318c4a1db430781310a010fbe1da83ee86e311541b845018c1e1e5c32444ed843e00a2273c99124251246871814488cf0f442334483a67248f2069d27b02a1032630384491586034c064846d12f220fc7ea8fd106974ed4241426d81aa46a49444133885620ea067cabd069609b406782f7156a2a143cb860f0eda480c4f781330fea4c3452d81d325d250ac0a8813116dd04ce3f4833f10962a52098c52f0b5d033e87686e9156a29d40678a85052610bc09840cf94ea2ad43cb84390c1e0bfc4f780cf072e1f9c3f68fd50faa189c8198a5b173a03c424882fb0aa215a4099941d14cd09b61368aa9089212ae53a8785156912463c3902f0d1e1c0c370849084db139c1368ab5150a2aa45338267107e3f442229213157621043f48fd507a22434561898501a603242418a5b24f612ac54f4483a57a2e7497a814901f61d1c241426d89ce2ad45548a8504da0c0c4f744e785f227bc554844918862ad226dc5c3090111be3a3846e81eb0a6c22e80f489a70b9c41f434b957a2ad41a584d31582158c53a44d3956a0c1456089ef14b21f9c7e882f7150a114c257d2130b862aea255c53f09330fcc9a74409829210221a5cab515522af4224834b188627ba1a5cac115520d2c5f78aba869715b43cd88d88557110c15542a982fa05e457841a18a56286a060c499034203040f7800b0c621e84425860328160aa4813834a834312640f781a086b3184c53241a1a5ca21f47e8861b06b2068417b93b51791126600581ef1889030630181ef0182196c61440c1801607bc622940b10fa3f448f48c1503de002c6228499189207bca05887f0fd203048fa843708fa2fd224cd40b10fa3f441acd3b505fe2f22154c35905522fc2246c4351379122651780cb16e511ee21d930488370f6413b41bf810206fa203c3f31d0d0a7e14f840486e71054203835e83df196c0f743598e8a25ca154c42106dd07be15485ff00160d640f784810c3618dc43e887f1fa21fa41b9855e881708dc5df42a980160d640f784810bfe186c318863710fa3f448f4887f0fd21d74154837303a628ac8fa845f0e8a288c7fb8498855317fc30d84810c6e21fc3f4887d1fa226b41b989f88097)) (q (ReplayFast.packedGroup 6 0xccc3cc81d5083a068406d8222821b052c0058631021a0714005843509ea4bac425873f0a76105c67b830d08f20d9466d835d2866256a086c7991b61036e247810d01b641ea0aec4330c3a0fe40ae82b88337030455d414b8336052c8c88c2c83df0304552414b8336052c1579191032e30cc2198601134e114430e82b907f218dc078887f0fd217140ac806d0362040c06041a18c561db430a83288337023c1578afd28222c520cbc09b1751043e30181de812b055c04a41058336068204dc10f020a026c0478ae50c3a065c1828b5f07ce180483f85630c0222f49fe8bc90e460c1c18c4197811e026c5728601032e03140efc2df2815065e0478ae50c3a2d7c9378a1c820b023c087809b020a187430081b112ea2ef4223842705da3f5431e81e902bb05643f4887f1659056602f840903b9052e062830e820b504456e409b821e026c5e9409d80ea212a04dc5c726ee0cba04ac3e7086a079c0f4817101e2074404e8095013610548da8104821f043c0a58ba5021e29e40478b9715b5054e18280c48297043c53c80c1011e2b6c22a814b0c06054a0a5c10f011e2b6c30e81c5142649bc5ab410f811e043c0a58a4d032e0dc430183091502002c0a9c6430a160fe20a5c19701822b9430e814b02a6115c19083d902b9054e30e812502b2180ca0b86371766054c43f414b818218541008125029605620aec603099e18da0acc61d0c06505c31b849d12d621fc21784550fd207740ef82b907f205640ae800e832f065c060817f149a27941d582ea832f065c21a8ae5150a2f4c3008b3f282e21fc23e8bb0832f2b949b0861d08ce4b8c22a861d10fa21fc7ea8fd10fd22d0c3c892bd0e8605c410b8b5924e22852087c08f177a4644572410b8bfe0c22047c10b011e043c80e8bbc821f023c085810f032e07bc5d04197832e07be97d81eba3c20cba0cbc61b142e065c5db85570bfe07ac0e28473090107ae30d8a17032e2edc2ab926d16b5065e5de845b24ae18c43cc83c526c20c32087c10b011e043c0cb901d03dd065e80e86030c2249fc0f58baa821f023c5d484ab011e043c00580c114fe2a044f285ff03361864239410f8692065c269887d1fa221fc062843526c2043c19083d9240e2f4a0cbc197069210d45028a470c064b94217848510fe0c841ec87e9240e07741648a1e832f0d2421a84d310fa21fc7e887e90c0649c424e8b5d06420f64909920707ee065c5b044d3a5ca2f32255c08f02162ef20f7ca7d03de2eda24ed27f16b1121693f8a1488cf27949378a68887b2a540f78bf4811f10f480e808e88c347841a34459819a032c5b3408f811e042c5f1443d887a11160c880c4887b023c514861b084749bc5b6441386122a42050c1d301410e5e1cb8ab483db49bc53a408f8216023c0f6901d020e2e4c208c7590002103e3a2845883db023c08581ed08b6495c97d819100e907b651c845303da0fb61f180c483db114c0f6848107c7180c184c745255d07b6229860303a60c241f481ed134a1d0c95741ed87c60ccc2e281ec87c7186c301926d255a1d1c5b843c5814a1cfc82543bb8bee13da18cc8bd0fd210cc8e993cf0eee030c0ab86e911bd023e18c810b011e030480e8aa8811f0c6422986030ace023c3858e2286330c6406084530016180c55a89ef1576155c3a292ac86330d2418c43a191ce1cca18cc6030632212c16080748693074c199d2a10b8a01b218cc0230323180c160410b8322042c5d442578e1609ea047c111011d064612b81910216027c18c41918216180c0c8800b01820b045484319916e2e4c2128bf517f22f64530833316da0c0c59540b3a572103c4e292cb244a02ca0c8c31904ad042e12b810b03220d240838b93065d0d2600580c1076e2a020c8c09f03210cbe3ac841300010646231863126ea196ca088a86821f47a45d8410b84ae043c0838b930eb2063c000410788be0c8493c83dd03224ec40858106821f118c3189375021d063e3a28410821f043ca08832e821f063c08787ee831f063c18cc42506310cbe0608ac08563185437e82b0831f111406084aa831b109430184870b0e141c82b409f9726044431789c5031a063c2b390c701b6449404f9198863318bc088844509ea159c2a5870b08d60c6441f425784ae0cbc224834927820eec5ab434984ae0cbc5098463107e211c7e8883d125612042e289d717450cbe1d0832f04ae504450f432f84ae0eec11a8b5e84af0cbc12b8a28865f095c2228349065d0eee23181c509020ede30c86030c6e21f47e8892a8757155c55a425784ae0e8623182ae872320f4a054349818a186419543358b4a3c0212bc257088a1094235883f1fa2171c4958022854f18c42ea4257884a180c318844508d6210442387e9107a4c6c15392e504ad0a9e061800b03a60a9a199c3b707850cbe3018fcd16d90cae30189688193032407c80b98f3202e2064c0c9185d096e27a861120a242cc83440c997f603e40648c50841b159c912829d0289054e45e815281931124210846b108222f43f480c90ace13d465391d30dd24d7a0a9d20d0fdd03260648153060e2d42064c0c902a60c145cd415397f603e46178c510892083462340c981f20a94382917701920bfc0a98bfb01f20a948bb870504121e647a7415384a239146d680b91d4611e411640c981f20a948bb870504a2) (ReplayFast.packedGroup 6 0x5ae7ea845503f608f20b4c0e303fe2bf20b1cc370ac631020acd22d104a2f2a07fc2490b51038e07f815902c605a497d80eb148e01d4071416982b203fc2e3848082c7056407f81d30666008c240807508720e120acc59f08c103fe5c980ff02b20dec60c415981fe027c0ac903306f6023c3018163203a10ac1618b711756484c06a8293119a1ebc3f481e1066e0cc41cd4163a03a30020acd0330e76023a07fcb930036186c2349033011e40745c08bb9052604ca054c4010dda037a017c32d005e052a02fc5f90775016622883e2805f011402c85c705fa02a4301802f00be40cca088b0f02c62b2a054d03300be00bc02293770b8e02a430180fe81532b4c8058acd0c320aaa02cc02f08c6016424090330152017c0b4941115b100be02f9033005e0bfc57e402f80b2011401783e900be40cc30180a9004618640ac926f0c6e27fc4fc887f086a481c190860324de27da0b4c61924de27f20acc0590152008c3018045005e0fa402f903315b22b3ca05843510fe0974903405f865a01140f2816b00be4ddc0ac82d503d1058e0b4826682b3180c30e832d008a06c431b8603084a21f443f88891faa1fa4424863d02b2499c1e88b1e80bf05ac196804505aa06c402f816b02c6079417f817a82b3111c30e815905d905ee30e92e311122124133817a82d718743018637008a05ac19083dd08ba133a0b5c05902c60bfc30e860302d618da0f4c1b100bd05667ea81e903f605620f2c2fd02c505ae43e8fd5180e47cc616416382c618749714163808a02a40b184470b8e0f8c0114163805e0b640b1887d1faa21fc02280a904ca1fa49388a3082c700bc16c80a910fa3f440f2824c81531cfc022816b005e0fa41b292f326760dcc20683250646087405480a3270503fe217836e80bf0dac30184470c3a4f044ac883f10823f543f4863d03d24fec02f814901a2031c0b180ff0f961f5a0ffc61b0399079617f82fb03fd057630e863710fe10cc0f2815c805f011401781ff02d6212c975873f237a384c1b0423da57a003c5ce41ff83fe08f40179033048e0964022816b086a0f9c9b183210c06187431b887d1faa171c01191f314610966301861d0c6e21fc45e87e9065a01140d88a3b11c615847f6815d0e46113418c83dd1455091e022860313fe27cc4fc856307ce27ec123887f25ca0962123c8bd246a0c620ffc04502d608f40179033048e10d41f393630642098c30e81ff24de23f45bd41ff8c3a180431b887f10fa3f54022816b086a0f9c9b1832103fe09968f982598b8e008a0ffc8bd0fd2474c7f6825903fd098e3f990330c0600bc022816b047a091c21a83e726c60976190932484b31c8c18c42478c06096430e824724de187431b887f117a1fa419680450362253c0ae8a591fda11345bf87231b4a0f7418c42598fe62b3a126d21d16e1091e9378b86847b0edc02c8022839b11241954079819a032c568402f805e01662e38044805f01e40178e13109500be196804500f20f9c24083dd05aa18c43ce87591b4200040d88999039a3a54731814900b216940178f0122663b4c1bc86ab0fb208f20b2c321032a08fc0b24079a066011412380790b8e05ac975873f03a20d8412c924c80f3091c819804502d6171c2e981d100461b5c03c86190c0618dc43e8fd5159247cc59a4247808a4ddc22e8631062610d4712423f83ae0a7a03cd0cf220601e40d7911700223cca10bc591048d05ee58c817b162d07fe0668488808b0114196814b05f20646196814b008a18c40c882f70eba45a43d08cfe8337000474585a51ded064602282010189037e31b887d1faa21fc22a8e23255e2e7495e81e50db61a8c3a585a307460e3c05a84f2808b011406f80c10a8205fca05887f0fd20e5a0bfc00b0335037e06f82ae82d30e4442340df808a0cb40a582fb02d20cb40a582ff040205fa045c2010595015e21782b727f50116196814b03fe015c1538d01049a011202bc1ff008a12dc092832d02960b5402b813d027213bc26c8e0d1c763c549598f0080af07fc0228191065a052c24d85c51dea015c09b905c80af368401984b709fe124c42b87c3109a41f417e82ff0ade049471d814500ae037c84b808b047e085c78a932709ae22cc78082e922323c8211fc3f303523b940db8e94842f0bf467f821704ba098c7728ed31d8a090c13541ff8c621e84196814b05fe01120eec20106d901160ff884b065a052c16a8db1054e12dc24d8ef504ca1174246831304a208fc0228ed31d8a09fc14081dc84cb080401141ff8c621e640ff832d02960bec23c8359082e0c84199820100e9098622487ce848f3a0c2c983608447444c43f421784c209947628da1027a2382100c59f068d07fe9ba879c83cf3aac7c081b51cf5077678a8da11912202c4004119885e180c0ee4003800604620c8c32d2066052a084c61109ea04220a9c435048d052e04a8191032d044e74a84791d0d036e0858aa2813b180c08940958296054c0cb808f0296036c586809517320a4c21792890fce1fa417381fe812b023c0cb814b01b62c340f38c4508a2187404e80230c0602545cc409d9732114430e8603013a025604a863683cf023c0a580db161a180c30e8abb0c6e505c43e82a31831025643f87e910fa3f5421793fb03ba030c04a410d82b2079a06dc5c7021a002c31885671b62)))) (q (q (q (ReplayFast.packedGroup 6 0x4c244f540c78042027406080c703262ad2063c0c10c36180c31b88891092062c4f54021801602a417b860300ae4b9443e8631018e064c3d080a9013a002c14d843f08ba184c3c3902f0e6a11d412282f3267e008457c40c78152002c02b92e510fa0a6c21f845d0c2618c43d08787205e1cd423a824505e61cec005933f13f1023e047800a80b311249e0805908d5026e819800a8043059c010409595f22bbc3f2812a811f0bdc0544059884229aa02bc0a9001e0312005c0570016074c04780c106662f3402b8059011f002c5428057011e40740058095038a07aa04ac0e31509023e04a8057024a074c0858481011e1cec04d80570016031c04e840b011d031e0718a69046a29f204dc603024a186c0058057011e041431c887f0fd207ec0f740958016015c04a8a1d011e003c045827b14fa1c2c07840958016015c0478095018e056204ac00b00ae0254007808b0222068454040958016077c4f2405995ea023a005c00b0c36015c97b808e80170254005845300ae023c0e9860303262ad419983091575002e02c845300ae074c80e8603012a002c19981488017114c005409580b2015c80e81e080b3025404d80db00b2504427a8057011e13a442087e90c36114c3018fcb274a07d42a88559018641748288ab10dfa29c202cc057011e025404d805881b72aa404dc09b01290276318848a813704940f0409580ae023c0e9809d0136036c04a80b104f61c2c4c183331549025602b808f013a026c22989eb012a262a06dc4530c36022c4f6818d13d5026e04e861b00ae023c04d80db084227bc13d870b078e2e9a06dc08f13d62aac058811103422a9204dc4530116002e005809b148d0276229800f07da02a202cc12500161204229873b01b5015e02b800f00b202740cb85cd1499027602c814b15da173402c80570116003c30182c10206295a02cc059032e187497b805900ae003c542405980ae052c02c81090116040c150809c8213022c081860108a20c240078aba80b3015c08480590c06052c0f9820123ea2ffa100c7e9069907ce0a5808b09620a845fc410980b2003c560808b001e12c455d41038666075420e8109020507965288af515cd078622280a882b31cec50b410b8666002a04dc0c1021627b202bc09b02b22b940f084f508a6186c301820115ae0a4c93681e50196015c2a881f31605080618480c483c3026c0058ae508a62c340858b0a82b327f404dc1e1013611441f1815883c30784100810f018a2d7c30e8bcd0b8a112c5e242018c0640fc0f0412383ae048a0f0ca1d1452016406280a9141e10a430189ef02be07820ffcaf714620dac603419588760f7411f8165064209dc0ca84ec83f74cc45e441ef88563d52005c00b038a02a20f4c0a924de29ba04ec09d17f1077e06280a88323400c5a988ba82ff06444f341678aae2c2a0b1c45b238d000e3b68615000502c6196901d0b3e003c05840f193062a1a063c37b0401022e06382ff001e05fc045800f0016077c3a282eb02ce47dc2a884a301e200042cc8548818f003c04580c108aa031c0078045001603040b18a8f0e762aca0b1c08b08aa003c022800b018217fc20984210bfe432c04540c79546042c0b1408b818e0bfc007808b018229542ff800b14ae0dc418440c7801e022c0608045149e2944005873b14ad022e007800b01820dec04540b18c620dec3d083f1028e1d149b94095885621fc7f08888801f02a417c800f060a02a2007c61b0c0606c409280c70c6e21f443f8fd10fd2025422a82b907f250340ac800f23222f8a007cfd11faa180c21581f5281207ec058803502b6003a04ac61b0c6e2224424887d1fa22bf40c5892b012a2bb2063c61b0c0602a4063863724fe2224424818b0725003e1a5800e82f7036414e416587ba0592001c09f0005058e00581ee82bb1844177413f885e09b2050c62f0141041e09f810681eb075407a414b865a052a0acc32d0129026e196809a81b3036413840c183620302099c4dd0a19031e17c808e8153171c05480c71731046e8a0811a818f043c0718ad70153174c099861d0152031c9378a40818f04cc06381198c3a180c0d8825f0c0611540ae40c7826618742258163005e046409980a902b205ec30e844b085e180c0d881e10c6e058443e887f1faa3f443f493fb018e23a41a582fb143905ee30e844b145105663098119087204cc30e844b015200bc9208a290dae04cc0ac81fe82c702a4525415984121b2475d40a981520c1c08c40a9826605640b1842f0c0618745aa8563015207a20b1c159005e18c40bd8bed04121e6476290c3248643348ed88671346058a0bdc1590c621b5c3cc86c91e29056608c8133005e10e4309924102f605640ffc60308aa0c240f4c5c7169d05ee2e3817a826707a409980e313fa180c93887e910fe502c2e28b0c83d3038c0998b0303cb27f42ac847e8267174c08c830701c62c0c0178aed02322b2436b82d1079604cc1f08eda82b308240f241338c3610a44938ac915ee082418b922d0e8e04cc2278159119a233c14a82970e5e209c416834106fa08c4119831a83cb0da476241e18c3a088c31b417b8c06187431b887d1fa250345fc41698dbe1c4441a88a88213159c08441498612291a08cc16903fe180c2e381df1859034643e8fd5257a21fc3f48603085e04649fd80d10292) (ReplayFast.packedGroup 6 0x1e8c18180f8806b000c01a400b8006015c18182f9060a0f743d1800b262a4b3c2b580b88017000c18280570f460c0c0e781c9138a043c2e383dd02ba002c048410f86060c1402b810f0392073c162821f028a1f340bd400b8eb6002c7a88f7104aa37a20aec10301ea03c40fe80ee821f000c3d1856b01f31b5c05cc1551e2902d608780f915da02845ff81a101522f8a050c1a117c6043c07c8aed285605c421980b1152a02845fa901d1452158c2888b6d0fd60e7c18081bf1655028608780f915da4ba4a1580730c1202c454a80b517f2173c03680a1033207141ea8b2b039a21bc3f488bd194e1ba40ae80b91451073608780f915da18a43a2942b02e2074c82385750e19071608780f915da173c5f6942b02e202c454a81c5073e40749de8a28838b043c07c8aed285602840cc85cf17da4ba4039817101622a544608ca70dd2057451482252779028608780f915da173c03692e9285602c405a8803014106860588a95016a4bbc5fc415d8ae2057207cc0b517f202c45cb8a948007000c07c40cf8006033a0cbc00307ad047e001811e82ab000c0aa419380064c02004c003001106460019176831b000c6314185800625020bfc0031c2905ae0018a7282d3000c4e84167800629220b0c00318a1056e0018bd682b3000c609414b800630120a4c0031895051e0018b108283000c61341318006308a095c003185d049e0018b6a8233000c549410f80062fea085c003157904260018b76820b000c5cd410380062d32080c003165103fe0018b1a81eb000c56340f180062cca077c003167903a60018b4881c7000c5a840df80062f1a06dc003179d03460018bba8193000c62340c78006306a062c003187d03060018c3c817f000c51f40b99f520c045b640b7885e25ea05ac0030b862fea058c0030ba22fea054c1d302a250ac09892e8813b36840d98e62808302dc09a8040813715a40fc405d8ede1dc402e4095884a3162047c0bf0b11014e03884b4809b000c1a1402d9b223b6c66d8cdd099625542648ed91daa00b48c49012805b364476d84cb1db2255401685351c5d00b68818ec71b223b6c2648ed509963b644aa8cdb19ba0134406802d051e1a6402985310265013689c85331dbd00b666d8cdd0f8a41040168eb3006201344368edd054a145c95286910aba1c0c2c5800d0dc60e92016d4271d06410c6fd82a509fe049c0168d38809b336c66e8031042221b46fd82a50282224c026851901d1022e149819080cf187c224860900c6158c7ea8fd1257a2e7497a924f0e9a168c2ee80b502d101662e8805780060322022c003056500d600180b8805f4ce43ba4021800603ba007c0031275002e28d8003801640cc00794110042000c017800b05ee2bf2010c00f00060464022400f800600bc00582f70c6200d400782b11629003e001802f008a002c17b800f0042180c02b805900ce059c0ff874f0a25019e0018045001e27f202cc003008a015c007802f00160bdc04a89f8806b000c022810f00ad00860058003005e0a6c02282f7087618c4010879f19fe340420240218eda03d40ca4003806a019c80e8059006a019c80e8067006a022c010800317ca095c130400380ce00d404580030015019e033800b05fe00d2033c0210c36019c04781cd15cd023e3018035011600848c889ad02062f7a033c021006a003c54a40358042186c0338423018e00d2033c021145100d601a8059804250445f1403580422ffc01a80590c3600842114059818e019a01ac0670872186c04786030042002c0bf80c124fe288431b82f7006a27d406d91e500b1023e04780678042019c30d809b24de10f45b6809d17fd026e010817f0cb6288a033c02100ae4b9443e8fd123d22f6402b800b05ae4cfc0108aec80b3291c9378b68806b008400582d501a2281a010c02100160bfc301861b0c6e21fc3f484fd006a008493f800f152e051c2a740358042002c17f800b05aa0084092861b0c0610ac31b887d10fe1fa40fa940902c2056c0b584fd1112212400780350162253455284970a9d00d60c58a508043008401a80590c36180c31b887f0fd222f427e90190c36180c31b887d1fa227c4550926f23d2031453b4059801602a417b8057046e015c972887d1fa247a444488490316302201ac021006a016430180670c06002c30d863710fe1fa427e81f513e2032c17b8a7680cf186c12f4059811e00d630d8035039a180c30d863710fe1fa427e88bd004210ac0058aab13d607a420081851fda031439880df2066079201ac0570e76015c11b802100ae4b9443e8fd10016503499f8afe8043186c010803500b2180c31b887d10fe3f443f484fd072a49bc063839c80b302a40e2875900ce015a01ac0210c3600d4301863710fa21fc4448fd10fd2212427e805924de064c04d81e9031229b204dc0c523d2027454c405993d606244f440358152015c01a92e5032621f47e891e9013a305201ac0570c36180c31b887d1fa247a44958a2a8043186c01080590c0610ac31b887f0fd213f40fa9409006a056c04d861b018e07b204dc61b0c6e21f400582d502d6026c4ef40db8c361d140e9876d0016475c090862f02e2040482385510aea03fa063c2f700150166010861b018e180c31b887f11121fa442484fd01b601640f440db8c06186c31b887f0fd213f4444884913c6)) (q (ReplayFast.packedGroup 6 0x4c54182808d07e6037404a82c5058e004a06fcf751efa141470d40dd894a368c068c5cf2085026e068810906060234182820b01c2189c3fe89e10c1a0afc06e809b0ffa127c03687fd0c4e08340ea811681bb13d42b3813909ca011c83980aa81a30c0c17c8567262a0384046830501a2189c3fe89e107e60b1c48d84a51b4613941bb40d186060384046830500ae1fbc30882c724ca164c2c88326812b025406885c302b1034604a80dd06060be429f8305011a033c06880e90932037a074c5c30129037618185c301d102561818305011a033c0688065035203740778c11012a2bc2077c08d00ca0c0c18280cf023206a40774119855205dc58340ef819e034420340dd811a033c032830305f20c140a08b3b176e300457c856d02ee08bc98a8e8481a303441e783bd1801034659d83b9165d019603280d101ba006a068c5c301a10376088862f0ace03848639125028a01c426c919880cb019495c844101ba030c24340dd860a0344181837b011a13fc067806507a615b41f992b908822714088814522be121c76a85051db10346046830506060dec048c3f3000606349c54065811a27141bd80d906060c1406880651006170c048406586f60fcc08889c500ca1d6420780dd0b9e15b424840dd800606343cf8f8c81a30dec4e280d9060a03740328410812303644e2806505f20dec181924502220c1400180570f3e03bc10f80d1028a439c04840d1a632034407793d10295042618180e282031a5409740c986fe032426384b91b9d03266e284c11f2102362e880b88037006c5858101188a02345cb80ce80370404622808d019e032407f8c2901ae1d140a88c49285605c421a801b000230541cc83d9240e23343f193b5179206048f18b4b037e00ba06bc0ff1852023406780c9021205c4a158b0b02f2035a086c3cd206d04260848b0b01924af43fd88d3281a035a084c0b5019203fc61480a91892023414880ce8207407401741018b86032207fc08d019e032497780d78b86311205ec925023502362e880c8809b051c02685d114b501360a385c325de2c32024c00302c100be0b385d113de01244fe802f1496170c0a8804d147100be0178a3902ce17442e189ef009b4bbc523402f805e02d4396804d13de0f340af8609011a483c518408d805e02d4396804d13de0f3402489fd24f6492c523402f811a00bc518408d809227f421a845b02ce4ba4a1581d306420f6493d8a47011a1c8c91193bf06ba035c05e831e811b1d1402689ef086618240b38775249222ec1ea8fd114064ed40c0402f82ce03c402689ef02ce01244fe83c1089e0d9c21a84330c1250ac97480730b3e00bc5c1803b03561c8c18a814d06be0f942e7906e809b17440b34049809a27bc0b380ff009202345238745000224943ac925b149503fe02689ef009228e439d85c7148d01360468a4700920f3422a815f206d01260b380b5009a28e402480f51495012602480b481eb1e5c425404d82ce013450183d103761d14078c5c3148d01360268a0f016a11bc51883210092292c1ed873f230101362378a31016a059c0788a0305b228749848a61009903c622a8167049e4f04026c1cb148901260248a3905ca28c49ce92bd02ce28c475093970b9627ba024c4470866013423588410fd220fc7ea860911d20234523862127d60434024408d8b86059a026c44720190126223933d261d01161e983b0800b06e40cb80db037207bc02280e300920134046816b001211dc3b680050796059405a408d809a01240b582f70796067408c404d82d6001417b808c809305ac00282f7018e0efc046404581b606e40f7816b000a0bdc0d881030092061402680211d66049c08487f7008902360108192809b06c4024818500423acc104815b256e01168198044809303fc07883c10042013495b810101ea057c065808d1caa01246fd41038362036c0dc81ef02d6001417f82f703a2040c0fc810101fe03d41e6815f019639546fd804921821c248e741038eda040c0fcc3d50327064c7594103820203fc1e680cb172e336c6fd939b020507460b582f7033906e60fd80da82cb059413b416b85fe00e2002c2ff000a00e623c800902cd001617b81f92486219c0fd800908ee00149be9275032100160fd800905ee07e4866924308ee476c72281b9000a032c7024005a48633bc72291db1d46001407f816b045a074499682e1007107ee17f816683f30bfc0e441f591564a4c86741f39caa3644422921683df06040f6c2fb01b503f627a85650c4e05cc07e854a83d71594306849513c107969ec919902e5078631385cf0aca13d482884f900da2c9a0e7c65527b9048e03b81d30245060617d8301060e073c0f085c317a628745af80230e8a00040f28bc90aca045497680770d7a12d43aa84cd030207a6306923a83cb22b41fe84e683c310e43cb88230b860cba0e7c2fb216e0c1c50e8301039e07845e990ed0dc220ac38141e196be032c36e882b03c1073e17d830116be0c1c50e80cb0c4e11e43cb84770ff22f4c36e91df03c21cb4306856513c213d405a92c70a46164c0e7811683c32d7c3778bc883bf0cf458541cf883200141ad41b988f23b746cd81b91cb907360e2810a839300840b341c587a604aa0ccc31100061e8a0aec79f1b42266c762410f828e05840b4811b016902e62e983050006) (ReplayFast.packedGroup 6 0x2c085800f029223ec02a8146801f02d4010802f009204ac2138035018e002c085812b07720f0a005c00b005e003c01080b4801f002c017800f006a031c2e38149062e00e41d683eb01c6187c8538063070e05c48e7812101b5002e01a80c7001602d418b80670072036c0468035018e002c05a80490866022a005c03907d20f9c04d8035018e00e41f3812b088601242198003075a015c00583e90c12486c485872b0e4a038c3d1816905aa00b408286eb0ba6055436b8fc31eda08cc1a7400b801600f40058039006a031c0a4805907ce04ac0fe808080cf00e41d68035018e00f40a48067214d002e00580b5216e19840248003006a031c3cc90ef0e821d1c7e2400b8072002c1f483e706150236005810480cf00d40638171030626bc0a3405780ce052401a80c7009200e41d680570256109c1e14067807a036c01c803500ce02d41f4853e80cf012401a80c70c120fba02bc03907ce015a01ec2d5000a04ac0249371028e188c01a82d3018d00e601a80c70b8e052401c802f23d22354424803d000a00d4063812b0042062405a403d8b8e052401a80c723d22354424803d0a3a04aa01ec06702c20b542e381490072018c01a80c723d223343a784390eb200f4180835301c500f616a8035018e113c082830d052610bc01e87af016a0c5410d80a480cf00e40178773032d018e01a80c721a2051a01cc03900c60bfc06d406380c600d406385c7029247a446688bd00720124227829308623fb43d7803d0e460c5405a8435240100e602485c7029200d4063812b00ce036c05c81050526120c07f809f0071019e01685c7029204ac02482d5020a019c040d033028d018e05c8104807304ac2138147006a03ec0634035807200bc00480350f4100e60318056806b018c01a8039021600bc004808d028e001407b91f70e8a171c03a4039805e115c046814700c602d401c80810856038c002830105ba0412046c08d23c2042a046c37b005e49ec0464063804200bc061812b00920c8401c80a1028e111c06b8063257a4bd40b887432252100c903870e8143008401781070142042a031c021005e01244668fd100c50286010802f0006028206bc021005e01243fa8fd500c7481c031843b0209030e061901d028d030e1728048811b0204071808d018503061e680b4811b003c04180c1004202d40af814901ae23343f4808c81af4ed40f640c3804202d41e68021016a057c0d88149007239546c880430e123a1c0bc8239028d023605a842b03b20cfc061905d01ad020601080b502be04940d8803904a20f2404081f28073023422f8039001e4ae4017408d811a00bc06c810b07ba016206cc039025602340178049084e000c0a383ad18b20284087408d801e00e601c8003011902860b0808d0256109c3d181c51dca0f6c07c80a1028e31649468149033e20fa050d27b25de0522046c161011a02843cc8152811b1e641968009011902ae32c871c813700b418540958d4e454a02ac5c70692033c02a82910129024623c8dfa80ab074c02a84f50a76058202ac09100aa035a048c09524f6026c00780908137171c27f80cf0c5a116c0639399089e1d1c0ba409580aa02d2048c055011b015c0174055839200b42e3810b039240740e28349039240740958449000601240c8805480cb0f6c2c6404b9d5a37840d98e7e805b023404d856d009600b406780e10c1a4702016c04b0caa03641828303011a0fd404d809100ca0be415d85cf012a00b41259343003200340b78528805b1b5c15d83f5005902561fa856d0272153405590b70a91012e181809b01d203641828303011a0fd404d809100ca0be404a8109050a033c15d811901de3b5476b804b1b2104661828303011a036404d8109050a033c15d82f900ca024404a83f5190e173c016d103005a2d12084c30505f20c0c04680650122026c06c80950212082c1c041098b9e0fd4067859309420aec29485c3003902561fa856d027a04e42a680ab02e6025402384e5094102ae26c916d00e20e9c05585b9003902563fe80cf05760fd42b681251daa3b1c76b813b1bf6025476c40ef819e0aec1fa8eda819303241bf85df136d0366182811901b203ba06ece8f1b3606cc72e40d982320c1406c820b0f3503661638091064210ec06c85932535036604d808d019e0b1c15f82cd060a037408c861702120244190843b065a15b403280d9054a046c85e841f0f36345439c838d06c611d43e6815702da00a40bd84b3028a152403f870b03821f841cf8fd1108611b49278afc8237337c6698ce7191614142d94119a3fe026a06ec109060a03740778ee48213026c18283ad01ba47fc077d2eb0f350376048832108760b1c4b282768137026c04880570642000c046830305f20c140cc81cd01f21d7467f8ee50ad6042406e838b06ea0af40a2940702b9037618282f90606066404d8057024a03e44598ed30ab612dc2b582c5058e088478a8f0d1c1a3c6c858850702fe3c0204dc30305f20c140928143027a04e42a6819901f23c347698e0d096e13642728f011dea0256282817e81230254181808d060a024204ac303012a170c3ac81dd0001025618180dd042a04f4182808d07e60be42b69315013602542e7825307f6410c00940dd860a0c0c04683f305f215b498a80dd1b4603a62e786d681bb0c0c04d82f90ada))) (q (q (ReplayFast.packedGroup 6 0xbfc016829300b22d540728479011a033c048813d27ee04fc10381f4812303541ea8090807700ec027801b01d20a4c377923d1186207c070403b81d200b40058453060e2c7402785c31732173c2e88095019e0f5401d404f8016174480e800b01de013c07885c3161903c63cb82270b86313a027c0ef08f2002c3cb84770ada03a4183802d09ea03c453a8293009d03c600580e9060e2e5c07884530076173c06b404f94b629d456084510e8a249497a842f0c1202d4466804f0f5e1c8c10b84f9062a2582078ca5b07aa2b22077c82b001503a617f800b203a170c5e6874515ca4bd446987fb13ba174454240e5a3fe002a071c01d27b2069a070c42f24a5036e2c8800881b302545a740d7812a2b22069c0ab1479000e2648002810b021400140cb8aaa000a064c4c70005031e2628002818b130c00140c38982000a05fc4bf000502f625e8002817312ec00140b78972000a058c4cb00050256364800280c3018404a40af80c64dba00cc01904f1029600e870881430c2c0168310813f4e241ad827726da06ba041c0830005021e02380868117141c7974087a326040425040638c1e002a02bc0030a2a3bd202ac745148d00e60438002806b037c70b85031c31002627880c90007000c612800b0b86002c30580390c5200d4004805500ae4f3c0ab806300da13d422d81d30b060e82031c0b5006a015c9e7800902be2aba02bc00b007202a46204055801600e40548c41006a01540178a59186d015680e80398072002c02a8b0300ae2e5c078405780b2022a01cc00b01161e5c02a80391606015c05785c3013d015e01a8b030016022c87686e900ae2e3421780cb1f5248fc2eb89bb1035015e02a80391606015c050815f00c62f9a050c03503b602dc5e082f71711027e22a806317ce30d40af810c80af022c005879700aa00e45818035015e005422a809f02be015a04fc0b716ca04345c5408b80aa00d404583831881022e01c8bec80af2e5c5f4405580122aba01ccb030072054c172800b0f2e00245588b970b8630ea01cc015007100d6005803500aa022c054805715d1022e00580350fce3f540048057151a27742e18be880af002c07a805581162c0c02b80350fce3f543f4800b13ba170c02a8be88117002c2e187e718723f449da90331789015e01a87f1118e002c00480cf15622a340458fed194e1c8c37480570b86239c01c408b8012033c3f3800b0f56294a01ac0150fd61ed4414839f001600249a8808b003e1c8c0508151181e00d404f83b5068a10b455640a180161fac1cf801526a2022c00f87230f6a1f9c7e8800901a6027c050940d1559028600a800b0fd60e7c9a8808b00121ed400f872301a6027c3f38fd513ba30e204fca5304322c02045c00b00122ac461d81bd02e205e4a158b04802b170c00540098012170c004808b013e10ac01c845707c236248fc925b086e3b941e58015168e2c145c7830703020b745214015865a1cb418e8f2510ce39041348014813f022c5f6815300710026045809f001202fa04fc08b060e03e2045c08b01371e5c005408d8ba2002a045c08b0072170c3cc408b80161e5c8fc8c4116060b944da80bd0161019e16d8f0480ab4adc1568c0e8007000c6208427089211ac03384490016118c41f8fd100a9000e212806708c6022c0468c3700062c0a046c08b00ce002c5208b030c4611bc52f8c0f178a1eac41f826703162d1416c81a08117022c0338a41030e03fa045c00b0c1e074c3148565095a04a43b68067254202043748a41178a2e3406583fe810315940f5916303ca4bb2033c00b0ada002c0338c4101022abc97792468103002c2e58c3900721cec9bb81a080cf002c2e884270ee6002c2318aaf0f36011446c8c3880cb20ac0674063801613fc2e880cf0b862e5c61c4003801613fc0018c0f256e01362e880ce8007002c0018005107e0134031818b1849018e002883f0fce018c5068a25146a099c500806502ae2612031c0f723ee1d1426d404d809a2ed447f8a18809b002c00180050fce01b427f845d00c601349988bdb16fa0b648b493571672065406780ad275501361b38455141a289451a82f5009a2802031c00b000a20fc031818b1469018e00580050fce0cfa002cfd1281a136a001c6231e521fd442080630006047c05f818b229a0014098400380c6000c2b180c480c73ca442088cd25121fc4463923d00c61154a0685c31876480c9e08c2080c74a243f6881f01aa3ca43fa88cd0c461154a0687910e8e170c60780230902291c15690ed229a2fa43748bc3056a0bec5a04059a406000a02bc60d01ca164c7cb404d87a2002c607806d22d20134933883f18ce1ba421d823f08ba4d5c0ca829b00ae033c28f802904860bca02bc04d24ce20fc7ea92dd248d0136607806d053611ec02640558b86484c240404988b2289a01ec83f18d500e63ac8001006b1d146064021886a106a007c1b102be11c2005c00b006a031c085800f256e051a007c035018e003c005810b076601540a4400f816a003c005810b006a031c1e080210016042c01a80c702e205dc0be814702c60522010c021005e00d40638039029200f40a385e30b1e0c1c92a80db01c608bc3698ec6807b002c0858035256e031a01cc00b006a167c01c81a9022500e60108102801f02d4010802f009204ac2138035018e) (ReplayFast.packedGroup 6 0x3542a2869b1b0e024c3bc85f1012a170403080750ffe3f9c3a4823a80c3025c3c78eb880a7042c6cb8ee90b2639640d9804c805b014c016802b0a86039c35986bd0dd2019a029c0e700a6003c030406780ce0a0c7814061805603ac700801b019a00ba029c08d019e003c0158061054a005c07386e90f361de423a81430112014c75c80d10121022607380671e063a2c33b814300ea404c029817d1d9602246cb41438b6e09bc14c84d480c3003c030801500a5018600a809b0cce005c0738075096a1d5400691930e8a01820a0c083005d04fe29a904520bd04f6016801682071acc00b400b8206002a09dc783001504e6114800a809b01340054087810e002a002c00500150206040800a826f070c00540a98152002a068c0d1001503f607e800a826b089c00541318712002a08ac115001504be0b9800a825b23640054007800e002a013c0270015007e00f800a82574bb400541298ffa002a093c6410015047e31f800a8237172400541198c4e002a088c60b0015043e2b4800a81f3159400540f18c92002a073c6470015032e306800a805b00b42ae407d801601b403e87fd013e04d48cc92ec813f002c3069265026a05ca03ec00b00d204e40b940698016189c038807d022d018603080691bb2031c6ef4069800603247dc40619f3e37240588f9a80b72784005404f96de002a00bc6d7002e1b3a01fd06123a500ae015802e8053075c0ea802880771b5c00b901680671b5c00b91b88063404c07c402b8196006a00bc02b002e016c144868d0d161a243668251051609d40198dcb1f4a3d7c7a0803122961ffc7f3907d10b23e9c01f8f950a6a14cc2df803b1f4500fe32a865921fe43f408840338d121a343458033023e046c0308da91ba600fc8a58069009d018604f800a809f1ffc7f3907d025a43fc0888de906ce167c99140338d121a3434585350a6603c40198f210a6a1a24346865500c2013c76940619c9240f4073404f80c2013c76240f19b0604646da40e7809e00ec769404f901a41048a58f2480771a9c0308f3d1c5100ae366801700b60a24346868b0d0e1a2433982511f163cec7bb8f87007e0a2c13a8dbf1eb602f47bd85350a66392c0278f88802f00ec02d86871f7a002c343868b03d21a3401d8eb905121b343398251002e3dcc090803f04ea3d4c86d8ea501ce1ffc7f3802b1efe16dc05540e7801e084483b80e71c31005e343868b03d21a24346803b1d7219cc128800f051609d404b80170422452c83b8e1d01cf0a9407540178d1a00ec34580970d0e07a402d86cd04a21ffc4038fe70f82376c0788f6921b621647558fbf094e415400b800d00ee039c12040af801e03aa02dc05b00160a2401d86471db1016e01d868d0d12016c0058647024e3ae202dc2750516002c366828900761a3434586870d1219cc12880b5015e1e6c17d810106aa0ce43238eb9012e016c10990db0ffe00040878fe7005621646c5412786763c22092c10b1dd104867b98f7905160482087cf531eca1d8c7b3405b8d1a00ec144868b0d121b34128805b101a4104145812680b70a2401d868b0d9a0944145809300b60492049c10f1b5d016e0498dcd1f56016c42c86a70476035479e836702523aa2049c06910ea43fc049836701aa4c8c2dd8d8b017a3a9a094c5bb264503c60788f9c824f3ae404b8095229604967b98f79024302f46db409f813e0e2208dc11b1bcd047e7b180bd1b69046e7d280bd1f6904666df8de51bce372c6d48061007e2232089c1c7003b00747a2411180d212a2087cf5d017a3d82086c5b12339042e6cb80bd1ded00ee366803b0213006c06580df801e00ba060cd9301863b9a01dc68b00161a1c2a881e8801f002c06f800f0182005401d844902124ad400d842508ca0bc441f4109818200b400a8b9881db364c0638d9881d3032477540df81660f4c01dc0c10076005461640c18076003c05980c125de02ca060cb9715f902ce00585d10049025604a8fad1bae02f47cc40a19b423bd404fc0bd1e01025e75c9403007e370a04ac0951f26030c6e3409581920252007c00b0b86002c2b6837b138a03a405980cf1006027c04b80b50182003a04fc0df007640cc05082872595025e06f803b20660284965800b0c5204e413f809723ba07c404f40b38166037e074800b0c5200b409b91c51fba117c2e880de81d3002c083806d01d1037e7f1880301d9022e0628d96806b037c0458034820f173c00541058ada002a081c4cd0b8612d2048c0911b2d04061ec843506424be436b901704ea1c1a07fcef51e1a02dc78040fb9dea3c540638f0c81f323942df870681eb03d407c8eeb016e3be207cc0c7017e3b9a07bc62f0e6503d677b8ee901723c0a078cddb017a3ec2012c02500ca1e6c067800b01e2273c53a40e983a640cc08880e881e3002c0128aa908924f0441f8fd1095d009600580650f2e03c400a8abb00161d14067860d03a64ba4a1585cf000216fc03680ab09ea0784012811480cb019400540f1819e296c1138ac081d3159427a81c301fa16044d940e18106368206acf9b1f5e02f46ec40919e06000c774405980b2024204acdd1016e375a048cd931b3202e46ca405980b23bac05e8ef880b303140018ee6809f07dc35380610db6203440a83af1c7d00ee016803b009e01645cf404f8076013c00d80e9060e)) (q (ReplayFast.packedGroup 6 0x16e40d18064803f0234041801e805b02bc01180330035008e0848e0d01ce3802004cb9700450016083802d009a00ac004800500f20424619801b006600fa015c301005d0026046843f020e0024031801b0066004e073802a80130424031808d019e01e40278d97001202140438013003500162318005007900b6077802d0f361bf403f8591200d00b609a80b702720c045aa401f820e03e4096802f025200b42c8801e805b016c1808053039e04548fe812a803b00b4034801c805b04bc08e807700f900760168128800f0464003400f801e007201fc03f01bd021600782e28107003c0714081801e45c203ec00f28510016007800480f7003c04040798106037a024c00f009101d603c80de80e3003c6c2406f801e1202011c00f004501ae00787d280d3003c1014065801e243a030c00f154d017608c85848097003c8be4033819a037a015c119001e037c06780f11c1a043c17180e0801703e400a806d0056012c019811901be03e424f8117001614840ea80a318a5012e08c800f01f20054015806d009603f4091811680b300e4048404b802a00ce0258090805700cc0154037823203e427a808d01961db404d84e300b2069401b854680b3046c00140578d7e01aa029c0f904b5012e0468074801701a40054043811a0d4201bc08d012d002e268800a804f1afc013402d801e01c46c24017875202f2006c08d0352041c001c04b005a000c0d8884f036200dc01680e5001a000c00b804301e6015a00bc0171d29012e016808d012500de2f58002805b023403280e50006003474a80ff01f601c41469135002f3b940da8e62801b03940468003015a0a1c006812d0b26000c02380a700de50a4101802d001a005c74a80990b2202e402581e702fa014c73b80bf006d014e0da8f7b1f1601f47ad404ba85202ea016c0032086011c046820300b1005e1288088801b000c27080471d2a02342c8811f015a080c2c9813b00ba03e400a80cf236602e4015806102f20c040ef4003811a0034016800d011a024c0018f1502060282001c00d002e047c03686c50006012c641822a8007000c098402d8b26024c00bc09d1d29003600686c500a63684362806d000602c47ce8d5d002e02340164017811a043408b400d9d2a00346f080170d6a1acc3588db51ba6027c2d28379005e09444294017801a005c6f0400d9e1a01ec00680c91de90036061808d1d2a164c0068033011a030c2c9800d01960434078400da366033c006812d0366232c73b407b81920234042807b005b033c2c9802c80f703240428d6900da019a035c07b027d00ae007808d00d602f4240808b0226011ca148059005612840cd865922c21522035c06d017a041408f80e7090233fc04a8113008e01ac09980ab000102f607a80e700ad02ee09780ce80ef011c03b40b98902007c011407d80fa43fa039c435264206b4039938e816f094401740978b7206a204acda11e2a03147804091812a040c048408f8e8a0d5a003c05103a606b404780068117025c0454095812a0492019c0330229027e7db8fbf018637a204bc0b7018602c477c4091812202ec076408b9dee022c78140859b9602c47d04077813e01da03ac07100ea01de6c2812880d70cd474a405d808e01aa02cd429025d0156190901324a24f22017c00f011a005408380b9005e000402a8083010a1d14531402f817200bc0468107001e02b400a81110eb202ac06980590b7e1af402e913b096a1d5403b92730e3e167404b80bb812202c40744097823200bc083808d001e02b402c801501f208ac0678ceb012e330205cc107011a003c056802f1b261b5c6cc80c7012200e60738da0805f041c01c80e7011a003c056802f019e00ac0a08d96805f003c0468107017200bc041802481731604007810700da1b5c04680ad017231dc09b40b98072049c007810700da039c04680ad005e160424f81070222317c6cb80b9017e369c29e8d948173160408885fb164e02ea05bcd99017e365201cc107001e023401280ad1b4200e4a0c40538172014c05b80c31bc102e67dd8fb1018a376a05bc0bf00a5025e06c817901ad025606080b701923652049c0f9019d01fe06580f9247501f67f4911c80c3397406e81071d1e06d40308edc801701c4023800a80eb01c403e40678b0204da01bc4a3015a0944145827304fe0a1c7348e791cd639b403386ad0b22011c7a28e7d2852393c341833b1e7a2034820914b041e00dc1528df3025e434a033c067017e031c73740679cea02dc7384061801e43d2029cfb30162374a025c04b1f663e540018dd28097012c05c80c51b95012e6f080bd1f4100b603f84eb0162012a005c27d001500260078053232600b4073802b1e8a002486d80908013014c0168f450056464c07380090d0e405c00b86d701aa150c3bc809500120a243b1812080a7003c01680e70dd200ac02993ff21b616fc033854280a7039c016802b011a014c28480750159014e77b808d1b2e042c0628ee91e0603442c892a9002e1ad475c80151e120a9434d8ecb0d06200c1b382ce805b039c01680610a12003c01580531d15018601680e700c204f407a4061805a039c03092a901e9018601680e700c21b5c0048089811a02b2030c2c7054a0944030802d01ce01d614580f480c3039c015802d024e3f1c0048687202e00cc00b86b50dfe) (q (ReplayFast.packedGroup 4 0x41c00a8011006204042c980bc80070054004802b000a0144001800b01ce041c04840058362020400c800d0012001c001801108ae026c0b78029029e041c017806d07be0bec23b805d00be0012006c00703620292003c1070012116c036800700f2002c02c40038012044400181d3035a009c02e852f009d000e083800d036200540528002801b0054083800c800b0014005807503be1c146fa8d7d036e386a006c009086a00bc2c983e50bea003401d8043002100360048435005e0f942fa80bd00620032005c107001606c4017828704e6005c00983a7002a003a009c0150012002c0d8802f05f6018414580ab0025005e00580150021004e00b83a9025e4292008c205000a023a005c009035a06c4083807d008e0044017845b274e01c400583cd264202a40e9830100960a2c00e801b0e0a044405e80570069002e00581b1020e0072005c0090362002c01783e504fe004c00a807280274c84010810700d5002e0178107001206b402083010092008a004c009084a0054022806e8013002400d8033020e06c40888013021201e40d88d97010a008a004c0050362041c57e806d03a603e400e80670121001600281e3020e00b40658009002a002c03d400983c600b400f808d004a0054004401f80da13d407c80cb0136000c00f80370b5e) (ReplayFast.packedGroup 2 0x5981070012001c0d681d3001601e40368111000a14f400080390115000600a8003031e00ec0004007802a000c00840058222002422d8003036217c42bb80f68007002422b80030016001447383d902a6039c08380150202015406d40058012041c01783df00f2002c05a83cd1b21000e00180070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30645 : (runProg 6 (evenMask 217) (s30645,get4 s30645 0) p30645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h56 h60 h63 h64 h80 h88 h103 h106 h108 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s30645 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4789,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5654,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2332 45),(R (R Z6938 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z158,Z3760,Z158,Z158⟩,⟨(R u88 Z1028 88),Z4973,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6024,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),(R Z7286 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z324 u39 39),Z4080,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u88 Z1238 88),Z5271,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1928,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1928,Z1928⟩,⟨(R Z2782 u120 120),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z529,Z4432,Z529,Z529⟩,⟨Z1384,Z5458,Z1384,Z1384⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z6733 u16 16) u80 80),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3202,(R Z7711 u64 64),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z927,Z4826,Z927,Z927⟩,⟨(R u29 Z1501 29),Z5711,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),(R (R Z7038 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z186,Z3818,Z186,Z186⟩,⟨(R u93 Z1083 93),Z5000,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1761,(R Z6100 u64 64),Z1761,Z1761⟩,⟨(R u49 Z2579 49),Z7318,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4219,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1281 93),Z5340,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1969,Z6432,Z1969,Z1969⟩,⟨Z2942,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z557,Z4534,Z557,Z557⟩,⟨Z1407,Z5510,Z1407,Z1407⟩,⟨Z2203,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2203,Z2203⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7758 u64 64),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,(R (R Z4864 u56 56) u120 120),Z970,Z970⟩,⟨Z1553,(R (R Z5784 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u108 Z2467 108),Z7085,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z244,Z3876,Z244,Z244⟩,⟨Z1128,(R (R Z5052 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1825,(R (R Z6234 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u113 Z2617 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u88 Z395 88),Z4296,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1328,Z5376,Z1328,Z1328⟩,⟨(R u103 Z2022 103),Z6548,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2994 u124 124),(R Z7530 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4606 u56 56) u120 120),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u60 Z1423 60),Z5542,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2241,Z6839,Z2241,Z2241⟩,⟨Z3357,(R Z7836 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1004,Z4942,Z1004,Z1004⟩,⟨(R u93 Z1593 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z289,Z4000,Z289,Z289⟩,⟨(R u88 Z1175 88),Z5226,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1857,(R (R Z6312 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u113 Z2708 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z476 14),Z4352,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1357,Z5429,Z1357,Z1357⟩,⟨(R (R Z2055 u39 39) u56 56),Z6656,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u60 Z3054 60),Z7597,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4735,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1445,Z5603,Z1445,Z1445⟩,⟨(R u109 Z2314 109),(R Z6873 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3496,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z894,Z4801,Z894,Z894⟩,⟨(R u93 Z1487 93),Z5661,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6943 u16 16) u80 80),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z162,Z3764,Z162,Z162⟩,⟨(R u88 Z1033 88),Z4979,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6036,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4088,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u88 Z1248 88),Z5280,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z1943,Z6360,Z1943,Z1943⟩,⟨(R Z2786 u120 120),(R (R Z7465 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z536,(R (R Z4454 u56 56) u120 120),Z536,Z536⟩,⟨Z1390,Z5464,Z1390,Z1390⟩,⟨(R u106 Z2171 106),Z6770,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3208,(R Z7729 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z933,(R (R Z4834 u56 56) u120 120),Z933,Z933⟩,⟨(R u29 Z1505 29),(R (R Z5721 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),(R Z7067 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z190,Z3824,Z190,Z190⟩,⟨Z1102,(R (R Z5008 u56 56) u120 120),Z1102,Z1102⟩,⟨(R Z1791 u39 39),Z6148,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2589 49),Z7362,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z357,(R (R Z4238 u56 56) u120 120),Z357,Z357⟩,⟨(R u93 Z1293 93),Z5347,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,Z6496,Z1975,Z1975⟩,⟨Z2953,Z7490,Z2953,Z2953⟩⟩,⟨⟨Z561,(R (R Z4538 u56 56) u120 120),Z561,Z561⟩,⟨Z1411,(R (R Z5517 u56 56) u120 120),Z1411,Z1411⟩,⟨(R Z2212 u44 44),(R Z6805 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3319,Z7770,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z984,(R (R Z4894 u56 56) u120 120),Z984,Z984⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5812 u56 56) u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2485 u80 80),(R Z7094 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u14 Z256 14),Z3880,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u88 Z1135 88),(R (R Z5204 u56 56) u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1834,Z6256,Z1834,Z1834⟩,⟨(R u60 Z2648 60),(R (R Z7414 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4314,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1336,Z5385,Z1336,Z1336⟩,⟨(R u103 Z2026 103),Z6572,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u60 Z3009 60),Z7553,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4678 u56 56) u120 120),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1427,(R (R Z5555 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u108 Z2273 108),Z6846,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1016 88),Z4952,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5980,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z7209,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z296,(R (R Z4033 u56 56) u120 120),Z296,Z296⟩,⟨(R u88 Z1181 88),Z5237,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u108 Z1861 108),(R (R Z6320 u16 16) u80 80),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2734,(R (R Z7445 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z499,Z4364,Z499,Z499⟩,⟨Z1362,Z5437,Z1362,Z1362⟩,⟨(R u103 Z2061 103),(R Z6670 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7611 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4739,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1453,Z5611,Z1453,Z1453⟩,⟨(R u109 Z2318 109),(R Z6883 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z906,Z4811,Z906,Z906⟩,⟨(R u93 Z1491 93),Z5674,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6949,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z166,Z3773,Z166,Z166⟩,⟨Z1042,Z4985,Z1042,Z1042⟩,⟨(R Z1733 u42 42),Z6052,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2554 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4116,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R (R u88 Z1252 88) u120 120),(R (R Z5303 u56 56) u120 120),(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,⟨Z1956,Z6392,Z1956,Z1956⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7475 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z544,Z4492,Z544,Z544⟩,⟨Z1394,Z5475,Z1394,Z1394⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z6782 u16 16) u80 80),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7735,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z944,(R (R Z4845 u56 56) u120 120),Z944,Z944⟩,⟨(R u29 Z1509 29),Z5745,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,(R (R Z7073 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z195 1),Z3854,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1116 u24 24),Z5019,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z1809 103),Z6180,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2603 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4258,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1310,Z5357,Z1310,Z1310⟩,⟨(R u103 Z2008 103),Z6512,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2964,(R Z7500 u64 64),Z2964,Z2964⟩⟩,⟨⟨Z565,Z4554,Z565,Z565⟩,⟨Z1415,(R (R Z5528 u56 56) u120 120),Z1415,Z1415⟩,⟨(R u108 Z2220 108),Z6812,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3327,(R Z7775 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z989,Z4926,Z989,Z989⟩,⟨(R u29 Z1567 29),(R (R Z5864 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2497 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u14 Z264 14),Z3884,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1140,Z5213,Z1140,Z1140⟩,⟨Z1848,Z6288,Z1848,Z1848⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7421 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4326,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,(R (R Z5408 u56 56) u120 120),Z1347,Z1347⟩,⟨Z2030,Z6592,Z2030,Z2030⟩,⟨Z3041,(R Z7566 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4693 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1431 60),Z5579,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6853,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1020 88),Z4956,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u88 Z1637 88),Z5996,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2521 113),Z7251,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,Z4061,Z300,Z300⟩,⟨Z1186,Z5249,Z1186,Z1186⟩,⟨Z1867,(R (R Z6332 u16 16) u80 80),Z1867,Z1867⟩,⟨(R Z2755 u56 56),(R (R Z7450 u16 16) u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z512,Z4397,Z512,Z512⟩,⟨Z1370,Z5443,Z1370,Z1370⟩,⟨Z2071,(R Z6688 u64 64),Z2071,Z2071⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7632 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z774 u80 80),Z4749,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1462 u124 124),Z5619,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2322 109),Z6907,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,Z4816,Z922,Z922⟩,⟨(R u93 Z1495 93),(R (R Z5694 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z6984,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z177,Z3799,Z177,Z177⟩,⟨Z1065,Z4993,Z1065,Z1065⟩,⟨(R Z1737 u42 42),Z6070,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2558 113),Z7309,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4202,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1260 29),Z5316,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1963,Z6412,Z1963,Z1963⟩,⟨(R u49 Z2895 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z550,Z4506,Z550,Z550⟩,⟨Z1402,(R (R Z5495 u56 56) u120 120),Z1402,Z1402⟩,⟨(R u106 Z2180 106),(R (R Z6787 u16 16) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7745,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z959,(R (R Z4855 u56 56) u120 120),Z959,Z959⟩,⟨(R u93 Z1530 93),(R (R Z5775 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7080 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1121 u24 24),Z5042,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1819,Z6212,Z1819,Z1819⟩,⟨(R u113 Z2613 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4274,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1321,Z5363,Z1321,Z1321⟩,⟨(R u103 Z2012 103),(R Z6532 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u106 Z2982 106),Z7520,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z579,Z4598,Z579,Z579⟩,⟨Z1419,Z5536,Z1419,Z1419⟩,⟨(R u108 Z2224 108),Z6833,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3339,Z7806,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z997,Z4932,Z997,Z997⟩,⟨(R u93 Z1581 93),Z5960,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z276,(R (R Z3959 u56 56) u120 120),Z276,Z276⟩,⟨Z1161,Z5220,Z1161,Z1161⟩,⟨(R u108 Z1853 108),(R (R Z6300 u16 16) u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7436 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z460 14),Z4346,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1353,Z5419,Z1353,Z1353⟩,⟨Z2048,Z6620,Z2048,Z2048⟩,⟨(R (R Z3048 u124 124) u127 127),Z7586,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4714 u56 56) u120 120),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1440,(R (R Z5594 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u45 Z2298 45),Z6861,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3737,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1024,Z4966,Z1024,Z1024⟩,⟨(R u88 Z1650 88),Z6008,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2525 49),Z7266,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z314,Z4070,Z314,Z314⟩,⟨(R u88 Z1230 88),Z5259,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u109 Z1906 109),(R (R Z6340 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2777,(R (R Z7455 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z519,(R (R Z4408 u56 56) u120 120),Z519,Z519⟩,⟨Z1380,(R (R Z5450 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6712 u64 64),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3195,Z7697,Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4773,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1470 29),(R (R Z5639 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4795 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1484 93),Z5657,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6940 u16 16) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z159,Z3761,Z159,Z159⟩,⟨Z1030,Z4974,Z1030,Z1030⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6026 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z325 u39 39),Z4083,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u88 Z1239 88),(R (R Z5273 u56 56) u120 120),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1936,Z6350,Z1936,Z1936⟩,⟨(R Z2783 u120 120),(R (R Z7462 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z531,Z4436,Z531,Z531⟩,⟨Z1385,Z5459,Z1385,Z1385⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6747 u64 64),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3205,Z7718,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3540,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z930,Z4827,Z930,Z930⟩,⟨(R u29 Z1502 29),Z5712,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7053 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z187,Z3820,Z187,Z187⟩,⟨Z1091,Z5003,Z1091,Z1091⟩,⟨Z1765,(R (R Z6110 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u49 Z2586 49),Z7323,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z347,Z4220,Z347,Z347⟩,⟨(R u93 Z1286 93),Z5341,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1971,Z6440,Z1971,Z1971⟩,⟨Z2946,(R (R Z7486 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z558,Z4535,Z558,Z558⟩,⟨Z1408,Z5511,Z1408,Z1408⟩,⟨Z2205,Z6793,Z2205,Z2205⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7765 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z979,Z4866,Z979,Z979⟩,⟨(R u29 Z1554 29),Z5802,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2472 108),Z7086,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z247,Z3877,Z247,Z247⟩,⟨(R u88 Z1132 88),Z5196,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1828,(R (R Z6236 u16 16) u80 80),Z1828,Z1828⟩,⟨Z2626,(R (R Z7409 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4298 u56 56) u120 120),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1329,Z5377,Z1329,Z1329⟩,⟨(R u103 Z2023 103),Z6552,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2999,Z7533,Z2999,Z2999⟩⟩,⟨⟨Z593,(R (R Z4608 u56 56) u120 120),Z593,Z593⟩,⟨Z1424,Z5545,Z1424,Z1424⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6840,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3359,(R Z7839 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3665,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1005,Z4946,Z1005,Z1005⟩,⟨Z1606,Z5974,Z1606,Z1606⟩,⟨(R u113 Z2513 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z292,Z4005,Z292,Z292⟩,⟨(R u88 Z1177 88),Z5230,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u108 Z1858 108),(R (R Z6314 u16 16) u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2713 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4354 u56 56) u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1358,Z5432,Z1358,Z1358⟩,⟨(R u103 Z2057 103),Z6660,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u60 Z3056 60),(R Z7604 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z724,Z4736,Z724,Z724⟩,⟨Z1447,(R (R Z5604 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u109 Z2315 109),(R Z6877 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z900,Z4802,Z900,Z900⟩,⟨(R u93 Z1488 93),Z5663,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z6944 u16 16) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z163,Z3765,Z163,Z163⟩,⟨(R u88 Z1034 88),Z4980,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6042 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z331,Z4104,Z331,Z331⟩,⟨(R (R u88 Z1249 88) u120 120),(R (R Z5281 u56 56) u120 120),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z1948,Z6378,Z1948,Z1948⟩,⟨Z2787,(R (R Z7466 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z537,(R (R Z4456 u56 56) u120 120),Z537,Z537⟩,⟨Z1391,Z5467,Z1391,Z1391⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6771,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3209,(R Z7731 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z35,Z35⟩,⟨Z934,Z4838,Z934,Z934⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5738,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7068 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z191,Z3825,Z191,Z191⟩,⟨Z1112,Z5010,Z1112,Z1112⟩,⟨(R u103 Z1796 103),Z6152,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2590 49),(R Z7376 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z360,(R (R Z4240 u56 56) u120 120),Z360,Z360⟩,⟨Z1304,(R (R Z5348 u56 56) u120 120),Z1304,Z1304⟩,⟨Z1976,Z6500,Z1976,Z1976⟩,⟨(R u60 Z2957 60),Z7491,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z562,(R (R Z4539 u56 56) u120 120),Z562,Z562⟩,⟨Z1412,Z5521,Z1412,Z1412⟩,⟨Z2215,Z6807,Z2215,Z2215⟩,⟨Z3320,Z7772,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z985,(R (R Z4899 u56 56) u120 120),Z985,Z985⟩,⟨(R u29 Z1564 29),(R (R Z5853 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),(R Z7127 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3881,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u88 Z1136 88),Z5206,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1837,Z6260,Z1837,Z1837⟩,⟨(R Z2651 u56 56),(R (R Z7415 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u1 Z420 1),Z4318,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1341,(R (R Z5386 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u103 Z2027 103),Z6580,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u63 Z3011 63),Z7555,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4679 u56 56) u120 120),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u60 Z1428 60),Z5572,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u108 Z2275 108),(R Z6847 u64 64),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3690,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1017,Z4953,Z1017,Z1017⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5986,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),Z7221,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4034 u56 56) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u88 Z1182 88),Z5242,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u108 Z1862 108),(R (R Z6326 u16 16) u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2743,(R (R Z7447 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨(R u106 Z501 106),Z4373,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1365,Z5438,Z1365,Z1365⟩,⟨(R u103 Z2063 103),(R Z6672 u64 64),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7618,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4740,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1456,Z5612,Z1456,Z1456⟩,⟨(R u109 Z2319 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z4813,Z907,Z907⟩,⟨(R u93 Z1492 93),Z5675,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6950,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z167,Z3774,Z167,Z167⟩,⟨(R u29 Z1044 29),Z4986,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1734 u42 42),Z6060,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2555 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4190,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R (R u88 Z1253 88) u120 120),Z5305,(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨Z1957,(R Z6400 u64 64),Z1957,Z1957⟩,⟨(R u103 Z2829 103),(R (R Z7477 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z545,Z4496,Z545,Z545⟩,⟨Z1395,Z5476,Z1395,Z1395⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z6783 u16 16) u80 80),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7738,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z945,Z4847,Z945,Z945⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5748 u56 56) u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7074 u16 16) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z3860,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1117 u24 24),Z5023,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z1810 103),Z6184,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2604 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4262,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1315,Z5358,Z1315,Z1315⟩,⟨(R u103 Z2009 103),Z6516,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2971 u42 42),Z7512,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z567,Z4567,Z567,Z567⟩,⟨Z1416,Z5530,Z1416,Z1416⟩,⟨(R u108 Z2221 108),Z6813,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3328,(R Z7786 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z991,Z4927,Z991,Z991⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5954,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2505 49),(R (R Z7189 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3885,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1146,Z5216,Z1146,Z1146⟩,⟨(R u108 Z1849 108),(R (R Z6294 u16 16) u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2677 u120 120),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4334,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,Z5410,Z1348,Z1348⟩,⟨Z2041,Z6596,Z2041,Z2041⟩,⟨Z3045,Z7580,Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4694 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1432 60),(R (R Z5582 u56 56) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6855 u64 64),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1021 88),Z4961,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u88 Z1641 88),Z5998,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2522,Z7254,Z2522,Z2522⟩⟩,⟨⟨Z302,Z4062,Z302,Z302⟩,⟨Z1200,Z5252,Z1200,Z1200⟩,⟨(R Z1894 u39 39),(R (R Z6334 u16 16) u80 80),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2757 u56 56),(R (R Z7451 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z513,Z4404,Z513,Z513⟩,⟨Z1374,Z5445,Z1374,Z1374⟩,⟨(R Z2082 u120 120),Z6692,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3158,Z7689,Z3158,Z3158⟩⟩,⟨⟨Z776,Z4769,Z776,Z776⟩,⟨(R Z1464 u124 124),Z5620,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2323 109),Z6911,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3527,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z923,Z4817,Z923,Z923⟩,⟨(R u93 Z1497 93),(R (R Z5698 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6987,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z178,Z3800,Z178,Z178⟩,⟨(R u93 Z1070 93),Z4996,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u106 Z1749 106),Z6080,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2575,Z7311,Z2575,Z2575⟩⟩,⟨⟨Z343,Z4213,Z343,Z343⟩,⟨(R u29 Z1261 29),Z5322,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1966,Z6416,Z1966,Z1966⟩,⟨(R u49 Z2902 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z551,Z4508,Z551,Z551⟩,⟨Z1403,(R (R Z5499 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u106 Z2182 106),(R (R Z6788 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z7746,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z960,Z4857,Z960,Z960⟩,⟨(R u93 Z1531 93),Z5777,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1122 88),(R (R Z5043 u56 56) u120 120),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1821,Z6216,Z1821,Z1821⟩,⟨(R u113 Z2614 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u88 Z389 88),Z4280,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1322,Z5364,Z1322,Z1322⟩,⟨(R u103 Z2013 103),Z6536,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u106 Z2989 106),(R Z7521 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z586 u16 16),Z4600,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1420 60),Z5537,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2225 108),Z6834,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3351,(R Z7807 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z998,(R (R Z4933 u56 56) u120 120),Z998,Z998⟩,⟨(R u93 Z1582 93),Z5964,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z277,Z3976,Z277,Z277⟩,⟨Z1167,Z5222,Z1167,Z1167⟩,⟨Z1854,(R (R Z6306 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u49 Z2682 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z465 14),Z4349,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1354,Z5420,Z1354,Z1354⟩,⟨(R (R Z2051 u39 39) u56 56),Z6624,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R Z3049 u124 124),(R Z7587 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4715 u56 56) u120 120),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1441,Z5598,Z1441,Z1441⟩,⟨(R u45 Z2303 45),(R Z6862 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1025,Z4967,Z1025,Z1025⟩,⟨(R Z1655 u80 80),Z6012,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),(R Z7271 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z317,Z4072,Z317,Z317⟩,⟨(R u88 Z1232 88),Z5263,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6342 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2778,(R (R Z7457 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z521,Z4422,Z521,Z521⟩,⟨Z1381,Z5452,Z1381,Z1381⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6716 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3197,(R Z7704 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4775,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1473 29),(R (R Z5643 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4799,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1485 93),Z5658,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z160,Z3762,Z160,Z160⟩,⟨Z1031,(R (R Z4975 u56 56) u120 120),Z1031,Z1031⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6028 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z326 u39 39),Z4084,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u88 Z1241 88),Z5275,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1937,Z6352,Z1937,Z1937⟩,⟨(R Z2784 u120 120),(R (R Z7463 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z533,Z4446,Z533,Z533⟩,⟨Z1388,(R (R Z5460 u56 56) u120 120),Z1388,Z1388⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z6764 u16 16) u80 80),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3206,(R Z7722 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,Z4828,Z931,Z931⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5713 u56 56) u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2409 109),Z7057,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z188,Z3821,Z188,Z188⟩,⟨Z1095,Z5006,Z1095,Z1095⟩,⟨(R Z1788 u39 39),(R (R Z6112 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2587 49),Z7345,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z353,Z4236,Z353,Z353⟩,⟨(R u93 Z1287 93),Z5342,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1972,Z6444,Z1972,Z1972⟩,⟨(R u60 Z2947 60),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z559,Z4536,Z559,Z559⟩,⟨Z1409,Z5515,Z1409,Z1409⟩,⟨Z2209,Z6795,Z2209,Z2209⟩,⟨Z3317,(R Z7767 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,(R (R Z4872 u56 56) u120 120),Z980,Z980⟩,⟨(R u29 Z1555 29),(R (R Z5803 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 Z2473 108),Z7089,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u14 Z249 14),Z3878,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u88 Z1133 88),Z5198,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1830,Z6244,Z1830,Z1830⟩,⟨Z2628,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4300 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1330,(R (R Z5378 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u103 Z2024 103),Z6560,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7536,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z599,Z4616,Z599,Z599⟩,⟨Z1425,(R (R Z5547 u56 56) u120 120),Z1425,Z1425⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6842,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3373,(R Z7852 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3668,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1009,Z4947,Z1009,Z1009⟩,⟨(R (R Z1627 u16 16) u24 24),Z5976,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2514 113),Z7205,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4016,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 Z1179 88),(R (R Z5231 u56 56) u120 120),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u108 Z1859 108),(R (R Z6316 u16 16) u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2714 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z488,(R (R Z4356 u56 56) u120 120),Z488,Z488⟩,⟨Z1359,Z5433,Z1359,Z1359⟩,⟨(R u103 Z2058 103),Z6664,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u60 Z3061 60),Z7609,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4737,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1450,Z5606,Z1450,Z1450⟩,⟨(R u109 Z2316 109),(R Z6880 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z904,Z4803,Z904,Z904⟩,⟨(R u93 Z1489 93),Z5666,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z164,Z3767,Z164,Z164⟩,⟨Z1035,Z4981,Z1035,Z1035⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6044 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4105 u56 56) u120 120),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R (R u88 Z1250 88) u120 120),(R (R Z5299 u56 56) u120 120),(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨Z1951,Z6380,Z1951,Z1951⟩,⟨(R u63 Z2802 63),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z539,Z4470,Z539,Z539⟩,⟨Z1392,(R (R Z5469 u56 56) u120 120),Z1392,Z1392⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R Z6779 u16 16) u80 80),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7732 u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,Z4839,Z936,Z936⟩,⟨(R u29 Z1507 29),(R (R Z5739 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2421 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z192,Z3830,Z192,Z192⟩,⟨Z1113,Z5015,Z1113,Z1113⟩,⟨Z1799,(R (R Z6174 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u49 Z2591 49),(R Z7387 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z366,Z4247,Z366,Z366⟩,⟨Z1307,Z5353,Z1307,Z1307⟩,⟨(R u103 Z2004 103),Z6504,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u60 Z2959 60),Z7492,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z563,(R (R Z4540 u56 56) u120 120),Z563,Z563⟩,⟨Z1413,Z5526,Z1413,Z1413⟩,⟨(R u108 Z2217 108),Z6809,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3321,Z7773,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z986,Z4923,Z986,Z986⟩,⟨(R u29 Z1565 29),Z5855,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2491 49),(R Z7151 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3882,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u88 Z1137 88),Z5210,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u108 Z1846 108),Z6272,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2670,(R (R Z7417 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z434 65),Z4320,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1342,Z5403,Z1342,Z1342⟩,⟨(R u103 Z2028 103),Z6584,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u63 Z3016 63),(R Z7556 u64 64),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4680 u56 56) u120 120),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u60 Z1429 60),(R (R Z5573 u56 56) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u108 Z2277 108),Z6848,(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1018,Z4954,Z1018,Z1018⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5988,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),Z7242,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4036 u56 56) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u88 Z1183 88),(R (R Z5243 u56 56) u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1863,(R (R Z6328 u16 16) u80 80),Z1863,Z1863⟩,⟨Z2752,(R (R Z7448 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨(R u106 Z505 106),Z4378,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1368,(R (R Z5439 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u103 Z2065 103),Z6676,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7622 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z772 u80 80),Z4742,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1460,(R (R Z5613 u56 56) u120 120),Z1460,Z1460⟩,⟨(R u109 Z2320 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,Z4814,Z908,Z908⟩,⟨(R u93 Z1493 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),Z6953,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z172,Z3793,Z172,Z172⟩,⟨(R u29 Z1050 29),(R (R Z4987 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1735,Z6062,Z1735,Z1735⟩,⟨(R u113 Z2556 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z340,Z4194,Z340,Z340⟩,⟨Z1254,(R (R Z5308 u56 56) u120 120),Z1254,Z1254⟩,⟨Z1961,Z6406,Z1961,Z1961⟩,⟨(R u103 Z2832 103),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z546,(R (R Z4498 u56 56) u120 120),Z546,Z546⟩,⟨Z1400,(R (R Z5477 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z6784 u16 16) u80 80),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7740 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3593,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z957,Z4849,Z957,Z957⟩,⟨(R u93 Z1527 93),Z5755,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7076 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R u1 Z207 1),Z3861,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1118 u24 24),(R (R Z5025 u56 56) u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1815,Z6192,Z1815,Z1815⟩,⟨(R u113 Z2605 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z380,Z4266,Z380,Z380⟩,⟨Z1316,(R (R Z5359 u56 56) u120 120),Z1316,Z1316⟩,⟨(R u103 Z2010 103),Z6524,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u106 Z2978 106),Z7513,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z568,(R (R Z4573 u56 56) u120 120),Z568,Z568⟩,⟨(R u60 Z1417 60),Z5532,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2222 108),(R Z6817 u64 64),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3333,(R Z7795 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨Z992,Z4928,Z992,Z992⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5956,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2506 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3886,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1148,Z5217,Z1148,Z1148⟩,⟨Z1851,(R (R Z6296 u16 16) u80 80),Z1851,Z1851⟩,⟨(R Z2678 u124 124),(R (R Z7434 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z455,Z4336,Z455,Z455⟩,⟨Z1350,(R (R Z5413 u56 56) u120 120),Z1350,Z1350⟩,⟨Z2043,(R Z6600 u64 64),Z2043,Z2043⟩,⟨(R (R Z3046 u124 124) u127 127),Z7582,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4695 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1433 60),Z5587,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R u108 Z2293 108) u124 124),Z6857,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1022 88),(R (R Z4962 u56 56) u120 120),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u88 Z1643 88),Z6000,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2523 49),Z7259,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z305,Z4064,Z305,Z305⟩,⟨(R u88 Z1228 88),Z5253,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6336 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2769,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z516,(R (R Z4405 u56 56) u120 120),Z516,Z516⟩,⟨Z1375,Z5448,Z1375,Z1375⟩,⟨Z2083,Z6704,Z2083,Z2083⟩,⟨(R (R Z3181 u61 61) u64 64),Z7692,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z830,Z4771,Z830,Z830⟩,⟨(R Z1465 u124 124),(R (R Z5621 u56 56) u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2324 109),Z6927,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3528,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,(R (R Z4822 u56 56) u120 120),Z924,Z924⟩,⟨(R u93 Z1498 93),Z5700,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),Z7013,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z184,Z3813,Z184,Z184⟩,⟨(R u93 Z1076 93),Z4997,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1751,Z6084,Z1751,Z1751⟩,⟨(R u49 Z2576 49),Z7314,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4215,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1267 29),(R (R Z5323 u56 56) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1967,Z6426,Z1967,Z1967⟩,⟨(R u113 Z2921 113),(R (R Z7483 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z555,Z4514,Z555,Z555⟩,⟨Z1404,Z5501,Z1404,Z1404⟩,⟨(R u106 Z2187 106),(R (R Z6789 u16 16) u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7747 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z962,Z4859,Z962,Z962⟩,⟨(R u93 Z1533 93),(R (R Z5779 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z7082,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1124 88),(R (R Z5047 u56 56) u120 120),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1822,Z6224,Z1822,Z1822⟩,⟨(R u113 Z2615 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4290,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1323,Z5368,Z1323,Z1323⟩,⟨(R u103 Z2016 103),Z6538,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2990,Z7522,Z2990,Z2990⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4602,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1421,(R (R Z5538 u56 56) u120 120),Z1421,Z1421⟩,⟨Z2230,Z6836,Z2230,Z2230⟩,⟨Z3352,(R Z7811 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z999,Z4939,Z999,Z999⟩,⟨(R u93 Z1590 93),Z5968,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z285,Z3984,Z285,Z285⟩,⟨(R Z1169 u24 24),Z5224,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u108 Z1855 108),(R (R Z6308 u16 16) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2688 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u14 Z470 14),Z4350,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1355,Z5425,Z1355,Z1355⟩,⟨(R Z2052 u39 39),(R Z6626 u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7589,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4716 u56 56) u120 120),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1442,Z5599,Z1442,Z1442⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6869,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1026 88),Z4968,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1659,Z6016,Z1659,Z1659⟩,⟨(R u49 Z2528 49),Z7280,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z322 u39 39),Z4074,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u88 Z1233 88),(R (R Z5264 u56 56) u120 120),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6344 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2780,(R (R Z7458 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z522,Z4426,Z522,Z522⟩,⟨Z1382,Z5454,Z1382,Z1382⟩,⟨(R u109 Z2121 109),Z6726,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3199,Z7707,Z3199,Z3199⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4780 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1474 29),Z5645,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,(R (R Z6936 u16 16) u80 80),Z2329,Z2329⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z883,Z4800,Z883,Z883⟩,⟨(R u93 Z1486 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6942 u16 16) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z161,Z3763,Z161,Z161⟩,⟨(R u88 Z1032 88),Z4977,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6030,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z328,Z4086,Z328,Z328⟩,⟨(R u88 Z1244 88),Z5279,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z1940,Z6358,Z1940,Z1940⟩,⟨Z2785,(R (R Z7464 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨Z535,Z4452,Z535,Z535⟩,⟨Z1389,Z5462,Z1389,Z1389⟩,⟨(R u106 Z2170 106),Z6766,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3207,(R Z7726 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,Z4829,Z932,Z932⟩,⟨(R u29 Z1504 29),Z5720,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7062,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z189,Z3823,Z189,Z189⟩,⟨Z1101,Z5007,Z1101,Z1101⟩,⟨Z1789,Z6138,Z1789,Z1789⟩,⟨(R u49 Z2588 49),Z7354,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z354,(R (R Z4237 u56 56) u120 120),Z354,Z354⟩,⟨(R u93 Z1292 93),Z5346,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,(R Z6448 u64 64),Z1974,Z1974⟩,⟨(R u60 Z2950 60),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z560,(R (R Z4537 u56 56) u120 120),Z560,Z560⟩,⟨Z1410,Z5516,Z1410,Z1410⟩,⟨(R Z2210 u44 44),Z6800,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3318,(R Z7768 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z983,(R (R Z4890 u56 56) u120 120),Z983,Z983⟩,⟨(R u29 Z1556 29),(R (R Z5807 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u108 Z2478 108),Z7092,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u14 Z255 14),Z3879,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u88 Z1134 88),Z5203,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1831,Z6252,Z1831,Z1831⟩,⟨(R u60 Z2637 60),(R (R Z7412 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z406,Z4306,Z406,Z406⟩,⟨Z1335,Z5380,Z1335,Z1335⟩,⟨(R u103 Z2025 103),Z6564,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7537,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u108 Z600 108),Z4676,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u60 Z1426 60),Z5554,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6845,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3675,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1010 u24 24),(R (R Z4948 u56 56) u120 120),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5978,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2515 113),Z7206,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4032,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u88 Z1180 88),Z5236,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1860,(R (R Z6318 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u113 Z2719 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u106 Z495 106),Z4362,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1360,Z5434,Z1360,Z1360⟩,⟨(R u103 Z2060 103),Z6668,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u60 Z3067 60),Z7610,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4738,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1451,Z5608,Z1451,Z1451⟩,⟨(R u109 Z2317 109),(R Z6882 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z905,(R (R Z4809 u56 56) u120 120),Z905,Z905⟩,⟨(R u93 Z1490 93),(R (R Z5668 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z6946,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z165,Z3769,Z165,Z165⟩,⟨Z1039,Z4982,Z1039,Z1039⟩,⟨Z1712,Z6046,Z1712,Z1712⟩,⟨(R u113 Z2553 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z334,(R (R Z4108 u56 56) u120 120),Z334,Z334⟩,⟨(R (R u88 Z1251 88) u120 120),Z5301,(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨Z1954,Z6384,Z1954,Z1954⟩,⟨(R u63 Z2805 63),(R (R Z7474 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z543,Z4490,Z543,Z543⟩,⟨Z1393,Z5471,Z1393,Z1393⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R Z6780 u16 16) u80 80),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7733,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3585,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z941,Z4840,Z941,Z941⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5743 u56 56) u120 120),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7071 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z193,Z3847,Z193,Z193⟩,⟨Z1114,(R (R Z5017 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u103 Z1808 103),(R (R Z6176 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2602 113),(R Z7391 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4254,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1309,Z5354,Z1309,Z1309⟩,⟨(R u103 Z2007 103),Z6510,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u60 Z2961 60),Z7495,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z564,Z4548,Z564,Z564⟩,⟨Z1414,Z5527,Z1414,Z1414⟩,⟨(R u108 Z2219 108),Z6810,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3323,Z7774,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z988,Z4924,Z988,Z988⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5858 u56 56) u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2494 49),Z7182,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z263,Z3883,Z263,Z263⟩,⟨Z1139,Z5211,Z1139,Z1139⟩,⟨Z1847,Z6284,Z1847,Z1847⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7419 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4325,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,(R (R Z5404 u56 56) u120 120),Z1344,Z1344⟩,⟨(R u103 Z2029 103),Z6588,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u63 Z3018 63),(R Z7560 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4686,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1430,(R (R Z5577 u56 56) u120 120),Z1430,Z1430⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6850,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1019,Z4955,Z1019,Z1019⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5992,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2519 113),Z7248,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4044,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u88 Z1184 88),Z5247,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u108 Z1864 108),(R (R Z6330 u16 16) u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2754,(R (R Z7449 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R Z506 u78 78),Z4386,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1369,Z5441,Z1369,Z1369⟩,⟨Z2069,Z6680,Z2069,Z2069⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7626 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4747 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1461 u124 124),Z5615,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2321 109),Z6903,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3512,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z920,Z4815,Z920,Z920⟩,⟨(R u93 Z1494 93),Z5693,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,Z6982,Z2382,Z2382⟩⟩,⟨⟨Z173,Z3794,Z173,Z173⟩,⟨(R u29 Z1051 29),Z4991,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1736 u42 42),Z6068,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2557 113),Z7307,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4198,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1255 29),Z5315,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1962,Z6408,Z1962,Z1962⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7479 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z548,(R (R Z4500 u56 56) u120 120),Z548,Z548⟩,⟨Z1401,Z5494,Z1401,Z1401⟩,⟨(R u106 Z2179 106),(R (R Z6785 u16 16) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3306,Z7742,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3594,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,Z4850,Z958,Z958⟩,⟨(R u93 Z1528 93),(R (R Z5757 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7078 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1119 u24 24),Z5027,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1818,Z6200,Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4270,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1317,Z5361,Z1317,Z1317⟩,⟨(R u103 Z2011 103),Z6528,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2979,Z7516,Z2979,Z2979⟩⟩,⟨⟨Z573,(R (R Z4576 u56 56) u120 120),Z573,Z573⟩,⟨Z1418,Z5533,Z1418,Z1418⟩,⟨(R u108 Z2223 108),Z6831,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3337,(R Z7796 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z993,Z4931,Z993,Z993⟩,⟨(R u93 Z1580 93),Z5958,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z270,Z3938,Z270,Z270⟩,⟨Z1160,(R (R Z5218 u56 56) u120 120),Z1160,Z1160⟩,⟨(R u108 Z1852 108),(R (R Z6298 u16 16) u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7435 u16 16) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z459,Z4345,Z459,Z459⟩,⟨Z1351,Z5418,Z1351,Z1351⟩,⟨Z2045,Z6608,Z2045,Z2045⟩,⟨(R (R Z3047 u124 124) u127 127),Z7583,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4696 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1434,Z5593,Z1434,Z1434⟩,⟨(R u45 Z2297 45),Z6860,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1023,Z4964,Z1023,Z1023⟩,⟨(R u88 Z1647 88),Z6006,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2524 49),(R Z7264 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z308,Z4065,Z308,Z308⟩,⟨(R u88 Z1229 88),(R (R Z5254 u56 56) u120 120),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 Z1905 109),(R (R Z6338 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,(R (R Z7453 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z518,(R (R Z4406 u56 56) u120 120),Z518,Z518⟩,⟨Z1376,Z5449,Z1376,Z1376⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6708 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7696 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4772,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1468 29),Z5638,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3531,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,Z4824,Z926,Z926⟩,⟨(R u93 Z1499 93),Z5708,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7015 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z185,Z3816,Z185,Z185⟩,⟨(R u93 Z1082 93),(R (R Z4998 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 Z1756 106),Z6096,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2578 49),Z7316,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4218,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1273 29),Z5325,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z1968,Z6428,Z1968,Z1968⟩,⟨(R u113 Z2933 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z556,Z4518,Z556,Z556⟩,⟨Z1406,(R (R Z5504 u56 56) u120 120),Z1406,Z1406⟩,⟨Z2189,(R (R Z6791 u16 16) u80 80),Z2189,Z2189⟩,⟨(R (R Z3314 u120 120) u127 127),Z7757,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z967,Z4863,Z967,Z967⟩,⟨(R u93 Z1535 93),Z5781,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u108 Z2466 108),Z7084,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1125 88),Z5049,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1824,Z6228,Z1824,Z1824⟩,⟨(R u113 Z2616 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z392,Z4294,Z392,Z392⟩,⟨Z1327,Z5373,Z1327,Z1327⟩,⟨(R u103 Z2021 103),Z6540,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u106 Z2991 106),Z7529,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4604,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u60 Z1422 60),Z5540,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2235,(R Z6838 u64 64),Z2235,Z2235⟩,⟨Z3353,(R Z7817 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3649,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1003,Z4941,Z1003,Z1003⟩,⟨(R u93 Z1591 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z286,Z3992,Z286,Z286⟩,⟨(R Z1172 u24 24),Z5225,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1856,(R (R Z6310 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u49 Z2693 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u14 Z471 14),Z4351,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1356,(R (R Z5427 u56 56) u120 120),Z1356,Z1356⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6628 u64 64),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R Z3051 u127 127),(R Z7596 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4734,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1444,Z5602,Z1444,Z1444⟩,⟨(R u109 Z2313 109),Z6872,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3427⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨(R u88 Z1027 88),Z4970,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6020,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),(R Z7282 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4078,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1235 88),Z5266,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1924,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1924,Z1924⟩,⟨(R Z2781 u120 120),(R (R Z7459 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z524,Z4428,Z524,Z524⟩,⟨Z1383,Z5455,Z1383,Z1383⟩,⟨(R u109 Z2122 109),Z6732,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3200,Z7710,Z3200,Z3200⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4782,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1477 29),(R (R Z5648 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),(R (R Z6937 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30645 ok30645)
