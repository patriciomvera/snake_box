import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s38785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 9003056034351061729318) (lf 57349)) (node (lf 57727112241161) (lf 9297933711458680799248) (lf 57727112241161) (lf 57727112241161)) (node (lf 118210990497927) (lf 9371954913417183887446) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693637) (lf 78074720927756) (lf 7315693637) (lf 7315693637))) (node (node (lf 22541129293831) (lf 3195235) (lf 8707800052675719594040) (lf 22541129293831)) (node (lf 1071961176664227982) (lf 100067638165556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 112713566560397) (lf 85222218203158) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 6125057700878335901710) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9346855575561) (lf 12885426211) (lf 1062977062656868440) (lf 9346855575561)) (node (lf 9076626847213796245654) (lf 7822284270745919422504) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 117112149942421) (lf 1130531062167699512) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041812513980628) (lf 7674728321559367811092) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1269899) (lf 1135007172595253302) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 7896026217641687826484) (lf 16980091053) (lf 16980091053)) (node (lf 6510321749) (lf 6789041405042750504968) (lf 6510321749) (lf 6510321749)) (node (lf 141304358953199) (lf 747687704002871332) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1335435) (lf 3522881) (lf 134153572876356) (lf 1335435)) (node (lf 128105521160329) (lf 7822284257551779889168) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 1130531058946473992) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 747674509863337996) (lf 1892455) (lf 1892455))) (node (node (lf 13490069641) (lf 3187075) (lf 7674737355146901635140) (lf 13490069641)) (node (lf 31339638464533) (lf 139650191573046) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449747527) (lf 11141079078) (lf 7449747527) (lf 7449747527)) (node (lf 8523735087) (lf 7231952417295469838350) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940557) (lf 15033172035) (lf 14026940557) (lf 14026940557)) (node (lf 12416639157) (lf 9298113868637915480104) (lf 12416639157) (lf 12416639157)) (node (lf 65426915254295) (lf 140754334285892) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310323415) (lf 9076843000750429503508) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1400995) (lf 963882483530252364) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 9371954894725486215220) (lf 1581121) (lf 1581121)) (node (lf 1135030266232471756) (lf 7305658325498614562824) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3187075) (lf 7231952429390097743908) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 15570108504) (lf 10000343173)) (node (lf 24741897609229) (lf 95668786282536) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147973) (lf 85221547114508) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 9002839847275296391180) (lf 16577781959) (lf 16577781959))) (node (node (lf 5167489035) (lf 123156241842243) (lf 9003056050843736145988) (lf 5167489035)) (node (lf 134702859460757) (lf 123158993305676) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750363153) (lf 12349300792) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906709713) (lf 1062927584633487374) (lf 15906709713) (lf 15906709713))) (node (node (lf 5704687637) (lf 963877533915988008) (lf 5704687637) (lf 5704687637)) (node (lf 1564861) (lf 7527172396562072010796) (lf 1564861) (lf 1564861)) (node (lf 9076798001593970114710) (lf 1130533262801600592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852597337) (lf 10067050518) (lf 7852597337) (lf 7852597337))) (node (node (lf 6641602578041397330052) (lf 1135030264486920288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 7822320312737077985344) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 135249057988616) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326217) (lf 101166210285606) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617368583) (lf 3277145) (lf 17181868148) (lf 2617368583)) (node (lf 1062952877763625100) (lf 112161729380396) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 630859) (lf 828747553519894548) (lf 630859) (lf 630859)) (node (lf 15906726091) (lf 9076734909961325903884) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046280383705464964) (lf 954870333050617872) (lf 8707908146763358076998) (lf 7527046280383705464964)) (node (lf 93696104730989123407855654) (lf 8264916056523206393896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150867) (lf 16846274670) (lf 14430150867) (lf 14430150867)) (node (lf 16309182643) (lf 6789149498030877360148) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429905047) (lf 1135014320159031342) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 7379562416274619760686) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 1130537662458789992) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675216444) (lf 8560226081394077073430) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 100616656707719) (lf 6420223621556246741008) (lf 100616656707719) (lf 100616656707719)) (node (lf 112713432342661) (lf 7896161336625625464904) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 8560181037701221892104) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 1153029267886997542) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 114361557975096) (lf 286739)) (node (lf 57728185999369) (lf 7822203192758487072784) (lf 57728185999369) (lf 57728185999369)) (node (lf 8486466154191170060422) (lf 10402988040) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 8559955859918876213260) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205138888510980100) (lf 3211625) (lf 1044936275599753272) (lf 9740205138888510980100)) (node (lf 3691405331) (lf 116560312827956) (lf 3691405331) (lf 3691405331)) (node (lf 114912724033677) (lf 1130537656955863062) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484301) (lf 7674593210272011567118) (lf 16980484301) (lf 16980484301))) (node (node (lf 1224988445433233416) (lf 13422362691) (lf 140753058463832) (lf 1224988445433233416)) (node (lf 35737953558581) (lf 7527172394363048755240) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470204565) (lf 891820488761327684) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298262528114529304756) (lf 1153030366190682132) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 156136825651212) (lf 954868685058244672) (lf 156136825651212) (lf 156136825651212)) (node (lf 4362592303) (lf 7822284277342989189172) (lf 4362592303) (lf 4362592303)) (node (lf 6241820749) (lf 6124994647185017716744) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099197104318) (lf 1153012775078117412) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1089541) (lf 3227973) (lf 127556637229126) (lf 1089541)) (node (lf 8560118005452542083208) (lf 7822320286348798918672) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745221) (lf 140754333794312) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 114358605185036) (lf 7449927751) (lf 7449927751))) (node (node (lf 1138699) (lf 3416479) (lf 9002902928456405270596) (lf 1138699)) (node (lf 93091568025198314593337380) (lf 117660629778496) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322848423588385046542) (lf 882796796832153638) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16040911023) (lf 9002839848374808018958) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 16913031292) (lf 1543675923) (lf 1543675923)) (node (lf 106115288703145) (lf 9372080988917983051816) (lf 106115288703145) (lf 106115288703145)) (node (lf 103367511432038939215151126) (lf 138001997561926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144050111280365782) (lf 7305649325995941199894) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 88255274378863047984037892) (lf 1135019269370642508) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223028284) (lf 8265006136212335362102) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523620447) (lf 8707610875103090622472) (lf 8523620447) (lf 8523620447)) (node (lf 3293443) (lf 8707691955289546227748) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3211601) (lf 16509747288) (lf 11074117765)) (node (lf 11068532865973856059428) (lf 109962437656616) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147913) (lf 1071941932861472780) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 7674728317161321299980) (lf 1908841) (lf 1908841))) (node (node (lf 3020005381) (lf 756694357259911184) (lf 1153055658179723332) (lf 3020005381)) (node (lf 9002857885867424759956) (lf 123159530176596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 114912724066449) (lf 16845930564) (lf 114912724066449) (lf 114912724066449)) (node (lf 140753462198504) (lf 9003056021156922195982) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 117110136283283) (lf 819749701120606252) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056381) (lf 8265060173910305767468) (lf 2056381) (lf 2056381)) (node (lf 6510288983) (lf 127553751547992) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862825528) (lf 7231952421693516349462) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 8412526040113556504708) (lf 95667175669776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 8265060184905422045248) (lf 1630403) (lf 1630403)) (node (lf 17248821471) (lf 828737104132898824) (lf 17248821471) (lf 17248821471)) (node (lf 3522833) (lf 127554489745446) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3473755) (lf 8707746009480191049784) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 138550008840236) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1053954476615417994) (lf 137998642118676) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444023324234301610) (lf 1098955282677694476) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 1134996725959720976) (lf 1153055658313941062) (lf 1171471)) (node (lf 105015777091751) (lf 9371729708147047514152) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134419) (lf 16846340214) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 9002758786880050085908) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237141) (lf 900818892459933748) (lf 1237141) (lf 1237141)) (node (lf 8389140541) (lf 9298059828740921819182) (lf 8389140541) (lf 8389140541)) (node (lf 1810587) (lf 1130538762775740532) (lf 1810587) (lf 1810587)) (node (lf 141304224719037) (lf 1062931982679998486) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 127005875298439) (lf 7379454313390888255504) (lf 127005875298439) (lf 127005875298439)) (node (lf 125908377247941) (lf 7896161338824648720460) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 9002947931467330224136) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 1153030367398641702) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 130854232637496) (lf 1204357)) (node (lf 92919941079177) (lf 7527082309176361648144) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964805) (lf 882790748243132424) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241445) (lf 7674521151578461880332) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740205152083120300036) (lf 3244397) (lf 140749837107256) (lf 9740205152083120300036)) (node (lf 16308936883) (lf 139650057355316) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 11007123492) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590573) (lf 101164599672846) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1225023080250834952) (lf 13690830915) (lf 1108019656671527000) (lf 1225023080250834952)) (node (lf 4362543159) (lf 9371846801737359360040) (lf 4362543159) (lf 4362543159)) (node (lf 1098995421161226388) (lf 107762542116932) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800663) (lf 1153035863748902932) (lf 8523800663) (lf 8523800663))) (node (node (lf 1843393) (lf 1135012670153392192) (lf 1843393) (lf 1843393)) (node (lf 8523341871) (lf 9371810779537410097204) (lf 8523341871) (lf 8523341871)) (node (lf 761933) (lf 6789140484234552836104) (lf 761933) (lf 761933)) (node (lf 141304359002305) (lf 114360215797796) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 17181491270) (lf 4630585349)) (node (lf 3154485291) (lf 7822338300747308433424) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852041) (lf 16845471756) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 134149814779916) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3539325) (lf 8707800059272789360708) (lf 13624254603)) (node (lf 99517816152213) (lf 112163608428616) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223437) (lf 91269867700262) (lf 6510223437) (lf 6510223437)) (node (lf 1144045712696983726) (lf 7674737325460087685134) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013707411) (lf 774711505823563816) (lf 12013707411) (lf 12013707411)) (node (lf 864792845495992488) (lf 7527082324569524437036) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135804653068487) (lf 1130534361642156102) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050110474928310) (lf 6789149499130388987926) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 95119098552453) (lf 1008922877850550356) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744825) (lf 7822338321638029361206) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321431) (lf 107761266884616) (lf 15101321431) (lf 15101321431)) (node (lf 3449251) (lf 8560181053094384680996) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 17181769832) (lf 13221798021)) (node (lf 103915460010125) (lf 123156577386536) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035209) (lf 10403037198) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257833) (lf 1153029266142167052) (lf 15638257833) (lf 15638257833))) (node (node (lf 112709673787531) (lf 878300893047848976) (lf 9002947965552190685254) (lf 112709673787531)) (node (lf 1499191) (lf 138552827412566) (lf 1499191) (lf 1499191)) (node (lf 123709085524113) (lf 16846028880) (lf 123709085524113) (lf 123709085524113)) (node (lf 140753327947984) (lf 7305586274501646270484) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 117110136283269) (lf 954857689941966892) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056383) (lf 8265096202707324796972) (lf 2056383) (lf 2056383)) (node (lf 5973385289) (lf 138004682096728) (lf 5973385289) (lf 5973385289)) (node (lf 1024123) (lf 8560117995003019984918) (lf 1024123) (lf 1024123))) (node (node (lf 56628540203047) (lf 109960827043856) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412161093) (lf 8265096213702441074752) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942032) (lf 7305793433487435923464) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293461) (lf 7231952430489609371686) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 1153029269094957112) (lf 10134610055)) (node (lf 131403384971407) (lf 105564793733166) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 1130537656821645332) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 9076842996352382992396) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96216999387271) (lf 11543273516) (lf 1098992666073038928) (lf 96216999387271)) (node (lf 100617327796375) (lf 7822230227550390878248) (lf 100617327796375) (lf 100617327796375)) (node (lf 46734814781461) (lf 1130511270958104632) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329169461) (lf 17181081620) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1515671) (lf 1008913530995081268) (lf 1515671) (lf 1515671)) (node (lf 499757) (lf 8265096203806836424750) (lf 499757) (lf 499757)) (node (lf 1826971) (lf 7305541231908302716936) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345000124) (lf 140747555405846) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8486322021408760414342) (lf 8264898028930557345808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412634141899923931268) (lf 9371909871923351961676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 1098953083654438920) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 8781587019075087368230) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 108864805060676) (lf 1204359)) (node (lf 128104447402121) (lf 7084369458605781860368) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874311) (lf 1130517864806744072) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 9076536751577721241612) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731907717) (lf 3252619) (lf 1153049060304551992) (lf 9731907717)) (node (lf 8929043885775664726162) (lf 116560447045686) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707800064226900869260) (lf 1130534359360454692) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 127552879132686) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059465) (lf 14228676692) (lf 9076897090125446414440) (lf 114908697059465)) (node (lf 3825639465) (lf 9298077839840896450600) (lf 3825639465) (lf 3825639465)) (node (lf 48934106587207) (lf 1130534361507938372) (lf 48934106587207) (lf 48934106587207)) (node (lf 69826975031351) (lf 1098959680724205588) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 319523) (lf 1008916278633300040) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 8265060178308352278580) (lf 12819292335) (lf 12819292335)) (node (lf 16980386013) (lf 9002749773083725561864) (lf 16980386013) (lf 16980386013)) (node (lf 17249050817) (lf 130852890460196) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 130855843250256) (lf 2483200005)) (node (lf 11745452171) (lf 9298113855443775946768) (lf 11745452171) (lf 11745452171)) (node (lf 99135164195684672269221896) (lf 1130511268005314572) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 7674674273965792755724) (lf 15638257831) (lf 15638257831))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 1062957271447437380) (lf 7453250302387237781643)) (node (lf 134702591025317) (lf 138551887888456) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223377) (lf 1071947981182058534) (lf 6510223377) (lf 6510223377)) (node (lf 17248936169) (lf 8560226076996030562318) (lf 17248936169) (lf 17248936169))) (node (node (lf 7748434236364146507923) (lf 864783491727163427) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516139) (lf 7527091331768779194412) (lf 516139) (lf 516139)) (node (lf 999917328870719638) (lf 114359611883600) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986913337) (lf 101165136543766) (lf 7986913337) (lf 7986913337))) (node (node (lf 99517413499013) (lf 1008923977362178134) (lf 99517413499013) (lf 99517413499013)) (node (lf 17248559289) (lf 9371864823832450269238) (lf 17248559289) (lf 17248559289)) (node (lf 53332690018385) (lf 127552476479496) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178761) (lf 8707908128071660404772) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543577607) (lf 3539285) (lf 17181802604) (lf 1543577607)) (node (lf 1062952877763674276) (lf 98967589650476) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044945627757707400) (lf 1130493676355878932) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638012073) (lf 9076689873965052117004) (lf 15638012073) (lf 15638012073))) (node (node (lf 112711552868493) (lf 900809545336029200) (lf 1062958370959065158) (lf 112711552868493)) (node (lf 65424767508519) (lf 139654889193596) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 16846225512) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 90169885884436) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159251) (lf 1135001675037114412) (lf 12282159251) (lf 12282159251)) (node (lf 1400987) (lf 8264952088618760306734) (lf 1400987) (lf 1400987)) (node (lf 761931) (lf 17180876888) (lf 761931) (lf 761931)) (node (lf 2089211) (lf 891795195497594902) (lf 2089211) (lf 2089211))) (node (node (lf 88859811120685952352403462) (lf 123154966773776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 9298167925027583557696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 9002893888271801679880) (lf 1925349) (lf 1925349)) (node (lf 3277079) (lf 8560118003799113007142) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 9002902921859335503928) (lf 13355901063)) (node (lf 855780147877691534) (lf 117659421818926) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939109294114947084) (lf 16845553686) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726093) (lf 9002677718788222386190) (lf 15906726093) (lf 15906726093))) (node (node (lf 95667176464522) (lf 12080930868) (lf 9076843033735778336848) (lf 95667176464522)) (node (lf 135801968320663) (lf 7527091329569755938856) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135043605) (lf 1130517868027969592) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 828743701202665492) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416360585) (lf 900819985864613942) (lf 12416360585) (lf 12416360585)) (node (lf 12953559213) (lf 9371954891426951331886) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 1152998479547695112) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902529118) (lf 1153055655092715542) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 22542605918217) (lf 7084324422609508073488) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839069255) (lf 9298122900026426048596) (lf 5839069255) (lf 5839069255)) (node (lf 7852597349) (lf 9076842994153359736840) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 1071947978161979430) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 1153049059096592422) (lf 155653)) (node (lf 31338833158153) (lf 9371720687753653223440) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575462789314) (lf 9372081019704308629600) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693605) (lf 6789041407241773760524) (lf 7315693605) (lf 7315693605))) (node (node (lf 40133315338247) (lf 3228003) (lf 9002947957855609290808) (lf 40133315338247)) (node (lf 8781505959233624260750) (lf 105565196386356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 137998776336406) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980484325) (lf 90169483231246) (lf 16980484325) (lf 16980484325))) (node (node (lf 44531361898509) (lf 12886237248) (lf 1071984262045827160) (lf 44531361898509)) (node (lf 9076653869361651826838) (lf 7896071247040891846696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206597) (lf 1130533261190987832) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041812513980596) (lf 1153029266679037972) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 156134677839884) (lf 1144021519950659638) (lf 156134677839884) (lf 156134677839884)) (node (lf 1135012671898681516) (lf 8264961099116549947444) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510321741) (lf 8559928836122088685576) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099734106334) (lf 8560036937906308562980) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597579) (lf 3547567) (lf 17181474884) (lf 1597579)) (node (lf 828755251310133384) (lf 9298023783451228373008) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933703852101) (lf 1130534357481406472) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449944167) (lf 9076545758776975998988) (lf 7449944167) (lf 7449944167))) (node (node (lf 110512261177481) (lf 3219847) (lf 891820484265033796) (lf 110512261177481)) (node (lf 64325255864357) (lf 109964048269376) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436399631) (lf 16845684774) (lf 5436399631) (lf 5436399631)) (node (lf 17114718443) (lf 7674674275065304383502) (lf 17114718443) (lf 17114718443))) (node (node (lf 14026940553) (lf 15033983072) (lf 14026940553) (lf 14026940553)) (node (lf 106115288719529) (lf 9371909852132142661672) (lf 106115288719529) (lf 106115288719529)) (node (lf 65426780905495) (lf 936857584546742342) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310323383) (lf 1153049057888632852) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1466531) (lf 1008918477656555596) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 9372080995515052818484) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826911) (lf 7674593206973476683784) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 7305739405685070168100) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3539277) (lf 15838576728) (lf 11074084997)) (node (lf 59926403964941) (lf 98967321215016) (lf 59926403964941) (lf 59926403964941)) (node (lf 110514274869385) (lf 137998105247756) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 9076626823570268815372) (lf 16577781927) (lf 16577781927))) (node (node (lf 3020038157) (lf 10939924496) (lf 1153049061109858372) (lf 3020038157)) (node (lf 134702322458773) (lf 138552156323916) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396644407632368042000) (lf 12349038648) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17248919761) (lf 1071934784022446094) (lf 17248919761) (lf 17248919761))) (node (node (lf 10182981059645083369476) (lf 1134999476013858856) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548467) (lf 7822320301741961707564) (lf 1548467) (lf 1548467)) (node (lf 53332287348821) (lf 1130537660848177232) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852597305) (lf 127553416003606) (lf 7852597305) (lf 7852597305))) (node (node (lf 8412526040113757855906) (lf 1144037461594194016) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 614467) (lf 7896107289032050409536) (lf 614467) (lf 614467)) (node (lf 1585320401457315920) (lf 17180983304) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375377) (lf 108862791794726) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617434119) (lf 3342681) (lf 7305793459875714990136) (lf 2617434119)) (node (lf 1433647) (lf 116559775957036) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 1130504671472320532) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 1153035863212032012) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891648401546) (lf 963877532305375248) (lf 9003056051943247773766) (lf 918828891648401546)) (node (lf 93696104703966975552176150) (lf 9297933724652820332584) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16309199059) (lf 16375832692) (lf 16309199059) (lf 16309199059)) (node (lf 9224480056519836713138) (lf 7305658332095684329492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145171) (lf 819754099167117364) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575925) (lf 7527136368864564609070) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 1130538761970434152) (lf 1810643) (lf 1810643)) (node (lf 14020088513050138345532) (lf 9076734915458884042774) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 127005875314855) (lf 6641584550441164013584) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377215173) (lf 9298113886230101524552) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 1153030365385375752) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 891803991590617126) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 12348751928) (lf 77978150488493595035746308)) (node (lf 10920940896786378440712) (lf 9297942718657935556624) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1035945575395639430) (lf 16845438984) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709733) (lf 9076464693983683182604) (lf 15906709733) (lf 15906709733))) (node (node (lf 79791760605864921497911300) (lf 3309929) (lf 1071957873766629432) (lf 79791760605864921497911300)) (node (lf 92487031301390908245950482) (lf 117659824472116) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510062301325) (lf 1130538756467507222) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484269) (lf 747675609374965774) (lf 16980484269) (lf 16980484269))) (node (node (lf 10035389073414974177288) (lf 13423370312) (lf 1071986461069115480) (lf 10035389073414974177288)) (node (lf 31339772813353) (lf 7822320299542938452008) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269653364932) (lf 1130512371275055172) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135041811574325428) (lf 936830092259754004) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1279072875734794252) (lf 954870336271843392) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8523358271) (lf 7896071253637961613364) (lf 8523358271) (lf 8523358271)) (node (lf 8389369941) (lf 7305586267904576503816) (lf 8389369941) (lf 8389369941)) (node (lf 9408965512754617893054) (lf 101166076067876) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 872488965) (lf 3260741) (lf 129755660517446) (lf 872488965)) (node (lf 1044936279962468488) (lf 7896107262643771342864) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933166948361) (lf 1130484879725854732) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 9395961868) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 3441021) (lf 1153030369411907652) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 123158187999296) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920488879407054862) (lf 1130511269750145062) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 17114718383) (lf 9076626824669780443150) (lf 17114718383) (lf 17114718383))) (node (node (lf 3422724115) (lf 17046986878) (lf 3422724115) (lf 3422724115)) (node (lf 12953526453) (lf 7379481350381815316524) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164807) (lf 1044943975603830854) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050111280365750) (lf 738672808166719510) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 88255274414891845003001860) (lf 963886879429279828) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223028280) (lf 9298023804341949300790) (lf 175926223028280) (lf 175926223028280)) (node (lf 778327) (lf 9002758780282980319240) (lf 778327) (lf 778327)) (node (lf 3318163) (lf 9002839860469435924516) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 2097240) (lf 13221601413)) (node (lf 11068532865973856059404) (lf 112161460944936) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035269) (lf 1130537656284774412) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047028777) (lf 882782498684698636) (lf 7047028777) (lf 7047028777))) (node (node (lf 5167489029) (lf 774708755769425936) (lf 936857580050448454) (lf 5167489029)) (node (lf 9002839869819446395028) (lf 138552693194836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206733) (lf 13288824902) (lf 15101206733) (lf 15101206733)) (node (lf 130857723298000) (lf 1153049057485979662) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 12147925125) (lf 864785697394393132) (lf 12147925125) (lf 12147925125)) (node (lf 1564851) (lf 9298077842039919706156) (lf 1564851) (lf 1564851)) (node (lf 5973401673) (lf 138004279394392) (lf 5973401673) (lf 5973401673)) (node (lf 1693418338862694456) (lf 7305739397988488773654) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1368103) (lf 98965710602256) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 9298077853035035983936) (lf 1663171) (lf 1663171)) (node (lf 15101305041) (lf 8560117987306438590472) (lf 15101305041) (lf 15101305041)) (node (lf 3178773) (lf 134151559610406) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 8781532985775163473976) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 139649520484396) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1679437) (lf 1130531059751780372) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1107962482066653196) (lf 1941613) (lf 1941613))) (node (node (lf 1140973579) (lf 1135014318145765392) (lf 1044949469739286608) (lf 1140973579)) (node (lf 101717107859607) (lf 6715425583125804515368) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309182611) (lf 2097307) (lf 16309182611) (lf 16309182611)) (node (lf 8389566549) (lf 101165002326036) (lf 8389566549) (lf 8389566549))) (node (node (lf 10134659209) (lf 954862087988478004) (lf 10134659209) (lf 10134659209)) (node (lf 4094074925) (lf 9371846805035894243374) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 140754334679156) (lf 1827027) (lf 1827027)) (node (lf 141304224653501) (lf 1071939182068957206) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6715398561535624495238) (lf 7527028265980833103888) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111747289221) (lf 8265096220299510841420) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 9076734907762302648328) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 936839987864404006) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 134152767569976) (lf 1335429)) (node (lf 128104447402149) (lf 7822230214356251344912) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 1130511267736879112) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 675616915825278988) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731907719) (lf 3285391) (lf 8707908139066776682552) (lf 9731907719)) (node (lf 12282388627) (lf 105565330604086) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 16845668388) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 108861181181966) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 79724190736521) (lf 13691805772) (lf 140753863868504) (lf 79724190736521)) (node (lf 3825655849) (lf 7822338313941447966760) (lf 3825655849) (lf 3825655849)) (node (lf 9003002017000365523092) (lf 138001863344196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 1044916484390453268) (lf 8523800631) (lf 8523800631))) (node (node (lf 15033958544) (lf 1144019869408149568) (lf 15033958544) (lf 15033958544)) (node (lf 12953575607) (lf 7822320306140008218676) (lf 12953575607) (lf 12953575607)) (node (lf 1024093) (lf 738665111585325064) (lf 1024093) (lf 1024093)) (node (lf 17249067233) (lf 11006574628) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 13959364688) (lf 1409392645)) (node (lf 11745468587) (lf 8265060158517142978576) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 828747552983023628) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 135249326424076) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3359103) (lf 9002947964452679057476) (lf 11476787339)) (node (lf 134702322573477) (lf 116561655005256) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448785) (lf 137999850078246) (lf 5436448785) (lf 5436448785)) (node (lf 16040960233) (lf 891790797451083790) (lf 16040960233) (lf 16040960233))) (node (node (lf 14161191059) (lf 878296496611885096) (lf 14161191059) (lf 14161191059)) (node (lf 516157) (lf 7822230229749414133804) (lf 516157) (lf 516157)) (node (lf 122609976533143) (lf 1130538759688732742) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372058511608756486326) (lf 7305658333195195957270) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125905692598437) (lf 1135023665269669972) (lf 125905692598437) (lf 125905692598437)) (node (lf 17248559295) (lf 7896125297933001785398) (lf 17248559295) (lf 17248559295)) (node (lf 17114603743) (lf 108860778528776) (lf 17114603743) (lf 17114603743)) (node (lf 3514795) (lf 1044925280483475492) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 130857722298476) (lf 7231862348606289805445)) (node (lf 130304812884133) (lf 138549740404776) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044949476249747652) (lf 16845488142) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241481) (lf 7674737324360576057356) (lf 15638241481) (lf 15638241481))) (node (node (lf 112711552835723) (lf 819744752043212816) (lf 9076734941847163109446) (lf 112711552835723)) (node (lf 31339772796967) (lf 139652339056726) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027399313) (lf 1269848) (lf 14027399313) (lf 14027399313)) (node (lf 1990771) (lf 675621313871790100) (lf 1990771) (lf 1990771))) (node (node (lf 954862087049461892) (lf 963864889196724268) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466539) (lf 8265105209906579554348) (lf 1466539) (lf 1466539)) (node (lf 6510288969) (lf 138005084799064) (lf 6510288969) (lf 6510288969)) (node (lf 1040507) (lf 9002839852772854530070) (lf 1040507) (lf 1040507))) (node (node (lf 88859811120685952419553314) (lf 112159850332176) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 42336097181701) (lf 9298113881832055013440) (lf 42336097181701) (lf 42336097181701)) (node (lf 843811) (lf 7674728314962298044424) (lf 843811) (lf 843811)) (node (lf 3326229) (lf 7305739406784581795878) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 7674737348549831868472) (lf 11208351879)) (node (lf 105015105872015) (lf 109962840309806) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162573) (lf 1130538756333289492) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788191944845590604) (lf 1153049057351761932) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 783705509597364358) (lf 13087637548) (lf 1107999865461997648) (lf 783705509597364358)) (node (lf 135801968418983) (lf 8264952085320225423400) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327403610181) (lf 891813891691561016) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576213) (lf 7231952420594004721684) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416376969) (lf 1135006073083625524) (lf 12416376969) (lf 12416376969)) (node (lf 8389107757) (lf 8265105211006091182126) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 7674476113383164837896) (lf 1728715) (lf 1728715)) (node (lf 9445872513899808129212) (lf 8707908120375079010326) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8486322024707295297670) (lf 9297915697060171284496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670170696942895236) (lf 9371954907919625748556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 140746615881736) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 1153035864956862502) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 114362363281476) (lf 1335431)) (node (lf 101716168319113) (lf 7527091316375616405520) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453641) (lf 85221278679048) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 1153011673955860492) (lf 16443547813) (lf 16443547813))) (node (node (lf 11342520453) (lf 3424633) (lf 1153051259327840312) (lf 11342520453)) (node (lf 1482805) (lf 117659958689846) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132620) (lf 1130537657895387172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735147) (lf 134149948997646) (lf 8523735147) (lf 8523735147))) (node (node (lf 14026940559) (lf 14362632278) (lf 1153055660595642472) (lf 14026940559)) (node (lf 4362543145) (lf 9371864816135868874792) (lf 4362543145) (lf 4362543145)) (node (lf 48934106587159) (lf 1130537660042870852) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310421719) (lf 140747421188116) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 417827) (lf 1135017068199903304) (lf 417827) (lf 417827)) (node (lf 17114325175) (lf 8265096207105371308084) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 1153011673687425032) (lf 14832804045) (lf 14832804045)) (node (lf 17248821441) (lf 134151425392676) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 134154378182736) (lf 4630683653)) (node (lf 15772016811) (lf 9371900831738748370960) (lf 15772016811) (lf 15772016811)) (node (lf 99135754527527676485877768) (lf 891797947766325260) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577847527) (lf 828739303156154380) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 3506559) (lf 1098986069003272260) (lf 1155085)) (node (lf 134702591025301) (lf 139651399532616) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395977) (lf 1130534359494672422) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040927441) (lf 9076734911060837531662) (lf 16040927441) (lf 16040927441))) (node (node (lf 1220629) (lf 900812295390167080) (lf 1220629) (lf 1220629)) (node (lf 1007679) (lf 7527136367765052981292) (lf 1007679) (lf 1007679)) (node (lf 1108007568553951382) (lf 138002668650576) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986815065) (lf 107762206408726) (lf 7986815065) (lf 7986815065))) (node (node (lf 125906229502117) (lf 1135024764781297750) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 8265096208204882935862) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12986944728738600517712) (lf 129751499767816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211529) (lf 9003056033251550101540) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 134156391448686) (lf 2617319431)) (node (lf 1062944631225090188) (lf 100067101294636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044949476249747592) (lf 747682760227078164) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1049465172316979368) (lf 936825694213242892) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552835717) (lf 918823943845543952) (lf 1071965570348023878) (lf 112711552835717)) (node (lf 65424767508503) (lf 7379472340983537303592) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 15838961772) (lf 5839167571) (lf 5839167571)) (node (lf 16443662515) (lf 738671708655091732) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642899) (lf 819750800632234030) (lf 14429642899) (lf 14429642899)) (node (lf 2056363) (lf 9297969756748374245422) (lf 2056363) (lf 2056363)) (node (lf 1007709) (lf 17181925464) (lf 1007709) (lf 1007709)) (node (lf 2056435) (lf 8560181045397803286550) (lf 2056435) (lf 2056435))) (node (node (lf 100617059377319) (lf 138548129792016) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115943859833552900) (lf 9371954901322555981888) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 1153029265873731592) (lf 1990885) (lf 1990885)) (node (lf 3293463) (lf 8707691956389057855526) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 1153030368606601272) (lf 13356032135)) (node (lf 1071961176664260774) (lf 123156980039726) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724082885) (lf 828747553654112278) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726061) (lf 82472901722126) (lf 15906726061) (lf 15906726061))) (node (node (lf 95667176464518) (lf 12080144436) (lf 9076897076931306881104) (lf 95667176464518)) (node (lf 7010591510958326464662) (lf 7822239234749645635624) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632900) (lf 101165472350264) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461493) (lf 8560117993903508357140) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1515657) (lf 963870386754863158) (lf 1515657) (lf 1515657)) (node (lf 16980123837) (lf 7084369478396991160372) (lf 16980123837) (lf 16980123837)) (node (lf 1663131) (lf 6051171642093026263048) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902529086) (lf 91270471270436) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 57727112241189) (lf 7379472327789397770256) (lf 57727112241189) (lf 57727112241189)) (node (lf 5839052807) (lf 9298167936022699835476) (lf 5839052807) (lf 5839052807)) (node (lf 7047258181) (lf 1153049057083326472) (lf 7047258181) (lf 7047258181)) (node (lf 3326247) (lf 1098969576328855590) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 286727) (lf 3309875) (lf 107764488110136) (lf 286727)) (node (lf 57728185999397) (lf 6715398548333900709904) (lf 57728185999397) (lf 57728185999397)) (node (lf 963880284776317062) (lf 1269883) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564549) (lf 81373255860236) (lf 7852564549) (lf 7852564549))) (node (node (lf 40134926016521) (lf 3309923) (lf 9076734934150581715000) (lf 40134926016521)) (node (lf 1466419) (lf 109963242962996) (lf 1466419) (lf 1466419)) (node (lf 121510062301381) (lf 1130531059885998102) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 8560027918612425900046) (lf 15906676941) (lf 15906676941))) (node (node (lf 44531361898505) (lf 12885450816) (lf 1099005860212703320) (lf 44531361898505)) (node (lf 9076653868811560468630) (lf 8265006128515753967656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 1130537659237564472) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513849524) (lf 891794095985967124) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 156136825323532) (lf 918839888039215168) (lf 156136825323532) (lf 156136825323532)) (node (lf 1564735) (lf 7379562419573154644020) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 9076437670186895654920) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099734106302) (lf 8707610890496253411364) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597587) (lf 3178821) (lf 114362497499206) (lf 1597587)) (node (lf 1044936279962468516) (lf 9371810759746200797200) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874309) (lf 1130537656016338952) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 101164465455116) (lf 7047274567) (lf 7047274567))) (node (node (lf 13490266249) (lf 3375485) (lf 8560181070686570725444) (lf 13490266249)) (node (lf 64325255864341) (lf 112163071557696) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449747471) (lf 828753601303609382) (lf 7449747471) (lf 7449747471)) (node (lf 16040943791) (lf 828740402667782158) (lf 16040943791) (lf 16040943791))) (node (node (lf 936828446616682632) (lf 16912769148) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953526455) (lf 9298167911833444024360) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038939215151174) (lf 1130517868967493702) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310192311) (lf 1153055654958497812) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1351717) (lf 1008918479804039244) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 7527136373262611120182) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338135) (lf 747672310840082440) (lf 6510338135) (lf 6510338135)) (node (lf 3219847) (lf 828752497295687716) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 15972810840) (lf 13221568645)) (node (lf 59926403915789) (lf 100066832859176) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 1044920335097200652) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 1153022669072302092) (lf 15503777959) (lf 15503777959))) (node (node (lf 5167521805) (lf 9664225296) (lf 1153051260133146692) (lf 5167521805)) (node (lf 6936804533563976614036) (lf 139651667968076) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 16845832248) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248886993) (lf 1098956382189322254) (lf 17248886993) (lf 17248886993))) (node (node (lf 12147925139) (lf 1135014319756378152) (lf 12147925139) (lf 12147925139)) (node (lf 1548459) (lf 7822338316140471222316) (lf 1548459) (lf 1548459)) (node (lf 5973401685) (lf 1130538760359821392) (lf 5973401685) (lf 5973401685)) (node (lf 7852466233) (lf 135249997512726) (lf 7852466233) (lf 7852466233))) (node (node (lf 8412490009117514285188) (lf 92368640737296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 9298059838636526469184) (lf 680003) (lf 680003)) (node (lf 1585320401323098192) (lf 7231952413996934955016) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408145) (lf 114360350015526) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764917767) (lf 3359067) (lf 7674728341350577111096) (lf 4764917767)) (node (lf 61026049810471) (lf 117659287601196) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 1130511268542185492) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 1044912086343942156) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 1008895936393117712) (lf 9076843028238220197958) (lf 918828891447050372)) (node (lf 93696104730989123407757334) (lf 7379481348182792060968) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14295916691) (lf 16846323828) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 747678907909849108) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145159) (lf 864790088797028387) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575917) (lf 7896071250339426730030) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 1130537662727225452) (lf 1810635) (lf 1810635)) (node (lf 114852565098911132447113276) (lf 1153035863883120662) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 100617059360903) (lf 6715371526736136437776) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111478853765) (lf 9298122893429356281928) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 936823495189987336) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 8560181054193896308774) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 127555697705016) (lf 1106053)) (node (lf 10920940896786378424328) (lf 7084360451406527102992) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1646665) (lf 828747552714588168) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 82472767504396) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740205152082650513412) (lf 3342697) (lf 1098979471933505592) (lf 9740205152082650513412)) (node (lf 12282405043) (lf 123157382692916) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323533) (lf 747687708499165220) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 8560036925811680657422) (lf 15906480301) (lf 15906480301))) (node (node (lf 1225023080250851340) (lf 13690830883) (lf 1099008059235991640) (lf 1225023080250851340)) (node (lf 3825655861) (lf 7896107275837910876200) (lf 3825655861) (lf 3825655861)) (node (lf 990909030104334484) (lf 936856485035114564) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023543) (lf 8560226080294565445652) (lf 2023543) (lf 2023543))) (node (node (lf 1581201) (lf 963877535526600768) (lf 1581201) (lf 1581201)) (node (lf 4228309039) (lf 8265006135112823734324) (lf 4228309039) (lf 4228309039)) (node (lf 761941) (lf 6125057697579801018376) (lf 761941) (lf 761941)) (node (lf 17249067261) (lf 107763145932836) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 134153707094086) (lf 1409359877)) (node (lf 1044936279962452104) (lf 8265042144118633463824) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259970569) (lf 738675560435449868) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 127552744914956) (lf 7986798663) (lf 7986798663))) (node (node (lf 9597722763) (lf 3473789) (lf 936856480538820676) (lf 9597722763)) (node (lf 93091568025198314593222676) (lf 138551351017536) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 891803996086911014) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 1153022669206519822) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5570207763) (lf 17046683715) (lf 5570207763) (lf 5570207763)) (node (lf 12416622761) (lf 8264925065921484406828) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 1130531063107223622) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050111280234678) (lf 8560027923010472411158) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 88255274414894044026257412) (lf 963886881576763476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223011896) (lf 9371810780636921724982) (lf 175926223011896) (lf 175926223011896)) (node (lf 8523604055) (lf 1153012773199069192) (lf 8523604055) (lf 8523604055)) (node (lf 3350935) (lf 1153022670682914852) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3162451) (lf 134155988795496) (lf 11074183301)) (node (lf 95119232770189) (lf 116559507521576) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 1130538755796418572) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282128667113555558440) (lf 8560172032700990390284) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5167751181) (lf 878296495001272336) (lf 8560226107782356140102) (lf 5167751181)) (node (lf 9002857884217955877012) (lf 139652204838996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432081) (lf 16845946950) (lf 14027432081) (lf 14027432081)) (node (lf 140753462198480) (lf 1153055654555844622) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 14295408773) (lf 918828892922937388) (lf 14295408773) (lf 14295408773)) (node (lf 1564843) (lf 9371864818334892130348) (lf 1564843) (lf 1564843)) (node (lf 53332287332425) (lf 138004547862616) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693418338057388088) (lf 7674674279463350894614) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 30239724216359) (lf 100065222246416) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 9371864829330008408128) (lf 1728707) (lf 1728707)) (node (lf 17248821469) (lf 8707691939896383438856) (lf 17248821469) (lf 17248821469)) (node (lf 3195157) (lf 135251071254566) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 9002893914660080746552) (lf 11208302727)) (node (lf 96218744414351) (lf 98967723868206) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710733) (lf 1130533258775068692) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792478797) (lf 140746884317196) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3154255887) (lf 11275624488) (lf 1062963868517204048) (lf 3154255887)) (node (lf 135802102669479) (lf 7084360464600666636328) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929188018558074372242) (lf 2097403) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389566517) (lf 127553281785876) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416376981) (lf 963869287243235380) (lf 12416376981) (lf 12416376981)) (node (lf 499765) (lf 7822338317239982850094) (lf 499765) (lf 499765)) (node (lf 1827019) (lf 76974940848136) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345131228) (lf 1098960780235833366) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8486322024707362447522) (lf 7822176171160722800656) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412670172896167502018) (lf 9298113888429124780108) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 1153035862943596552) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 8560226090190170095654) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 135252279214136) (lf 1597573)) (node (lf 101716168335497) (lf 9297969740255699828752) (lf 101716168335497) (lf 101716168335497)) (node (lf 40136939708425) (lf 1130512367248523272) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 90169349013516) (lf 15906676933) (lf 15906676933))) (node (node (lf 11342520455) (lf 3482023) (lf 9003056044246666379320) (lf 11342520455)) (node (lf 16308953267) (lf 109963377180726) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132676) (lf 1130504672546062372) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 114358739402766) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9731956877) (lf 14228414548) (lf 140753998102616) (lf 9731956877)) (node (lf 35737953542185) (lf 7896125290236420390952) (lf 35737953542185) (lf 35737953542185)) (node (lf 1098999269653250196) (lf 1044942876092203076) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986798647) (lf 1062930883168370708) (lf 7986798647) (lf 7986798647))) (node (node (lf 1335331) (lf 918844288233209928) (lf 1335331) (lf 1335331)) (node (lf 12953575599) (lf 7822338320538517733428) (lf 12953575599) (lf 12953575599)) (node (lf 15101305045) (lf 8560027915313891016712) (lf 15101305045) (lf 15101305045)) (node (lf 17249067201) (lf 127554355527716) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 127557308317776) (lf 2483134469)) (node (lf 11611234443) (lf 9298077826646756917264) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 1130504670935449612) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 17181016076) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3383707) (lf 1153035866970128452) (lf 13624270987)) (node (lf 103916265447589) (lf 117661166649416) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223433) (lf 1044926383417786406) (lf 6510223433) (lf 6510223433)) (node (lf 17248936173) (lf 8560181040999756775438) (lf 17248936173) (lf 17248936173))) (node (node (lf 14161207443) (lf 810740302842593320) (lf 14161207443) (lf 14161207443)) (node (lf 1007677) (lf 7896017206044386557996) (lf 1007677) (lf 1007677)) (node (lf 135804116066455) (lf 140750777180230) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913385) (lf 747680007421476886) (lf 7986913385) (lf 7986913385))) (node (node (lf 99517145063557) (lf 1135023667417153620) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559225) (lf 8265060179407863906358) (lf 12953559225) (lf 12953559225)) (node (lf 17114587351) (lf 114358336749576) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 1062939679261392932) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3424597) (lf 134156257230956) (lf 1105927)) (node (lf 130303739076749) (lf 139649252048936) (lf 130303739076749) (lf 130303739076749)) (node (lf 936859236700815496) (lf 828747553117241358) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638241449) (lf 891789697939456012) (lf 15638241449) (lf 15638241449))) (node (node (lf 95117487743109) (lf 864780748316999696) (lf 1153035867104346182) (lf 95117487743109)) (node (lf 31339772796951) (lf 138553498501216) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101206673) (lf 2056280) (lf 15101206673) (lf 15101206673)) (node (lf 111830139851395719213236274) (lf 8559964871516177481748) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1237015) (lf 1008900885470511148) (lf 1237015) (lf 1237015)) (node (lf 1466523) (lf 9371954890327439704108) (lf 1466523) (lf 1466523)) (node (lf 12691792317210438565960) (lf 138005219033176) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1007731) (lf 1153029266813255702) (lf 1007731) (lf 1007731))) (node (node (lf 88859811084653856798556166) (lf 116557896908816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943860034904130) (lf 9371900858127027437632) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106994141370981130044981282) (lf 882780299661443080) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162391) (lf 7674674288259443916838) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 891813887195267128) (lf 13355835527)) (node (lf 131404458746023) (lf 112161863598126) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 1130494776001740822) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 1153055654421626892) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 79174434898054) (lf 11678277678) (lf 140751447720016) (lf 79174434898054)) (node (lf 105015642742935) (lf 9297969753449839362088) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972254741) (lf 1130512370469748792) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576181) (lf 7305739396888977145876) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1220745) (lf 1144013272338382900) (lf 1220745) (lf 1220745)) (node (lf 1024061) (lf 9371909855430677545006) (lf 1024061) (lf 1024061)) (node (lf 2056403) (lf 630578720528236552) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 9003056025554968707094) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1384489) (lf 9371702673355143708688) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 9372081008709192351820) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 8707908112678497615880) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 1044926379995103270) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 13154058308) (lf 1597575)) (node (lf 128105521160357) (lf 7822239221555506102288) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745223) (lf 137997836812296) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369543845) (lf 91268860657676) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490004101) (lf 3449251) (lf 9076897063737167347768) (lf 13490004101)) (node (lf 29140480991253) (lf 123157516910646) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854107422429315212) (lf 1130538757407031332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960495) (lf 135249460641806) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731940489) (lf 14362001475) (lf 1153056760107286632) (lf 9731940489)) (node (lf 106115288719541) (lf 7896161319033439420456) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426915254343) (lf 1130538759554515012) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310421687) (lf 8707908119275567382548) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1351843) (lf 1144024267454660680) (lf 1351843) (lf 1351843)) (node (lf 17114325167) (lf 9371909858729212428340) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 91268592222216) (lf 16980353237) (lf 16980353237)) (node (lf 1157564759124213952) (lf 135250937036836) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 135253889826896) (lf 4630814725)) (node (lf 15771984011) (lf 9372080975723843518480) (lf 15771984011) (lf 15771984011)) (node (lf 99135754527527676485861384) (lf 936833944040112140) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 8560117989505461846028) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140957195) (lf 3539327) (lf 140750642413636) (lf 1140957195)) (node (lf 103915996881045) (lf 116561923440716) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535388905489) (lf 1130537658029604902) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248936145) (lf 1153035863346249742) (lf 17248936145) (lf 17248936145))) (node (node (lf 5704425491) (lf 918841537642201128) (lf 5704425491) (lf 5704425491)) (node (lf 417835) (lf 7896071249239915102252) (lf 417835) (lf 417835)) (node (lf 1108003719927611542) (lf 1044949473161969744) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986815033) (lf 108861718052886) (lf 7986815033) (lf 7986815033))) (node (node (lf 125905692565637) (lf 1135024766928781398) (lf 125905692565637) (lf 125905692565637)) (node (lf 1597507) (lf 9298113876334496874550) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 130851011411976) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260681) (lf 1153049058962374692) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764803079) (lf 3178841) (lf 17181818990) (lf 4764803079)) (node (lf 1062952877763674252) (lf 105564659515436) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044949476249731208) (lf 1130494775867523092) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449976939) (lf 8560226075896518934540) (lf 7449976939) (lf 7449976939))) (node (node (lf 774698310208405636) (lf 918841536031588368) (lf 1098987168514900038) (lf 774698310208405636)) (node (lf 30239992635415) (lf 7527046293573482151976) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151123) (lf 16846258284) (lf 5839151123) (lf 5839151123)) (node (lf 16577880275) (lf 8560027921910960783380) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159239) (lf 864786796906020910) (lf 12282159239) (lf 12282159239)) (node (lf 2056347) (lf 7084369475098456277038) (lf 2056347) (lf 2056347)) (node (lf 778323) (lf 1130533264412213352) (lf 778323) (lf 778323)) (node (lf 2056427) (lf 9002902903167637831702) (lf 2056427) (lf 2056427))) (node (node (lf 96218610196615) (lf 139647641436176) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111747322053) (lf 9372081002112122585152) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 7674737322161552801800) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 9002839861568947552294) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 936849883469054008) (lf 7305658333200028598407)) (node (lf 1071952929991475342) (lf 138550143057966) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912724082829) (lf 1130504671606538262) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639757) (lf 7674521152677973508110) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95667109314694) (lf 12215148598) (lf 1153055658985029712) (lf 95667109314694)) (node (lf 9076653869361651925158) (lf 8264961092519480180776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632852) (lf 138001058037816) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 9002839851673342902292) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 101165137297544) (lf 963877534855512118) (lf 101165137297544) (lf 101165137297544)) (node (lf 12685058221) (lf 7527091336166825705524) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956932425629850) (lf 6124958618387998687240) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544902398014) (lf 6789149506826970382372) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 31338833174537) (lf 7527046280379342618640) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 9371954912317672259668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 1153051256106614792) (lf 7047258149) (lf 7047258149)) (node (lf 3457321) (lf 140748629147686) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 548871) (lf 3375413) (lf 108863999754296) (lf 548871)) (node (lf 57727112224777) (lf 7379481334988652527632) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035937878814244998) (lf 747682759421771784) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564517) (lf 666609716570521612) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740061023700435124228) (lf 3178857) (lf 1153035866164822072) (lf 9740061023700435124228)) (node (lf 3691421747) (lf 112162266251316) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 1071941933532561430) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676909) (lf 91268994875406) (lf 15906676909) (lf 15906676909))) (node (node (lf 44531361882121) (lf 13423108168) (lf 1108013059601662040) (lf 44531361882121)) (node (lf 1515577) (lf 9298023796645367906344) (lf 1515577) (lf 1515577)) (node (lf 134705007206549) (lf 1130538758749208632) (lf 134705007206549) (lf 134705007206549)) (node (lf 1103514964915290292) (lf 8560181044298291658772) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 156136825651220) (lf 918841539252813888) (lf 156136825651220) (lf 156136825651220)) (node (lf 4362592311) (lf 7527136372163099492404) (lf 4362592311) (lf 4362592311)) (node (lf 794717) (lf 1152999579059339272) (lf 794717) (lf 794717)) (node (lf 9445881521099733975230) (lf 9002758795676143108132) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 13288276038) (lf 7158066364012550996100)) (node (lf 1044928033423917192) (lf 7527172381168909221904) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120437257) (lf 1130538755527983112) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 108861046964236) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454313395251101828) (lf 3391869) (lf 8707755023276515573828) (lf 7379454313395251101828)) (node (lf 64324987297813) (lf 116561118134336) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449665551) (lf 1130504672680280102) (lf 7449665551) (lf 7449665551)) (node (lf 17114718439) (lf 8560117990604973473806) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 16912449603) (lf 1204243) (lf 1204243)) (node (lf 12416639145) (lf 9371954888128416448552) (lf 12416639145) (lf 12416639145)) (node (lf 103366625961301253300994070) (lf 108862053744710) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805189939383) (lf 90170020102166) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 29140078370853) (lf 1135019267223158860) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 7822284278442500816950) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 794719) (lf 8560036922513145774088) (lf 794719) (lf 794719)) (node (lf 3260675) (lf 8560118002699601379364) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 16375513176) (lf 10000375941)) (node (lf 11068316684945203691532) (lf 105564391079976) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455614601) (lf 1130531059214909452) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 7305793435686459179020) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217707533) (lf 13087408144) (lf 9003083072441500418116) (lf 42334217707533)) (node (lf 9002857885867424759972) (lf 117661971955796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432137) (lf 13154607172) (lf 14027432137) (lf 14027432137)) (node (lf 1153052362330144976) (lf 140747018534926) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 14295408787) (lf 810742501865848876) (lf 14295408787) (lf 14295408787)) (node (lf 1548443) (lf 7896125292435443646508) (lf 1548443) (lf 1548443)) (node (lf 53332287348809) (lf 140754334384208) (lf 53332287348809) (lf 53332287348809)) (node (lf 7047159865) (lf 17181098006) (lf 7047159865) (lf 7047159865))) (node (node (lf 8412526037914533249156) (lf 94567664025616) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 7822338327135587500096) (lf 1614019) (lf 1614019)) (node (lf 15101321425) (lf 7674674271766769500168) (lf 15101321425) (lf 15101321425)) (node (lf 3457297) (lf 11140792358) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 882806687940509752) (lf 4765048839)) (node (lf 61026049777679) (lf 123156845821996) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 1130517865612050452) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 1062926485121859596) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891648401540) (lf 1008913528579162128) (lf 1153049061244076102) (lf 918828891648401540)) (node (lf 101717107957927) (lf 8264925063722461151272) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309215443) (lf 16510050422) (lf 16309215443) (lf 16309215443)) (node (lf 8389566579) (lf 8560036929110215540756) (lf 8389566579) (lf 8389566579))) (node (node (lf 963870385950048390) (lf 864790095440904244) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532541) (lf 8265006131814288850990) (lf 532541) (lf 532541)) (node (lf 2056413) (lf 1130537662861443182) (lf 2056413) (lf 2056413)) (node (lf 141304224719085) (lf 1044917583902081046) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 127005875364007) (lf 7084306408210998558736) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907571875973) (lf 9372081006510169096264) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892515) (lf 8560226073697495678984) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 9002902911963730853926) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 129754720993336) (lf 1138821)) (node (lf 101716168335525) (lf 7379508356586416799760) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120453701) (lf 1130504670667014152) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 7305586270103599759372) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740205152083120300038) (lf 3195245) (lf 1107986671322464312) (lf 9740205152083120300038)) (node (lf 12148170899) (lf 138550545711156) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 1130494776941264932) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 8781397854696597929998) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1225023080250851336) (lf 13691543628) (lf 140753326932056) (lf 1225023080250851336)) (node (lf 35737953558569) (lf 9298059825442386935848) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098999269653364884) (lf 1130517868833275972) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8523800691) (lf 9002947938064399990804) (lf 8523800691) (lf 8523800691))) (node (node (lf 1843345) (lf 1008911880586788928) (lf 1843345) (lf 1843345)) (node (lf 8523341879) (lf 9298023803242437673012) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 90169080578056) (lf 8389369933) (lf 8389369933)) (node (lf 141304359002337) (lf 108862657576996) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 135253218738246) (lf 2483101701)) (node (lf 1400875) (lf 9298059812248247402512) (lf 1400875) (lf 1400875)) (node (lf 57730333810761) (lf 10403020812) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798631) (lf 130851279847436) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476770955) (lf 3506557) (lf 8560226106682844512324) (lf 11476770955)) (node (lf 101716973740197) (lf 139650862661696) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448841) (lf 1130512369261789222) (lf 5436448841) (lf 5436448841)) (node (lf 140203773452463) (lf 9002893891570336563214) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3422740499) (lf 17047249022) (lf 3422740499) (lf 3422740499)) (node (lf 12953526441) (lf 7379508371979579588652) (lf 12953526441) (lf 12953526441)) (node (lf 135804116164759) (lf 1071965573368102982) (lf 135804116164759) (lf 135804116164759)) (node (lf 1112522164304265398) (lf 91269531746326) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99517413531813) (lf 1008922875703066708) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575609) (lf 9371846809433940754486) (lf 12953575609) (lf 12953575609)) (node (lf 1040479) (lf 101164197019656) (lf 1040479) (lf 1040479)) (node (lf 3416479) (lf 891802892078989348) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 3342675) (lf 135255500439656) (lf 13221666949)) (node (lf 130303739125925) (lf 117659019165736) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 747682759824424974) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 9002893890470824935436) (lf 15638257865) (lf 15638257865))) (node (node (lf 95117487743115) (lf 810737552788455440) (lf 8707800060372300988486) (lf 95117487743115)) (node (lf 9002857885867424645268) (lf 123159664394326) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206729) (lf 13959913552) (lf 15101206729) (lf 15101206729)) (node (lf 140753462165712) (lf 82473304375316) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 14295670933) (lf 918841537910636588) (lf 14295670933) (lf 14295670933)) (node (lf 1564827) (lf 7896161321232462676012) (lf 1564827) (lf 1564827)) (node (lf 6510288981) (lf 130852286480472) (lf 6510288981) (lf 6510288981)) (node (lf 1693417238545760312) (lf 828744800714293270) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 30239724199943) (lf 105562780467216) (lf 30239724199943) (lf 30239724199943)) (node (lf 1613893) (lf 7896161332227578953792) (lf 1613893) (lf 1613893)) (node (lf 17248821457) (lf 1153022668803866632) (lf 17248821457) (lf 17248821457)) (node (lf 3277077) (lf 17181229094) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 9076680890955053170744) (lf 13355786375)) (node (lf 131403384971431) (lf 100067235512366) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 1130534358286712852) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478765) (lf 9003056020057410568204) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96216999387275) (lf 11544059948) (lf 1071971067906162768) (lf 96216999387275)) (node (lf 135802102669463) (lf 7379508369780556333096) (lf 135802102669463) (lf 135802102669463)) (node (lf 1744981) (lf 882806692436803640) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 134150351650836) (lf 7852433461) (lf 7852433461))) (node (node (lf 1237129) (lf 1008905283517022260) (lf 1237129) (lf 1237129)) (node (lf 8389107765) (lf 8265060175009817395246) (lf 8389107765) (lf 8389107765)) (node (lf 2056415) (lf 6789032397843495747592) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131196) (lf 1107967979624792086) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8486285992611741450374) (lf 7895963147455695224848) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7822338331541218279556) (lf 8265105227498765598796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 1044909887320686600) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 8707800042780114944038) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 17181376568) (lf 1138823)) (node (lf 128105521160359) (lf 9371756716550672252944) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933703852103) (lf 936833943771676680) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676901) (lf 9002749775282748817420) (lf 15906676901) (lf 15906676901))) (node (node (lf 13490004103) (lf 3359091) (lf 9076843020541638803512) (lf 13490004103)) (node (lf 16308920467) (lf 112162400469046) (lf 16308920467) (lf 16308920467)) (node (lf 8117504253868195217548) (lf 1130512369127571492) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 9530179598) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731956873) (lf 14227767363) (lf 1153051262549065832) (lf 9731956873)) (node (lf 4362543157) (lf 8265060171711282511912) (lf 4362543157) (lf 4362543157)) (node (lf 1761367) (lf 1130531062973005892) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 1071938082557329428) (lf 7986667575) (lf 7986667575))) (node (node (lf 303139) (lf 963880284506996808) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 7896125296833490157620) (lf 17114341567) (lf 17114341567)) (node (lf 15101305037) (lf 8707601867903835865096) (lf 15101305037) (lf 15101305037)) (node (lf 17249050849) (lf 129753378816036) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 129756331606096) (lf 4630618117)) (node (lf 15772000427) (lf 9371864802941729341456) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485877828) (lf 882790748511567884) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 7231952416195958210572) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624500363) (lf 3408255) (lf 1044942872669519940) (lf 13624500363)) (node (lf 101716973625493) (lf 123158724870216) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436416017) (lf 1130531060959739942) (lf 5436416017) (lf 5436416017)) (node (lf 16040960209) (lf 936826793724870670) (lf 16040960209) (lf 16040960209))) (node (node (lf 14161436819) (lf 819747502097350696) (lf 14161436819) (lf 14161436819)) (node (lf 516147) (lf 8264952087519248678956) (lf 516147) (lf 516147)) (node (lf 1108007568553951430) (lf 140754334302278) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986913369) (lf 8560036930209727168534) (lf 7986913369) (lf 7986913369))) (node (node (lf 125906229469349) (lf 1144030864524427348) (lf 125906229469349) (lf 125906229469349)) (node (lf 17248559293) (lf 9298077847537477845046) (lf 17248559293) (lf 17248559293)) (node (lf 1843297) (lf 9127526408) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 1098968476817227812) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006706695) (lf 3490133) (lf 135255768875116) (lf 1006706695)) (node (lf 846771849111306380) (lf 95669054717996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560226109437932765320) (lf 1130531059349127182) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108474212521) (lf 8560181039900245147660) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112709673787525) (lf 878307490117713936) (lf 1044943972181147718) (lf 112709673787525)) (node (lf 31339772698647) (lf 139653010145376) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008921229187940496) (lf 15570526312) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577896691) (lf 6125057704176870785044) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256777044238822162438) (lf 1008913530458210348) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056371) (lf 7379508373079091216430) (lf 2056371) (lf 2056371)) (node (lf 778333) (lf 17181139032) (lf 778333) (lf 778333)) (node (lf 2072827) (lf 7674737329858134196246) (lf 2072827) (lf 2072827))) (node (node (lf 88859811120682653817520134) (lf 117657408552976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 8265105220901695832128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 8560172030501967134728) (lf 1892581) (lf 1892581)) (node (lf 3211543) (lf 828753596807315494) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 8560181064089500958776) (lf 11208417415)) (node (lf 131403384938639) (lf 116559910174766) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 10403102742) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484331) (lf 666610816082149390) (lf 16980484331) (lf 16980484331))) (node (node (lf 783705509597364358) (lf 12080021539) (lf 9003056057440805912656) (lf 783705509597364358)) (node (lf 135802505322663) (lf 7379517376979811090472) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327403610133) (lf 936849887965347896) (lf 64327403610133) (lf 64327403610133)) (node (lf 134706483601589) (lf 7674674278363839266836) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1515669) (lf 864791194952532022) (lf 1515669) (lf 1515669)) (node (lf 12953559221) (lf 9298167915131978907694) (lf 12953559221) (lf 12953559221)) (node (lf 1728667) (lf 9076428662987640897544) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 9076843001849941131286) (lf 2089087) (lf 2089087))) (node (node (lf 31338833174565) (lf 6641602564839673528336) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 8265105231896812109908) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 9003056017858387312648) (lf 7315726437) (lf 7315726437)) (node (lf 3260711) (lf 1062940778773020710) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204363) (lf 3506497) (lf 127556503011396) (lf 1204363)) (node (lf 128104447385737) (lf 9371765723749927010320) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166964745) (lf 1044920334828765192) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074085041038983332) (lf 7674593209172499939340) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11342585993) (lf 3539321) (lf 1153055657374416952) (lf 11342585993)) (node (lf 64324987412501) (lf 138550679928886) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898083468) (lf 11141341222) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735143) (lf 17181032462) (lf 8523735143) (lf 8523735143))) (node (node (lf 114908697043081) (lf 15033720928) (lf 1153056760912593012) (lf 114908697043081)) (node (lf 101717107974313) (lf 8265096200508301541416) (lf 101717107974313) (lf 101717107974313)) (node (lf 48934106488855) (lf 140750642962500) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805995245751) (lf 9003056024455457079316) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1368227) (lf 954875284275494988) (lf 1368227) (lf 1368227)) (node (lf 1144019871287656622) (lf 9298167918430513791028) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16980353229) (lf 6789149491433807593480) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 17181212708) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 17181573200) (lf 9463472261)) (node (lf 1417261) (lf 94569274638376) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 1130517865075179532) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 8707691942095406694412) (lf 16040911015) (lf 16040911015))) (node (node (lf 3020005387) (lf 92369916026920) (lf 8707908145663846449220) (lf 3020005387)) (node (lf 134702859460773) (lf 117661435084876) (lf 134702859460773) (lf 134702859460773)) (node (lf 53331750395921) (lf 1130538757541249062) (lf 53331750395921) (lf 53331750395921)) (node (lf 17248919785) (lf 1044913185855569934) (lf 17248919785) (lf 17248919785))) (node (node (lf 5704425477) (lf 954870334661230632) (lf 5704425477) (lf 5704425477)) (node (lf 11585104751533025017898) (lf 8265006130714777223212) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1108007568553853078) (lf 1130531063778312272) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986683961) (lf 114359276273686) (lf 7986683961) (lf 7986683961))) (node (node (lf 125906229436549) (lf 1135030262339436640) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 9298167919530025418806) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 134149546344456) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293449) (lf 1153055656032239652) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543626759) (lf 3211609) (lf 135256305746036) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 109962706092076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 10403086356) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 9002947933666353479692) (lf 16040960235) (lf 16040960235))) (node (node (lf 918813498284261508) (lf 954852740864573456) (lf 140750776631366) (lf 918813498284261508)) (node (lf 65424633159703) (lf 7822194198753371848744) (lf 65424633159703) (lf 65424633159703)) (node (lf 102158438002440724053245970) (lf 15973179502) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 91269397528596) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642887) (lf 963877534318641198) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150015983770) (lf 8264961095818015064110) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12765696389844770111562) (lf 1130534363923857512) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2072701) (lf 936831191771381782) (lf 2072701) (lf 2072701))) (node (node (lf 127005338443943) (lf 6346436645261274316816) (lf 127005338443943) (lf 127005338443943)) (node (lf 125907840344261) (lf 7822338331533634011208) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 891787498916200456) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 7674728331454972461094) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3162467) (lf 8560226100085774745656) (lf 1122313)) (node (lf 1071961176664260750) (lf 139649654702126) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871749) (lf 1130512368188047382) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639725) (lf 675618015336906766) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1187857) (lf 12214362166) (lf 1153056758496673872) (lf 1187857)) (node (lf 9076653869361651925142) (lf 9371765736944066543656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470319301) (lf 1044936279022436408) (lf 134704470319301) (lf 134704470319301)) (node (lf 134705544077493) (lf 1153022669609173012) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269907) (lf 1008906383028650038) (lf 1269907) (lf 1269907)) (node (lf 16980091061) (lf 7822239241346715402292) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 78074452492296) (lf 1810525) (lf 1810525)) (node (lf 14093884496544365527102) (lf 7305658340891777351716) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 57728185999399) (lf 7822194185559232315408) (lf 57728185999399) (lf 57728185999399)) (node (lf 127008023060679) (lf 9372081013107238862932) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852630117) (lf 1153055654153191432) (lf 7852630117) (lf 7852630117)) (node (lf 3391789) (lf 8781695105466144456742) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p38785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x494605680dca49f1b5c381524d8dae1864381524b8d621b2a924c39905f53aa62f880269d4f49347534e41a492493c92590ea9c7739bc71d8e3d0e823902753cea51d4e1d04754524fa49241fa926d24d0e8e1d0c762524d9d7e1d14764524b8e8a43da446c815111939be7378e690e863992737c7470e8a39ba0d4c197006a09140d45249a49243c43a1907ca4931d1c3a09082a48f1b5c91e52458eb21d5c3ce47318dae1c1a396c72d0bc61cc2921c19f03e7190c0f95241872a468a91fc3c70b2a165c1fa523d8c761e04395523b84b2098411a80dea4731cac39482f90a7148de1778538a46b02b406f52338302037a918c4e30dc548be05680f4a45b068411a8026a4570b640eb5111803617ca84ed09d0e861d04847509da13a1d1c88852298782019c1fe5227851a0d7a912c7390e6e4222911c19f0c7e17ca910c0fb0f71487e1a3857ca43b487450a86eb1425487637686ef1471486e45187baa43303ec4434831906222843dc48b3916622d4428521799ca1cd46745215846609e2909cd05054231c2908c4fb1156215644e8854a41f01141f9520d8be61d6c36e857ca417065c8c081ac914f0e241d247af914e1ebc44dc8730b7d1d2e455874b0f631ec444d43d7877e0f5a904c8a110612bde16c8af6a40f065c0d446d98eb61b62902c3bf0bf610941eb46d98db215f2901c233016603ca900c6fd0ee1039e230858308ed038e071800f01cd47ce8f985bea3ff166c1ee8496a3fb1d642da87250f0d474e1c491d2a3f71be437985f2a3f31d4c3888778a3ef0dcc3388762a3eb17048f9c3a923e321e443d881ea3df0e5c3c451ed8b7e13dc0c347738b3e1dca8f5c7570ee21dcc36b86130be547a60ce80430c360ae410d81c6a3cb013c1f747a5803e006407a47a380161e943d151e38cca11a2070c0b108fa0382205c079081546ce2e0877f235f44cc438440b879214d4320840a9e8714d48f24f3b873a1e2a767c60f07d91f460cf82eb042e07c23d5c5fd035100168d98059000a017479e408387361e12002d1b3020e01640028f3e81031eac3e8400580b600148d980591e5d001632291b300b2016c02e8055235e1fc421f8f431e823cec8d98059033e020404180550e8e1cec79c8f4505da07c400281771d9d46ce083805d2366478c812450389fe140c2be51e78b6e064a8f2c2f92381478e8d9805d02e2401c8138747205247863629030a3bf02cc13680f2a3bb0a541af51db8b36126a8ecc28d05f946ce0b891b3020e016c02a8fc51f823f1c3f887471f91474e1b483a8a10b474c83e907f0e7642128e9d1d321d61cfc87c51d38e8e1cf487951b3a3a6041c8d951d787920584205478b8eb21e2a8e9c0550c8a0f24205853500aa1fc40b8904fa09e474c80591d58e7a41228e9c73b0e8e40528e8c3c7033a014401351cf8e8e3f928e6c4e10af9472e15982bf06bd472630a848f07d9471e30a848f07e91f3645187cca38b0ddc0c951c38c3a01441f8482d90de20b23f5c8a30fd5470636b872e8fe31114098c6372379001e098835e800b17ec0038005000213d43a383d91e7220b410787ab1e4e1fbc06181a88f5b1eb43f847d38f5a1f4a05cc181017146ce02c805b00ba01548128f3f1f8a0f240b8864523664022430c89310c146fe05a80f4a36f46dc66a504fa01a410439f904e880b0f2420251bd8792101a8d7cf3d079246ba8ddc63d0c8a09ea8dcc0ff032546b61e491aca36f1cec67451b58362009a8d9c40b0a6a40cc39f903c9173007c0b348479172211a8d8c75903e618fc321878aa35f3cf479791ad8c8a101a8d5c64303e146a60cf81f2a34f1e541dd51a5828e053401351a3846609fa422c59b0a191ede2d3858709521edc42251a18792102a8cfc3c90c8a102a8cec19f0c8a07ca8cdc597098a125a8ccc4e10a25465e45a88448f9f224c3e74891913222428cac6d70e01464e2cb8496a32345f42aa518f8b3246361bf918b8eae1dca8c4c8a3104d461e32281f090b722d442d5185a2a221ca3ffc8a90ffd1ede3db88710b81460e89b8872a30320b443787eea2ff0de48af517d904e228c42f47e1901222743f047df8f5e1f7c0c347858eb21e128bdc827114622228bcc18101e92d861c5839116c145de376836f0ec145d6404889d115545ce45988b5100d45c6119827aa2df08cc34981b304b145b62eb872aa2d71ecc4575169817619ac8af51678c761caa8b2d133114945561b69154a2c70c141a98282a2c306840d1835ea2bf08cc12e47f38fe62284412515d88ca15f28adc75707021a543ba513d8ea244f28acc069014e003c07a515780e203d28aac7510b261bb43b051539032454645487dea29f44fc1d2514d835e0df412b514b87960f342be51498a8a136c27e452989b614a28a3c13b0dca143a8a2c28d228708cc1be835ea283164c0c3513fa26e206289ec5930ec144ee30c83f2917b1fa407dc8a10fe503e607c801701f521fe45e8821874a1ed63da88208f431e8443f85d49173225445c4803916a200a89cc4e10a1d44de45488a6a26b01a407a5133916a22ca898c37d04b144be1d4912d916622d440b512b871244a61b383a90186207c0c487b38f661f92893c0c30312449608691238fbe22a43e243ad8b4e17021d5c3ad06660eaa890c58706ce061a2e2c4630929170e2e285570b85) (ReplayFast.packedGroup 6 0x4a4a989c84d0fb94c462ca850ca61f1b5c964530d8b2e1252985c149027147b601b91eca6130eec1a182faa60f18141ec53059f2614847ce530386820c12980c04525ff183c1f852fd8c6a196a97dc83524c24a5a97cc0b101bd4bde10c806d014d4bd631a92b0a5e7067c31f81f1004e0a4c09c5127a24e3e2a978c50d25df15cc24b52ed909620a2974c50922754b7e037840493e312d44f852ab896a2392937c4650171458e1cc9162a47311c41eb522582063852900d1f90bf600ec444918907b147e62fd864ca3ef49e493e51ed88e248128d8c61507e145de2b5850ea24f3e540ff8f7a916b18fc0f748a98f9e002a450c6450811227631b84089133161c8f648978c8648e244ac371224d221603392aa9107067c8d8487b878e4ba243cc3c724dd21be39a92248f57065c3d5486d8ea247da435c757240121a62d691f881cf12c407347658ea21d920d6c197035906ae0cb81aa87ab0efc1ea43db877e0f6a0ecc19903b10ff61e083fc83ab06640ea41d38332074a3bdc7530ef51df63a9877c8ef31d4c3bc48678ea245da3b0c7510ec11d8e3a887628eff1d4c3bf482388524b7a3f3c8230fcd1f2641187c8902321ec408485790f621e2420c87b10ad205643d88408f8320543e047a990de1ea241bc86f106d1f6e43787da907f225441f483b912a20ea3fec8950ff91f1e44a87c69013227440448059152201219fc8a9067d20f6454883c8dab22d436a484d916a2132406c8b51019212e44c884a8f4f22843d3479f91421e7a36ac8970da9175644285d490cb220c2ea455f90da157a427c8690abd2136432855e902321ac2af480590ce157a26fc84f09bd1e9e42684de867f204419f428b900a0a2a005c7a700151e7e3cf800a8f531ea400552eb8c7a100a93ec06724f94a3620f928ca4bf0f2492f5255833a4952918c75b246106a630181a8a3c70f2c8f147738eae1dca8f2c3c723c947be3ac91eea3930f1c8e451c7878e471a767c3c71d9d477e03991de827305fc09c46e38eb61b8a3c1c7590f051e1e3ac87868f131d643c441ef833e07ba0f6c19f03d911a61e58468839306740e441c7833a071a0e1c19d038507160ce81c483d7067c0f543ef878e0fba1fac3c707e919a63ae86688ee31d5c3b8476f8eae1dba3b6c7570ed910261e484088533068c14c44ed879a13b20e0c19d03811dd63ab8774a27b0dd489e43f1878e0fc21f6c3c707d946ae03b91aaa4c7190493147d180ee1f428fec39b23f9467603d919ca3870f1c8e1515b8b3e456a974c48907e14b9e1a9834d05f90bbe270853684c314d432082ef2381096e12d834504c14b9622191bca4db10a493652e38c8246f2970c06f23794b7e01d926ca5bb01bc8a2c63d237918b630a862c90270e648a247e58fca0cfc43d8812a5b701b410a92868ff720543fd529383fe4a4a96cc46509354b5e173835ea59318ec9645219a43219328d5c19f05f246aa96ac7a310654a1e0cf928690a722a442952838c324a0c3b384ef249a0a6c0a1526d877e17ec93652d380620232968d15307454b061e092c0a59f190c17691c0826704cc2be52538a0a494a966c19904ce07521ecc3bf07b1075e0cc81d6a52706643139292a5970dfc1af52c98f021ca2963c101011507ce03b819f05f207ca962c61325051f6602c92c30fb24a5a95fc19f257d4b0e016808ca583147c1fe5187833e0bb48c352bf85d6461a95ec0b10af94aee03a91a0a5731b5c317c6190c5d4a1e3219286a56f01ec8cf488d911a1f02948c5312521498e1e480790a6a10228d9c06324c5228e2cd850e912716a48d9488f9146223a407c8b5101e0cfa3ecc7d911261ef295ac12909ea00ec0a152b386fa0b32958c6d70e514aae28f92aaa55f0a9427c8142a5570f040fe863125560b5c93e4407879218dc22484068a2b067c8c345118a22158c28a408f80ce023a956c37904ad0fce1e383f2a55749e41fe52a98ae615b429b52a786a609e2952c34504f14a8e31c82192543113c915529f82ae20943eac8a10fa94a4e16b81d68c5b0f1c0259292811f18b493c8199011d4a7632e8674a5371b7c1af52998a2e1cb294bc12902ad4a562f285e7004d49e693c8836904f209c45187bb01194a4e24983f089231244240857ca52314ac2be528f808e037a946c05d0c594a2e17982f706bd220645188810ba907c60cf81f0a51318dc220922b8c1e196a317c50905761c1a048c19900b6023e317922a8003023c0008090a50f0bb40f85285877e00c41ec52838dae1d9c380528184760d7a90dd21b104d49fe0189272a4fb066431881d68fa318e43e8462d878218b428e83fca4f7013c0be527990de1fe293bc56d092949d62f486b0a4e70efc30284f307b1483e1e48443241d14fe14d87068a7b14f42b5853ea35b01ec8d6527189c214ea937c6d70c3217ca936c4f507b149ae9358156a2770f1c89d526585be4992935d26110691efe445808d060721bc3df430186020d2c18152698c1a196a933c70105221c12932c1990c4e018c0eb44038792100a931c19902520b5c0eb81570fef1fdc930c8930fb1497e03a8406859f06d40a882cb859e0d0c165518780f6461a92ec5670ac20e6c3c3525b833a01240e0470b81da2902382c70b0bb61c1292cc8ad1003225440052578dda1bbc5e952558c3a0722929c5010af9)) (q (ReplayFast.packedGroup 6 0x331c0fa83c908ea180401b8ccb129e030c46e94c3132a0f5c051882f18121f04a5d54c38826105466b821f181152fe0bf8181297d5306051865908ad52fe0e2819d0bba009a4a6c17f030225344a78026a97b46f42218441044d52ee02e808aa9730784115486b8b3a0dfc43554b78c8a01ec9cb54b5819a0622a59c1db29630c9c11554af829e0cb40be54ad8cf21a142f954ab879a0f2429c54a98c2a184c28554a78b0a5062a52c75d294719942be54a18342067c13c43e1898e0f8422e549f898e1a242cf84e107ba51f428585c523f552762d487530b0e2012a4dc4e10a1951ae161946aa93308e413f5497878e0f2c24a54958b0650daa49c6830cee17caa48c6f50df617caa47c5a9278e46bc2df548d8bc6175c383548b88ba115431b91a0a913076c924822b06a61ae413d54878b0e51da9e3c38f278d52162c39477230a16faa41c4b90b4e52062c3947728ff46142e047c98f9221f2a3ec64f28f70ffc22954798ae615b429d547786e2030c0c454758b522abaa39d0af1bce1054866547183b609f2a37c5d70bc21a5c365546d8cc211a2910d22103ad50f61b2943ca8d7186c0e44281864e0784111427d85020d3413e53bd88c24ef2a34c6890929519e26d884ca8cb1e4ca31c6ab28c1512e392944aa5cf4b9c13d5461873a1e22a2fd13727a55176896877ca8b71bb43778be2a8b31a640e5839504f5515e32181eca8ab1614433545389d204e2a28c37b2315513e2b1853aa89b01cc0f5544b82c20bfaa24c5b523dd0ab61b581a706320ab2a23c61703894fe609d93f88e971d2c89e544580ee07aa0e1c6170385510e8b5818aa88316042a785baa87f070c30d86170ee94f1e2d493c6a87b08c4125486d8b1e21b2421c7b5108550ee3789174a8730774013543788c211e23d4c1e5249117563d485d4a86b1c7439194338d0e19ec2f95431871650162d69404a85f1b9489e542d87161df2a15c8b127a550a61b786f10ec122ce26d85450e2213f4459877ca80f0e04a03542381aa508aa13c233073a09faa12c1af0589508e0678026a84315b424d541f8c2a0fcaa0ec811115d506e8a78760a8330e9489f8762a82f15cc24d517586de45d43b054078b32501aa0ac61907e1504e31f81eca8231aac1ce827b00e609faa07d1330efd50362728138a81707e47e448598fce2162a04c7b5113d501e3cb93f2a80b1c443be540384ae500630b81c6a7ff0dd42c9866b0ec54ff60d782c6a7f7138429c53f98dca0b229fbc1cd05c14fd60398026a7e71a2c8c553f1915e215c2dd53ef8d1a4fb606c825ca4b30aec3824249a4b209229f5c64108054fa6350877ea2eb45d415553e7916e44dc43353e58efe211c255455d8aba13ea9f1c35304b14f86270850aa7bf0d3412c53dd8176096a9edc0bb03154f6638986eb0b5e0e3c3be916522794f5e2c586eb0ec14f562d793c8a7a71bac89e53d1a2ca1d829e7c81111754f361ca827ea7971c643be53c9871e4f1e389877ca78b0a1c40753bba77611da9e1c36b0b1203349e0c14103154efe31c81eca77b11e49ddc83f0fc54ee632092e0902b205445753b78c36070a9dac4690af94ece287850b009e46c29d8c04d03814ebe0ed82789b4318440e14d8b80f21012141c39925ae0a0a6c4d3af1b16019c0328d889b174ebc6d080631b154ebe02c805b00ba3cca418c05b083e18c4046883107f94eb630893ab80860712965c7070e020a34965532f80e64cba9d4c7ef06060016002808c81ef02b408a80f6a74f01d48a248278062209c939526d805a4b0c90d926ca60f13e498353a58bf219328e5c00f0166472c0e3532d80e64cb29d1c02d08564d229d0c04903894e7e219864ca70b18749c25379809a4de29cec00d038d4e6e1af93998db60a629cbc61d00a24d0a9cac1ef102607c2175c07705d607c29c9c04d0c360b0c0e3539180960fba9c7c53323414e3630e805107e9478e05891e2a71720641d35389805e02329c3c5e90bb21c1a963c02b00ae4b1a95fc20f257d00160028000a70b01441f947ed8fda06aa9c1c115245d4e0621f887aa6fb17ec9be537f8c1e112c43d52e9809e4ba243dc04b10f54df61ec83d70b12136c23c884f907e213a9a2c21326894dee08a9250a6f308743089377856e071a9bac07902614dce30483d6a6cb18dc9b253678c5600ac0809366a473182491c5371829e0b229b7c4630cd14db614682fe8fdb1fb40a1536b80ea04c29b4c62b00b604149b3c267011648840ea5365888a497a9b1c64503dd4d861eb917ba2f619329afc61b038d4d76146839905fd4d6e28593598ac214ea9abc5d723794d561be915ea6a7036424c5351829e44e29a7c15b02714d3610f804300da4d129a5c61103894d2627a83d8a68f147c20b83fca68b18e4308934383e207bc0e3881303894d0630e81c6a67f0d3412e533d8c3a0712203c06f080d4cee09480ab00664b561e092d525814ce602181c0a66f01bc098533580de112405347ed8f9e1fb2999c045089e029a24fc05b04024b0a24cc4990aca127a998c68d0d954cbe13b863f23514cb613b88b4a65722248c484b324094b0603292c0a65316fc4028872a64f147c0b78f26a64b0a3416253238c8607ba990c29524614c7e11d85f2a63b14241fa531b88de481298cc5990ed94c5e30a83f4a62b18f48d0529380c6) (q (ReplayFast.packedGroup 6 0x112429c8c33199631dc2bb85690a1a334c0c0817f00da067c013851f135a317c27a8cc6986715c42bb853902f60d3c1aa82fb18ee30cc16b8cd31996147c04b817f030225ec4be8026986715dc2b4850d02fe060462d8cb1195a30cc6544c5583ea53cc63092f7014e01bc63b85710aee4b525f0cc5517c24bdc036811d00092f866528be118c30474049800498ab33ec6308c7b02fe15c42b485770302113c224850d19de14e46798c3389ea147c4d689ab012e009a5f0cc7b00c6066467d8c610ae215dc053806900de315429c8cf30a3e18c45f093a90c5a33dc619841726752f8667d8c610ad215dc2868cef09ea10445f054f1a9e253ce006803f000953c666b817b03ea53c464f81ff198153c60bf8181033e01b4a638027000a0f2408e946b29df114c053546b891a48ca695d46b1a5553360bf81812999284634680dc8fdb181c15387ec93ef27dc0668a10a9db0d641a3818101be038c0248258a9d7047ca74c03f014d53960bf8181033e01ec01354e18af615a40c080e301ba012c24a54d78a764682a69c2b70a1d52fe2068088a5db03fc07c4d4fa5da0f5a697c04d297d32e62fb82010c99321e03980fc989301a48bc4995a9ae26541ac834f000a01cc13d94d329ae2654002807300ea01a4604807129ca333c624802b29c234bc6438cb91062353aa73c59306ea1d8aa72cb3529b5538666784a11995535ea6b8005001a265436094e50326133c265817b29c15396a6b8005001a26543608123099a134ca70cc092362335c1ac834f04fe3144a718a4929c24d8ca6d54e3885a10d468854e199be129c665536380f64d8aa6fc5930ec553762c99418a9af26546288ccf094a337a4cac9950d6a1adc2b885690ba2064c00280930249265605e80050d661adc034807500e63024a6d845b132a535c4f454db993e080466b54d98fce22c43b154d78d661adc00280931812049403a845b132a2922a6ac32b0775534e08d80f8915322a40a14885883e2212418c51f1061534631891b2817b00142b88577185e02f46288101181201ac036806f18ee4b566658cd30a72147c0bd92d4a99f03b453c52d5993e31dc1a7835519820bec16b8a9a817b0154034807500e601c46048ccb193e31dc01581990c62334c20f8885198202f40bb92d50252317aa65d4cf2996104c2148d26a99f342468a841d1a21532ea658d2aa99b17742ef8026a7531854022844d2751532e2088d48a99310642128d08a98f05fc0c083c7008a009aa35c40f1a29289e51380cd13f54b6e4f580cd13bd31266248c3aa5870cb41114c4989423122941c16102f930b6017802b185949ce026946a99d71eec04349978bd21a5a4a6c05d07f922fe32f9222800b33ac66b8cd3000a1d1c6604005800a33ac66b894d19a649cca63817118ee05fc0c0817b02ee302462f8059025222fc01383c70792332c22c851f132d22fe6178c090056335c1ac8347033a06540cf82571922327c11381fb093e24c445f9282800b30bc6758cd7129a334c93994c702e231dc1ac817f068e15c40c094ab004e06740ca819f04ae324464f803503f6018c0bd81771812089c62f8005126222fc09492838f7602fc3d1527399a633ac66b8c2f129a4b0c64f92730e76339a939d4c300524b6c3218c09086a49cc663928302e231daa63c40d085210bc6638ccf298b18549d452c3a58610d42148c09008a331a961d2c30c4e530c617864d005222244459189060653140028c08a58707ec1008c9100863022939d28703ea083c0028c910f7646243f5927307b206ac67184ef0536184c398528380b210d4a618029002615c41a78051009e324462f820702524b0c3dd87cd0fd606ac1538ce30e76339c36b82ed250621e4395865f0f1153160228041198e208c62f54c38bf617f46638051192152ee0dc82569d5305fc0c085ef1d514ea624383f0a74707f4046529582fe060494a519f894e3142675c94d166b1afc675494d86b20d1c12e894d19b630bc8cf8b35198d2d3e31c865a966b01146048cd3166a103420f843529852cd60228c09009e317c66980511922091401485710aee4ea40fa8207040607e49d18cd71982327c94387d10c72339c29d8c7703e214845a7814106422cd29d4d3a903514e8e0228c0900a2324402785690aee0f942878adb040e07e466b8c9f0c7249a28cfcc2f19b62534014857b0ad215dc1e7860108ea1274a5d82451922010c0268c0918be334c286842b274613d44178bdf0f82030c002808903ea017402d80591996327c63b919f07fe05840f854c3a98a335aa5dc5690af60f3c24e8c2f19b611d44a6834706b20974a61804d18be0f3c2b485772976334aa61c5690af60f3c24e8c2f19b611d44a68029068e0d6412e94c300a605dc6048c9108ea1804660820303522b743f7822d105a0f5c2068415298b04c466554c39922010462f94c3054205ec66054c3868e0d54a614b4193f603145a04001881a0002a61cb3102f60b12a5dc50d09ea2d124cac9951a4610c469349958836107c69c494f80b24a5a4a6c34706b209742bd817f0ad2060466d8c2f129e3244122894d093a0f1c4778026929b3244122817f030225342398475199e331c1e38027033e177c64f83f1089a112c604822703f224c24a7cc2f19b60d1c1ac825d0af605fc2b48181033a4744a5f8027093a) (ReplayFast.packedGroup 6 0x89aa91c38716bd5486148835eaa3f337c5f5551d84be0b32a8dcec71d961d04766551986be458411b85f2aa0b0df4a82551781da29eaa8ac1bb04b5544e8a88cf6aa23012c1fa46dd8dba17caa87c45d08a601bc8d0550d80da07aaa85c1031c6954261ee8494aa0f06e412d550584b20abe157835eaa071abc2f954fd8cb253f2a80c71d0be553fe0ed94fd814a08aaa7dc0c7286f12cca1b54f9846e4dbaa7bc387229d53d689e94f382761b9428854f18d56196436554e5817633daa71c3a71032454466f54cb8d5a4dbaa64c7b5075153160d78d2b0589530e11b8668a8531964a1454b58ae61252a53c3dd292b053c288546b8b2651daa25c3dd0a21097e1a9825ea85302949fec1af04594fe61be81bb27eb08cc12c53cb8d4a1aa42f951cb8302472a449c7531125487e2cf921e85cb104c1724c618422318265cc62719714e8e1b494a698bf016c9d145298b4a14a262dcc5f18b54d261cd944a8503025414053478962525291cc37d27f9127e21a849e8f4f01949a34035806a48e23aac03b26911b563aa86d489bf0f143d3428b878a137a0cdc19b05154ebe1b89366a4db0e3c9364cf786ea33da663c06f198d4dce01e9372a75b162ca14527f885649fa983c03b260d4e9631e938ea13b427439a873d0e76423266bc61719ad32b630c8caca72f0f24a72533d80a24cf29bec21f27594c062279300914301ec450525580a2495290fc757090e11ec90f918aa6cf1644a5a533b8b220e9c8a994b4a657470c3168256a63b22c43da91d2a5ab0dd42c99151226e061c9fc913ca58f076c924526d8b5a4f2a932c5b307361e1a90cc59709961742903c365074548162c6947699bf164466f51f98b5216fa8f6c79523dd310e2d285870b7d31066218c410af922a605580331151467e2df9181a35e1df2294c5430a5144461cc93ae9a570d4c1a181af04b1348e13d827f015a4fd2684c37d27c60b1a67fc36927ad33de2c9818899e70d341a08cef8d1a0972671c6950ee5337e062818899b70e74355878499af012412a81c899a711fc247857c9997184c45f42e5806217ec312808d0f761ee48c4920907b215144a642e385ca0cdc1714cc7888e53aa658c61704a60712656c04f263931de01e860907b131860368643272d1eae0bf81810f55313e00691bc985b0f7422e41d5a43207523f7c07101f9015602a87ef181130161978222945728ac6938d2308463422515ca2b1a22105c6864a2b8822103c69c47ef98c253cc66d8a2b081a30140029233189e124c3f74c05812e28ae66d85710aee301400280bd00de01ac29c8c2d19ae332c63b8cd3195a147c5154cada9964ea46678419085e349a616cc05000a336c359806f18593016a798c0519b532360b7853a98bf532469184131a19313e0c0825501b91fbe6488cc7007a1fba617c03d0c12481a616cccb19be01a48cf4c05830203745f0c68d01bd2cd603980f2905b007488847ef97c2336c0c080df01ba11ac11f8255192218241eb9181240d015666d8b3519b630b402a840d0c5a33ca02ac05519ad1eae0ce8049004d01566168055001a012c0238be1198e317c9c18c5100ae49b46694055980a20b41e48c2d17c2336ca7287ab185e1fbc02a8c4f011501560bf818100aa016c013819d19191fbe6168c050f5630bc41683c929ca01fc5f081a5044e32c404580570fdd30be66d818101fe0374617918119591fbe3f7808a9963336c627c7bb231232b23f7c17f0302015402d8027189e045446447ab905a0f24a728c05185a2f840c080e5246608fc07f8cb10f561fbc181808b00b6015c08a8c4e9963336c0c080e504aa3242602cc2d180a336a416cc2d17c2336c0c08ccb00ba18944168c0501161eec18191890fd6222c6178cad01ca530c3264cad88d612342498ccf240a331a617cbe119b608fc12a87ab192130160c08c2e905b017466d818101fe20b4014803101be124c663482d81fe2f8466d8181105a037ca3580dd08d6124c667823f04aa331c9028c91105e1eb43d5482d81fe189460280bb17c2012c02494c3198e324465680e3047e1eac3f487ef241220b41fe83d708c216ac259937c995b012c663862517c2336c2468ccf265647e2617c029006200bc6638c91092609540724c2d800a32b40398c9f195a30b4617800500e22f846658c771062334a656cc2d195a332a617c02b185d32b66288cad19b530b6658800500f6338c03a800d17c2336c35b8cef185a327a677c43f298930b666f8c2d000a015405e8cef0ff20c0c0458cf3a9c6335a677c62b03aa099c6284ce3800a01d403d805517c2336c65886b7196a337c6638c9f18a2335c617842d26cd32d621f8ca89963001403a807b00f2006c5f08cdb193e314466b8c2f18ee333c313802b08664da49638cdf0f761ee4181865f0c7a462407d888b23da49946638ce710f24e946714ca9890e470a5f0ccdb03ea2cd45f094db19523154002807b166a2f84a6d81f519523154002807319963144656c4a70946337c35b8cce9953335c1038c9097c32f846044ca599ae08246604c7b880214e262ac04918a9303664f8c9103f23022603cc7b183e301c0ff8c0c98f731ec67f8201194931ee10481fd1969316e6958d3c98ab185c12a81c497c305bc0ba8be129e130ce31a92a097c353cc0bd81f50ae215dc5f08c55089e)))) (q (q (ReplayFast.packedGroup 6 0x7aa0c2c0c503091dce168837d01fe1e64345877323160eec3b78565069a1bd437d825904ba06740dc80df246a008c6d683132ba6459c74e55d38d9a1b2433485f30c9e135a6d6c1cd2ba52b9e5738dad072a46e2af5c37519bd57a6162944da7f21f9c458942ea7f304ec976c37522813a1e0e680ed1d0d36b68dc8ae7075e2b9c1c98dad069a0d2c1be80ff25da06bc8a68259058a1a349478017235205d431c822ca5db2b9c1c98dad039607b4a26950d0c720e4ca8b92ed14a136b6573834b06fa36b45738393153a294457383b31f9e073453d4dad835e57ac1114c5182de14f2573d1b906562b546d68ae6980f05d41164ae795ce301c0cf95e903ca079c9fc892318a21d6c3ae85f2abd30df41dd95e90f2a2b5aaf4cae706fa0eec5288c07033e08ccb04801d00e601b413f86b9194a57a2b04c1f10c86294454e83130e264052afec5770ae214e2660c8b70ef9301e1958c069893104c6ee4c0786fa0eec660837d15ce0eec07f823304f245c448f892314a21ae4af48c49180d563e1ba958eabf70a3417d4ae7a3720cac57355d3aa2e3a1aac8c0bb2bf5560e22c84d6aae70dd42c99590a52b22c43b251cbaba6370a5f0cbe104ad2b9e57391b8966b05bc1114ae795aa36b459a8ae69cf735fc70081071d292cd61be83bb01fe57f473d828d252a0bfc528864303de01cc8e586c52b06545c59a8d7f1d223a541af8203020e3a0c1268e00a397545c6bf91cb1d2132966528c08a52b0a34afe837d00ee05a40ac81ef058a29442f28639037248b494a835f1d57302c662820919b139ee0e581ed28ae07aca26863900ee39ea74ecb790e26545c7554e7bac122bf43858e7b2ae60b6c74e5609aa2e4bb2afed50d00da0a34afe56079afe35b40818db4ab271c0416355839816314c0828cd0a5db35fcab991cb84123a62573c37d07762b9c660c1af044633041124dad835e0df41ba8dad24720b14372813b227a45ac8a04dad8b260dd41a98d2b229a19acac94cc1835e0df40ba82c50d7e34aa64fc6510be52b9e53d8ae701fe0a3417d816f05fa0df41dd815d02d205840ac82c505924c3c5288c9f198a3f0480882671981327e0dd80ff1b5a472c9768c9f1246560a976c1fd1afe099c6de51cba39603ca6d6cca303fa302a573cdad16be2b9c189951725da3a426d6ca9d14a207341898fc09b37366c6d656058c6a1caaa15c37522821f9ca15560380d2029c00780f2a24733dc8918108ac030e44a0255ff85620d7aafec1ef0c8605bc17f55fb8f6633da901c03f04ad314607f88132af2060402a80bd004e19ac06d94ec966b060459a8c50998333049018e90ab070df41af9583029648b2901c35f00e2480aafcc395234d57dea9595f58c7209eaaf9d41328ae1e12af8c06d264557be13f82790c7e57b603681f0abd34fe435286a92bd24f2aaf5c175058957a63ad9536abcf45440c255e5874246e2ae0c39d2b81578e2799070a7f31a1c9fc55e18752205c89993e8abbf163c2398762abbb515c8ce81eb00ee14f26cdcd9b03f637eaae8c13b2ba1576e2cd9138abb30da43b055d784660dfc345877505720962aeaca67240a2b223efc7df1031574e71a81011d3d574605d818284cb09943bd54e386ce538aae7c3ab102e44ccae2c38b0e265712ae6c67926dd572e0a782ca84bf0df412f82c4ab9306bc12d55c78716569618895a4ab8b16bc3be55c38d5e3ceaae0c6af0d5a54daadfc68d04b556f61b383892b77558466f55b9a29647aaadbc1b5059556d609d814f030e060c2c680c316a156ce0748268ab630c4499dc367267556be05284d6ab5b052c16255ab8d121dcaad4c36719bd569ea3c849aab4b0e9c40b913327a94fa62d793e8ab474f5457e55a18c961d32acfc15f080214f2acec5630ae61272acdc31b075556660d19538ab2f08cc1ce86ab19b654ac3219170ab2b11d48325593817656463b1916b19ed563e89b91510b2633dc3b180bb0cd64d52ac6c5612841562e1a582c4ab131a3491a55878eba08dc1af558580d2029aac1c37d06be0b140dc922cab0351ac533557f89ae1b32abec1af044955ee05d91da84cb0cf413282e0aaf305fc1479142aaef164c1ba9571030d55d60dc814b05953fce7f98f6505ae421aab9ce91289a3f02ab8d16b227950f6a1e956f90021f8aab1c31b2ac555b62639330aad7029422d556987ba526aab3c07703dd559638082c8aac70c4457e5561a2a60ea2aafc59b2a1153fe32c94feaabb0f7424c555b85964cf428854fb8b1e19c4a7d5559871229eaaabc37d06a60ac412b54e5a9ca55561a992d4a9cb539412e5553845e0d7aaa8c1cd061e3f02aa7c311153955361a9834506b24c7aaa5c353068a0b1aaa4c1b7014a08b2aa3c5df0bba0d4c1a2823905920b1c0269545828a009aaa1c2910dc55506148953f858e0b2402681c4aa7b0e1c1d4495792aa255c2f9553b8ec65326a6488b0aa730a3c013553786fa450c8b082910be554d62cd83dd296a142a456c58f0ce222b2a6cc3730b265364a3548ad818e21b44569437907e50da9b3c3730b1e19c43b188af0f664d9aa80c7232a0154cea87800d008a468422d552b84f654ac13f55318096117298fd161263e0d7aa97c3871539548e1c49522aa5b01d422c528780e64a1aa95c07303e154a6a5585f2aa4f454c1d55525835e) (q (ReplayFast.packedGroup 6 0x45c2a6cc38b29b113ae27586e2ad5f370c71a8107207d5ab60bd8226ad571d6c14b835ead530a64b53c01f0022037ab52c3632d195a8e1b383a8ad4319ac372876484cb0a1c13255bb86ce56eab4fc6590d915a768a8965aa75b596c8b593acad37454cb2d56998362026c1165697aca22082b4ac19d033e0892255c461096612aab24c1412c915a4e0d880db04b55a4601f80dead1f0a4c17f42658ea61c4c132568d87165a2e18b83a6ad131a243b65687814a05f2b42c243101d5a0e26396818cb21b42b3fc3b91c4959f636b872aacf70e54b3cc32f077559de1c98323077530b631b85f2853b19646164247853a091ab3ac27b064e0d4c963565186ea5942b39c293258d59c61c49206acdf079413c566d85260d7ab35c2592cd30124b33c611038d59968aa91652809598e308825aaabb131caae5661aa8e15cc8ff565f8fce22c48aa565d854e44f2b2dc36d0b1a05040c3543b8b260504a1d5659903258b28b4c3750b26454489b9168acaf1bb4ab856558dd655c2b29c5d70e0545a667b91690ec54d060289340aca3454489b9141054a44f2b27c60d0e0559361b49581ab020e8a187c30f17060c545d4430f86160c3c5c6564b872a0eeab24c7e10555591e05d92958b260dd494a8cf6ac8b097412c964380924d7ab20c0210026037ab1fc049008e0b12b1ece391b8e040475155038d5a540a086c10d237158ee917807500d2115ab1cc2c9009a0b1ab1bc023002a0372ad6c1b52b5953561bf86fd0b3a1dd2169c1752c6104361698395021a0dfc3cc94d4ac6b0fac0a88844ac67166c24e85730a2558c6603804305894dce2069372ac5f0ffc22d562d870e0e8ab0ec6110c1a0b2a086d1b906560432adac5e90bc21cbaad1c4e12a8f0f7442254e187f240920dfc1bf0595536643f877ea94306840cf827aa87308e407a52818b6a1e2a928d00f1f1609147124e3d84fe09ec039922e9a5f081c6d74c07858a55bc0e24b1f80d248ba4e0c1df04f9043607f810d03251dce3ae9280821b2b54086828d2c3a0b4c1ca83770ee62c7c0fa962105920b1ca9f816902ea18443d48eab1a5e551c1af42d589c2166c1ee850a821b2b541bb8da705a60e541dd80ff2c3a1dcc08681f52ae21b94adb82d50d72568c4e080c31c7927061ca837707761ad435e925101ba5384a5080232a42301a16ac37705a60e546d395710dca56dc0fa877301fe27040749251017a1b94061859329b2389461888950cd60b5425682910d96194439587391c6504361bb8da705a60e541dd961d0ee6588408686a90d7256d41489438821b51aca6c87e30cd61f1c08655b5aa7e176ca1cc72b209d043606182d328720d4c13d827f2a5603a431c810d291312b4365543985a61dccada953f045e175ca954e43ac0e01dc13c4b1f86ee0b4c1ca83bb051a0b4c1ca83772ae21b94164816902ea053ca448b1e9c7b02f41bb82d3072a0eeca1c95a32a4248f471e8e430e8639c271ec7390e6a38f2ad1c35304de0b240ba822aa8732c9cad1962328d527061bb8395294209fc13e949906a60b2409d814b028a053cb1689c128722c92b16cb1f03ba009ca1589b0963f1bac58f4c078d724f2c0db8c07059554863ad9520ac0f09fc13c863f03e147362cd91cc9cf7581c73d8101020a38a2b15c6e70f4158a636b916d0e010b4e169832b2371589e274857cabab0d941d449a59346269401353a1aade4e84162556f858a186c16455538d321b3aa1bc2c70c2e54fa400c59f10010b4e16991b890031a243ba42d5aaa65752169c80106fe0b4c3cc886b0ede56ac33594372c3a0dc4061823105aa092eab7824aa86f0b4c400837f0f321dc42bf876f0cd656ac4358773165a2dbc06182d5286e1f8aadbc14b2b6d579632c822a9003579440041d187160ea20e7c1d1039e1752aeac371058e0b240d2813b2ba94fa61c893e884cb0e34899880d04ca203aaead61f0305200616987732baa2f645b38b3f06e651ac06182310fc61f9c40088b1048e0694165814f27a62f42aeac3771b4e0ddc53d82d3234e587411895b5050a2b5c11883710ea6203c3ee946b15a956d606183710ee60b1c16481a52c3e56d2169c2d32371560689f913caa3f166c24a55178c821caa169d5810dfa0ddcb0e82d30f2256aca8b8ac915821634259889485a7587453d86fd06ee1dcc3cc95ab07760e4c07f80e304620dc406182d31c490b561b892052a3d0b4e8d38ad7153a57543a987130fba203c16982d51c3a38cc0f98e0cac4b190c39556238f6622eab10c6e52ae355c4a3555818dca1dcc56a95712b01587eab78246ac3b1dcc533561b82d20b12b0cc2051f914a563f39294a247030c89151a787222b5a6d3c397234d367e8b3853c9b1b367c6c682051b4d573635195ccac2f158428656158aea159c2864d81820e3602b04c4b301da0432a05d6091f2a502c6dc5609ac1208041038f7aac27193c36553e58b5e4f92b08c06900da09e2b07c15d0f512b9e1a982b304b11dce8dc837d15ce1dcc19481af0f321a2c9efd3df077558363ab837d2a0a09642b482b90ee9582e6e18fcf03f23e7ab04cd8f03f636723b9c32b15ce0df43b995d3872a1e641dd4e9d86fa06e4901477395ce0df43b983971b5b1e441dd477395ce29441be80ff0f321a2cad583bb069a0e4c12c825d153a06e406f8773002e) (ReplayFast.packedGroup 6 0x1db2bf4c37b0f3256aabf3c71121e55f961ce8784afc718dc201568d8b8647c4b4657e186c60c5cb8357df8cfa4dbabeec3632d155f6e2d285490b7d5f661b68186afaf0e448cf57b1af6210b42109018a73b07b40f585d727395f563da83aa830b16440c254ff864e53fa172c05d05c959ce1939672ab6f0cb4adb54cb8476532a275c29709d54e9603c93a4a9430d6402a866b068e0972691d4a11a4522ce2d688b296bb0e3c5ae57c786ce5f1ab55c17f2d554c7698e886ca81f16a4a0785beaf0f5e1cb8e97d39baa10946f757d1858e4ba416250459d2e41147e357cf86e61d82be6c37103115f2e2d48a5497cb0d0417f4be3af962f942a18be2af97151c2a68bf8af93005c00680e4af8f4b440c4534f828a4d3abe2cdb503f23f12be1c5a90b4a2b4abe0c61907e95efe2d489dcaf7b5d0c32d57bb802e003406e57b98c8a17caa88c4932a215ede8d58536af6b081c0fc8fecaf6708f433457b1a03e105481457afa08236dc104900aaf5b5eb4585854316195eb62a6854716395eae1b391f4af133754bc48deeaf5336e46d884131b6510262eb8408af4f15cc2b2850eae5f5cbc45d5181a3021702a07d40f10e15e962d4942caf470d2c1a082c6af4316a41c591f4af3f170c8f883aaaf170674bc542afa8160abc66c8c0b2f3b0804651579b8716224abccc353051a54aabcbd19d04554f8e06f81b927c658fabcac9cd291e2772985c4e5261548c61489230af2710b485657918d16535244ac587112955d61be81b92aea2b9c162578f81765e361b38188af0f5e1c85b841521ad5e2e0d08258af13104c6ef5787884210b4851578590da29f2bc1d00b1b6e080c7c9578186d20742bbfc6170d2d5df69c28498aef719ac02a534f89d24d3abbcc1612bf55d0626084bf0a9e2f7ab8ad7412e2a27a2bbbc61905955dd6aa286caaee736d40fe8fc4aee319448d4576f8c1a1844163576d8c1e0fcabb5d1830ec1423e7a7908f05be3f5abb4c393072a4672bb3c5490a9e2b1a573c37d15cd5d961bf94910ee95d8e4fa948f13c9467e2d4919eaec33e4c7e381f91b6d5d7e2cf8494932f176c4cb575d8a1a143c37f83f0aeb75d6c4e35743833a5d0abadd3af13a55d660da8052aeaf154c5e15755954a5d4e9d78a5c81af035c0135751851a0e6c17d530b851e4c2aba7c5df0bda1a5aba6c61727554d3e147934eae630adcb98574bac7e037a918c6f724615d261a59230ae8f4cf428682c30a1554661be9518ae8b139c38d853aab2b56548405743833e088ab8ed0cb21d610846f255458c2a0fb2a88c6152a213e0e02095449efb5c7418d83111489372ea7680049b2b01bc02180a6856b030c15a4d91aa021e2a15ac0cd13a50abe15a82ae9b1b36546e58d9103f6081c6c64dcb9b2a08240ff8d8c9b2336441008f7c9b2b36546e581f7040636326e5cfd903f2372a6cacfa71f0607f46ca5741898212ec4f5573fae7e5d040fd82071b495d066c982011f015cfe7d98def03f23fd2b9ec6190e015cee1be81bb0c1a0964684835302ee0b327e4d73b1f823f241048d9cae775cec6dc81ff1b5d5cee10081fd20195ce62a4854f179d5cde147814502715cd603880732bf55cce2c285831585281e2a98a06ae63470c15c8510aa734584a9c835e8877192c21d557d865a55f2b97c8570b815cb689f83aaae57153c2a98a28a08b099c82257298bc6175c3805593833a068cac9572780e201a40be57258a9e2b2aa64c36929925762961c1af2585564e2f885df2b255c8e67f8369229d5c868218e2b2e3f09147c9571d948e0c4c549571b9f8e0b5c7a057198622296ab8bc38923a657545344bc18aa6153c5e05715897e2c229fbc38d27ed5c4e2c285830b022fb24f7c54913dd5c462a78abcae1f0b2436b9565aade5592b86c8570b8514962d28524ae1700640068152ae134ebc8a995d4ae0f0e2c43f9404ae0b17bc2ee8706ae070e2c56b525b80ee14e20e1d33d0386496c24c56c18b3a47ec3b854df86ea454489b8cf729be02ecb6057018dde5b1ab78c31b202d5b6e18a96f085cf0d7c1738278ad87186c38151dfa3be5b0c5cf51df8dda5b6a763d1df25153ab67638ead0e8a3b32765cec71d961d1c75656ff8c2e0722b7ed2550392185c24a430f861e2bf4579830916095bee9af81c70c2e1dbab7cc17b28155bde007800d01e95bd60e380190bb60a6236ed14b0dba15f2398c7310f0d5bce14c835eade3069c7c54eef85460a8477756ef8b6a5182b76c32507755bae19681b50136088ab74c6df053112ae2d780ed09554f061b6858d27815b9e1508f9eace70564b3956e5a27e229ab71c17124e15b861c595ba8fef1fdc0ec56df84023f3ab6ec1fb1bcd5b6e3758b9aadb34edc0e1876eadaf381470a82a71c615b561338fce85570d8c15556d386d21d8ab68c4e70af94836320920c8ecb08c41b5833e89571a84255436f86de1d92b5dc5e324e9338e1c08ce2acbb06c4b5d5141acba4502b67c1b304b55b3630c8706ad9706cc1124c9f8caa327ab63c36d2d8d5b2630c92caad8f5924b2d567986f259e2b62d24d0a1d5b0e3778bfaad8319ac12d53c5871a4f12b5fc6db0e055af63929270ad77036c12b56b98dc213a414c56b78d1659143b74b83ad6e2e341888b82ad6f0c5c1868ba8ad6b0a5417e56b3850e0aa2b58c1db0732))) (q (ReplayFast.packedGroup 6 0x304e048875b0eae4e4cb0a87008e671b146764119881a04646098733238654a260cc0910af2159c24b8c55092925f660c8c151a4a10c4694473392fa309c399937f196530666458c19082e3072645c41b083e34ea399c97d0122309c62a8c13023215e42b384950d8a1cca613c0910af2159c613933d092e1b0424e4c2786b60d24677497d984e304c08c8c211a5a107c4be4c27982604646458421184d322e6458c149827046404880431826599c9a08d0b307234b2685c1190122304c9a080432cce35542098d0a9aab60e468b4cb39966334420b8cd4996704646664c1382323334609835100d601b404883571aaa10747c1830705f632cc641939f85ae07fc5224f83823210342b38575307260ec9c291e929a5355660980691aaa33643198ce1094e314a6aacc13003a1d743ad819d305e17cc3088d171a1710446a54c138122010c20680a7024610340488043014e04641ad8349024e4cf49f791c2824f049c6098d29081e34ea609c42308223492093cd0b1a1e105c6894119881a049c6098091008601bc6ca83c906b615e40ce8d55198e046405c80271f064d3c96f4f8381220d6c1a481c1038e185c12e4d55996a334468ec42f19a9049e0938cb5b07e3362093c127086a344c65a8735306e34746a94cb58ade0f240ce85670eba15e41ae861d18fb48346aa4c13824e304c30e8091081a4cf4c1f8c2106b60d249cf8c19196a315e43d825c824f049c2148cd4824f60fc2068c7d184201bc9ab8091307e31f4610840d00de010c6ca83c9033a4a140e38cb7024e34fc2118d4a824f066414d83bf06b615e408c811f18ae311c05c8061004e3e0c0938c6b115213d46a5583f833a18446164c7f8d7a34da048cc7f199a02441078213033a4a1430d8cd9306b60fc66257b980624c6a942c75d0eb60f24bdc4c298d7a30a263fd835181602441098cd9012231fcc178643250a612e3a3873d1aa94a16048820f198931fec258cc919ca01740fa875b0eae186c63f87bb23121c042779284b09733240fa8091041e0b943a18cfcaa2f1d6c3ac9516b09330649cfc42f183917e62fc939eb08f346c3a08d12a50b17ec21692848bf317e4672539fa73e33428fbd84319c934763ad875723ed024668e8091308b1d6c3ab984323ee3392c21c74119a94a663dc9209253248a28fbc2b92d853476048821d19b1260e1969254929b1d6c3ac87290e56145c1688caa81230244c1a822a8123194404845418b9e34ea048c19d0c2230b4c218cc50a8260d43ae875b305e17cc4a68d0b006254a40fa875b0eb234746578d3301221fe41818c5e929b253420a91f719d20d5c1a882fd03ea1d644c1873f1965260e16c89830e2232aa8fbc75b0eb2347639481610e5532ae8fb9228929b07d43ad8759195618c4c228d1d0e521cac28b82d12a5249f493c894cb08b32ac0fa80910ff220dc9468d12b08760d46054c2d8eba1d6c1e48c2cb0830f24906583f8e8e1d0c6a9583d805600b461552d38056041c0454cf18e8233f265fc47507ad322e20e8c1c98ff10b49694c7d8856352a613c4351a5125f66a5842118391506c1a822b0ca21502399cd371a4210546144541833a0d5c1a882fb306a08ac30887330eba1d6cc1785f307920d5c1a882fb03ea15046078ca718fa33f467a983d19e115062b78575079215046138c75195e32cc65f851d05b625f2613c3c92a5215bc2ba8541184e322c641808f18fd309e1e4875905ae260c4be8711184e34cc68e8d55307b00c44185529aa52307469484151a2554a6a948c13083e342aa94c41108563052399c75d0eb615bc3ac86352a521ccac1dccfd083a33d2683c73b0e8e341ac1cd8390826107468958399a5210a468558378e7a1cec67e58358436087c66c9833998a1d1c66a58318c761ac2c17c75d0eb606741e3861d0be50f562ff84f308de0f52c16c5fb0bf2346ac15d385098a4e326a7c46f0c02353c261582980da010c10880a6b04f135426580e30d7a38d2c12c6192fe14bbe2cd92ef0a25075631381d48e730e2c2c28738b047153c2c091f8b043133434686ccab831d64ae04d91873236421edc60907b5181e01c86070359590e15c9642b02f1444270816b0a1615849fd5815b02a605c6f1581f86aa0d3c17d581db03a607c86f841b21e9607e20f843121a960766f98ded082e378ac06d80d21aa42ac21190de9e4b0a841518f24b0370a8cc0cc4f715e1605e855842b21bd6056c0a8df3082a42f2c0ac411083e376ac06d80d217a103c87a580d87ee105cc06581383ee3f3ac08c2d101f649f2914c6312451603e83d841120e1603685a841121a91fce3f981d8b0173e448419809854e3bdac03d01309e64012c02d5612241578eaf19090b007150c621545d871616b4a2e9780b00301b417d55e3abc6427abffd15125d95cbe2d4972f28595a6eb4d83a29fd316542854fe19fd210447f057fd8ae6159428557fb8ac2142aa74c5b127f53f6e2b585d09f0b5eeca744da99f0a365c6e681f71b513e167ed820303fa3e127edcfa903f23f6abfcc11d093146062d49180a417166c28543dba4160f6a9efc37927bd5fde8c285bcafeb579c43957f38b2e49dc2e857f18b2a44e2a8ec37d035e5472bf7c5930b76460c89e473986d247e48cf887310fa44dc3da95d90e720e9abf6c28d06424dc2bf5c6890f1a) (q (ReplayFast.packedGroup 6 0x25060348113245d24fe29c872c811f07fc04747cf8cd61f3a444cc47189a1cf461a47cf895a05ccc1787cf307e18f436547cf82e660bc3e7809102e64cf41ad834904ba02ec03f84ad305e4d0408c87570eb2116c365863f0d5207545728b0f1622164c1ba81892c464fa23e7c6330eab33841eac4a119990b9661388a2855f309c28741d580fe0d6c1ae8351055e3aaa0b9cb1505ca60fc0b9807f03aa12b422e91ac85cb33240ea82e5023205cc58a983f19b25ee48c4888916350b9666e83d503aa024462a82e519910f560b9807f162a60fc0ea84ad08ba07542568c19023202445848b15307e05cc0ce8cd919ba080430b9285194505ce0b983d5307e33321eacb1507aa33641e481d5095a30643ad819d17f21f3c3a0873b1aca35a43aa864128651f3e1e4875d0af20d742b78567033a35346a986170e6a31f21eac3c903aa04643ae875b033a24fc4a0894d1a2e357c31e85f30c3635846a583d510561f3c0b7817502f632146358d01054a4ad24a6c3c90eba1d6c0ce8ce10c7a17cc30d91f6928324fc1e4875d0eb606746108c230c7a17cc30d8c250e82307249fc1d50d3219aca4441d583aa2c52399ccf506a20d5c31a86391a662bdc65741d5b07e3364399894d03aa346435e8d2083ab253439981d502e624fc4a08c29184507564a6873303aa05cc49fcc7f1a6107564a68733127e17dc5868b1d03aa359c3a08d5083ab1d743ac863d0d62098c577979d0232328c02d81d4961b0f244a687330eba1d6c0ce8b0d0c4217cc30d9834961b192403f8eab127e17dc08c917b07921d743ad819d19c2335431e927f0be6186c672494d8e6624fc2fb86490232188c5868b15308a33246058cc51d5600c4609864d2312222c1818cd50e82208c62f8ce50122067430d93931299304e31185f702320674444864d1972082465392850c3633c46824b1d81221d6c3ab8c8a963732e46514b1582e63332586c173199a2506048894095df02442b785750c8a145403d92bf05da535a4a6d28518b9250622381231b2924fe66e86c319d91cce0b98d25307e34fc39981731a4a60fc69f83c901221d742bc875b06ba15bc2b38757033a186c9c9920d1826351439e8cf88eab1d743ab977e8e67350c3a08d3a82e7250434e81730d7233b20b9ccd90d3a1ccc0b981798946314a0b9c091265a30c4651804902f205cc1fb80910402302c034811329dd1cce34e8cc902f205cc3aa86d109460464048875b19ba336462986010e664cb44128ca3241208040ff92291816331428b91e92592485a3aac69d0d6a33b234ec4a119c10b962388c3082f333240b98c19023202443ae875b033a0b9434e861102f211bc584893d15dd05e634e861102f204ec0b98119012206743aa96150eb61d5c380475582761d743ad85670aea144c6a1875509f224fc577469d85ca18040bc803b02e6046466c86250c9a480444484f523124c6c69d42e582f205cc08c82e51a821a7469f8625240213d469d42e597f205e409d961502e60fdc08c809105ca19242298b0b09ea13e46a942e582f204ecb0a81731832046404882e5129a13e4585893f19ba02443ae875b033a315430b8c4715df193c2f942e5812211c458984f91aca0b943598d60856f1d646ae92f520ad05e604885670aea05e49c9850b056d25360488d6518aa312a15bc173056e33424a0c17319a11d5658584f31a751cce01b8cbe8d3b1afc6a342b7856e11bc23880910c0b30c462a8cdc856f05e40b98c1901220adc58942e58942359a15bc09102e630643ab8b190b161d6458d893d02322c241fb875d0eb615bc1a883570aea0674229861126f217cc31c863505fa14dc57c86eb162a0e3c459417982e630641fb81190122319c15b8b092c2a05e45898c6908aa13cc8f48c70856f0244237847118da3154615417998d2318c0b983f7023202441a4875706ae0674b0a81790c361844ab78c7108a62bba0bcc1790e7e31ca0bcc17907ee1d743ad856f0aea0adc29c91ab18ba0b943a38c6a85cb18d44a642b792822c342f9863508a505e628b8c670eb61d642508c6f0c761ca20b9cbf90c0a611c66a85750ace142c30282b70e660fdc08c809105ca1a743aa8b0b08b205e43a0862518e2208c4129209258205cc644475589e613d4612817918e11a76c1a8605856e335439983f7023202442b785670aea345c5fc850b1ac213cc58584590c0a1a740b58539190a147c58e469d9a0235841a4835718d60b241528af0856f1ccc65b8d1719aa0fdc3aa84590232159c3ab857517f2142c6b0945b0e8a13cc39b8b931a02358c15b869d18d532de3aa8cd507ee1d6c2b787590aea1d0439d8bf9184a35a410088971979322e30d939318270ae4b0a87088eab1d545fcc61b18251d5666a87330ace15d42858c8b1a2e358430287451a011816279860507ee04642b787570aea05e4635875510561f3c0b98539190a147c95a86ed17f1322e66a81190c4a60b4c218d1b19164b0464481733069322e08c883323121d5463881790e8e341234ecd170c0a32cc65b80670c6206641e085670eae1d642ba813b09f24c1c289882501f6482464592290c76145c6af872d05a20764350869d2c562ffa659c75b0eb2190c176872a99171d6c3ac87290e56145c1769229196d2bbe5878b0b0de22bba57bc2fd03fa2bda613c04d26ed) (ReplayFast.packedGroup 6 0x428a336c42b0ecd15362a689228bf30a341be94248bd70c84bbc454d8a9a12b42c985a70b8221cc1e38b1b1231153625684df124615342eac5c328be21ca278c6c52045137e48584df0baa00944d893ad12e213462698b14877b13c44264025921600941e483c709a22c32012c90b11c617541de8025002a008c06f85eb0bf225044cf88e1018a133c2e68e628bf3172c2e690f48bd717ac2fc46079a72173c6ab45418a82356a2fcc0150046242c47180df0baa00944cf88e1018a133c61e8e63187e17248a545eb8bde1d7c2ea85dd0e020ef401289410dd6444c2e790f08bab137c57b892289bf00942c983ad09be244c48583c710e6454489b8cf729ce02ec33584c70931137e1de84df10e6454489b8cf708ea539a26fc0250b260eb21fdc0c527750ef601288890b26239c4d280251112239c4d680bb077a0f1c1ba85930b4e1704439913729ce4f5c33584991636267a1dec0251112239c2c983ad004a222447380c1019a032c06280bb135a0dd42c9875110e221cc8a8913725da44f4a7393d710ce04ec37285ff0dce19ac236866d07f62334468951d07790fee89b94e7227a17fc8a892ed004a26b444488e71216164c3a88aef077b0f241e390a11a1a343c2f585e50bba0ef42f785a7109a04b41fd8f910bf23f7c0cc80670c6217521fdc12d032e181c3f4879f07f6137a577c3c9078e53024d6c90b15de134c4d64aef804a22244738593134b33dc8a889a4935b009444488e706ea164c1e389ad0b4e17044399151226e4bb489e93d702761b9428888e0935b031448584c71225269643983ac911326942e785cb111126961e390b51a1e34344d048e792160f241e388e709a62c32473c5930ebe17742f783c711ce25c408693ad10ce1c0c4d888af0a221ecc9fc48e3898a26b2012c02512151f3e2d385be804b12b41e483c708aa009405087ce91bb0e2c1d347cf95ee1f3c2f7875f0bba1c041e386eb2042250482347cf802a008c25689ad01be0f1c470899f018a2c247288c370b92238a012c4ad078e0f2446e84550ebe1774012801d002a17bc0118aef13621f3c4d28b090142239c4b880df018a043437687031c9d2bbe9d680a112e126b62cb8aee92e3239c086897091c70f1c7288c3911c526862e488e38b9a452a46ec4ad078e169c46e887322a244dc58d8b1d19ee44f4a7380bb0cd61264375899e91bb23742c985bf095a0f241e384550a9e26b43e78549134212fc05088e2935b15244d648dd895a0f1c1e4845511ba2bbc2b0816f29552c761ba9151226e577c67b48dd895a0f241e38455097212c405088dc9637454489b94f525d92c561e383c9161b028422a4b0988e211bcab94af7878e0f342ca8af7289a143257bc3c7079a3fa2577c3cb078e525c24b866b129b02ecab9494189e613d4abb4889878e347c69085c722951f3e1e583c7079a166c285951f092e1b9433596468ecf0f241e38431083e4282323c03f2a61188682485231e810ba617492d6810f040404346058bfa19322fcc19f0be620b400a934287ab1384b0b93fa85cb5ec4bd442b78dfa5fb2157c6130ece493a0bcc50d282a143a0b9d035040a402208cc64110f10246028808b272e52da045c08b023234ec0b9982f01224d041578cf90572350c3a0873702f10abe39f874702f3351431a8d3e823302440b9861d267a0d6c1a481191952315a08cc17302f20abc048934105724e4cc178119089a112c21f82b702e6112c157874719b10ade3ac8c631a02303c67a8d070c86329c24f820112990abe0488173267a0abc0488179272631a40b99341057233f4c1786210232470c226844b087e30746a58d29005a082402e808d0606222c32685f71a9a1b0c6ad42af86b60d24244848704b905e604881730c3a159c2ba8179184e143c157417982e605e4157d385098e4e320bcc09102e64d041a4835726e1022e045983302f1023e1ba94dc8117023c04581730c3a02442b3857523d20aba047c1730c3a023c3ae83c70eb6488c67081730c3a022c90783d483ab3334674851d19a9023e0b9861d0116483c3aa8cd502e61874045920f305e18ec0bc811903aa47a46668cc51946023c67441d58e8233920bcc08b02e605e42278cd882f332d40bc8173305e02449a0933d23864e140ea814f069215bc1ab85750592336431a85370d1a0adc681873f1a9907560b993852386022c048861d0aea47a4172408b8c0a22243028ccd033a05cc30e9285194605ccc1780912682302c0ce861d250a19240ea8aef0ade0f1c2b3875d0af20d749068647057205e425686210232016c3e7808b0606222c2fc46478c0a191c444ccb51999191e3028ccd02e618741e3875d0af20d742b78567033a4834c258cc48c0b0fdc2568173305e18741e3875d0eb6181431c922308b602440b9933d095a4cc48e1460582e660bc3028cd90c661a72302c889181619241fb8173305e191c0bc8091268204643ac805d03aa25044a68aef011600ac3024aef82f202440838604929b1ee4c0892989283128465d488982e660bc31d8ce90e7a611466247cf8c9205cc30e8091005a1f3c62a905718da1cf46138d028f9f05cc30e8091005660f4613888882f31f3c605809102e64cf4335835b069209744a68ccd012205cc99e866b06b60d2412e894102f125360488173267a110c6ca80d92385))))) (q (q (q (ReplayFast.packedGroup 6 0xb44910808c9973022c6518c9303f2302a65bcced199a1a7635c86c50d3a334265ac6350e5132be09080e299531d6c3ac960495d72bac1888aec994f175c39443ad89720eb2645d5610311322600a825d04b202b48da4c85802a0e64119828d102655e40c094a12c7e009cb9a966e98ff0d4c1a282c481af005406880d698fb005430b88be98e700543d5800498e331c46398e5b08de392a639c47308ea42b2638d0ed1cce11c485c4c6facb6298a636c587121531a6188979e92170d9c8f944d186c65a32011c32126b900564858015004613440c94c6786ce161c25c91f498bf0e2cb514c5d8f6a26d262bc3f921a53156388942c91671bac2c588b28a531c342944af78b0a2bda626c58723f247c446e4c498b661e0a46ec36711b92c361cd878892530e5c58648c79d3e5b5482e45dd872a45c2011c929118e008c34597e90f3225c42ee8379031a0cac9f1933f077500962d48024988f1e448f74c3d9b3607e4103900292470ee47ca8db904064032479c3b90459231e0c688c70322248ca4188f2983b449c60e81f72c3130e68d79440986f1bb4bf74c35848a40da615c0c51c5130a62d49484984f0e4435080ed27c91ebe3d7876296370d6c58d4c25af8a3e42611d16510d930767e081fb201930660d38e14982716dc26b4b359bb62cd46f14c0f822a00125fcd1c10f0d2cd62098dfa963b02ec0924b1b8116096258ac08b06b60d2412c4b0d86f636b257bc36923e52bbe1468c06942310846e949bd8d5651c2499c39d126526e68f883a6936b0c441d549a98962170244ac0ed112926968a8948693432cd417d431d863a19b24c6d58b0775262e0459342930f1634377914892e30e04345876e92c30e049f9495facb6216427e45ef862e1bb41b4886722ea22c419b88208bbb17742f787030e0e25162ce893d8f321a2ca2849338d5609fa497c68b27e9244e3cc886a8e9f50243a748eb838a0b2a2f2c3770bc9235e1b4941a8eff167428646079a5648e22f2c28d063a0b2226fc28d063a0f361c982fa879706bc16543c98722503a1e3c38b233d047e18a83aa804b12fc2e0401da35e16ea00ac18f1216133c00a83cb078e008c00e8597092a284424b401d921600740c883c9078e133c22a8175134a262c00a816f0c0e26342a288d70046037c4c380c50966396a00ec90b07920f1c2678455003a1e4c2d99219135a244c32c811f004a0d9c4a289a9079a0c6c9688cdf11d50f361c283890f121aac4b0401d92160f241e384cf08aa244c32c85dd0bde1dfc497801d0b3216542e6870109be25144da831b02f6578a00ec90b0716244c32c83c9079a137c1b3801d128a16bc18d83a7102e44cca1694050e1a25c44de401d9216133c1c583c9078e115448986590c92179400e94070f2e257c57786b31372268413e81cb03e20e6413f8353068a1dc4b8281752c620c1c57b8933267624f257bc367071601fcb188307074e082e40e87fd0415268608b89a09373242c1e483c7099e26e422a4aef8f2e242c1e483c7099e11542ee85ef23161db40ba837f134a1c1a4afc3cb078e51a23bfc90b099e24a42cc87970ba2168c2d88367125e0e2c89794050efe1a844af492989be24a2475c0a111d528ae10f81c6937305d44d249b19362129c2508e8893633fc42518e8e935b16642d9878f0ba1244e489890b823e242a4b8c5b10a6d24668b28cfe92270f241e384cf08a5188631090268c0f0f241e685c78b6214e22a6d02b1f1e09147134541872a485208fc11f0b8e105c2a68541078e406a2a0c11f0b8e10742a683c7203e1b142a045c78a9a0f241e390188a9b047c20884231232150408f842908220f2436290288a831534206801d002a181c2e3854d02f6047c4b889ad023e15341e483c70a8226c4855816f02ea3c2427a8553122526c60fa83c9078e104420e90c302de05d410c8f551e0653447f049ad87920f1cc0749a5878e0f3498849718a96047a489c3c9078e26c41ea89b88c0f0f241e3980c823f0f1c489811f0c0d25062cc88e18b62174208fc9410a9a23841108219122607d48058fc7023e1fa407d927d02de5c6a08fc3c712821534470901d043e3e4c4b8904303ea30bc0d4823f1c56047cb1b48e192260f1c47049a1803a008c07a499f9cd6148c70949718d821b0c88483c71226104c85e4941802a00742a6840d014e0f241e390270246181a470d04108264072303d033081e40722e3c123014d15361e383c90b8e5ec4303854c91a35c3445746078d8a60522e3c54d11a21b142e3860691a30f1c1e49814911316d42be45c787920f1c2e38767882210746eb466d86ee369a2a6c66d0a990f6e01e83da8c0f0f241e397888b8f37442148de08a9b0f241e3854d1baa377c2078de48a9b0f241e3876707920f1c85684152195137e26f854d0a8322241e483c70a82171c51584ad0b9e181c2088d348a8322241e483c7024e12b42e78541082234da2e3c3c907960f1c1e689a1301a172c2e3857c91130f241e583c7079a2224256980d0b9a17240938a2b0af915361e383c90a9a238446884df1232108c80c491987924092468c4df078e105c208901a8cdb19b41e483c711a1239e168872a91c3238426f88e7081e244e1e4902691cf153481948e3885a3122470c3c7203923464668dd1082e374a466c423082237723b3c4270836) (q (ReplayFast.packedGroup 6 0x3bc15993550c2e0ac41dd8c750a2a1b0c22d8c7d2f5e1e6c34683f10ece1444516972b2e823902516c10d145931f63618a490d1a0fc43b34c75872a0ddc9aa83bb0d6a177256fc37704660e54a9082b1119a5c9c63e48cda48201cc2ee42b18466159c1bb83950562555ca50835e8563159c1ca957904660ddc1dd804718f21ae41ca823315be44c41bb856705620d7c3d58b1b008e55e463c83bb0d7a233258dc07500f609e2466c23315be44c41bb83950ace0ac41af87ab0ad223342bd84952c2206ec023845b029e0fca466c39504662b7c89883770ace0ac41af8181031a4f8a3b3d7b12f0e23343b38dd09247248c58d82051a5d2c6e6c782091f152b7e1ca856704660ddc023957918f21ad41dd456786ee0d5c3ab875b01160b1c2b38b1b0c261c041bb835701160b141ca835b0ace095cb1f83bb029234ca2b3c18d06ee0d5c04582c5058e1d741ad85790eb6159c1ca83bb15be25e4071827f04f22e4c63a86190d7a125256fc37706ae022c162813b058e049c3ad875702ea053c380976f0c265524755830315c650ac56f4d3381160d6c58d82570d6a31e2698c017001a037a3d4c28d0f5134b62ca83dd233615cc2864d2b842257b2694c14f2fe1349614683210591348e1c497089a4308ecbef4d1f8c1a465266accd50f0d3476390871b0be5346ea02912d11b934662c391f89a2f03e47004d1386d254ea63ec23318f9343e11991a318fb09e48af8c7d04ad1f7e1b387df11b9343609d97fe9a1716d43c14d07a2a244dc97691470ec134161bf877092bf16340a0895e806b109c01a4d03849e094c1af4d018c6a1b7c2f94cf985b60b5c7e64cf59e8a0b647974cf1813a025c0134cef8dfa44e2674d33d2e9a1262670c2cb267a58ca66ed52728ed335631d918b0cbe2cca668c0750809333632f863d0be5021e36c85030e1100ae02b802b010d332e24c92551f2133262c085be91534bb44548cf685df16c41774cc58cc202c42344015802a364265fc0152a3132f600a976499770054acc4cb7802a54e2659c0152d8132ae00a9502993f0054ae04c9d802a54da64cc015263d325e00a954c992b0054a804c8f802a50d263cc0151a451eae00a87aa917f005445f4c75802a332a632c0152865318e00a93ca98b300548d24c53802a524a618c015293d308600a94ac982b0054a484c0b802a508a5efc01525e52ebe00a922c972700549114b4b802a47ea599c01523d517ce00a85f2804f0054013498d86ee2632597d1bd0bc211a2588cb111d86128c86d4b11894212947594a2b80de4b924cec043145525f62c285a9233e16fc199976a8f5f16142d487ae92f3011c9bd493f808a0fba473d32305fe07aa0eac70f1149049e09381d530651efe31391b28adf15bc3ac85752a2e24fa399c75b0ace1d5c2ba87030e0a186428646058e0a4934286412799b2049c302469d802a5d0c64f460599da07542ba87570eb61cccb2785670d3a183c28586c519aa339466886051992302c279843117251a7600a875d0eb61a72399c0150eba1d6c1a483572ede1a763df8c2d0be61b144be86510d3a1ccc60a47bf8bce5ef2302c08b198a324c1518ce4824f33640ea808b0eb60d241a8875706ae05bc0ba82c5024e00fc08e92f705f632a4302964f11cd18162ba856f0a76022c1ab8349058a331466a835106ae0bec63c8ce905b614845c0412781160d5c0ea8349058a33b41ad85790ace15d412b86bf060618143df93010a1a049c30688e7165e2ccc1e88d131a3613dc63248e78116239a093c5750ace14343ab808b06ae0d24162875b0e121b1409388e791ce325464d82a518b1049e5978947185a049a473d21305460a9c63147bf8ace15d42bc835b0692022c12b835703aa0b146768757060618149808b4b166214349d68b448c0b1b1424d43038116324c618824519b900d601a921b25a507560ea8ced0772173c92241d5811626740ea85fd192507565d7897911ce2674bce81d51946016c168808b0c0a1efc443888b24120c0c588938919392c4602d808b0eb2545c396851724524e2464b47bf8c4e1932387d13327d118164bc870f11ce26745d7979d03aa05ec04587590e26089c58841d5975e26744738ced0e1e25e40ea808b0c0a326465d862700b62f7a302cbaf133a239c0458c21133a2ebc47389790c0a01640b88c748c0b022c647802f0c461efc3024c2180b6324c3118bdf83ae03ec4438604975f05ec605499d8e1e3362473c70f1339075666c8cd11a3a33640458c93194607ec3ad88e7199a2ebc6558517259207525d7ccd90eb61d641689167236d239e0458c93194607ec313875b0eb24e9c31e8c5300c2181466a88870e7603ec67488e703ad26764ce8d3f1a9610c40bd8c20933b05ecc248433086a34ea4bcc70f19b2335439d8cb319d1227613b86b08eab022c1ad834904ae18b458d470f99da1c3c36286b9235a1d54668470f99da32dc35c86c50c6e15e42b385750e1e4a2435f92690a16125466a8cd119ba3324672846f084613cc5ef470f8d7e08840fa808b0eb233546518cd1192633846058cdd0c56016c218802f0cba180c9b48c5300ea227465e926319d232fc38787370e2633944ce860d18591c3e0cc81d712f22ebc3fa870f110132fe3ad8757063e593c39b8ce4997b022c649802f00b615bc2ba853b1952) (ReplayFast.packedGroup 6 0x38ac6b68e051c1a173c3ec84311c511d264da8819103645443d8890712a613844b589550b625fc429d86e50e1a1d224b5c19f033a030c6b68e151c3a3814706802f05be04a43f6874892a7177c2f8819d0e0e25444b580c32dad241eb2d9205128d1d3607f8013004203742f385f10e5e26644da89071032206c8a887b10e9a254c90289aa8e9b1c5c3a68545122926664a4897b018638ac71985211c19241e0cf8387136a538c40d87b1120e254c0618e1d1c660b7c70649078e2e1d243a686e50a96241c4d1944b1331241e4878d2d120d26961208ce5060e33e41d589a5103133e64a489b50b0e207c67ac8570759339e2da872a99cb0c9c12049a19aae4152120c19f03460674ba181751a8a05bc66c824113420c041a0870d058a230c477839b070a575440b9133125623e43be83170aae3372120c2411185330e99d88ca848309044774c9d8d8a4242120c36502de05d40cf819d193a33941c383111e72481c6618f8b1f82389416e88170482203a672c1a3033a030c7128e2b062e1d144b18e312ae238d41628769130133660028902926b205caea489f8e9a227c3da953d11f91f96a04874c800b24d43f2800507260e5c1a085e70be2068c0ce872b19b20cacb0d4cd9833e0cac49bc93719b233d479c4cd985be33e47e04937a02a33e47a249358fca00141c983410346067449a893706520b140ba97429937067c0ce8f9f3026405a49ac935072617c41cb85e70e5606747ce8f9f07623e2c39f8f92926b24d40fb83b30656405a49ac5f1072e0e4c2f3872b033e3f3c7e683b11f821cfc7e347e5800a0e5447a88ef11f208c41b5839311fa326c4768385050e0e5c4958753126a230c0c8891f0fca521a64dc19f033a07340d38f7a926b027c49a49b78d32231a4bac9750dde26da625c6ed11f1266e2a9948e8607131ca844005800a3364672818d1336049c2ef85f10eae1c0c2bc80130042037418180c32e9e312c26391ff0e11266e2ef85f10eae1c0c0ce8d4b119e326c0938d6b034e0ee44cd88c899cb33642ef85f1000a1d5c3818ce719c9336600283490eae068c0ce832b19470b140a795929263068c0ce83b5abd20b1a185c19f033a336464981fb194500160d081a3000a0dec6a94005861624c40d0801b03460ed4002430b92623574185837712b2177c2f8870319ce0ddc4a3819d076e55dc84f8fbf02763c92185c931061635760d0801b034600161af8c9d00090c2e1db89310616327471a819d048a3e7a6abce31048a3e6a64ec0130042047406e49318616355c1da974311da0ddc1da97431262004c0108c9c9263177c2f88703033e06744988ce71275327664e8d5b031a037264ec19f033a091464e4d5b833e067470e8d6d03f238526abc1a10346354e1af818d1aa51c2638489730dde26ca6aac19d2f051c2637686eb12d50c2e02a91610e120c2a4a1c19f033a307435f8da892773e6c7e581f91b7d0f36212936086170ddc49d83b5076e250c6aa818d033a232c0b781a7079a234c1858fac9aab0ddc49d83b5128606740cf818d1196069c64ecd8f1f1607f47bd4c059f1636bc0fc8fc092870634467493b9276250c1bb85df0be20edc381809f1a96418249dc19f033a24ec4a1c18d11911c2602a870922c124ee1da8222926b067c0ce8c048e1303fc2f3801300363554ba787090d82121c26391bd126a029c1979694926b067c0ce822728160b9449d47099aaa004c01080ff01ba0ddc0cf819d0e120ed4ba18c9d1c2a387471281f7126a250c1519294993b5d0c0cf819d164630940838daf1b1e07dc6ce4709876a5d3c64e80ff0026006c053802101ba0ddc2ef85f1076e05d4b3087090026008407f80dd0036067407a8d56993b177c009802101fe03741bb801b0be20674b4a8c9d0d7e1c0c0ba80f31aaf3ab447c8d571f223bbc8044d57a44a040c7778e249aab0edc82c4d538026006c01080dd000935460d081a306f25e2cbbd835e9a9b25bc37689be9a9723a437688ce9a8f1a541c0978a97c30de400981a1033a00845f0978a914f4fa489688a69a8b027cba14d4386120eaa6a0c30929be59624adc3870712256a1e6c19f03460f3269fc38b125534ee143943a9a6f13142e84d358026008406e8ce32c8134be2cc921909961a24a10499b8cb25a524b4c9690dda266a673c9470dda256265dc4cb093132760cf81a12d2a1acc13d4c7586820bea591c0c312612c6e33b8b1b0f1215842b6918b068a19a258dc341069a462c57fc5650cd1020e64a8082919b1c8468547ab813606c411147198d561e2a2b3c6fd26a10d560ed91d885632334a508567072a55e4119837706aa58fc63c83bb05620b2416281af0d721eacb088b1b033a32149238ce7194a28b46d3871915fe1c5c5914a2d8ae215dc29b4719a48e15c42bb8a450e3214dc52748cd8ace0e54abc823306ee4584a908a2d119a44c40dd804918c631e2466c39506ee0eec1588a2d04aa0b2c11995210c262b7c35a88cd27052b7e13f88bf04f128b62b3823306ee4d5412b8adf145a06e430b8395268a177432f8633193928b61ca83770466095c8a681b90ace450c56f8cbb1026581c0778a2d0322029c8b082b326aa185ca9083bb18c655b43618e4118ea12e463ec4b113a531d608689d8945b159c1ca83770466095c0dc914d10262b7cb0391431976))) (q (ReplayFast.packedGroup 6 0x1742810c1931186240a801c58507593fc61b483a910323fa689b8cfe9fc34f1c89689b491931d241d58819103e454442b93af11b634bc34488e51192169caae894711bd232646485e70bbe067c0ce88d90cb6154cb9f4fdf833e06746024fcd83664fd27d6d33d009a14427c1ccdf17e93d5628a97b69e5f167c3ba4f2ba826515c3c14f098d9e197c368498b8456010c11242f580da010c30d898a85e30bd4178835e8f3f04a402f879e9e070a4ca294e0580f638123f6c1290fd93bbe2b6856b23fe5744aa34ec38ba205dc8bb4ead8b1e11842af4e8f8c1a182c3b64e898b66165432d84cf1ccf1e4c2e848278856209a728c251049a4a2a727c17f18165282719c25b1c3b4d0424c417382e63e42709c3990eb6468c3ae823304f22e4c3438b149a1f0e64119827903ca1d5c1c08d0f181605fcb364d0f87021d5c1cc8233294247746874e0d8b6a383261acc351c51225625c88948607166c1814d038116340a697c7971a5d33be2ce8cee98ab16a462a49878282261a471c42511c538360b096bc98c3022c6304e0581164d12470c59511c12c6e3c68b1a9a03068c6804dad86f2592a38cc39d0e3136a62ca93e0856f0dfc15b4d918c1a493a64bc34d192d3316045934c8907120c662499d8c2226726b5c68129f135a622392dc9927022c64941cf8332073a6b3c7572b710b9e1cc82e69acb0db48a04d63829655d26b0c34b2f31357e305973a9abb0c44ae74d5b865a56b264bc35b192d355e2da8d1d0f0d354e2da8d5186f60e5c66a4d4b852a1b8a268c55309a133563c88cd5188d35063c695aa937326e42df4d35852605649244d2d87021a549f64d1b81b256fa0eac1d522a920861838820924b0d9c0ce83a71032537c4924d0d873a0d7a67cc11504ad339e1b38d4099cb1644be34cd99aa20012155c309050e0aaa661c3672f41328e1b381413009254e0cf81a112a524be1c0892e99370d9cc0247498e92312e1c0868b2f152c8e0cf819d2c1605ec64d49c382ee14324dfc5a9290126cea41894a92df25bc4d789c3134f16340a083170fbd26961b68cde92d7067c0ce8e151c3a07dc7124749800a46e43cb80ff1a6a501c4d3819f033a1d244d9896b134926ce7228c9b1645269ea0380ff0f2e34d41838749193626965918e3493335be460e495d92ee0e344ae49818d6e09f24b9c5851a25254e1ce895292b306345f04951834606741be82c4920f1ca418248fd8a8e310a40dc6e5103523e6a2785d09187230c2f385f1120e0c1c47c832105ba254469486e512b21cac1b3958111a623f24acc5b12dc52546461890711f20c8416e830706ce177c2f8870112b226cc2c983a71032454489b8187027626fc4a8912912e525662ef85f10e02230c48388f906420b7418383670b1a0e9c40c9151030e04ec4df899912b244a44c049999186241c47c830706420b74b914973831e266247ec36712f60df496889a691f30c1c2ef85f10e0623f448a836711f225ccb2d896dae02454419b938a91f34eb447c49079256230c0d18925120e34fc9a482dc920f164c2ef85f10e060d9c1d494c910321c248a88906925724940cf88c312da0d04bbc82dd033a164c1b383a9134a5322461c9251256230c4bf8cc30b26532437286eb1896328c48a48c3925624944bf859311de23d489588c299870e2447a4ca3829e26fa498c37d126126fe0d1819d256526ee0618d5a934f269c2c88367034206740c480bb04ad0d5618f835493571ac436349a58dca206468682ca9303063c474497b92b24cec4d3492b92f617c42f38729033e068c4958307062e0bf41a088f912db068c0ce8ca2925724ac1c5896d1a3626ea4b6c92b07160d9c0ce8593134a56043ef86e50dda04ec4c0896c934b0e2c68d498186420b2a4bdc92b0716260446e8817226650149ea897a93030c444c0897b0e2251724ccc8e927a6237a469c5b311a525fe2d9946492d705ecb0549638612247e1b494f70ec1246e3da953c91fb05dcbf848d38f26486244fd1832fb51d3e3da978084871614aec4241848609042ef85f10e9e0cb4381474f84820c9c4698cd90e9e09041b38307033e06740bd818f044e192448f88fd1236152438b889e91a7090c12085e70bbe067c00d85f1033a0c9c196817102ee1c1c2ce84e10a1a52f42f385f127f6339c29e474f84820cb43a4800511aa090c3728241060e177c0cf80130be2067401080dd064e05ec4698703044e192432c88d912c623942a9874f1369258e1c387971a5e330c46d424399b21d241208307064e0cb40b8817704851f662cf97ea84870b7412188c30fb223e416e88fd050e247cb808587122a0e9c2ce850f103e138442b97db1235251e2a78cc89187063c46142438486063c4b542dd870e23f2121c7d9074e206489b8243128e45544ac4243874e207c42b881922a2090c4df89730b0e5f6c99d965b1376269caed89b284871d441d38819226e45440cf819d011e33dc8aa8243048a258c19f82dd1ef525ae009819d0042232c46980dd11d2352c1c38d57011d254e355827a85bb0b7479349498b0a16fa483d2ed103704ecbf847d986c60d944a342a79da63db41538f2a8e93090419687488e9b1614a644749800a240c0cf819d048233940bd822702ee05c418381f5134a03fc009802101ba19243a685170e9225244bf80c31c6a) (q (ReplayFast.packedGroup 6 0x6a002c0051a1d23260028e4e9187001466a48c1800a354244cc0051aa521e60028d56810700140414849800a33c23b5c00519991da60028d1c8e9300146424709800a322206bc00501ad04660028118802b001400a46dd800a30b22f9c005197917c600286dc8bdb001465945e7800a61022efc005195516e60028c9487630014647430b800a359a16ec00518c909060028c6283470014a6341a1800a31620cfc00518a506760028c30832b0014610413d800a3052064c005181502260028878804f00145a54021800a2cca00dc0050be5004e01380058482001418d8013033e09040ce8089183a07d42f385df1fbe028432d4013833e09040ce8089183a07d4009801b0be200843a480c92c9e04f47ef8f8b1f82404c99a9333014e2494802840d201618c42798c77104a48249608f3902d61444384413d800a0c6c12040c980421d2400283a1011204f2010c0050742022401080c9027b24ac0c940c9804223a4002819f048206740448c1d0be2233cb2783150dda404a010c0c912a20014044824100260674010876b06fe0e0446780dd11960c5492840c9827a03243a480050742408209ec19d0342067c1208089183a254435f8259027a032400288cf2db6232a09ec0c912a200141d0819d0112177c2f881a3058a0b1c09d814f0e020d9c3a4879711ea601447240c9800a067c120819d011230740fa85e70bbe196c050831b1fbd0016002818d019204f4002819f048206740448c1d12a207d42f385df0be2068c16282c7029e1c0432d87990f2e02844c4898f0a9e355209ec005033e09040ce8089183a25440fa85e70bbe06842f88341068e0d2466c813d06fa0dfc4a586bf0cb602847ef8943062635e44bb890725961da449d413d86820d2466c80c992ce00140cf8241033a022460e81f50bce177c32d80a106323f7a002c0890026008400280c911aa37f41bc80bb01be5e2c6a3866b2ae623a2064c089000a2f8404480050e9226444988749132202240cf8241033a30742f889672c9e3e2418c88ed1f5500161208013004200144a580dd11aa030c4b5408982f602240ce81a1048207d44a883b10d7e44c40098021019203741858307027a065416e88cb11ca232446142dd8e92230c08641958026008406e8241129626ec46a413d819202240ce81a112a20ec435f9131061626cc4a88241076202240ce819f0d8a309406481a10d7e44c435c8321060e25a42dc813d070a09ec4ad413d8756207c42b8819226e4544009802101ba09040fa8c671196232499d889911d103262f385df011209040fa83b10cb602840c78171033a067c4a886c5184a03fc20681a10d7e44c4190830b060e17b40ca85f111b2263c460895706e20b741d2933b121e2064261890722a2212461e89af2f1a061c05d80bf019204f424c87a32512362246cc30b0112254412081f50762179c35f85df0cb602844b48177033a067c3628c2506420c1c2a7895d06ce0b741d28819226e24540ce81a1226253544a988d912f525764c484b112a62612483c14f12a51da64c886eb13110ec6120819f033a2662044c08906172544120800506f20ec4bc586bf061502262ef85f101121c0c3b48241033e06744c88f8902f624ea1d8c95107623362044c17b033a05dc120876912a21e644b38c4b1296069c76c819f1ef607d419882d10f1a264c3a485e70bbe502c6c786b90cb6016c0168f99081a022431587b901f61a840ec476982ee25443b4879711851da61838951075620648a885df048206740cf817b281607d41d083310d7e30342f887690e061e7449d90491a9a0e0c2c3978f04b51da618389510756205c899817b12d205c40ce819f048207d4a0583a106621afc3c687691276241c4b789750e6e5e92483c5e7033e17c40d1859d0a1e1dd42708341120d1da61d08951048207d40ce819f02f6502c62585e70bbe196c19886c50d7e303465c8013003617c401087690e0e45841cc819312a603944ae4953860615ccaa348f59a7e0e244a988f492d309040cf819d2ec1257607e812492b3167cb44495196460902492c241033e06747c78fc303ee401a481c4b529c123b6120819f1f9607dc80942418be206744769139120624940b88177065a0904b2790611de23e7c7a3904b0fdb13dc01c87ec848323b46258240924b240c4768241033e06741118d4502ea2544492874920ba233a492c8ed0482067c0ce822302ea2544052890320aa177c2f8870320c2412c6a6855312d1240e4ac905511da240c6a28192920723b41209127070241544ac879d12a60c9c4ae8307124a240a89cc8ed033e0674b569694a24f067447682412f16067c893817b0d7e089a893c8ed033e067435f822492b323b44ac8240a0bb067480b96e71de141560ce81a111da090482a838104ae351c0c79640a0b316c48d05055918606444814fbd8b0a154c2d384b527e2219a7c4c6ed12cd25764ad895c9a7f34fc4814dfd8342067495680049b370dfc3834d79932219c44c24c3d8b0e16344d749a3869e15c43c44955862a4cea487c9552676268a477c0cd287a4eba124c86d0ce2092246fcd79048a37f246dcc3d1b363e241008fbc91b3243c43688ee9133236c1b488c311ca164c976913d1132170409d86e511be4aaca2588d8936726cc46a50498eb20e6c8b050438e1e205a815c595099e) (ReplayFast.packedGroup 6 0x55749768867227a043c5e1813b17161b940428b02967b225459e45d5979e5ce42ea4c778b262b3c4eb8abf075a2d1e43991512bd522a606280c3168d21960628c5e8f3f1314a9a46e98b5e536234fc75b23b91a6e1c58ad28ceb1a6c34f86e90dce19d4448886485b70b6c3cf488185b622a20e7c2db039d002e16d800a90cb0b6c43247a385b622023d0c2db0f411bc616d87a286df162c378836e98cb117c24d4c5fa24a33da581d51d160531762e790bc89f70f3c27d4c538d1a55725bad1d32f022dd24ddc87310fa5944bea48478956211c9f449b398a64bb24aec705208d24b625c8558924f26ec3b0491da2d221ca48bca79112a299240ac815268d244616e895c876b0df40d7828d07692426a2682c6920b0e2c1b295e091ff4f5c8c1894691f75a7443948c5848209fa44cc4b10d425e6a408c6ab13460e748b8942719b61d641bc96791d8e565a402c81710e222941d389490e8a090a2afc6e51145149e0e093b71f5914963cc832b2c950fee3cc819285630cac15843c58f1a25821e1c59b01ae0fac97843c181765f1a1dfc7dd10e2229467b95df0b810b6e1fd82db077e152448e43bf85b60efc4828811125a0fec1e088c519090f0616d83fb0b0e0f141e1881f0f6a215c2d389a90abe17044888751096a249c484819d19090b6e1fd8587078a0f0c16d891d1132249c3a8880485b70efc4828367102224b41fd8587078a0f041e185a518864ca4632887110fa0cec183885b0f6a149c29281550e1a0b6c47f839b26da5a2c47d489987f6161c44c87cf077e2414408892d10fa1ed4462c9b51c1a23fa44cc811125a1e3448b83fb1132230e2d38cc891330efc4828811125a47f447f874f98ba21f21dfc3fb19e21d3c493889918be16d446189111366170c0c68873077e231262fc89919e21d3c49383fb0b0e0f141e1891d0b4a317c99448998e9e249c67883fb190a15242ce889912391d3e1fd8587078a0f0c3a8874f100b169c994474f8ea20fec2c38d0f190a13842a989090b4e1d3c402813b10e6551c63b4d0f923a15241fd4cf1902224b21dfc83d077d33662da8341068e1e24a5288788df316d4270859d0eae1db48c586f906820d1c43c94a30f1133561c08ce307da551430c876e998318641f64c5f8f223562408ccd51022167462f83fb0b0e0f141e187530b524ca466087e7293a21cc66c856711f6154cbec8909027655a40c68911004a231266cc3fb0b0e0f141e1949d10e65f6c48e481199aa0fec2d48587078a0f0ca4e88730b821d4c40888af19821f9c99489270aa60dd43a78cf7227a577c484813b0dca512c4884cd587f616a42c383c507861d4c642932898bf0fec1e283c3293a206462f8904999b1674013876c99830fec2c383c507861d4c2d4855e8e9f0f141e1874e997b139caa14cb98cc2462a659c287061a5c0258dc6a316352486392871887f70fec4904cab8e6e1d8264ac4c92cc1323e11b8235276932263098706990b153c48b4c7793522442466c6a71199319eb72886c98cb0f141e185bf18ca21c419a884c913f161444f88668d2b1a548ad850926a531961e283c313720cec99448c18b3a2302631c6ab2d61316622790d693670fec258892087f70fec4d94c53827617921dfc3bf078603142c884769647118c00d474fa5da164c98943fb8e9e0fec484481ba26e4544976881b227925debdd840487f70fec62984b712ed0fee1fd8911099615442a588d3122e247449688e10ea60e2c2d78797124e164c59188050e7e3302629c3fb1222132c8194c4b8b6249c261ec1a100260fac2864c31809644ea616c79724312c8e2c98b22984f100c20285d7001a0fc2610c3f11b5130563cb85d087f71d3c484818f118a12f41fd49938bb211a24c8d14f10d910261f783ed001a10224bbc18f11891d3e0c784cf0e9d23c68aa83172e591d3e3a783c5078623144938599135a24b43a9897712221e5c2e88ce30ad615b42d185b111e226444c9891692ef25dc4d94c0b87ca526a5a5c6ef12bd25de25983fa8e9f1d3c4bb8b4b125925de4d989770e9e24b448b8cff275a22c447d87b5136a23fc5f0c28d06424d224bbc74f136624744968977169716cc2ca8e6692a30f744a886e52a6a5ff4335894d23fd1d3e2c985af0e9d25de48b854512ed2cce18897228e9f1d3c4d94b2387160da43ef881b2b0126ee37287630cd654d24d9c19112090fee1df83c32b5216441fd49af8b8a009a4c9c58d262648124c8c3dd2a8e47fc0ba97bb2915213e4278476931f165c69b49898e4a14f24c2c0a102f925ee23281a092ef0efc1e289758dd6162c9088cfe8e9f1d441e283c30e9e157a4b7c377244d25ae3208a2a92d306cc32a822c92cf1bdc00d495d84660d0c149825922be0124009495b92b6430c20a90e692b710b421090aa8ab324542ac8c2692af00948c289a4900b0f0c1e2880492a3166cabb913d027622bcac892f08cfb19f400d494baf4657ea4a1c4872a8924ee2c293e7278d24c61c583690e7216141d3873f0e8a4f44bd2492b8b522b32492c5c30b8216a42a78acc922b0e4425c890f8d42224a483c68d22fd00962c1802491eb0d94bd048c3872e0dec2cf88c291db370c0fe8fce91d323a46e481f91f4923a60fb81fd1b2523967c082031fad2366026966691ab0e748b848cf82e214f2465c6130cc2)))) (q (q (ReplayFast.packedGroup 6 0x579a95ec25b04ba06cc908528f82ea3c0c6a64d4b8e3e352a023c37902c205f4023928f2476007c0d78152a4b71ae4115517590ce2b2a302c6050a1d2fd60d982269107168406f923325791f162da8883233a496a3e1d17f22ea0962085d2f302161f0c3e29151107a33dc5ff80e717e94bce0768a7ea55b256c2c3889315752ba6956889315d14bc62ec81c69f8f5dcc8044da5a01641040ff8fc691d31d6c3408b1491cb369447488e49e033c0427984f502ea3c3a780d0b302ea13dc78052e5808a5f0257fc23715fd4b769ba8536a5af01cc034822aa5a708cc1bc940322fd4b462bb9256a40708ccb0880a70086480a960c3b923cd4afe2c397f50b81001e0bf8006a56706bcaa5914ca4874674921853ca55b29544dbc391136d4aae3678f090d6112aebe585bd10e2465c52584ab14a926de4db88929b4b23a46d2529984ba185c12b5285ad561a0292bc5752d720d7a928c163175e0bc2922c6552d9548e658d876900361a9c6854fcd8d0e17642eb8fcd1bf948b621a84291ba548a6361947d05b948961ba8fac8acf16742b3522381da29c2910c453008a116a90dc5b528c5485e2b194b4a42b05940b18d4ca427053cad15211846e006a906c45b08b21b0c9c6825b009648ea8f9c5a723e5481e11b95cca4030df4a6251ff8c8218d422d51fba28a04c436551f99a6209728fbc7691a1547be270853700f249c28f5d4af014a4ee28f4cbe1152d47761c58387154132e65ff93c7177912a62cf85f2877b169cb2d8335a2a221cc4a341858b4e118425884a881cf161c2d38cdf018a11840c28335077a039a468d3d30a9e2342185ccb9061546de3928300a36b0b54a2695a2a36712d44e849218b6a24822acca910ab229b28d7caa72cb62a0a67ad1af227a33d445751afae4a1bac2a98ab297472e8cb2d8bfea34b4e1412d519bae1605f28bdd03f1d3e04146e151778caa1b2a8bac049246945865068a21275a288a8a7cbd517224eb45ee4a2f945e28ea719c0db2d2638ca8a5c3e508b1452602291b0945f285c9d68a3c941f28a450793ad145d451e0bf9626a2830c2469d5139a51e05f2893c9cb13aa4eb44ed4d4d9a9a034c0095125865a50a282ecfeb05ae41f2686c7590466343282ac6c51f9141262eb83f4a043097412d804d175d3f7e7308deb02023aea7e5c16502c6004a7e1ca7719fe29f27e0c1af22613eb62d388fe9713495c5c786eb17113e963518668921f12c44874f898dda258a79cc56326b13bc6334801a9ccf27544e78cff13b51a4e2a789d48d031a4c340801a9a9b35340094e4f8b0a160451c4dfd8d621b22416c7270e3e20b26c9d6671b134d0422c4d79aa1640fa6b3c28d0e4e32fa6acd4790cd1355e37584fc9aab01d429e4d53811657fa508c6c304b9238ea3988e3142242825aec38b07222d726a8cbaf01711f269a0935f0a1504463e48110966b2cbc2be495b92b62cd26a6cbaf24dd351e8d693a722e11b8e27386e29a8b05840114c4782be311a69fc68b22bd34de23485e90bc21caa68ec23304ad345e1a594529a1f153c5534cf18b02160c55e4cc986264fda661c06f0a79311e0ad80129873100422a4be98b4e12c4a204bb3896230e49f44b9780ea004a3b2cb9d021e04241bd868b12e22e5c49b876522be592cb21892e926f0e4cb7647659766043c084893d0b3a2e74671858713ae1d945ce810f19c62e5c5d9872d021225c4345837b06562b9c1dd834d04ba34c4ba581eb003e059c49b8a9a9767043c084893d0ac22e744b883971252311c3c386a7064a47025cbc10f021224f42ce8b9d0d16338c2c3837b13ae59dcb3c834d072e09640d78765972e12fc3b24b9797662e5c6598be88ecb1d944924b9d821e1e64084476590e221cc8999151134a1d945ce496d8482079c13e48a9875e0ca49cd469b8b72336a084c10f0326275ca0387970d361a2426595ab06c20dfc08497f307ba2aa45328a8b12da2b1a084c10f032616643cb869b0d121db426597f30c3234bc02583f30de6501c06e801f2f76101446995ab06fe0d141a08aa915a622a4084981d1569042605d89d700fe0424a67824118f122a63e3881d2d4a2a2a34dc8a913ae2aa434d95bb157d22a64eb810f0326501c45480e312fe533c68b496d862e25b4902497baaba0c0c4a997bb12f5322e25c85c2990b153c8f94b818972330a3ffc36719151d969e38b80848f1ffc1b183890462091c3b24c778aa62ad262fc12902ae002e930800a8cff1a4433f801a9787254455a4b8bacbe33da5bac4d70d952d961b68188821f043c5684b47a2a22c0e43983ac821f043c0c88b02967b34c49174b03821e275c581897f15520da42c9869b2252344c1d4866b1032454489b8a652f1a455405d935515152c0e0878aa916062dd440b913315a64fa453c4b0393ae234c53c95bd157d24ee323923488ef0f4423b410f83260e84087819312762b3a408c795102124ee4eb8b030972275c2c2893b0b8221cc8a8946b14c92c0e4eb84b906f224ec2c2891d0b8124ee2d197c3122f1e54a314025968e0092087c10f159e245c1958325160624ec5694b0393ae1e5407c94cf1d3d245e4eb891714f20de46d389d7125a2b4a49dca8b12762a6a2ead15129c9043e5eb8b6518ee275c59e8bd70b0a1a3425c80ed075a175462f887310ee02ec8a891370f8e) (q (ReplayFast.packedGroup 6 0x194c3348d0099731b2c22991670bd64d02573c09d07fe112436586b10bb2071c5738e408567025c04e80bd1972342412b825d011650046819521056632dc91480b92f4e4e32684c35302722eba667cccf06f239ec8048fc71a1240d4329864f0d7e559c0f68b15260e25bcb35477d8972479c3cc80070b0e1e541dc84ab2f96290435f85c1210a21c452a870d22660e443be4d518ac6158429c4cb9812e02742b984e91aa22122524c635255128462738cd289bf176c8b644ab86f23564195919a85ff001c17f8a490b6e135c3468cc70d8a479c3cc8795095a0de41dc83b302de05d42558a11017653ac244806d07aa161c4928cb910e6137c8a89210942316dc36284d70d1a284412d835330520bec2c38cb9997229cc537899b14fd32e66d28553125a2aea524d1e70f32479c00382ff02de0ecc1dc8d9f06f232e425c8a4899731afc99b853d0c6a196c2ed86110e56096412d803f06a64bdc17d4a499b3e479c00382ff077229240b783b3024e05cc6ca80430a7a333c65c93310c761ac42f485d90e56359c0e34cb9800e0bfc8f38d9f077229240b98043014e005c0b78d950a7a60a40ba83b306f2161cb4891c320660f54492887110e644cc89b92510cd6500496294e70bd63c0465c525184ba1b2c11b983094930de43cc84ab8972161c520919b14921a342a984aa9b3f1e548f342ff824e001c8f383790b6e0ee41d98d9f095a135c34687950f321b1435e8d6b233641544918ca505fe036c0698c471ca1485653793d514fd48462c38c129ca34d8caee8e510a790bfe12e83532bba058417f88e702fa20b49c981bb0c3a5c2cace920aa337161cbe58d590b8221cc2ea8a529b3f479c1dc8007233612e46cf9008a33712e452485532065367e7e38d09206a18e432d86111f22080c6da4cc7998e365412d4d59af96161c2e08873226e290ca2a8a529a1308246da400781f2001a67ac72706012e8e273872a8ab306bc023cc7f2299001e2ac8047000e138496091e70f321a34b49809502de05d45d18d4d2486228c9009453248a5afa2acc047000e4b042ac80a502de138404d817519ea15840bc4cf58cae4fea2acc047000e479c960879509c2029404d809502de05d4921924507e2143428883d51e7206c6320967c82170114020850c81bf01ac03793fa808f001c8f383b325820de406f80470d1a25a4b4992151b3e1c7c3939307003609746b580d30d7205f4a5c81a0808f037c8f392c1000e011c36293fd045612b44b487990f2a4674270810b27f614f42d1924f03e6228a023d1e72582037c0238e7b01a6311c0be813b0972169c73d80bb257d037e00391e707664b041bc85b701be1e644b485590cb223cc115808b0362078c0f08c7324a233d436186bd260e1a7c9458d59003533d6639808b1cf6394425c90848ab3156426b8e7a8ab3058409389690ab2078c8d693fb0a7a15c438f9211251515664b495fb060208ac111925b05f6493c35f91c3049a3404bfe866881bf001c27091e72582037c3ca879912d2196411593fd233a116c256810b27f614f42b085a3249e143c0f9c13b0b0e170443991512fb21562085d19d09c207cc03b8537235215842f181690e06143a06fc5b709ae4b044b491e7008e0fc4093800709c20ecc1bc8e7b2466342469880df0d7e007c11a8fc106be5ba409893992ff614da023c00d036223ccbb88222800f011c003810b1747058404d8cf48217001c023810b23ce0ecc96081610d1a1b1435e89692d2608ac6b58d9f03c64af2003c007008e042c25691e706f2026c04a816f02ea35349a7945306a61e543cc8a110b0e02ec5adc92510e6454467b8b65174624b45ad4007808e042c8f383b325820de43cc86c527fa08ac3469693000e284411a8c472336490a609ccf716ca2a3a023c10b23ce4b042db8c132b5e05841d9837909ae1b144b4920d008e28441ff930786a608dc17f92bd8e3e006a6a5c4e71a95304e08585b72b5e479c08592c106f2304c36297972419304e609810aa51f07cc29c4d9f86020bfc14981e11a993426698822b0796178c8d443cb87660de4b4c88f327fa48cc06f824d003e5bca14bc40100f9042e8f383b325820de43ca879902161a34b4983cb01a6311c14b930719eb025494742978d1a5a4c0698c47000e029404a81751a9a4804a298353052e09644ce86cb228a367a003d69301a6311c0be80072e1606bc9fe92c31a12467448acd1f0a790f2e73d825b093202949c2410ba3ce1e643ca83b325820de4b898cf501760f2c0b0804700fe00fc05296912466049c11a80b10d3e12e4492810b10e216a489986570a7a1c34393928b0ef20b7492286991de1195e8d693b90601011e02386bf04aa23ca1e5ccf523ce34c43cc83b325820de432b803f014a05bc0ba96912466049c921801f046a49141af926709724c4c29e83cb2dd1195e67a92c10cae479c3cc97130f2a12e481985531576245453946578cb25e5c32b4cf5a3ce1e643ca92c106f239ec0b78cf509724c6c29e871f0e4e0b7495e4cf59cf6029404d83ef2e2612e4819892510e244cc98d853d2c523c0467a8cb8a6370254989c0a5277204c48424f038ac6158479c93b90a71001e06d8d4d2486088c045824d000d195e22a845b0096195c1fa416382c63c0a983ce7b0176036c0698587188e0eb40be88730276) (ReplayFast.packedGroup 6 0x2714825972b0ca60a5c36888db16fe131c0de852b1106367a680c8ed202d338e9a78848998f16d48fe8f2a984b081c7cf4c13808a0fd25d1cf1303fe3b925bfcd8911b528169ff85d491d30e4450248e38e3e5ad2175c06d02de490a0f9d1c326560962003d1e7000e07cc47182eb120e00649c1807511d10bae47191e7000e07cc05e899d243636b41ca823306f249042a086a905d624dc28a853d0ade4a6cb124b5b91d201d4b7b938325a523a66d6817106f224dc1588395046614f42b787a516b500666d6839504660de492085410c7e0bac47482b1126e581c28a853d00322d6eb7495fd06bd2676b7b8b3d05624b4a471c1f323ce001c1bc967a91831a8c6b347bf8d46006a1d6c48d0d1a0de449b87bf02de1b443669337075912361bc817b1b4d0ebe74b81051b6d07ce07c81f2875b340c29e41f3875e07cc8f38007075a0de404e809702f605bc0ba8d4d1a2e0eea0f9c3ad03e60ebc00391e7091a1efe3468cc706f224dc671817b02de05d41dd8da727be14f41a5834d1a0609743648489133a0f54b87448da3ce001c1d781f3075a1a341bc89372a1a238c36886cd01b6034c99b86330972311c32d92a10c1a357c0bd8175302e12321d6c0f9075e1a340f9800719c6479c1bc893703da3a7c8bd84ad0b0e0eb46d38c2483db07b4a0986390d910eb62c383ad10e645448e580bb0656304a246cf1121ea421c7f990fd054b0a9427b8b7e891707fc3df41f3800e0ebc8f381f301f20de419783bb069a59741cb80a519c6472c8bd80bb01a612342568c4727be05f40d981af16b60b540d0924f2b3d11f6346968283e7479c1bc8007075e0cbc07c83bb06960d341a78351072e5974460868d19e64f7c7e080d3188e34046b58ba30d9211f4245869d09ce15f42d184b903e605f25adc58716b5340625c8699072e0e148bd86bb09121f0cbb492ac918305bc0ba8095118131460b781751183514c6a643af8972479c1bc8007126e0ebca2488c12bba03e42c38e9f184b4bcc2d489b70b8221c48999214918303e419788c1014a1964b4f91cb04aa08b25d1c6cd04aa39ea574d24d293523062db84b909ae40fa45fcba30a790f6e23a83da875f03e41d743e78caa006a1d7c00723ce0de449b83af0c661acc1f38d030d621aec11b825d04b201246b4917b266a31421f3c3af23ce0de40038397077605ec197832b1a021aec3518e7b1ace02ecb34860d12e212e42c38c251ca10ebe8f38379000e24dc1d7817b077605bc1cb8d031ab214f21d7d1e706f2001c49b88bf28261a641d783bb1f92369c1c2858722f612b457443afa3ce001c1bc8937017a0f9c68183af2d760cac1bc893702e214f431e86b105ba08dcac396a904b90f9e8f3832b0b6e001c1bc8937117e504c05e85b5072e1e1c35386a302ee05c438d876905ba1b4426b88c10a7201f422c84e924ae0f9c5d748c18b6e479c1bc8007126e16d41cb87870e361a9c16e86d109ae1a8c3b48759117e504c05e852b0802367c05d91e32d4e4a44b74857f06be09344cc8e511182290c5228cb3149939465218a5322aa45ac5b24d9fa532096c0de8d08917f0de449b832f07760d341cb8d032d763f3445f87c31ab2314245fc63f117e47e48d44d79962a0de4a8283ba9ad3087c8bd4d67872e21e26accd690c7a4aaa681d1670c7649d2587c3930d3d238e6bc8e9e820336cc0808e268e7b462c3b7859d291907961519808800f479c0038233072a1cf44838e3d0e7a479c003890701a6036c623837904661a3412c8b1501761e643ca81e505620e5413b86bd0d721e94917961100ea1f0c0e393410bb62b9cb1d8a2d064a3f242c397cb0972170447188732a262c3a516c233247a0a6429d857706bd1f0e197822a83cb0ac41ca823306f249042a0863f11d2241c34680db01a609640ee81c70bb61f0c0b6c1e502da31cc1af47c3ac0e145400c8299247a28b41af41dd846645bc0ee87c3048131ee623817c8f875aac6a6473da3ce001c1ca823306f202f439e832502c21a7c3be87c305ba12aa3e1c0070e7a479c192823306f20ac492091110d7a1ae435a96450f8524460e386b504b11cf68f38379000e02f41588233072a0ee439e84ab0f321a1c35f86c3167a095c68196bf0f8712e4720473da3ce0ee400380bd05620e5411983792482150431f87990d7a1ae435a82ff22fe2c5412c8d311a56581c4b483cb2d7e1b7c25c9009206a1cf43a190fa8efb079c67a44ab84660de43e142ff872a08cc1bc835f0d6a2c5205ec055017a0ace33594ec82db0a540f38910829b1bbc565411189c2568c0a6814702da31ec6a640078efa12b417f800723ce0de42db83b3095603e43ca84c70b0e356403f844d088e05d40b782b307aa02ec08889249ab3131c36283b906f2415449193632bba4834ac181612682053c0be4d01a6c657744c4c161131122263ac88888957479c3be84ad000e1e543cc86c309551dfe270877e8efb03e43be4ccf8c16598a65cc3ff0c6a14f2573c56124ed1df625c91e70efa1e641d983b905fe001c1bc8ccf013a025c0ba816f15ce353434684e9269e161c1d68d0910e609748a880bb24212b9e8f3800705fe0ee41d9877d199e05bc0ba837905662b9c35f825502e52b9eb4880b1046a0bfc04e923323ce1e540038379162a48ec1af8e5115ce14f436f8cb90d72))) (q (ReplayFast.packedGroup 6 0x169c8f8899c996f1d641ce957904660df4499941101de232406494bb196d36b611c8d5e9b4b0d4c1a282c89b3f1d5c40987490ad2575a655d26d2c0229ba498c6cf0d961a2c3ce48058e225f5a39cc369071616a439c8931100a2064899913719565e926c4c38b15890f561ea953c9ad70e1c54b46f98b3a52a437c4d69819223ca4e0c6a91381359e0ed82289abf0e649134d59819a271a516c6a91459354e07780f1002534fe3c6921a98b316d43b48718843b0decb258395046625c449788f30d1634fcb22821d18b134fe345960c9a67001408a88f2877f0dd42c183be9a5716d448b45bb8aa616ea00ec5a9003a1de2125d3af019a092a68bc4b12fed333e99e93b10a19331e1b988fe91271a8425a889299871e548fe4ca58b4e319e8c2899c98b71a1ca8a4c5982421b42605c63f2acd06fe37f8151037d2fa6bc28a5696ff046c8224b5b89ae398a573d28f0a6d28b632786ce940703140668a02941f16746054a078b4e26724dbd2f313b922662c1889893531d44756499d8b0626a24c6c03b255d248e1dc892292df1a1c8bb49698f1a48e215ec2bd1aa524462218c5885eb0e4c4b7421184220bd2479c3811a7d1d96003876491d308cc88848c1a72e38121aac39906a91f4e0389382817b03fc05e40878c32021a1e6c5fb07991f0e58a95048e930df43a445bd8b0e16f236dc3810d161dd22eac38914e915061c4838b14fd0f5689693c6879716141e543ad8f1a2c6c1d643cb86d226e21d6c37f056604f42b1876f0d06067c3b4954285ff161c1b389b885ab073c135c26b094a09a2159c37f027a1dc20eec38903b90a2e1c3933a83bb19c44b941bd86fa27820b6c3892ba904b61bf86fb0edd032e89e80cb025a050c37387d3051504461b48c6681b733fc8c18be8808700749f4404188ce5eca00cd25508b1001e8f383790082001c158967b126e010c5ad801880870e54119899d2c0e003469892d2800f479c02083950466001c1bc8043120e1a340698b1504b238f435c80db064a04442a0922f2c224b5c0b2cfc913890446119816c81b7241c11983951c7a1ae435e80db01a6311c1bc868d04b22c5415881110f4a48bc13b96110f86071c9a085db15ce28b2088c6b90d7a1aa448380db01a6311c1bc82330d1a096458a82b10f320e542a08d2b03ba071c9a081110a2a176c573835f08ae48f49388c5b141d010e8f3804105621e641ca8233000e0de40218165064a058434f877d05ba2c54255825906be150488896c305e64d0489384e126b5059600391e70082010c158839504660de40de87a52dee34cc1af82992732176c2f182b3065e12ac35f86c302c90ace11989112a5506f68f38041000e010c158839504660de492085410d521ad435e86b905fe45fc58a8259009234ac088832f07961b6c0b2cc7d1c810446b7a96068087015415994a08083001c8f383790086251407c85a702220cac0a78da7008224dc4c681af13ba2714aee8d0102de05949098c7d0b0e17044db887313c2282a0b2c3ad1b2a470c1ea4041800e479c0218111029e0b542ea8041242631f48f380430222053c16a85d50082577400383790656369c4e2858709c206f44ee816523021c340b78f390a7a110c28645d586560e4c0b085eb051a331c0be4041800e46cc8f381110086053c16a95dd000e161c1bc832b1b4e27740b289c5037a4604020816f014e1c3466142d586560de490086bf16fd04468f383790baa24dc07c80070086161c4a288c1194a12b468b8c7d0d1a0b541ee8e3315ce04449af93de9183175400391e70086161c4a284e106f223a42da91ed1b4e1a9c46081710d0e4fec8de88f3095a1b44667860d0c1e482c69848f38b4e161c50345d5800e479c2d380430b0e25141bc879511d235641c9832502c223cc2ea85c1095a25a434695a305aa0f740ba964528fa1174329930692d3001c8f385a70086161c4a285d518fa1702479d1e706f235640b083250726001c02189450f2a161c47480f909c2340c052865903c2078c4b488f302fa5a6463993070116051c6a6869f25161c0c16e853d1e724084285938118fa42126acc00723ce010c4a287950b0e23a465284ad18fa1a3416a83dd2abe38cc573947d08ca311cb3e92709a2f340c0528659233a116a652c5a7140f17542e048e993ba23a450386a1072246cc6524d03814a19643e14ca591262772474c5a711d1281643989e1a26e2812474c5bf0bab21cc89b89cb28aa276a175c6a113c106f682a8fc68087010c8f38379126e001c0de85870d265e520b2c38f11d1010e8f38799037a001c1bc83b902ca010c35f97bf194a393c34985bf10e221cc89985d527d2282a021c16523ce0ecc1dc837916fe010c0b782eb0bd60a34663c06d11cd0bae00391e70d26010c1bc83b902ca2dfc4e282eb1b49329651e8a3b06ea23fa021c00723ce1e641bc83b902ca2dfc4e2934f076606f472789231d56329434981bb0372010cbca4b7fa7fa06bcabe8175058a0a341754165a3ce001c3cc912680870de4146896f2b0e2ebc0b2882d26d901060218040891b42748824041808231fc74e41bda3ce001c1bc85b50f2a47b46d388c1065e123466381bd12e2186c306888391b627120ded1e70f2a0de46d3832f198e0e5c07c817102ee0cac24685b523da23043c387590d0e479c00383790b6e) (q (ReplayFast.packedGroup 6 0x2aac0ae86db0dca0aac420ca9d151a16bc1b187132d6645cca1644fb82ba201c69988f3017613ec5468a9d18162b22403caab1582201c54647758b3a1bcc36d420d841a2aaa398c59d0ee90aae155818d155513ee5d48bd11706261c5c644a984b6097430d834d0e610aae2548ad702ba1e344b88b1b0d160aac546813d0d4e23ba254c15d07022cfc1068d3302b908361d0815d1582201c420415d94ce0574bf48aab06e22dcc106815d09f612a4ae38a9c89530c840b084a9120a29ea254c37f10021bd437d868904821df469084a889f72dcc1c5820d06fe057440086e50d1253542668ac9159e16342d6854509b6501425588b708be214c27d975e96e708341bf815d167f350456b415d831a05723f0c2b30c8609f20aec15d155508365338a8d031a2aac3f0820d02ba2e0c1b58b3f2a5e0e9440b91332b8a2a7259fc4cd15ae2076344878d1636350466683410d4e1e1431a86c68ffb167464f420d841a2aaa34fc0ef293108365eb8b3f0fc21a0c1b5859d2e060c5c0ae84cd16e6294434f81a722ee13840ce881d199e2adc3fe8f931f22192c218820c96e71a242ce8b7314f505760ae8ac097af1f843418ad696e7133404f832703b659cca59822318f2195400681c8967f2cfc18b8aaa967f1f8459f8aaa96c70d0c63a42938526051ca064b3f8d062b5c82196708fc306343f0424b86e2092a4c3c28719d51f8654687e1153a32cc56447e1951a2cfc4c38aab17ae2ff45bc83170dde2d2c3f096c718022c9c1428161064e4b1a4c3c78d0d3647f45b88b4b16e521662c68859130e136c05d885118ca213259fcb3f16c62aac5ebc9a715912d8e8d3836b17b62ff418b969a967f098c3c68b1b073647f45b18b3f0d1213343ec916f017632f45eb8bd0997b0c5c65e516fab1a12640448786997b59c440c91512cb62b2259fccbd100e2f4459f8bd6997b2fac5a58bee993f1a242668c788d071e3458d8b630d0531e606b824696a71324a9a47e18dde0504b2d87e105592d460d38a50965b0fac24b455b8dca56da123c49909360fac232801283074544be681830ab6091a56fc6f5197925a618b91f892c31a3c254487fa54e0c12420c3670d162584546884114f62b5cb818a51063621fc9f44961825a2a32420c3211f8206bc900880b850208d40a2469da7fa08dc37a869c900f05744b48adf12c21674155880715ad0aae4b0859d053625c49c383810d162a7456482ab1816202c05d884104b609744c3861b069a21e45674adf92d20a6c5c18adf06c62a7453d8265102e4842403c29b17060d8c54e8a7b1592099440382aa95bf1e3456b4969853605743458adf12c225c42ce938715920c5c596896915ad2cb68fe925d159e16e442c861b27b92b7e3c68ad7062e25a61b188cd914e29ea3ffc34b05170d4c1488ade82bb299c0ae828a8d3f0d94b838ace85172a74188828b15390ace58d8cdb28c61584010415d85661ffc533869b2e064cec18383990d360c6c5468a5106fe0a3404f81db2ce60d54a5992c71ab617ac111865102ba004c3948c7304721a7a3ffca67062e1a6cb81933a85671ffc1598b79165a0e2cb8445ab88c216aa3ffca7b0ffe299a37ccb1b0f1a1be23ffc7ff2a462332477c78d06fe2c6c8c5876f0ac204f48b787828df31be44b488790ed21bccba448cd84620d9458d878d119a0dfc99d88ef202e0c1cab1866b034a027c3b7822d0ca204f2466cb8326751ffe58d878d23fa04b45b18683119a1ffc5b98b5923da2dc2466cb3716a62d2c5a847ff825a1ffa341cb1b0f1a33340138683241a067a3ffc38905ce2a321d6c78d07591abe3b4959e875b23341d642b39a46299a096cb1b0f1a0acc92e8723025915a62c887fe83770e04119825922be0e743ac9579037631e435786ad193e15a42f94ceb86da4f04377964897af2f5c42cd3c110b2261a3d5c1db2ce623a419380f101de1eac0094c0b85561f849e042ab82820aaa421c39b23b24db4605878a88f3210c23c4c0f886e01743788cea828b05140a5801285571bbc155467f84660e741c08005022a03c4607915f25321a7c33f85df03ce235237cc4e10df124260dd89092add011e0d7832d008d48560a28012967f033459f5211aab20e9a906c5b926412d2e26d8545169547e618d8af298af1c4462b51ed930e21649e1519b82764f6a6abc4db1aad460e26d941d27ad308e611940492330e2c48c9404a3030c6cb83517786360e922d5c5ab28cd11de2c48461095e11da8b7c6350d9145b62ca850e9a0f0dd4683512d873649943c483b10e3a1c8c35183e70da1449e335808ea10f06bc8a692b3289a31fa713c4cf2d01129e2538e2699a333442015021aa8a3b3c3684d7986365c8a454c19f231512ae3a984db279e5012173c31726750876119839506f21d5c3cc893d0d1623cc10e89712c9615a42558d792d4e591417388a8a02f0334b0f93ae8d371e3434d4ff38b9e41fa3bac3810eea5354b224fcda15e43ac2158de699a333447e3c63d235a09f2788c45d0c6e1152780d0231c6a11c481f424f849e31fa756c6ed062e593274ec38705fd39462c296d285671e3458d82b316c7175c5b1412d8e3a16e40cf812c96c71a9c0414b39a7d22d8a50dca1b01862ce2727c239002538f61bc8da68d372c6c35594630d3615843418e8f0d9138ce18f95fa9c0b) (ReplayFast.packedGroup 6 0x2a5c188808f2c9a5f1c33586e50176144405f8a6106fa1d940d28c5b04ba0fc411b86af175d02fe1b4953d10324544976803307120c44b2686e7011e17fc40b880d100608c449a866f017e0a240a181cf0f9609a416d87a10e2a0b8a2b4c55d05aa5ccc1c4884d0712169c2b4484d957a1ce4b918ac5062247a22aec2d515865ccc1c48df485ab0eb42b38cf105aa5c441c485a71132321216ac3ad0ace33c41c485a70b7e21c489993e919090b0e15c8aa5140a0b0c55682d509de2ab4065c3750ea2160c2d38461140e0efc426887322a244dc0c480cb030d0b565528aa71a1e4f4c45588550dd60dd42c188d111fe2c242ae42c3954a0eb42b38aaf28ea2ecc55342b9940a0ae40848aa907121334161858706ce326c1d4813b1032207c8a8913710ae5e3405d814915a237346cb8ab485872b1cbb385810b4e16fc4388873226644dc9f48cff15a636ac56842b985aa138416182b9029e484c45186e50b0e0e241b385a70e9a47d425a8ab885ab4d3c15c82c3185213345f482d506fa1a349f78d1b01b2316c37e9353046a08dc8e8959f0ed2333216acc650712169c4b982d517c2241464249738a9e298a16ac5a72e4a0da463283892e2e47d440b8819100645441c48973299217fc1b487450a9e1b9c5318a9919365e3449a82310cde04ac01980bf05a930a60039717103e30a442b869320065c92614c819103e44dc42b8c8b1ccd0f2635886330da10b0e15c8aad0b0a0b0c27091b50b36341c55188731b2d0b0e1ba8fad154d0ae61e4858707120dfc400868929aa0eb461484cd0b4e321470293ef1a361bf411a82c303720ae40508c7a9c0b31e42a7890514c532165668367190930a61c48007185216a4636892d0d251a864ea892d15990f2634494d5075a2a9c5578d0f0b020f241d686a1155d37d625885a72f5531962c28581159530a64ee912b14d52fa61c48c6494db166c683489b8aa6226a520c55318d928161218a6c8b7b06343b242438b7a090c0c6832b06ee16145208a570eca2814bed4a418b4e27241b988ff14ee5214ab893670aa61b9453a94a714e5090e2de858514e21ce41b48a7f1482090c2a4855314f229cc5f091b514de29d44a4ce052a7910de42b8a068487090c2d389488487053c2c2873914fe0da43af887310ee21f46149151226e20ec3da837d0312090c7288be92a7a02ec372866b14ea29bca25963317c20eac53983cf086e29e2614c36910e621f489b87b5048654f437297ed14dd29062c2873914fe0da43af8a771f8623fc45885a50f6a29e4a9e8be114dd16f6520832b14fa37d4614858714f216940c697e9139229d425f85bd10e64544a438cdf14ae0ccc71e8c7514fd30a60c683ad1392001c53f8c2914ad29065208df594fa15242a78a790ace29da520ca411be937de2c38c749beb29c453e8a790b4a37d46fb85bf18ea21f453f87b5025a26d45374df78b06160453a814914ed37d61c38541025a29ba520d34f14e229f41bf8567075a29dc53f85410b0216a4a479823233e503c53788730e1a1a64146832102c2454418082ff22420c6c09d8a411a4a55bc6ad81e103c61bd4009819f1bcf010400d4dd78642058439383010c8a14f26e6c3dd2aba5a8497743298652369a21dc37f2b55021604283f9087536ae1bf8d408dc3178cb2942998dc20a62598c0c501862cc24c5c22513165bfa6cfc78d10d505460a893249b331524bab4a1f8e2e287a63ac54918e9144e82e8f5e8607166c18183dd2aba15cc8cd85129b2f169c2ddc4b50b75338689b915106ea33dc9768763017604ec3358ce09ad312fca404d17898e25425f8c31116f920162a488048dfb0364346977d1a3505261bf86fc826b4c2c0a4813511452ee65f88717177133ae2648950999f12d4b8e456986ce161c2b48d1308e647d21e5c5a7079533361be83a10b6e1a3426693ef046e32f665e86b10c661e743684cbd8f3a608237ec6fd100110de3a184b5086d327e2a48711078d10de1fc8436987b16941c48c3c98f30e246364c758e22467a632c5a718d930f62a48c6c9873345c9d74c0b899a03643468e1d1a353006391871d17af06544c349358b261d4449a808f2d0a5f1a5b9c59b18792d4626681c2840308047404b3f82b25a3a591c66b2af5261e24c91db07d22c8a429c8531b323eec1008f86900f210440348ef86864c0a466c011001a059a429c85303f6081c6d54853a00207e46fb42098412214c10182051be9214e6e68207212508267d48fb90412365a420c841245a3f32420c423085e10c46eb48139bce5c7420e8ddc900f5f4c6f246db809e0fc234ed5332f8113ee5338b5115190aae0bb96c5138508368ef909e834b0354a83415d91ce0bea002c757000a204c07888c880e305741c0868b041a456c68d93ef099a08dc9a980712f2204f49c2864f2ada18f4050845a80e305741068d1b0d1613349a9805101b20e049f7823522b6186c0d286e522be5fa415581c7013e049464380fd00e212ac5c18841155512ae1a68353064e0bea106c18d1556057410688f3017624bc27d9791271a367c155838b153a2b0456485af08c21c4c2c884ab285a2b3c45b934f107a35a423b8ab70126134c61c420d955613ec106836702ba181cab188cd0555181e3458fc1013e0cb434e860689f70574403892f034a34cc5c184fb0b3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xddc1959631051a296ca478a6b065221cc6218d2b021d0ca68a8913719ee44f40e286e519c10b4e52e85a729090a5e5538cc714b909c60f8802304e2043c14b8a69155a521469585a915b10a5e01181f1052e0ddc1958329051a0b4a194c329290a157c2d18916865328fc52d82c38626402a14bcaa72caa2972138cc650b4a16fc43888732266454489b82711596481453442718b4a31941388377072a0cac1dd879518a605bc0ba926d14520b0c52d4271a7a62a9a0f8c3a123cd071606280c314c1008e011832b23cd06fe9e38acc834b2a84c118a9880ef14540f8863908b5008e01185b7238a01dcb25819280ef16dc1fd4023a3ce0e5401185b7238a19b4b2581a500ee053c0a58169038a09c47e490550d72225413e96291aaa06fa0e2c66d0e5a043c0e285150a9218820e2cfc926965d9c47241bf872a05148bc8239057a248c35c95f680ef4714b25839502fa01dc0af934f037e556c37f86f704820714721891304fa22fc11d87a10a2a452c19a41c5872a5bdc07a8c07038a08e46b095f5124506fe0df8fc90d7223aca1c827c834b479c2db91c52c960e54011866d0b0e277c1ae934f0652053c0a58169034a244cbdd82710a8e0a5c73d972b2ec509c628a853d2c5258942ed9540834b05a40a789df0b0e16dc8e28979034a01cc03a853d2c52151c44a86a922ce09c442685712a41225613d8353129250dc3654547af9612b435e85c104f6555443941a5829e277cbe5814522f246fc11c95210a8609ec35e86b922ce1ad479c849b210a12e41ba81a48a87145461281f0865316dc8e2802323ce0e541ae89df0cda5f2c2c3817d0a861384aad86ff0dee09041948e4304fa31fc4928f548653057c07a8329047209ea194c4e102be14540f88f550c72158419484ad08b62252194c3290b81150e2ff85b7238a008c8f383952c960d740be815f037e150c721827d06a61af49d08e7a8a8716dc8e2802323ce0e54b25835d02fa057c4ef866d2dee03d49c18c0704720a4447586bd0d72090435a85430a8e4cf4bbb454788ba1264420971511a22c2a2a1c55f147d0d761ae807702f90d76336858706ba277c09d8b4725d90d764f289f513de523a03bc8cd180e0d2c1478076837f2b6c0f883530d5223aa011d1e70b6e4714b2581bf0276053c0b4816700460d741ad8be90dca347c755957713bd06fe146960f073219b4692932502fa55bc603933d18e60584b7b87732f86150c37b896d037d150e08786e52e5246845f184590a8e150cbd74be38d8a115432d454785ca11642a34167851a583c571814480ef23340b38c072e4e01dc9534adb980e2b6c1644b75aede196a571c1811b592b6eb94800d03e123aea95827f0bae5ca4b7b88ea94530e6414680232c1e49240f38d25264a55bc36b808b13d331cc64c466d8b6e19b40c949df95c6520c4f94547af5a27a4a428ada866b1a5c5ba41a593be0cd40d245438a8e150c5144bbd8ac2143a5a1cbbd24da2ffa514cbe3145255c45a14c85813a05f263dcf6521fe148487a4a1b818a286a145c759073a55e41be80d905165284686428b86fa08cc06c80d11042097494c828b002514a6355859b0b6a3cec38d8721032a532c3b486ff07d246620aac1550a51314e4ee947714d5077e0ef801a81a308e4077846501a202e2145c0f1051530a628a95ed184b190c29e49d7873a1e0438d89d692c3175c2ec89608bff17fc4ed4be9851a357c04582c69767166c90597fd092a2c26271819495a743d47b2851f21a928c68dd92ba93e3106c86b43af875e40ca4f0c563282d275e64b952a936741446128dc292cf370cb6f905092930d4c1a2892daede54fa492c5612e8d244e7279606921b3d7c29190ca917f0ddc35c93cd04fa0d4c11d86392ede006a0dfd639037e259a2efc3530522177c13d48958b6e12e44f889e8909b22fc29c46fb899a0dfc34488010df61bd41208d2104fa1b2c31c813c904308cc1be94ba8f9708e493747a189c258d23c8c6a70cb51c563c8886a8b7b201456c4269954e2abc2c08804817f02fc2de82688b070364629426984d202fc2c1832b06ee0634bf489d71b4e5f0c5328d69157d160e0c6810e84d302fc2c18268866b4d9c9d7833514711abe32c845a8b0706342c180070cde0a242d486a1138e009453446a1a6ce35a44ed458388d606343cc8913075a001c071858310e64544bad93af018a25cc73645838b06249425f97bf0d2616fa134c0bf04d228122aec4c1236509a60c6826885c72b6454f899b157109a6003855d0cde09a42a9854f0d42484c55d892d13a109a6171858704d1157eab894850dd624aa134c0070b4e09a42df837310e623fc89b86a12f9e13840a7855e8cdf0cac33645ff938e27542b4c5a7198d0b8ebf482e28abb274c44a8a608653341c43942e3800e0b564ed948314d10b0e1b997cf11fe1b944d98a9885732754bdf88fe84d3271c4968a6a83bb0ddc19440bf817e281415c82c307120b5456881dd04d2299216ac3890b060d9c6918a652f225d9c8f942c3817e2aa215cc0bf05722afa144cad926ce29aa0d2ca3511fe28c205fca0505720b0c2ae82d5071202fc0d28269940e073e1be836910e621f441089e0834b07741b497330e7229ac5f0894914b502fe15c8a05058615a40a784ef0aba0b54b998389269e243439c8ac517c2) (ReplayFast.packedGroup 6 0xdfc0f393af02da032c1348d411549079e14d8015017e1694121818d022f31e452e40cb831a008e14d8015017e169428b80232ece0d541b8948513aa23fc4ed40238b0e0a6c00a80bf0a2e090c011812d2ece310c4399151100a314a011c37f0b0e0a6c00a80bf0a2e5d9c621887110e644cc8a8883d1956314c6a0975b290e298c0738a60802b00540658289022e0ca4190827103ce161c01182c326ce0bf42d384cd05a621ccbed85bf0aa62f0a17ecabf078e292a161cad1078e294a144c27103ce008c00a80cb029e0a240efc3670b0e0b0c54f8a9b26ce5f6c54b8873099a454489b978d017637340ef8a9485870d9c2c38387136a0c4499d8819103e5f1c89b885701765f6c5688abf0b4e13346e68c770b7d0a2600a84e104e2079c01183670b0e053c1618387136a0c441ea933b1032207c1448d0710ae4e8c2b0859b0cd62b142d387191b2e17043908ab1095a157a161c587029e2a7c9b38739152e14a4550428995b214a4561427183ce008c2c380150196053c53481f10652045c51f83c714c907c62d383670b0e5c6452d81b72c5a247c270881f0dca228c42b899d14c1079e0118015056e159c0db83670b0e367c0a481e705fa15241ea8a9a836f2994b8c8a5b0a92169474e40cb83e2008e00a814f0046063452e83710b0e032c5569367154a06dc55497db10e613348a8913719ee02ec6e68aa303bf334448141b78b362ab42c3814f09c2169cad18d0711362a8a065c18d0b0e159c55485490ad1008e0658023065a161c138810f0b4a06dc2a494850b7e276c4e788730a8e0ddc96a828d0b0e5214bca41b7819609c4087858700460cb400a8a6914ba271c1ba85492fb60ddc1ca887322a244dc96a95eb0ec21d8c146829114c21b943358a5b2b96523c0db8c530bbe532c0ef4155856e297452d85490e2a523c53540cb8046055400a856709c2053c2c385710196166c29488a305aa1b9468382c3116e27349e389dc81970a6c00a85670a2e13bc1448547155a032c55242898ae2008c0aa80150ace14942d48289158914963508525152e2b14a439623279115c62c3802302aa00542b384e114d229744e38a5b0a8e29ac2d493c9004a22dc5368a60822f055408b4437813e52ba0c2c3f903090f1eacd91f12fb5045e9a7814f051a0c841cc960f02c235143be955b02fa1c7c37f811d0132045c64b801b002609fc33280b886530cb414681db2ce6583cb75801301de08e488842b9842609ea0b3ca9f15b249b45684015802a0ca40b38a6b057204b452e85a712e6296cb8c8e9c82cf0ca400a82b914ba0e2c2c38973291e31d452d816714c90ca62c380150ae2079c2b89767269e34fc0b391dd22521a4c194971105fa4ebc2d48c6686530dfc34489610b3e200426686fb0dea03c412080d71a421b2c24d813d0c6e29220f3c5a303ce0ca40b397c30b7e21cc8a893af1b122b1463a8abe82cf0dfc190875702ce349437a828d2ade4c94b07839902c21df44f4432986e20bf468c887322a24ebc1ea8a9685fb477455095b11589079e2d1837106fe1d5c344896110021bd41208d21027a0ca4be185bf086e21cc14683210732583c0b38ae3264a079c8a882fd1a6a5f3438691d101760f1c24c84cd18a50ca61bf880112c21bd41208d21027a168c1b885a7065210de2df887d0f6a10da2d1c37106fe350409685a70b7e21cc43e91510f6a4ebca9e8a968ae30ae46878569857215a45579475290a16fc4e7887322a24ebc5528689099a15c4a478a928ae30dfc3ab828d06420e64b0781671a4a4c94ab786f518e6326412081e705fa18d4365456985720dfc6a08aa50b4e30e2292caa5031a274a1aec6ab0f1a1f84bf243298e4e351215cc37f0a4905561cc835c802b0d542b8858702aa005415c85a31fd221cc46142b9857206343548154802b0ae40aa85710b0e0ca4355936706e215a455e84cd0b4e16fc439887d22a244dc3da97cd0ec626d405d866b1532532c00a4329831a1aa215cc15506e20ca42db81930a8e0ae20aac5710652161c4ed8acb031a2ab40aa866d15b105560c68aad0b4e16fc438887d10b61ed44da81548d53169c14b466d8b5217fe1c58c6c82ab2a7cacd8be10642294c0aa8ad0802b563436584990c1e00522b8d7250652161c9b3854f13aa2af40c68aa70ae2168e39c8acc8ae31334bb38553156602845f085b50e321c6c8ff81950abf16d438c921b0d5653c4365865313ad151e1bb832b2bf110de8ee83a886530ca4a41897286bb076c2f5435594c6489453443298b4e161c2df887322a244dc194948527a629a20aac28d06aa05549634329959651ac5314023804609c61bf852523cd008e011827106520d7421b810f13b64d9c2a989d32426274221bc54904e10d76194814f0046161c13881f1140227e41ba832b0a92154caad810f13f61b94909876113fa0cd621b88ae8653008c34982708047520c01142c3aae20b52011c02303e2161c52e8a6906560ca4581402384e207c4011807f1a1e5c944b9837706560e54ab891230dca03a40b7817514523694af7427184e207c4161858713b6271c4e793670656274c16988730f9d0b4e89b942f19c10b0e2ff8271804609c40a781f105a60ddc1959631051a0cd452982c3153d0cd6138814f03e20b4c19583352c42556a19ac587004609c40a781f105a6)) (q (ReplayFast.packedGroup 6 0x44dc1b3837715961c541c5829f22790a4e266877d03420a4c1e1c1590786004a149d1dd2fb905660ac82928efb5a941bb4715a2a25944b2d8aca8ae3169c1b38587002a2a440e88819103e454442b91212f1a16fc2e0813b017612d41e38c9515090d76344878d0d9902662db809903250bf62d38c7d28fe5d6a173c0152906296214fc29f1269061e52e9483139d026604c8a5d002a2a0c17e82e70b4e0d7438a84cd103a2ab44a8818686bb169c52e801515061aac1ae827d155a4d9c55284cd0ae2061e0c384b515451c5652e8a71154a015c50342fd85fa0264354ca5d0abe2a92350c671102a21b217ec09905ce0bf40cec59b155e29c42c3839118ea2aa427093e908be22dc5518d07033a2ab222fc3911125061e1b88587002a170443991512f9a061c05d812508be05ec15090088bbf133405083dd1e22166c34489af16a50bf617384cd013200545418a5d155e161c17e8aad12a2515455188af10ae365a17ec587099a1a241358aa92fb621c4439913322a221a4be68699017609f4365849925460492135c19d1546154c25a903281331aa404c801503060e2469186a114b1060e2af8a568133026435485df06ce0b9c00a8a75150e298402b816d1032060c05d8a6114ea05b440b8803046217542c385a70b8212b413583731496073454b8e0d05f91bee53a8a61120a2b1237aca57113229aa350c6a1140d1aa604c82e70bbe1aac13e839d29321aa405084d3024a5f24072804b0c8e522c32c8e0d00ed1aa61ae85668d4321f43da97dc8acf161c00a85670d26281c4399151226e4ebc4338a688d272ac42d38ac3096a154c61b45df8bbe026426980a1024a02ec00a866d8b0e5e348a8881910e617945038d892fb917965038a868bbf02642c382c28acf29645439367151d0b0e2d38015058617042588566858721cc43e91510f6a04e426493af0586159e25a8ab089935a9453542c3a2a24ebc47a8ac4827329649d78a8681330b9c09c8099099a20742c3856701420f74264845d0cb233ac16145678b0e00542ef85670b4e17042d188b1096a1ed4539816d14bd159e439887d0f6a5c5c2b383aa8bbf00545028a850712169c5204099802a0b9c04c81388ae302841ee84c9256e115204cc4cd01a220742c3809922a21f9c43988b10ae2169c2e085a319d6132456845a3896a2a144338ab88ae31524621413985ce04e42a084d10ad3133405083dd1e22326c09d89531612551a268c5250b4e15c42b484b509a115c653f8abb0aa631e22b4ca73120a297a2b3d65114f9149600a8a59140a2414548413985ce034426680150b4e161c1b3809922a21f9c40c8873116216fc2e08139124e02841ee852508aa3c4495b8bb304fa1a94013854915a104e625a8abb2d4a2a1204cc58722425e3409d80bb06e60494049809902de004c14984e502720d2c1a996068abf32949d744c9814213241ee84550eb213842da95a30a4a10040a382b783020ada292c0a107ba1324ad184550802068222fcf91024a027c99c42e785ce10e600a8a8306ab0ef4553428586ce0a1c14242e786aa117c1e382e708720ef45038abc85cf0f1c2928a63157a2b341c582e68a4b0ef41e3445f8b0e117c2af83bd0a490d561aa84cd0b0e0f1c1b1856708720ef453185a70b8212d455980a10ad229dc0b68819163a060a2b4c35d15965d9c49086ed12c62a622b3c355078e0d8c266858706ee159c531838b2f420ea425a8819156645440508b1d2f99159e1c58ca2878f00542a78a8886ab13342c38355078e157e21c87ce86ab161c00a8a5906aa0d942d385bf18f221cc5029151226e5f341ae80bb151e04943b1809f26725c7a2a3cbc702822e1a21cc87308724544637452592562af42df887d0fce4ebc531445f802a296454383551a464d9c5028a8f06bb24cc1a2835c887321cc43e91510f6a596c6a1811f02da2a6452689bd14ed0f1e1bb831718990dde1de8acc86e7027c0924355802a19b4548413382a605fc09943038a423cfa169d59d10890ade2cd857d08ca2dca14bca03146d0a267b190f30a3e434a142c309126909c65a3965a84d3167c344870d2b4d079e9d582ca83bb2334be488b901c9055664b8668822f130425d89d281970d948bb405790e621f48a887b502da5d52011d48313a9005608b829b002a032c2c38023029e13bc05f85a504861524bed887310ee21f48a8913710761ed40b68155155a2404ba9875106e651aca7397cf03122a944e7866b0dca02ec18184cd2c662a8c8ed83cf07f212d422f84390f6e4ca402b84dd110105560c6829b002a032c2c380bf2fb621cc8a8824310e244ccb008c530656152408b80230b4a52140ee89db05a65d6a08bc29b002a032c2c380bf0b4a090c53485492fb621cc89b913d0dca045c14d8015017e5f6c121887122665804535880d0046053c1bb832b0bca0b2452d82850e2e33240ee8a3e8197161c14d8015017e15240aa802305360adc00a80bf0b4a090c2df887110fa44cc3da8cab019605b46cf8aae82ab0a6c01182b7002a02fc28b81b702a9032e14d801500460adc05f85a50b7e21c48998cab10e6454438a818d18a5008e14d8015017e169428b82432ece310c439887d226e1ed401181e702da032c14b8aac83cf29a49e98a6280470a6c00a80bf0a2e5d9c621887d0f6a21cc8a880230486) (q (ReplayFast.packedGroup 6 0xf1a021c4bb0b4e161c2e0887d0f6a154c0218aaf08731504bee40438b0e169c2e0887d0f6a5a940218a70878f2ce45e643c387120ddebee913f28a90dae1c0868b16361e341e2876f0d9a1b442b0860d0d4e196409e801b2c8a1b5c1a6878686bb0e04345878d0ede1b44366860d0f210cf61908748866f1a2c39842ad8d1a346c15680d926a906ee3ac839d01aa55e40dd8d530cd61a443ff805522850ade15b8b72861703fc50d42478b36091a17ec39925cd0b9e1b8901685ab162c6ab42d3871245da135c56d04d50b0e2ca8ec2856b133437e42b38f1a0aca156cc0b16a10aa60c6881081ab0354410429986f6574a10ed7e904390a4e5028b58803308fc00c40bf853602fa09bc13705310a168af925084e30e04b5b426b8aca0c2a02bc40b23d5008e02b80230032005452c8a6106da281c439915119be0634bad424987ba5f645b2813b01760924a25861305a5008e1358271004600645348d1714bd09c600c826b002a29647de8a6884d75fa402b4249a896551c271870283bf303c21e4117986a3e4200cc02300ae005408b8019072e077c1978d030cb20294116925508b24adc2708d2b19861f120efc1df04d609240d394831389092602b802303be045c00c824905aa005429387951a2e038c15a8e1a8493077c02b801904d61e541cb8023022e00541bd97e90df22c6c07182b50bda39b435387850c86340c2938e1b034e15245274019822e077c02b8015003209241978659014a08b492a845d095a131c16185a7056a520435089d28493077c08b801904d60dac011858704e21bb443388a5115622bc89988090f66521c4e289dd0632069c15682a902760cf419b8249280a274cad1810e84e3077c16a80198046045c02b801506f61e642ce877128a21bcc0cf864f04e20cbc68180a50c8a0064116427183be015c01197e9056a038c3cc826b0b3a0dec00a943f1c36069c4e28a5512ae292a08bc1df00ae09ac14981172fd23ef416a411780ae077c13882930f2a16dc07182b5022e2d6a138c1df052600540ef82710aa60b9c2c3828513b6130416142e780ae077c3cc97e901c60ad4736428590ce0a1445742c393b626fc56c4293a9062742142c5870f66215c142855d0b8109c65488a8504e2272a142c5570b52314a138c4c1137d008e0118a630046015c0c689c7002a29642c082708047077c0119483050a00540ef8293275a272a14fc4070a790a4e1de8a14850b520c0ef80572fd2160417e426b802a0b9c4e5426991f6600a0f8d067211a13e477c41df831a015a0dfc07300ed06de3098702813316a404c41a5871229f20cec4b11585061e44f8a8883074f5c5474099871626e202bc09900ae1aa208fcb91170a266c5bd409980ae169c2c38099002a2a0c52e818708720db4266811f155a254455184b50b8221cc8a891372f9a1d8c6b280bb0cd6332a08fc4cd023e177c557819d154603c425a87fd04d633440ac8aa90e5a315a09cca83154e4eb4556411f899a207414940578b6e064c04c81a5023e04e402b8a6114ae0e2437a83bd1d5a298c53486830df206da02bc1a50132047c09c81bf00ae077c69188f11585015e09c81830b0e348c02b83bd2fb62af437c8abe8307060c53a41bf834a026408f81be83bf29d49b38a7c837f1bec69181828273005452c8a871a46281208fc0ef01e204e408f8a61140e21f43da8d43037e296c34d892114d2227c532411f8272161c0ef82690ace047c40c9151226e4ebc4338ac2823f350c08f81f129fe292c9b38a5284d334fc34d85a703e20e1c184933b05fe152455f41f18abe2a5a0efc13906ce161c00a82c30cda033456283bd07aa5f8439c8abd152e2afc56181a102b2283c0094139802a04e48c285e4834b026400a84cd034a077c0f88a5914ae0e241de8ead14c6207453441f183e213342c3801504d220742d382851032207c8a8913710ae4484bc685c1027602ec64a85a2850b05b41428a7d1c1a227c53c4269852609a41de8317103259c453b4293899a1a243c68b1b1a821f641a0948d022a45ba142cd4302da29ba134c36722a21c54890965b14ee2b2c1c4829f0e9907c6502838906ce161c00a85a718f247d425a83c70ad22a120efc1a50a82077c5358a57002a29642c393e908be22dc52f91510ad231ba0efc1a50a4a15042688569077a0ddc4828a76834b13342c38099002a03bc07881a50d560d740ef8a5914d20ef42f7889f14c604ec532892103e1077e26686ab06ba161c13481df1032207c8a8913710ae4484bc6965b027602ec8ba84c9192a0e1c1428d971571077e26686ab06ba09a42c385a71a860a4c0d084c910e60f0c2c381df1b2e568c54a44c98b36454489b978d0176132460081590e32004c2b68b2c8993219c54f42939a86161c14988730b7e5d9cb928921275a2a62149c715075509a61b38587002a2a3c2d388ff1512254454284b51b2e21cc8a891372f1a394405d866b048a332a0d2c587002a169c0d28a59037e206440f915110ae4484bc6965b0b8204ec05d8a63096a325452f41bf802a132452c41a58b4e03c407783670b0e00542b88293102e206440f913322a244dc42b91212f1a16fc2e0813b0176069464a85a3096a1ff455d815907aa2a520d2c58722a25e3405d965b099a0ddc0df97670efa5e940d2816104d11df68a8965b2242) (ReplayFast.packedGroup 6 0x384c3a440f18046010c013812d01e1030614d80c1029204e40608149155a45544578857004e33ac5038aa48293008c013812d01820d540118043004e03c62db823309a624bc3ba833703661964120893081df5bbc35688788183010c01180f101820ef414d8233004e028435584d312662354077823312661aac1ce81bf0cb253c44b7845b0cf6316451840ef89a624840778187158d03c606083bd0536161c07881490b6e1e740118043004e028426981850cda03bc58e414986da47747568ad907aa2a7a078cacd0e722b2a077c0f101de02840d081591aa60f94a45851108ba0584a4d8d911e7103060118027025a0a6c0118043046634b447980bb0cd902fe1b688732d2e21f2023c3111efa44945404043831a052401380c10046134c0218a830b4e2ab405f837511fe15245538583154a12c481940438292009c02180c1140a0d9c0ef8047017e060e5478fad1511011e1b380230b0e16942a497db10e621f48a891370f6a060c0d280468307060c0c341df86ce008c2c181df017e2a2c2f28e0d10fa246c54041df987a28120a4c0270086008c096c4d306d503060c6812d0046010c01384d306d6161c1de81df018205242c18aa715323e24565414982922ab4552833522a905261c481491d5a281c56140c1804629dc2c180c083bf077c1218e0d154e0f0c565424395520f0c56841df94f2383453b412d8046010c01384d306d604b20c3c187159504b62c397db113e052455640c194e229d40a48a068087063402185870182281409681cf017e15242de85a50349073e5478739152103060118027008616dc3ce829b0182061623e8c0a8183169c0608aaf14e22ab4552870f077d03062d385870a820524756819d0b81010e0c6858700860304096ca05155e2a0c1c88c75017d030601180430b4e009c2c385410182449405f854918ea0bfc18d8a54818328142db8a910182226454340438536009c2c380230b6e03040218aaf14e22a941c8890e80870a6c011868b0702010a060c38109a6177c4008c0b270e523432c86b11261010e01384d30046028433680bb04ba096c092823501fa003403a86af1b25009e02180230182009c0c68cb7025a2a8c5428ab906ee227c1c38ab512422a52060c18d0046010c2c380c1030a28145428aa3157202fc1c481cf2fb506160608043154629cc1e18ab88183010c0138023078a29cc2ce8ab3077a153c0608a84827b2ab46348a9e8087009c01180430466161c0c68cb7126603a409e8a831b2e21c443e91970f6a26d45408c6312420ab45458185150d04f67de836d0046009c0218cb7025a08cc49980e9031a154c2c38aad062e169c6cb89b910e20e1c8cb8a9f18c624841568ad1030a1a4a096c3810d161e3439e82b28087063402140c1825a04f2021c553004e008c02180c1017e090c09e88fd10fa1ed443a87b110e645442d285530046011c0de8307065a06945498a470e2e56820d2c38915ed04f63458b1b0f1a25c4303813d06ba07b43538b7e8183009c2a980c1008606945568fbd150506962a981a5140a2a04547838d06220f2a0d2c5870292365a060c02307021a2c3c683c512e215842ce84a90176161c25a85c310e64544bc691ae8087009c0118043017e090c096832111fa21cc43e9151037a1ed4023c587155a0d9c890978d05a604ec05d804714a5010e013839b004603fc02180c10d1a036426682b5181656348ed8c01013e0c9c1b984650f161e1c643925a818303045568a830272227c7068aa88183030425d85d5150e0ddc56140c186ce154c2c385c310e621dc43e9151226e20ec3da9121031200cc0a48a0511ee2a1c547818307120b4c060875129ce44f454483a708ea11b470687431516077c2d284dd2651052643e87b510e644dc8aa81a52fb9010e1c0868b0f1a0f144b886830e7a47f42b084a919aa100c090980c804f063401380431576161c0a44043804e008c0218d3315762a8c7f08a948087063401380431575052655187391571010e2db81490f3a009c01182e30d1a036426682b50086118c8ed4149804e2aec0138b610b52008c34583810b0e16dc1718d1b01b2133415a93532b1a34b434a81490eea4d0411a898706e6194407e8c870fde24c4142972723de12ac34c8307281e10e41b38d9885c72a8c53988991561047e548843d0b4a02fa013c18d0046009c11985b7023e036426682ad1a5a027c67983730f3a351cc0e411f8046009c2d385870b7621cc8a8883d023e161c01185a70b760f1c43982e307932b64ac78a9085c7161c2d385bb078e161c2d385bb10e244cc4398023096a0b8c556958f15050b8e62a972f0e722b443868a8f1a8a0b8a1e3c87d0f6a21cc89b915515b25a94556411f8b0e1a2c4798d3301762d94bc6811f29aa2f041e3948f179a11dc5ea43c7974e11dc5d24043899a1a341e34027804e0f240c6804288bf0cac0de40438b4e154c021843d955e2b642a08af68793063401380230b4e161c2a985bf10fa1ed40218aaf1522566c3038a548087161c22f8a04804f008c2db80430d1a036426682b5031a476c231802719790f1e1e49820804f008c14d80431816036426683730d1a0ad48ed846501fa01d4231809f070220040138651078d10e65ae94d91b32503a1e3c553199d010e0c685870086169c2a985bf10e221f489987b50872)))) (q (q (ReplayFast.packedGroup 6 0x159e0028ba88abf00145df455d800a2faa2abc0051591154e0028bba8a9f00145e84549800a2dc2292c00517f513ee0028bfc89bb001456744d1800a2fba264c005158113060028a9c897f00144ec44bb800a2f6225cc005179112d60028b36896300145cc44ab800a2e6a254c005171912360028b9e88fb00145d04477800a299a236c0051691117e0028af2887b00145704439800a29421eac00515f90f2e0028b048793001459243c7800a2c9a1e2c005162d0f0e0028b6e878300145b343bf800a2b521dec00517b50e360028ad686ef00145f9436b800a300a1b1c00516f10d760028b5486ab08140ff8f86868740047dd81f721290cde034952c866b173c22e43158e0a1b8a17fc6872d9d044e05681132d210b9e3c991fc85c714e4971853a85a71c84ae1427f8482325c13f42b58eb61d7400d42b38186031456e42b1835e0df48a6880b26490ab61a0933e85170df419696991ac6356c328829105b90a167e09589229909a6106809884cb0014a978eac84930014038824311e22b52106c005041a09240c78ad4849323c4002818f1519090e0028a8c841b00140c78070811b0234556414d829a2a243758a8e829b1bb40a641dfa0261cfc82f41cf839e123484e90950e7e44620e7c6e510de42748838745212d06fe2da839d0e3209ec11d87688377201c42081bb1f9a109c85b41bb88665e4a0d9c0050e0a08320d2cdaf2012041c712419d820a3a420b3d00b201a401421481668307001427d4167800a402c80690051dd6208c27a9190823f00144b48b8d06322c12086c005156d03c60788b210dda2bc2078c6eb0dde2bd2073d4c3003502fe05f900d0e8a410205fc7430e82402a04cc0051555023655288ad14b902162c59182804f001453388ad15810096b5881db064e4914120402383b659d200ec005021900661868264802b103404640078e22287a002c007000a005407382b123cd001e00280e7004603c400c821d000e152404c4007800e2a3a00cc01901e2009c05f8085004a0dd42c38739000e25942a4871109721ebc4be8675003902fe0138587000e021405f8b81171d02fe2c380f1017e454443997da817f039c01188f30176009c2c380f103120ccc63a4085804e161c0788007193e2832013c007004e2a42003c0f10a92001405f808501e2310c43891330046001c01391e702ce0266073876506f224746214085810a039c05f802301e20de42c3836d188621cc8a8916916ca02ec8bf809913b6255c3468ac28133039c8bf8027147a1a347c14085823e16a42ff80f1113e047c04c80bf0306255c0788c4310ee20ec439915110e244cc2c3802301ce2f2c43482490d322f14b5884c1010a2c1a0c1c0f12fc2227c511411f813202fc08f80f1188621f43da887322a2008c00380e70b6e009c3ce80f10b0e0db444f8bdd1f060c5cacd824916522f9c668832707f241ea08fc0f11886009c51289bb147902fe07380230b0e03c40c18c428133039c013811f0b0e02640ce85a90b7e21c4439887d226645443da836d01e22d94b2d926d01762d0c01187af2ca219ac46e917f174d026608f8587033a16a42df887322a2596c1b680e7004606cc0d2838b0132503c05f83150d325ac459041b381ce008c2c385a90b7e21cc1bc91691595069608f8587033a16a42df887322a2596c89b915517a5067608f802701e206741348c43229e26ec5ff419d81ce009c01180f106f209a4621891d17fd047e08f85a901ce008c2c385bf030721cc8a88b65017623ca08fc183004e09a456640f1804600143b240e7800a039c0788a7d140a008c44f876481e3008c07389c9004e29fc50287652fc229c44a297e912ae03c2073c0e7023e0e442c2802318ea1d9208fc0e7004e008c3b285850ebe152444f97db023e2a4422f887281cf008c07383910339039e3b285a5004e277456c858701ce2b14bf48aaf0a92150448540e78b0e169401384bf2b7a1704557887110e625148a8883d01ce2b320cecdf70ec9061ebf48192827b04f44ea418581b6276a013c005004e479a0c1c7650045036e0768a7c804f060c06d80050f2a009c0114183802a0cac71e40db800a1e540118007021e1524825402781b6009a0a4c0c5167504f60768a7682733aec75b851d1d6104b6249926e804f001c01340f196962db206dc379126d03561b1962c818325540d3833905cd011e1a18be480871c4438b8bac804f0e5c3cc837b127a1a2c4b885610e7a2fe2002c18d0046010c0608027150632dc0118043004e001455680c115060df42db879d155e011c54993c722d222da023c32119da1d22002c023008603040138a8303760014a3a8aaf15264f1c45d88572f22251c55340278182008c021836701aa009c078818306fa0a2c02380db136a20648b49725033a04f206dca99153e036c54b40f1804e030401180430b0e073c1be812d008f0df411983210e92022c67c8e12804f03040118043046634b4013867f037617943a78a80804f03040118043004e161c69991dd11e6011c1e040d58182008c021802701e204e406a8cb7151e2a0467589b523e2179206ac1390046161c3d58e0d01aa2a2c54797db10e6454489b94df224244f49a094f28273008c2c381cf06fa0354096c12d136a2a8439c8a9e825b205c40c913322d20f249e38a9e81ab03540ac83211aa6) (q (ReplayFast.packedGroup 6 0x1e4c2d9912c867319c49d780cd2779092e99d83390495154e086897f03a111e60bb851083a32aec063c30f08f2031c1c585932252297a063c0c71572074454a83692b8d07461b4830f0aa60e2c08683a10aba0df414681d1102e20648999151226e501467b92ed29ce44f408480bb027619ac372881b059a12e49c28cba8abb157454243b5863e0ed22aec38b1d5a11e60638ab8861f154c4e840c7821a1e5ca03855d0b32154c187837f10d6462c33589d107162ac452f8ab308c212cc06395d50b1211e2187c10d280e15742a9830f150a0e2c18b8ce51561157608687970876132c0f6855307420424bf08a848aa7063c08644f98aa6446c27c911e8aa7154c39a87412229154e88e8737221113e639d9112897356a455843d58b561f721e1c5631fb50e5e2d888f886df2cc44fb41c5838a35644e9436d818a030c5a243158d3a543a187c6e316810b869c297d0856328bc374828085170fd491881d4850f0fc4c1283ee850328645108a231a76283213fd13b0c320224281846307e1008e1cc802283ab270413f406987920c642464019831a01a4158801880d30754143818d055212fc145806883ab0a1c19282a90f320752012c2e1004a0aa40c6828100310b86143818d097e0aa4034c79904860efc264965f134900961bc823305c244440348b0f00490b860c6801885631e5414342a9831a0a6600e84be8527161c9f4838c850f0a1c14982990552161a14cc0ff06f224dc00c429381fe0de449b8019072e0de449b82632cf257cc26080ff04c603e41cb96791d0e10e2143c18d097d006625f801d04860e3426080d5071e0db48aa8ead114a0264389838f0ea60c341439133101a0064407877b05c2161c117945884e30dec49b421dacb645ac1b741ed8f2e250203ac0752629061e0b0871f052a49c418a40d5877e1d340c382b1003a0cbc1c0868b01aa1e644a2821d04e207b4117834d077605dc149836d04850a4e14984390982073476f84b9039a328466f87dd278a090a149c5710aba0a4a06ac74d003a0354126c36d06ce12a206ac74d030e0ac400e824d061e117c1ea83c50796035466f424d830e1d341df82b1003a0c3c07f832f0d16093412d88f30aa64d049ce8331201e401423a83c2849b0c3c34583811a625a9c126892f04b207ac11a969106623012126c30f0d160e049a08049049a4d7c0e396fb0e62176c2eb878d02a61cac1988eeb202a401480984f90531154e1988e24865f46e423b801d08da03fc071879906f65b6421c8c1904850ac63a683bf2fd246e214cc2b10aa5061e3a680ff077e061c14c40ed81da161a14cc74d077e007407f81930f320dec197829912520eec1a6874f128a1a2c12e89711a621cf49c391a90d62340cabf474f81fe064c19780e308da03fc07c8e011c4a03b43a7446d81fe11b23a7c571061a0a4a14ec4c7014a0a723a6c749077d1d2e119811b0242260415682788e9301c425f473980e2064a2c1c0b706bd11b6062858308d91a9e47397508d2b1bac2a2874a8d273f1c97043058d261a5418286a71bbd1c862ed8ca68e2b0c6421c470f8b3201c237ec9671b42582a37dc6e124d11bd61e4843d26ce0f12379d57707911bbe1cc887e8b07030c0668582852f08fc06182968dc708fc0618a268d5f18dca3745bd9d9e5dd21f3c25f18410f0631592cc8293030c0a4425f9b52013cbf841b9ac7e06e412f43bd8ca20f9a1b1c36307820e441de436387160e241b1456986ca26422b3c4f50b79157665985488a9f12a42b38cb30a9d12e625881410ab906ce3ce81b2878712e41e195510ad11a3eb4891388cfb1a3c33e46ad808a49ea354d1e507de01140be40d5a2a60352100c2011b063a340fc8e84840308046be81fb1af5080610382008d4f1a5420c8dee8d432c34795469b9f225ed4b6e8da28d2b1a4c182842f082e3782182c433086227c203cc079060a20b49f5469390265c7421a841f21991a4628e851f1eed1a0e7ee81fb068517969c682cd0c2a17920a8c37d0372054233fd069210211c471f46758b460262336c32125050d661ac8c8e8c0f507c1f7913b1e5d17fe17894448bf3166468244fb8a5e34dc2be4395aa8a4692195cb0715da4eb4580427b89961b42034c19100d20cbc195817b04f60e5421c427b80d20c94997827a872b303427d800d18e509ee0c6835903020e5413d85ef80e603d2034c18d22f20d641a3839500e601a4b25879b04f61ae492d8fc9087113ee606966729b630221abc35701160b12158c71309f50a2e0c684bf2fd2241c1df80bb17160074121428186465fa40eac587048638f41c681d5077d033e15881af051617e406782812429066e0c9831b0bde0ca421c40818102066a2f7c3170485157e2c89367019a12ec2af83872f8d17b630786150da1179602783f48bbf0c4c2b345d586d25062049c093013e07ba2e1c18d01320d9c03883bf0b264bb43f388b1041a1d8437283cf0dd652542ab45c181b21a3426684988b7f113c02283f287b709141ed45b7884e16da2dec429104645f42aa4005800a5562038c00500e116ee002954e8b6f00146a7430f800a0c3a2d4c00523bd169e00297028b4b00145c145a3800a54ba2cec0052ac5161e0028a7a8b0b00145bb4583800a28ca2aac0050aa9130e00284c28b0300145fb4571800a2d7a2b4c0051769) (ReplayFast.packedGroup 6 0x2ce322861d0172007c25f873500a248fc8d6843f0ba2015c05940b98172007c25f87350c3a014491f808b272e0094048820f0c8a28ac03d88c108c652948d084e9252214b46a6817d24e6073a05cc01f097e1cd430e8051247e4e5c8d6843f0ba2015c322807b07ea02cca5280b589c24682059c7930d61015e012801f011601448d6843f012218743228a2b03b602cc05a80570cbe02e425f923f0e6a1ad42e840b98c3a01441fa812519ae095421b814f0d2e33bc0ee40578c3a014404591ad087e007c01280b3016a0fd4048820f0c8a28ac02b812519ae09543ff80b9087e1914515812507ea076c0ee94ae817310fc09293970906039434f83410172494c28182c8817314cca574057811601448d6843f003e009405980b500ae09540714057803e12fc39a861d00a248fc04591ad087e174401280b3016a0fd404881db0c8a04dc11c80b90cc2006c12880572461094611c9499073a4f3425f879701f904de00f84bf0e6a1874028923f01164e5c8d6843f004a02cc05a83f500f6004c27280f7a8da15f205ac645145601ec249847f091e04943e584bf01ee004a059c0b50116187402888c1272e46b4048820f003e02cc13a826f087e1914515807b026e0af40be825104a614b48d04251897e01c40c686d10d561e7209bc27504de02440ed8025003e022c028939700f618740e4825106be04dc12984bf01925aac4624253a72e48fc39a818f09224be42be40b58c3a01444609397235a0244107801f004a076c059827504de10fc3228a2b024a12fc91f87350ba206444bf879704a602d4205828b01f9094e0be82bd01fb273c4e589db23ba3ab205ac051235a0f7430e88c1003e0094059827504de10fc3228a2b00f6049493784bf002634bc462840b2d5613ac15f8704816710fc365402580a246b421f88c1016609dc3658645257600949c6848f012202cc1368273003e022c0289397041e18743228a2b0a0203f42b580b5051e07241299284851f0a3c15e945281fb123c23f808b0afa139c3409255057a05f207bd1a10e6a451a059c08b00a24e5c8d6859f004a4e3407b861d1182141407e8c8701661a34048808b00a24e5c8d6938d08fe4a448ce843f041e1914460925505ea4db41cd86670c8a15c495587350f39199e56f867c8b3f191495d40f78116187402888c1272e46b4012938d0a0a03f421f864525764674322807b01ee0c3e4f0958d093614ec23192bc81fb467421f864500f6165c247859f25763ce4392871f05e6006c07e86670da20c3c3ce40fd808203f2282d19d0c8a01ec8eb45018a5a14cc6694025804a1404282808b00a2007c39e8147016b4e5c03d80131aa602d425f87350af91cf603d808b00a24e5c28280250a12024410788c101fa191403d91a1016a1c2694881ce804b02441078645145605f40458051272e1914282807b004a1d6c3a740258122083c02891ad0c8a01ec012919d1aa6056c8d0450580a246b400f8091041e191403d85950a0a12fc3848d532342056c4c247098122083c32291ad0a0a007c2ca84bf233a00964c281612575007e0458051235a10fc048820f0c3a191451580ff0e7a39ec00f83f5004a1c22178c25305e100969cb864500f61d6c3ae817d0a0a068405a91a124a6222439a802503251d760b4874f0b2a00640c9474f8a1e4e3c3a7475b89c24aea384c01f0c3a01441fa808b272e191451591ad087e1cf473d80ff00f6495400e87350e121d3e8df85028e1334a495d401f8116187402893970c8a28ac8d6843f0e7a39ec07f807b003e495400e923f0e6a1c248df857c8e13022c02891ad087e18743228a2b0e7a007c92a801d247e1cd473d85730e12451c95d470980a24e5c3228a2b235a10fc39e8e7b00f6004c059801f24aa024410780ff0e120af413980f88e1339ec0be852d2575007e0458051272e46b41ee8645145610fc048820f0e7a39ec0d7875b003e02cc05a81530e121a344f04709887e39ec07f864500f61d3c384853302f91c26669857d0e12165c1bc81928eb71914515843f1cf603fc03d80f48e9f10fc95d8e7a8e7b03fc028807b0e7a02b43d280128e7b024410780510c8a28ac8d6843f033a0ebc46087471d3236e408290348e6b191403d9058833b40240ce8dae852f0a5c5a644b5ac7a12d46c08e028e631384954857c88bb32e4a3d41bb83761174063471588e65652389c07105311c3e387859905311b8e95b92bb04f10fe61fc80c68d3b16bc3bc45ab8b561012345c6b9262a0c12342c6bf243115c63428571032916ae98a9613234115c615a96d08aa71964ab544b99422065225ac105020635ba22fc37f0f2e56aa22dc0c712b6470c4d9430588b60c1406344578cfe38dc2378e3887a3115c3b380c685cb0b9406343b587a2031a1d9c0b5172d0c3e1d983b706bd030e00e80190e2a12d4061879906e201a418781a704850c3e2c9845f0542510c8aa41898b36164c1ba9151226e341c0c494e70ae62c8a086c5b109c2238490f877e818f043406341d18b6230b2086c1910219031e551810d03a2234c18784b9152a154c55895a90fc645443f3883f103222c406395bd16d24554acd8b5715ca0ed4a7d8b2a818f0434a0395a90fc61f1c0628553018e15c4b048b6a8ae304342d9839b0f1e26b4c13878889730d9c1c38311074620648a884b88abb))) (q (ReplayFast.packedGroup 6 0x1acc2ab40b380023e3c059926280033e4c000841e816700042058f8e80033e4c340800103ea02cc28f82151e4d02ce1fb807f0d4202cc3a78304816700040fa8681016608568d58f7b03fa1932059c6a10d020fdc0598f9b0322063c08485b106b64fec68f40b39f2602cc3a28f8a8167199c7c6844b0d4201741fb8f9302ee3b640c884f7031e042425e85c710ba1a9c1e14001842a00040bb8f8a800300047cd87451f2500063338f8d042a3e4c17c8f270a3e1a84340805d07ee01fc6498c910c321b5c05992b90a12112c31a8f8b031e347c3838f91110a1a444d6837f1ef60004b3e8ec7020a3a0a10acf9305f23c9c28f86a10e9e085217cc6e302d2085602e8f931db200b400a821505f23e6c3a2864c842b3b640168f910d020fdc03f8f931e4e05f44188f7b094608549438e8285f31a0403f91ff0cce3e3404483f7060a1ee407d805d05f256d428b86910d4119360b88f8a85f30b4417c864c8d231ee49048f9f0d22145c3c992f48dc7199c7c6844b0dc61d3e2e78f9e8e7b0f0c2e346e39f263e5437187471f151b8e7c986a10a3e05c479346a18d02199c7c6805d00fe3e4c3508f8b0dc6112c39ac7471f291b8e7cf83f71f260c143078691106a218425e874509de197c7cd46a19f3e01743338f8d0d021a847cd8f930dc613dc389c1771db11b8e7c984bd0e8221747ca86a7a4121a461fe86290d211a867c986190cbe13bc25e885d24120ff431286291f2a1a4635c8f988cbf1b5c32f91948d0301741fb8f931f3a1474946883510721cfc39b8f9f10c21f047c58f9b097a13bc3408691119e2e72348c0ff00e252fc382802d05763b62340cf9d1f26147439f8f8b1f3e0fdc467818f1739199e1fb807f079e116421d84548cbf1c4c383464da4fa3dea325c88d081917ce8d682228aaf12947cc443b8d8a3e7a1d4c79d118d085610a821706090d6e26781ec8497064425f41d18206041c6bd41c384da37220d3c13d0c9a2a9a09ec64b13aa069c55e813d2dc22b3209ec64b13aa155c0d38abd2b521f8c3e381c31596501c0e2813c834f155c0e18acb280e298c3cb843b03a22a24563831706b6069a0e1c5570ebe092c0e18abc8497192c4ea95a90fc61f1c062875f0aae0ea4566813d92fe582453b40c184962af432589d50be62b34259855712fe04f40608865159517ce060864d07522a9a125c5570182193455381c38752069e4698acc818319345538a4d0c9627542ab94070f2e298c18d80c1157a10ec2658a89038607440d38ac71f220d6c25785f315990306526864d154e0c6c2ab940714c61e5c2cc824b018219ac8c68a888c9b06442ab43a99596164c1b4838b0c96275489494c90752344c5318817103219ac899915119ee02ec9f48a7726aa0532325c18f0aad188686784112161044626484770222161a1c4c3891af1177e1cd828d0d4d06260c488188b3b16741e5859d0bbd17e615691a283170dd42c784611352213c3f383cf031604ec98845f38f1e16cc4c745f18dca5fc407845bf818a2a922dbc18102fe21222cfc045050d162e2b18f392772171a2c0c595293515567298e5b0a3e38422a8ce590a42383a2a5c04502f20fba299c5330a9642cc20890f08a97105c20790ba8a674374854826d21a105e62ca81788a47430413691048a0b045cb9084170a9909ce2d8827327f513ae80f902908224102262d01d083a4062261c45f086a1602206c40d0c9912f620685548857103426143d9881a0f621ebc40d07ad0ff620683fc818f10ac063442d885a031a214c429018d12de25e80c6895f12dc063448f895e031a22fc551018d109e21380c6884b109406343d387a6031a218c431018d10d62a580c688431084063441f883e031a20ec41d018d106e20d80c6883310640634417882e031a20ac415018d104e20980c688231044063440f881e031a219c435018d10be21980c6884710bc06340c98c96031a05ac0c90169015e2a28056852f280c14b43d5a3761b8a1adc3652e0d06e61be81b886b30d6c1ac40cf864e033a0dfc6ab037d0e569c88394878300c42db40a3814657921afd4610d4109ae2bd826a80c301841e043578e1e17ca199c45f0e250bd61a4835685e3183c2df42d58bf21c4a169c5b505a50af62c98d06856f0ad465f428f856a17c2145c793189109de96f97e3037509d630786da84e716542d88c4b09c25fc4320850d237a003413f426d8846031a129c5932991094693884e125b9083e8c58d9b0ed907765ce810928a2043a09bc4e123de49c40ad82b6825b188428f851d1e8903263488f670a46441a05ccf3d0c42148481740b59eb6435c29090e48167116418284c5195902462bd94c280af22cc16a86eb0b160ccc42a88ab0ec100963a8859307aa33da00fc0510c3a01ec32291ad145610fc0128057233a007c09280b307ea02440ac80c88123015c8ce92550c3a014405983f50c8a007c048807b23ae10da059c08b00a24e5c8d6843f004a1914515801f024a01ec46080d901ae124c92a86cb016613a48d040b389224e94b9b401f8c8a187402888c1272e022c8d6843f003e02cc365807b004a12fc91f873500ae467405c83f5016a198400d91a108d2352c38f80b70dee51e417881c8816b02d42be40b9a47e468405c801b08c6451c009823d025a010205ccd4b0e3e1b64a3c84651f95) (q (ReplayFast.packedGroup 6 0x85618285cf042a112c20f84212211113e6f6841521a9112e6f190e70866437a21ed721083e15321e4cdb7082a40721e2c41f082236c2197c4eb098a104c214902686330d049524183804e135a034c18301aa12fc00c8325003a038c2368e25035201a20c1c4bf004e1d7c00c801d01c611b47148183003212fc23680e3078a38d418c967e830712cc25840278792133c00c84d3004e12fc263832f0792133c00c84d3097e131c013829908da038c21e8e310b52149c0c1443d899e134c14c8027276e060e0c18000804f134c267802703250c8e32e87a2804f009c191843d0cb2134c26784bf098e038c2368e2d1c4a1d1c7154027887a131c26784d301aa009c25f443d899e00641e440e785ba039a1e4c4d3099e064a1e2c43d079222b41e244459b82041481e443f8a065cf221dc59515d25fc2179c2f31d6d0a26144890d0a4214747ab43c185423c3a1d9c09d012e314217cd1ab0a850bce758851f1cf90aee729841d1cb90abe6ed84111bc509c66fd84291bb5098668e83412345085e10b82611d72105c75a42618846107475842179d6e3acc20c8ebe842b37cc6fd841d1bc507f60fe8e4b082639520fec41d0852391a0d5ce491cba10a472d41a98f3209c2085c47d0dda0daa059c23904660372030c59509c24fec1d9857c80bb584405386ad007e5674085402b805610c41368db0805736d4063901a802b0054015405b80b636d420f902480b7105c2188db2805f370c218903e805b39ec09284be805705ec0158431083e4784812402b9b66105c01540158c6e005494492e1005a10c406384f1203500b66d8826d005700b46da4015800207d41108217002a36740158db104da36d4110802d8d8a370a015c02b1b6a4dac6bf84a51b7a1ae46e1402ba6fe4d9435d86c11ada35fc6de8dbb035222f40304015842e07d4218802b002a1b147e2401583ea085c01580c708620054362901a802b00040178637032e183c35c86c50d7e40e481b862b0cba180c00a804b07e211ac9b58e9500c21fd444787eb0f4619cc0d586d30ebe1b9c14d8703207500560008e29002a497c74a402b818e10c40009023207e3f3c9bf93650d761b0471a8e9f002b00ac3dd87b90fd603ec0d4806120a500067c982151b1e10ec00082151b1e3e4c02c805b00ba3c9c7bd8f8f002a3e2c3e88f950e760f0200ac2151b1e016c7bd805d1f1e191402c8f271f261d1439f8f9b1e863e72000c2151b1e00b47ca8001089e3e32000c3cf04c200547cf802d1f2a02cc10a8d8f00020aec7c78b9d088a07f4a3c8f390d7e1252130c2611f3e00b47ca82151b1e00047c78441088a3e347c882af08020aec25f8107020a38549178e82857700b47ca82151b1e00047c784411f1a00c41308f93002a3e7439b8f9b0e7e3e2c05980ff00e252fc3de8861097a1a0427792591db10abe05984d108de1afc7cb42619f2600547ce8f9f005a3e5405982151b1e098427784bd10ba218c90487c1251a3e3c2208f8d006207f4a5f8c4b01fe2e72130c02d1f2a3e4c00a8f9d0e6e3e6c306873f1f160be47c784411f1a07f40bb8f271f263e7439b8f9b1f3e02cc6488ed90d0217342e4818f10be2e743e69479256a1b6429f41fd9f2600547ce873f0c99005610a8d8f089607f40168f95016608546c78f93088211147c68031104e00547cd87bd0c1a218425e84ef1a3e0aec32f41fd805a3e5431a82151b1e3e4c6498c9103ea0abc7c5874503fa3e6c7cf8f7b0c1a1b5c00d8623088214549b1826105ee0bcc64b87970ee64b2c1ea8d9105821602157c2151b1e112c0168f95016608546c78f9308823e341578f9b24fe13cc415886109790abe0168f95088a110413082af1a3e0aee4d6835b25e90abe30686351d12165497a949b06b60aec6c84261805a3e5431a86d70c1a006c10a8d8f08823e3401880b31f26197c27784bd10be218c8c487c107b252fc30080ff1f2e0a6433b8d90805b08547c986490e8e1cec7c58f9d0c460abc7c987471f16188c059802d087e3e342b38712805b3e4c3a08f9b0e763e743a38f8b0c46098479386410dae192405982151b1e06ec31786191db200b409480150f721ef43ea886102ae12f416884ef2cfa1c044d6865e8c4708542258d8e890b08546c78f9319263244218841f018e3e447c78f8d090a11ec94888a0887710cc7ca843108750abe0fa82ae889f1104225c0011f1d0f062058f9c85f308540008d8e842b085417c844f1f2a112c7c942f9842a3e4c17c84490c450be67c782150cce114c17c86291f321ae47cf42f9842a199c7c78f8d07823e447c9816f1e4e1e9c41a886105f21a0627a84bc87830f0410a8f930d023e3c22487348d034c9c7c946679f260854228862388963e5210acf93042a3e3c20e8f95082e10ee21d8f908aaf16c48e64215a5c23e4c31b86411f2a1cec7ce40b3842a02ca225c747078305ec7c542159f2610d410a8449264e3e3a10acf93042a3e74982873f0c9a3c9a10acf93086a02cc6c780011f1e110410a8f8c81673e4c21a8f950e7602cc7ce42afa30e502a059cf9301663c9c28f8f8f0c823e5428b87411f3e1d1c7cd930f1f1647049678f9905a20c847bd862302f60abc031940b1f2e075c2fb80fb110e103217cc1751db102ce0b780b31b1d08567c980c7088a3e4431a851725763a0c08283c11f2e) (ReplayFast.packedGroup 6 0xbdc38f872701b216c4190812702564a2c15b823d09c214ac1de970f05c208de0ba82e481b31e5c06c41f38e2227d20f5c9eb076a27b20c1c25b138d046624d89e1093251e423181190b8d048e1c38b32824300540c1982701c6009c34984a71c5d046e51a80cd140103662cc88a8802b135403884cd002a12b42648591077e0ce423b4083846e0f1c37483ca80d3167403884770abe132200ac027099a0484034825b2386048c00a91ad04d20b9401386390c22196a034c123023611e40138015235a09a426a84cd0d6e1b0c343867b03d601a4a13808306be57cc2b5856106820d340f989c301b1097684c9071082641ea00ac1230e9613542c384d50032026426a8019002a02440f5401589aa097400c8269099a009c0f5831f00d21304aa8973128160054bb0431f86624154b78425d84d2135421c423788b646b44b341eb89aa00641348071099a048408d8123046e150c12e8099087207ac3ce801906c6009c1d4960b1a0223b42c297310a4d07ae21c8c5b06fa009c8d681eb06420a34279831f169e116a18fc0270d8a0b920f5cc5b004e07ac9df800d07e20b9212ec121046e048c08d84cd004e097206cc59d01b109763a591ad004e17e413086c1072908de091812109aa09a435b86bd0d760c7c1be8c5b26aa0974b5d823708722e4c4b3431f804e133409086b704b6470c13484bb235a451431e874b001a4bc435841b3823e06ca134c4d5063e048435b95c9003209a21cad1c305c90c7e23c831f09aa01c401385490f3a048c210847909aa133401383b90729036683d80d920e1152626a806908f20ee60908269065a053c2ac431f89aa009c8d683b902460c7c115936504fa231c2c3431f88f20c1c0918027235a135426684c90a8654940d7831f0d82096c06a80bb0b1e19d4be380988a8711e426a826888f3135400c43b98246009c8d686c52a4a08ac11383b9099a470c5fa86c309aa01c409085430806178c38184d500e21e7423c80688a870ab45fa822b2a4a01c43ce80690b6a13843c5876915fe0aaa1dcc027235a13542ee858702360ee4463452586ce229a0f1c19503c6262a255c5ad071644bca16448d8ebe16a4abb426587f2435a034c4ab04ca009c18e84bf091a1d7c3ca82990b521c14254903b122e1aac51685610ada1b34367866b0cb24a5403480bb020e125c9508dbe84cb0c7425f848d0ebe0994261c01d0b522572255c31d0325099613284c28147196405192b706090c7629284ab063a0242255c18d095514960c680910a4901d603a86af257512ae255848c8a4b08342a744bb8d76048c172448d81aa15242a182650b02149408784bb09b60c742a285a912be12322c0c1a9012115262a18071031a12ea2a1c0d50a7f0e84048426584ca035466180908a4f5c8c2a4426584ca0244255c099095616ec2d1964c84cb19bc13244ab8dd6069a132c75f04ca16d448b87050b520634254c4bf01f203b474d4265812212a4132854e8953169425484ab0b465c8a290c6831f5514769b18ae689e7470cbe8412d9c4a40240818e90817304b405c44f18b2e4b62236c46d0c4209b420b90a688db43b485c840f21b108d6278846d046a107485344f1a172440420990d889df091453044eb89d64192267c4cf216513ae6e380c720f9113e22790b4882b408c818841120950abe6ff80c7219104f6157841481b7036c91197230279134e16b8f70855f0abc20f80c7215510566f98c5d082a437a24ed22f237e1272268c4d1215a374c20f90a089a313440638415219513466ee84111bc90f261e49026899f37a406390f0898f0cb410644c58db6494c258c5d703d2005c8de442f9a7210bc6a444958b9e06ea065c717019511f621a973e88af115c207841b1bb5115e6f1842721550ec60c0801287372b64ad28a9e867f16c428a8f550b8d0ade2c1857c846b11b485f41f98d3611cc70c8e2303f235da065c0c901960c6c3f242318cfe1c5422b41e98bb20fa4234416d82da16540c9416d9d9e05460a890bd21ea109c6f9415182a242d42188dda82a309b40638dec825704ac2ca81610b96165c19086a902a200ae015901d2066109c6db4151825605842c5414382ce412c3a3905082570a645f0816106420634387828d0f3a05448d686570bd60d040a1817d0276053c2e185a10256376c2668431216905460b08d50819f15842b180ce82875f44170859b238504ae3ce90bc81b310546e740cfa46e14da048d1b9097e026406c82d100e200cc1df80cf237212fc04c80d900e208341cd828d0642050c09591d90e460242095c3210736054439181e9167e04aa0a8c39b2ace02449b6414386fa2422048c3b10e3a0a341cd85b9056e1a8c048412b86fa0c8414687590bbe07bc46485ff0bc608d45d7814502a25592067d1b9097e033c8dc8269097d036604c819b013246e425f820d196e03641d5881908ee45449d784c881b3064c04c839b00e20364490820d06421aac266828d03360eac804901110320efc96a84a1068a0f5480340d9813204ac06c84cd240e1a342e08d1b2b1a18742dc820d0642033c421412b813201c41688033877e23c40028587077e11dc0b6823100662062040c43507f2409a019c3750ea2454489b833f25da33dc89e93d3006604ac0a186e7010111b6214841121c1112e4a690868843408c81884151b85))))) (q (q (q (ReplayFast.packedGroup 6 0x40b420b903a805b0c94015c19300e20c743ce402380460584016853d00f20c1435f86b90e4e26240108d4b02b213849fd94e90ac215b4285850f009e183c13a801b01ce261c020812101ae0372011c161005a14f403c83050d7e1ae44c481270042352c1148177046a0ef40118237023e16c42e385cd0ae619a41a281e102661ab4015423783221e640c682990b5212a211ac161005a14f403c83050e4e083c32d422982c200b429e8079060a05f419392fd041f183c01541e98862105c1368dd0818703c43cb811e80f3058401680211a9605ec03c809f0136025406194e90b8e0adc27481e90025082e844841920e907a63cb812d1c8207a41058419220a12bc90e420ba0ea080686e874321ad07a6211841704da03b40edc74521c504b635c86bf00820ef2076d07705e2418a061c079013e12fc0bd802d02c200846a580c301f203b474a8e93082e3a5a061c02303b61ae412082250c3a0cba03cc07903d206340bd8019097e45647c28299025a4ce4061800083d301e40168989023d01e60bd807f02c200b401094e90b8e063c15b819100f2072c03680a70d5a14cc3cb80f11712566c064831b041501e65b180790a6603663cb814c80f34564178893f008a03649a08217014e507c4f097bb00f207a4385818513c64eb44f641e98732480a03cc0c9029a0d0a016c161005a05ec32b402da35a05840168301064a01e4048811e80f305848d6802d06020c84193807903760c94010818f18964d048d68301060e1e4c3cb81e90bae18f41f996f70096458c0fe88531cf627120f4cc4b235a497c8de800d07e6507c2ec86cb0dde1ac203cc161235a00b41808327251200aa016d1ad0e4e14c4295925f237a01e40164165a3ca0fc40f49252805b046c0dd8725024e00b40c78165092234c20b2c725005a063c0dd8e7b2962059419089c5268226620b2d4b102c907f65c4921d01e2150406d820080f314ac39391bd24be14c439291ad00f200b60168121823e063400c97ba823f1ce43ce40798b9a049c01086bf00f20034bb6802a812710c41368dd880f305842878da902ee09d4307981f09220c3a010c1610042049c03c85b10b9e024c625823d27f61c7c39393b9237a003408f87972c9d047e0dd827f0237046c08f8d3d0866305a08fc4310846307a08dc42f1835024e01080790f2e008403c85cf012616c409381610e0a5ca4146832117c2046c0ba92e104d2171c29e834706fa0afc2b984e7232a4b1468f843f0bb211b490b80e3023e456410b8121034e117c63881fd020613bc7c841fd83fa3992090c9d3138e31c4338845f1471047e963924a82371c14190802100f2173c0b0817d25d206ec107891481b301143034093831e01e6010807900e203643828be1012503660388e0d012706343ce407983260a6403c8325072600840b087990126195c8d6817d11c604ec06c409382c2048429e407980420fec38240218042024c192819301260c9c0bd8321004247f403886fb0dc20054367822925563c2418291450bb60a541cc91ad00f1024e08d8021023e01c4382828d2e52058400a82351a8a0c040238093235a0b8422b844e846b197c68f86130da1047e0c9829903521c1208dc02102c2046c8d6853d27f61c7c3938561023e0484454837b0325047e0b093fb0ac214f4393871f09c2063408f814f0dfe10dc336850d003630cc00a8f08823f01c4926964f04ba0b9404f811e823700840b08b6306021c7c393811b27f6158445491fd02420054114828d086e49245ba92aa8453593c0db86d0824305849fd85610e3e138414c924d2c9e08dc286411b82c20c04393871f303e2d8c010865702fa04ec0a7850701b21d5c135929081b31b94b2796c304523634379402182c216c408d80210b2a238493893fb0e3e1c9c8d691bd002e0034086817d029e2d8c06c87030bb2607c0939291099611a2086c4e10b620584938859506420aac0bb810d02f1008608d816102420c841939387291a49a4010853d01120b92010c7050b3252349c385b1235a008429d88ef09ce32248c54021a37a005c2cc87570b6200841a382352521048608d85b102c205f4974812105ca06ec8d685cb06021c9c8de80172e160b04afd834f06a24a4413591950bb208d690c84688243048410786c10e79083e8d681310c6e0c04b85871f058e347a090c5b1024246b409883012e16463c68f41218c1a14f429c871f1a3e158c107411b8b6205842c585d102f6195c29e94e90e3e046c0908e8f0d82083a090c11b02c205ec32b853d0e4e1c7ca74858b024219f41078619065d048608d816102f6195ca74818f0d52501c07181c50241046e0b085b102f6195c29c85770aea15cc29e87270e3e53a40c8818f0b1617440ba91fd232a347c21f87050bb2184c1469565046a132c1be8dfd258e456408d80e304ba0484159831b029104860fe8e728237274c4e386711d96046c09042c786fe036215bc321031e05d469282cb068260a42f5426986420a3411e81610cda4c940c785cf30520c040f6970e847b16c41908161029e4fec32b866c83c31c9c38f8321051a05840f08e33069e0d4411e8269029e09ca134c0d92e1e0b840ba85cf005508f619094fc83c31c7c39380d906420a340b081e1004e5a1c32c80a5029e0cd4182801f2e7a0b1a0f0d34f051a356c0f080130302) (q (ReplayFast.packedGroup 6 0x17541d286e50cd620645a9913708ee13048aa8243029e14a426e84350195034621c8019097e005418e829d013e053c2948cd101a21bdc18286bf29960ef2068c32d003212fc18e814f01a20b3c6d29411026a004a088c3a101221aac1ce8019097e005418e921b19b61b3c1068439098e18d4397814f0dae572c6d282b8806700c41c6400580620e340188059000a044400c8749062200ca002c019097e005418e803100b214fc2dd800506d206241d140d58032092425f4059874200643a4836b01220352018c3a100321d243bb879d097e005401886d10cd604cc00e838b011e539c0cd9165052500c601883a10eee0074168813306d200643a484dd2fc25c1ca188243060e066c45b81bd006500c61d0877700321d243ce801d035206cc20384412046006425f8dc30062145c16881611e8e0164a5f87b90faa253c2e141b3803212fc00a83a10e921ddc3ce903f003a04cc81881610a7a1c34bc08817094244cc34e41a987421ddc010801c833f06ec99e940a80b7016c6db841b204d064e6da90330866016cbf1903482db1a6407484a504fa3d5c8d590d282cb4d0446c81ba82bb089c8ce8304827b003497f413380321d3200ec09901aa0dd41c695c70981006600c801d026611dcb2b8242826703541df81a92371006600c91b8820b3a6c082903a8257166460a412189d2171a06cc02708a614ac2e685b10afa022c06c40938f2e0644173809302c20c0429e93631a8a047e38281ce81af16c401081610ca6196465c86bf0d72035c29e9479060214ec9b184e7192e3bc206bc6b90d7e00840b08cb90cb2194c3cb871f1a3e006c02080d70b8e15cc2748669298621241a9834d068a08ec0be892d2e16057206bc6bf0d7201040138659031e1e5c2008441080e03d40be85cd028a171446c868f04b639ec4e3921d134102860b08021004e1e5c06b91b70322024c05086ca81b31734013879708a60cd430f929102ea0bd438240a1831e058401080d906021c9c38f819505ba038c05040d9813a1ab424a40a182c20c04962871f0e4e0b740ca944712964c5c05040d782c20c04393871f16c6607c1738021004e036406b828d0bd655941a886b10cca17340ba9291060903662d884e10b2a529435840d782c20c04c0f870501b20b9c0108191004e488406b40d98e4e0b9c2d8852b0d621734a5240d782c200843ce809301b20c04393981f01ae16c4a7485c70ac615cc2ba84e9026605f442480e7021b3074078802e81cf194c35f86b900820a3a06cc5b126c61474a74853d0ac615cc2ba95f1026605f206bc0930042058406b804d809a321206bd34102c20084013845d2802599c0e385d9249502860108027066a028407c8da90a2e05d406c80d701c23904737810313a611c425290c681c33b247578ec50ace39e206bd06d212a42342b38efc8127008432c80a5045600843ce80270cb2029424a8305003f007c1164083a096408c0638dc2808f14841aa8342805f41340419046805b43dc859842921e100ae04984ce80475c846388a60804305840108023005e011c06b802b09c2383400a802b09ae12fc451814f023e00643cc824308ee595c1df402b805a00ac0be83b7031a04ec14c84d7091a20041df40d782c205ec32b8047005e008c0108d4b0a7a1c9c06b84e127f61584287850b002a4ea40bd84d707d21af400d804126de06841a9834d3001035e023802f00560aa4017804702f600ac0118021031a06a425f86c50b52130c82680838e8e404a023c02f0b9e008a017c023002a00bc01084e10046020c26b88a3029e482c243848907d60fa40b0819302ea05dc1c9801907764c2423b81c9008e46b4242843d11bd020e011802102c2312ca74825f1b521c9c8d6810d237a607c00b807108f6049c2ab40719b525fc412f85b1024e0592017c0211a96058403885b1005e05ec15b81750cae14f439392190105033e88990e9083a446a041c59f0106053488990e908224322038c299032606a42d49060805f008c0b0802f019e01c410a813d0d5a5db2067c02f004600840b08327019e08548de872709f1033e3f8853d027a183c97e4071a35a33d48de402f804600840b0800d005e04ec0bb970b1bae1ea42e5807100f20854c1591ad129501c609380f905aa0a34bb6813d235a0c04c0f8b6312964a445ba81af0d76038446391cb141250ac505402f801a008c01081610cda05f4193802f019e599c26586c11a62096c98c813d00e246b437e85f0819f003401780788107067c98c407980f2020c62e842d2211020e21980c7218501e61388df280e30abc889402fb056250cbb69319042a46b446d80f1222637fc219911a804705840118079005e16c447083970e7a174439393b9031e165c09591bd02da0034b858287037500be03c802323fa00840c98071010600bc0bd8175013e06cc0bd8d2505960df49be974d0da1020e01191fd00f2008427080d7060e0c84193817b02ee09340a8850f1146033c94495530105035e270802102c200bc32b8175177a4fea017c023005e412a03cc02323fa00846a5816107260c940c8801900f213840c684bf07764c2402391ad112e1c9c2b0856d0a16143c2f686db02ea06548ed805b12f20eba03cc079064a0e4c0c68299035216a49848dbf207646b420d902c80f30c9432b818d053212fc0d485a90986) (ReplayFast.packedGroup 6 0x18540f68015026619ac0c4819f0d7e1104145865903c2035412f82ab0a6e0c04a88938d07ea057c0b0919505f25bdc16580011cf627cc4f1821d13d9067e039861503da005407781330cd60624182962f08020ad40cf80cb022a015425c80f707ea13842be91bf0cc2120c73d801b036e05f429d814f0e3e03f20dbc0ef02660584205923101f9007e00f822a81ef062400786ad0a5a03da0cfc0730c2a005407781330312078406a825f03220c04a88938d07ea05f4b7b8161045a0b0c0cacd8d032a12d44e24195845a3df20a8c4eb02a2109c0e141519b8a10c48334073831206ec35f8191026601ccb578b3d22f501ce0dd86bf00e619640a84073826606240dd86bf0322274c00a81510c9e115403982dd01b6145468089c481b7058438f824280e7038c780401581de04cc0c4817b02ee05c40f68329063a005435f860b0cb208a41388243056e465494480db05ba038c03980e32d5d036e121818904e2352c4cb86df06620df416682552d5e01ce78089d2802b05ec0b88329063a06240dd83050c2a100415a801507c2065475484b8802b05ec0b88329063a06ec30a82b5060a07b40bb80ef0266062400a832d0642145403980e3132e1a5c4ca8661087e06a40cf83f480e7062416e837d09ce0c94148853b2cfa06a42f2401582f606ec30a832902e20c740f68177060e03bc099818900e60c9c00a82dd09ce0c9429d82932a224e341fa815d2dee34741308e7b06c21a6415840158376185418281ed0312265c34b876b036e198c0d483f52dee0a0408a80150f120e140fe80db2a350a060f68383132e038c0c4872b0a764b441c28e7b03fb274c4e3933b050101ce0bd817106520c740dd8615056a0c140f68177060e03bc099818906624d040c382bf05ba1dac00d81b701c60e0c33181a9132a0ba41fa96f7050639ec0fe8a2f00e60bac82d432982e205dc0bd813300420ca408d8305037607b40c48335026a08bc27081a90ade181432086f71196140a19ac1bb0c5a046c1828189283e4e14aa291c90d1a11fc2b88645044e067eb7b8e7b033e2712194c17b03121afc35981e1032216f40a8402b899e00ac6f8842721750c960c49744863f4774a7141d19f22074470b431d997258ba180c04f238d0bbe07180af22610b860c4850280f30b84177841700f10bbe832841120e50b9e173841704da4062173d0250822406a172c6412e52073a170d07520fa103c83342d5a04e40cc207901c85a70b4c85690a3083242da169c2d32196104c87542d3881e109486b412b96022f3c1898021174d001609580048243048400240d981b20012049c0930009035e06b800481430284002407180e2001208cc11900090b3e3cf8004858f13c400242c3867e0012160d18f00090afe1738004857353a400242b78e7a0012157c35b0009062e0c580048557171c002417982f20012154c54b00090a669888004852b17c4002429388760012145c685000909ce1398004850f464c002427fa61a001213dd16d000909c64c7800484d70a2c00242698aba001212fc3c30009097612f8004849b0a1c00241ed83da0012124c3e70009090e1cb8004847b09ec002423b9fe6001211bce27000908d662e8004845f312c0024229a056001210ac2c3000908364bf80048407234c00241e191c200120eacd29000907361778004839334bc00241bf9b5200120dec9ad000906cec13800483535fc4002419bafe600120c8d2190009063ea038004831b48fc00241898b62001209ac595000904ce0c78004824b1e5c00241158f260012088c5b30009042e3cd800481df064400240e58996001206ac5d1000903462e780048197173400240bb8b960012051c5c9000902662cc80048123165c002408f88be2f1a03cc26d20c501d600285cf00f101ce0fa819e80d31c442554061800a16543e44059866e48ba019c45905c900c610a8004803b00142d8806080330f2400c83c5203100561ce80ee8003000400a8c0480330f241e280c71b6500560fb82031b3900160028019097e063404c4005874200c40028091071900160188059000a005400c84bf0742007418e80d5029e0cb4900866b089500560188059003212fc0028015074200742ce84390b46164c1b497c7011e0e9c05d866b102e2064a5082ad100613047568243196e06f43e1858702f608bc0e695b30249001603981f5003212fc1d08005012200cc0344005806600140188059074200742d3835d06ee066c2b44073806600140188059074200643a484bf00e600743ce835d06ee0f1c0cd867106520c9c84d810b132e06dc84f40738742024400c84bf000a1aac00a831d00661d2403986f5041a027c263807501a2028c06540d1803212fc466843680eb006425f831d029e027c03a81b52eb231fc08a893280eb006425f8015063a053c04f86ab073a1a7c3a480e506e601d46a983d109ca1964328975d0a2215848e08718819746c497f86ca80e7168c2dd8005073a1aac940871b05a6006425f8015063a1a7c019803100b21d2437a809f0196034408881bf18b2075464b807303425e9c89386688223006425f80150caa1b2c30a81ba81a300643a4924f1b22184c36540cb886e311c2ad964c8067001401980cb003212fc08880d10419032e01983a1003212fc18e80910b4600c402c8593000a0da40fa859d11ae))) (q (ReplayFast.packedGroup 6 0x347c14f409f8582027c5e38bcb0dd655c49008a60813f0b040478d6b013e42441888ff1176d027e5d883112121023e047845f1ad62ec45f683112c9a1d0484c402d82ea029404d824d036e00840bd80ef013e056c016811700aa067c047845f17620c440ca9064833f0b4c72090850c8259f408a90f4822f06dc0cf907d1e16045c2a3419f836e023c6b581ed033d00b60ba80a5013609340db809f02b600840bd80ef026607b4016808f04da108c6b581a9033f117c0cf41a9802a06dc02a920101c6393422f836c805b029404f81ed02ea026c12681b702b60054010809502de05ec077802d00aa47ec169402d8e0a00b45c48d6b022e07c40cfcbed1d5a2e5208bc31717e100b6016908d1e323db410f82191f6e3fec15082d716f9027e00a8175014a026c12681b702f603bc09989d3013e07b408b8c7101c64804382921d217611bc886411783da274c0db802104da045c382921d033e41b208bc01500aa48040718116813f05d40db80a5004205ec0778133013e4194856819f88be28741888a20822f09b421190bf08e63932057c0ef0039027e04f815b014a0ed4235893f002a02bc07189ff022e03349be81aa815f027c0528021143a00540cf825b015e5a420cfc21b043e06bc50981950612092c5104195a0fe10a483e40af815e0054177825914260de41c08a2119ce28e20adc0a508d624fc04f809b03ea005425b815b043e088405e8f91032e406c1e98195047e2c5412d8c2f2d4e5a4408980af01620bbc3f480a904b2054c1c0819f1d463bdc0b782db1e99067e819873f0e8a1c1487e90fb0a66032c9484195814a027c23584b701c630aa0adc0a5012a0544235893f096e056c8a2813682b70294235893f096e054404a90eb215e10448a290cc82a3005436541478822433209bc2d3083a10a485040e1948e2c6457c81231625015600c8637003a0154627976c80ab038400c863700aa196c0108015026e3f049618233233904de09980e1003218dc02a865b0dba00540c48137036a051c07180dd242e06320a3c015003218dc02a865b01c204cc09b832d02a212649ba925f02fa39ec93989d300561d146384137865a17ca070c40700310156107817b02ea587200cc18900aa038400c85d72c3a05c403082b681ef06741d7874503bd0066070801d002a06240f68019022a035412f82b70aca14dc0b88d1f0ed236947d2401983da038402a934f003a062409b81470c6a32a4426817102de057c07b8018828f07b4070801d031214f429b817102de139c38082cb270a006209bc1ed269e00540c4864f109a0ad40b8816f02be115407b8537255215dc12f84e7087e1ae400d8da50cd103de0c4852f1a3e0b2c9c6818d23a1038602a818902d20adc29e863500c304544264055803a058419080d7056d00760f081ed022a00740308055035203840e682b90c6a0584b3e40e1831218dc22080212cfa094202ac01d03da01840f08115031204cc09d817702ea05a40a7927105721904220802124be03f40ce83af01c2015454740e18e8a55da030c189036e06fc0b4814f1b2249c200ec01d036e05d40dd401d803a138407081e1022a07b409b806102de03da09bc18902e249c4320967d06424932030c01d0c32142427080e1026a06240be815f02b614d4030808b23a2014409b818102f215f41ff846700361bdc00f81c680c31384070801d0a1205f429a815f0c3204d400a818900c20bd437b8137010e0f941ff8c4700360604a528040810f04d40bc811b001e2cd2030c4e1003a14240be818902c203841168f551b1a057c0f686e100c20f948de40618a1205f40b08189026604d40f0811503da271430c87030e66057c3728c471d52021c52391bf0162477425a8aeb04a6015200ec4e101c206240998015037e06a40ea825d02ee05d40b492710c8200741678021024e046c8d6925f003e1244030819480e33df425a401d835205d427080e1003a0684200811b00e100760f081a902d21384070818924e219040a3817504ba07540df811503da04d40998017030246f41f182b5003a4a4423380b10036061c73d80fc831b02440c0915c828706240b784070a7104360c493b919190386155816f060901ce09189cc802b01cc0b780150d7e101c15b4055861a0c5c5d54015831a01cc0ba810d036e07b400a819f08a6050c02a86130c2e0b2c0a6802e80ab1ad406580a5013a19ac02a8175036e0ad40f387052802038400d86610e1103860ba81b70e0a025c05281330312145c27381870afa57b48df8c1d029a09f44e2870b01c1079e08a80a5013a05d40db818903ce139c646871f03f9079e0db92290e02079a0fed2c50e560b2c36f8cb12e1d050e0398175021a005428b81428387184c8ca41b789c20a620cfc07302de06240cf8f0301a9067e0c6807302de0624010811525c221320c6c07302de07b400a8189031a49c4121853d0d7e0b92016c02d0a46108c21290ba831b0434a3e807302de07b400a86410c6a0ae403c82d32e521d14299410d80e605bc0ba81ed002a19ac0c480450c2a063406a86bf00aa03dca8883f5283e483c346847f014a14f46748571258a190c165810c81ef0ae44b5822e80e700540c48073033e06dc182811b038604d4270812719a603dc8d841c3aa8a507c35681270a0106de0c486bf03c20644810419f80e6) (q (ReplayFast.packedGroup 6 0x1867728ff71ff200ec300846f07ae20a4448929d047e037424c81c51c4101060458023002a000c073802902ea01fc0208ee51fee3fe401d860108de19741eb88291122212c94e8673085612948914041804600a40b7817b0082422c16b8f6a808305ec0b780290006023c168808b0b6e025c011801501ce05d40db8133094a024c8df80f5008202ac2038061056d02ae22e801503121b1c06580d9051d024e58884070079023e84782d705b23dba045c0230006039c0148175005a05bc0bd81330a2e456402c8425081e022c2529103080e436a045cebf080e3aca02ccfeb21de3c2c7af85131d6e018c315812904ce1fdc0ab40238046005400180e7005205d40b7817b0266022c89a80590079022e20386b9056d016600a802902de04cc0c480e900b200fcb4880dd012209fc90b8b150af651e4055853880b3126463889d32066040c715403d9d163a9473b8eb71d823afc01d846f0c4e07fc1e6402382de04cc016808f08ba060400781ed002a000c0148175036e05ec04980cb0d72114c01e808b04fe008c02c80dd05de2c54055811e811702c42328022807b06040f681b7011602c401e408b81164a448274093856e1124368403d802e003c0c48565237e51e433280b701aa1e04358827906320d2c156970f0381000e0148175036e00b40b7817b026601b4614802102c616dc4248003265a22d431f810d002a04ac22482af0d4a1b44049871f003603642bc80b108ca40cc0118211007a05349ca81c51c5500f6734803d1d89008e12d80228257008415b86b908a50436016816f1852009c010400382ea05bc0168c2902c6008442480a90b6e0b44073802902f6145c0018f1721163dac01d81290256111c29e90db0c860194086412b8a2e0054877910b0c0211bc1eb88250faa055c032812b21b5000e0b7802d1852000c0108447002a04ae22486ca800705bc0168c2902ea058c01088490b6e0b440738029036e05ec09985170a7a0aac38695f10c860bdc38f84d90aea3d0400190751df2019431481178252002693583fc800708e4054800300ca409a001c2d1021a3c1431483fd106620d48c487eb24c2055c0048003025e045c76d860926e60f64235858902563c6427e92cb10a2184c36a83231e2904ae76d86e505460b2c0d6823f01c60dbc7034117998a114c0688f1a821b00ec09481570fae49843e686f1106a26342e9819707fa3ebc10890dc81cf00a480e40ab82de00fc03781750a563424099802d014e18f40c480d5252252943c080b123c61ac45ef83b3069609e204dc1ff29a100f62568103002a126463889d2805300b40b7817b02ea04cc28b809b007a008428a80e7021a3bcc7a48fd100520b7c9dc906e8053018c6ca8fa1032e04a403780a7007e38dc01492970fae1f6c37887f901563a84b0193a704c641ac31581d8821b03bc0ba802d036e00f4010851708be04aa073c133013601bc016803d014e00fc01085151b2a05bc0ba842901ce045c08680d11e4600f40ba802d0042039c0db80ef0a2e13d4095c12b06360c4457d410d885209b401081b7002a12647c8810d1e19045e203809a821b09b427a82a1021a387c1ed8fee821b07dc0f58b1315f6031416b8e1081cf026c203803d085209b40ba817b0a2e08ec086403d807a05ec04d844902ea145c0b3403d813600f43a38449203d00f604d8175036e1d1c01e40dd81ba038c058827e807b145c0b7802d08920274223801501ce16dc0ba8c6b1e1a3c7423786010e8a3c7c08b8edd26e600f441787ad0e7e3c8c79080cb252204dc0928704826f0a6c9a781ad109209140588e08822f05d428b816f005a112404e8447002a039c3a28f1f0b6e186c9af8ce318d60ffc3a2873f1e463c7c79080cb232a4a44233835681cf13d42b3803b097a217c8c487cd07b217d430486011ee6045c7dc409b8136039c0138452822f4ad414d81c6821b426477f856720e1039e0b781210136212415585770ae6158c29e81890c6a114407380d4819f2bac18b832a813705bc0ba81b7005a05ec0778021013614f431a865b0c1a03047be980680c314f431a818900c1026e04d80d1015f02bc2118136815f02bc20b826d214902be0a390ae813705bc1558563031203540cf81a90852439a047c00f002e029a016c02d014a008404a809b02de062410180e5015e023c1f985d7237a2132047c015005a02940b78189242e043429c402d805a03440528021012a026c0b78189011e195432886c10d7646f4090884d002601048fb408f805a03440bd8133011e063c07181c5013d023e0ba80a5013609340db808f0e0a00b4068802102de05ec0e7856f022e053406741178176029404a809b022e056c1d8929082b715cc086411789d20432047c02d01a205d4052809b049a06dc0b7817b011e056c1608117032a41c411a874721850656068819508ea027c9008cae8353104c2089108833f42ac11a841d2185065688b90c50852443a0adc08f005a03440ba80a50136008404a816f02f604cc360815b01c6027c0628d58813f39b472287471ce5023e04a809b005a03440ba80a5049a06dc010816f02f603bc0998189013e1adc3608a9702b6038c0ca81c50f060eb40e1808f1cde42420cacac51aba2a920adc687049e06bc1be82852afa0b143ff9242813f274c12681b70582027c08bc21f0596) (ReplayFast.packedGroup 6 0x189401483fd106e222c189840c807b1d1c7f68f37007a18a491e8ffe807b04a403280290f4e20cc41a8861097a0c441898939027e1bc201ccee50e8e3b9a005c03b0012008c0b78133005a000c01b82ab09ce158c15c82f1024214f40bd817501de145c168802116c646dc393844d1092005415b80a9007a4c94b66803900163b9c76b8ee9040a030a01ec61d267a4e34069830e80172d8c16893252d9a1d1c005403b801205bc099802d000600dc15584e70aee15d429e82b905e2048402281750a2e31840368c292be20bdc053801305a208e405496c900721d1c28b800b0e8a3c7a005c00b0e8a3eea005c00b0e8a3dd201cc0391ece3c4c7d9800b80ca04a4005403980721d0c78c40398c4a00a43a18f6c8053019408b40098046000c0b78133005a00dc15c82f102f605d428b802900723f5c77c8f4f20ea4224614812900ca18941688008807305bc099802d000600dc0908029109202a401182ab0aee0ae4178853d079e05ec0ba8517007603b47ec8efb1ea23184614812900ca3e9c168800ba52e065c01c800a807705bc099802d000600dc09080291092008c15584e70aee15d429e82b902f600ec7e98c292be20bdc11c96c90e8241e201dc16f026600b400180370052113415b80150242212401182ab09ce15dc2ba85630a7a0ae40bd81750a2e189401d8c2905a200f4972874121063d4c77e87a700ca4bea01ed5f104720bdc1ef92cb0e82404a01dc625089a145c7988ee11faa01943d38741106a3f7493092e502324a5c05682d1248e26c2014c023000605bc099802d006e0ae4178817b004230a47eb8fd3083a3f62011c16f026600b4001803705720bc40bd8023005200f401d8417083a08ec84c403b807a00a43188067004606640b78133005a000c01b82ab0ac60ae417881210a7a05ec0ba8517089a21241fe8015106620d443084bd007601047a8403b8a2e18c403383fd106e222c22681cb05e21d0401d92e518264e3402385f5081900ee1ef82c7015a00ec72084a31d4d010605482f11df604a427b86f1212a00e4972811900823e9a01ec0290c62019c011816f026600b4001803705720bc40ba851700b20ff441a92610e8a1d1c01e82d7252e3bb201ec03705720bc429e803d1ee901660148023000605bc099802d006e0ae4178804502f605d4010841d270a44ec16580591daa3cb47ba82a103ee606202cc2cb03960b5c02c81f7008e0a9476e405985ae2912014c023000605bc099802d006e0ae4178804502f605d4014805900424e1489d82cb00c24e7c7838fb121c607dc3f640619da23d6c7948f5d03fe606a02cc0290046000c0b78133005a00dc15c82f1024205d42268849002a01643a38f5a80b302a422681990556158c15c82f10a2e018c16b87471e0e04a494b87d70e8a1bc4871803925ca04647d8804181a64cf2014c02302de04cc0168003006e14f415c8045079e05ec0ba8ef51e9603b4014874120f200f630c803b855e4652014d38522763e8c83c81fb0fd9008e099802d000600dc0b7817b02ea008c0149074806f01140378443014d00a602281890a2e00a405380df00de0bc489d82008053110c4888f5909163c12011c003008a00b40b7817b02ea145c1fb80670c620ae417880231e9e3d9c0ff8029089a0ff400a88371ed2222c2fb840c80533d3c1fb82b901de00849c2913b054e0b2c5754023800605bc1fb82b905e218c403381cb005a05d428b802305ae00a41fe8021270a00dca68809b03ee3eca01bcba3148900a616b81cb106a20e493087fb02ae075c0948ba2804705ec805400382de05ec01480e70046034401b80410076000c2098f7105ae32748444003807605ec0b78029000600dc020808f0046016416b8c83190200f47ac4059807605ec0b78029000600dc020808f004633f467d803d20e900ee020803700460344073802902de05ec0ba8517088e048442480a900763d6416b907480770664033863107fa20cc2698ef91e9e00ec09486f08083008c068800300523ff201ec0bb007900de01180d1000600a47fe802301a200a40b780371ee100f60ad9290806f066401180d10006039c0148175005a05ec099851700c600f40108f1b025200dc0ab87db0ff201048ac805901d6273202ccea525263afa020c6bb22b209f48228a6e807b018c0cc802301ce00a40b7817b02ea145c22384510242212405480371df23c14789863107fa49e494940378076317a011c00301ce00a40b7817b02ea04cc28b80150046022c01b90ed1fd63c2c7af851300b218040318b1f18e201fa01bc08b013a008c00a800301ce00a40b781750266145c0208061006e3c5c7b5910b00c61804237807e806f04cc0ba816f0052039c00180150046022c04e804100c205ec31580371da63d3c7b4803b0c0211bc25084a507ae3d6473f8825080e03e407d8f6704c607fc0e94037826605d401480e700060054011808b013a0104030803700c618ac0cc846b18e211bc08996911e2a3b04054803b0252099c37887f503b100de28b813302ea00a40738003002a008c045809d008201843158097005a05ec25280370122485c24e8143007900de0318037022639dc760860100fd00de01b85f50c1218042fd8ec11f6a440407c966726aa4eaa01bc06300fe381c73b803701f20f5c13187f280ff00ec094929f07ad)))) (q (q (ReplayFast.packedGroup 6 0x2400c84550802008c03b8035026600540248d010d72000413e9667269648d49aa4049804e00a432c800900321154200802300ee00d4327865302660054077839f1a021ae40008dcb2cce4d2c9a7837d00262ebca908de68047009c004801908aa10040778029003a19643278653002a035c04e80db0aca008c0f78d010052196401380090c9e0054077801d01ae036c329809d0aca008c09980f922f6271201ac0270012006422a840101de00a400e86590c9e194c09981ed002a062400796f700923214026868f02961c14027818701ae02742b2802303de00040788ecd1f7e3de473a90fd1bfe432402f8034809f1964013807700020142024c133004e002400c96f708aa10040778029003a1964329801502c205a403b804f00a60124000405380e2274c118831b06262862027d6f7009e0124028c07113a627944f383110461013eb7b81ed00a6038c027870524ce06e2027c1ed05960a5406181051b7d0066014864f0ca60ad401380ef003a1964004813303da005422083f5271a0064006804b009e1ab4382816100ee01440f6800f2dee0004382829501120284061c9ed13ca279c4f9914113c5028625a81d11e4a2baa044c189022a032c4e280bd09f5014632c864f0ca6009c0c485372552139c011800101f203dc4e24029801204cc01381ed002a062418281bb005205f40b0852d0a6a022406780c307ca01441168f551b1a0144025800f039e1c14933870103720b142f480a1068e11a436c80cb013d033e01383050a6a06ec30c81ce8187009c077801d07e902260138009060a14b4b1781bb03120f841ef8c47056a0632014c02700120c140dd81ed031200a42b985750aee139c295843f039d00a600480270376013c0b48305080258bc09981ed002a0624077801d005202441ef82b5031a004c07a814502fe1244187801f02ca01dc6c689c5019e12d2014c169031214ec0048027037603bc00e8043009e0c14200962f026600549c683f50bb2533404482bf00520354358826f113a359c06c80c301c65a9c89881528187002401381bb271a04cc00a825b0185036601380150da2032c00481bb01de00749c68043060a04cc10481731d564a448f18e7b13a611cc01e40d5804e0542061c03d01430acc96d4029857e005401480a113550226013801509be045436840438c32009c8ff80890dae465458d81ed0e5100f671880431c7639940bb803d1c11010e3a08e2a802328ec5128a3d0a8a136c4ba400781aa04940618307060a4adc0dd840901de4e3409981770146032c08480df01ce001c19383210e0a004438880d901ba271490e88528023049408a8e7b145d001e084811500221c445dc8007063e010a008c3050376039c06f92b7271a102400880dd01b1039eb7b9049257503767ef8103020e3612008c3050376037c95b938d0812274c06e80e707ea003c00895330bc61784276846906b2095c1a383490af9039e30a82ff20ae07e44e240df881234c432390492341037607181c501b3388c6bb8e711c1638647358627093e081c2fe864a81ab0c140dd840909f20c5431e86ce818f0c2c6ae814881870c140dd8409039e0c54172863d024a1b3a05dd1dd2b7502de396863b0e520e64b5d40b18e5a18ec39486df05f502be07281c5036502ae05590ea815b138c36b827a8157433428f8f608017002cc0540a9815202ac6a480c71a2902ae219842d1a2102a660f8c1b0852304204ec18901a9026e96c85ef1cf5026604c81251d1d025e12d854d138d022e613818901160934007800d237a2cbc2eb83ed0a060922049c61919820fc4007800d184e2cbc170408f8c824fac04591bd001a0932045c4c523c9021e087809903b9020604090f9086637aa040c423086237e2031c0631cb501fe105907c80b7016c0c9406f80de43d46f9841b21bd01be0378431083e4352037cde3082e37b2033c13501224e42032d1ad25c2089a030c0610d7e0192030c0d100ce018400492de80c301840dd406781a20054bf1406581a2011c8a4803080c7395420c8e6480c3018409e813080c30184613812709c2062409a811b0afa12c41f886db001a021a030cecf07da24fc1f785d7189e0c1202cc4af091e274a023c0af05a5010617382d4807305bc05c4003812200e435f80030102077201cc02d012203540c4803907f210d486f403b8122126424b86bf0ada035201cc091007203540cd856d0d120a1c08e810e80731afcbfc8b9c8007000c016c4d103d213440168dd5081e377a016c4d10836109c8514029873234d42f581528047006c1208154801707941e04009826605bc0168003006e0ae429e82ab024215d42bb84e7004600240058029109200e47f18911185257c417b82390e865b2486e4039805a000c0b78133006e0ae401481211092002c00480230556139c2bb857505e214f48e78c292be20bdc11c96c90e8e076a014c00b0012008c001816f026600b401b82b905e201140ba8021270a44ec6148f7f1fce3ccc7f18fe51dc608143f6400b8012008c001816f026600b401b82b905e201140bd8175007600e4005938522760b2c014841d200200f627b81a680533fd47c082a1040a290a005c51702ea05bc0018133005a00dc15c82f10046002401d803900160aac27381210a7a03bc2268849002a0adc054803d1fee3cd47fa85f700ca) (q (ReplayFast.packedGroup 6 0x12bc4e2401d82660114053806d0212007421a8264803b10642118fe303fe41d200cc01502660114053806b001600040848c3301710056005800100b5002e0008133006e4fac94481cf25d2362c0be40098012002c00093eb25124212005c009000204cc08480030016080c00a922b0c6a18e4319828902de01bc35f82c722ae04e413e8018802b000c0008133021200240058203060a01140b781752b0a029c14480ab05e601b4396872116c6607c1f98ad30e1a072410180910266028c093801519a618145779355030a26dc064945d148d005627f8e40801700040058305008a05bc0ba83f105120aa4390811504bd002e099800125fe48ac007800d0d5a18d431c8633119a09ac17e80f3003204e2004c0010266042413b8047005a01e40b78175051218d432d86110c1a0264b0e8f910a2214cc0058a4306362e22001c015007e000409980090006011c0ba817b003a038c69883f10552029c2ed861904be25bc96481ce803b04cc00080090006011c033862d03ba10d400e8d491a721064693401d802a002401f8003008e019c316801d0266000458f848100460254bdd820302f605bc01080b300ba1b443658755014602dc28181ce804300540bd8003001204cc000804700ce18b40ee8435007e007458f8481004601b4101816f042e26dc38881270052028c248850309c6390401081ce80531b1c88a80b70161008e02382030266068c0538023024a08f2011c17b02ea04cc00081dd004605ec0ba816f042e011c0998001086a01fc01492b123aa02d2014c5e313821b844db82f50e2210fc05186c70c764452011c27b04be138c72081cf086a00869648b10803b00040048003008e005401f913b07e64e442ed85d704061ca40bd81ce8007005401f80032eda00240204003802a00fc09980031a625a4498080a702ea0a6412f84e30259000e00a80010406000c00e8175002d000e00481330926000a00ec01502de00240998001026a02e40ee4019826626dc21a97e6802f02b465a40158002002402d401382d201f40d040098002002409989768013000400481331a621012004c68d00024bacbf186ca800306240008021002e008c04880e5040606440858009024e00749c28029002a30c4025848101a65db41f991470062175c009807b00ca137c0f680192e7e214c39b8080802b00a400b8001004603940c48191021600749c2801504b500a600b8001004603940c4819102160074004809103da0054101802925b22784015800d006605c4024813105ca46f2024c0010266008c04880e5002a005c0c480090322042c00e802904064b644f0802b2dee4e1473d8505138d00ce0c482e2805700840c483f3188e137c29d40298266012cbdd976d07e64d5c0184023802e00040118001004204cc024803301de013401481270056031c14b4029809200cc0f080170002470c09981890eb21be405789a30f1200a4685808b06960d0492682b902e25f42026c04901de00cc09989d3138e013410686f91392276c98e89ce809b01240008127006604cc4e389d3019a00ae0008133009200cc07181e109c2005c0108189036600a4015927104a205c404f40498216034400e40358d964e9c73d4033826a138400b800123860084099818906b200cc13d824902d2175c29c92710ade46f40478d31068e095a019c18909c204d41ac81e123864ba430c817910f6003c12b834706923364049873109f609ca015d2e902f2003c09a967d0bc2190431a84690a06310461d841d188900a62708135002e000413d93b304ea1b22011c3ed0bae0fbc00691bd0002005c767893f0061005e0008023001201d400b40238012000400b86c50105005e00b800103da008c00480ef00aa1c140a6802a804700240dd4017836e053c09a84e10a1600040108189002e09446c886d70c6a1be43954017826a138428581b7000200840c48023002e00243ab86f9015215f40b481b128f1008e0db82b902d600ca00bc1b7029e04d4270850b0dc20004010818925c246f405481bb002e057c8f780e50ade493c4c992908003009c0008189032203bc00e8023034e00a41578aad154a0dd466f87e711624f5a000c0ef004e000400e82af022a00a40d38aad155e4f4c2d793ad114a2a0c899832127922a4a014c02703da0004077801d0052083418381a7006a01241839723275a47741908a9080930e2cb914035860e2b641b3858d2b8e1f7c54f814106422a3a014c0090002008c0778027003a0c1c09981ed034e00a408a803514fa149456c40358a825c8a014c1a701f2009c0f6809d0afe0eac40c9151226e00a467f818480533af46c381072f19008e0118027000205c400a8009063a0c9408a80270da21b3432987be804703bc0138001003a0c1c09981ed00460c84517916107164874b268a39134e2852011c027026607b40778034800304cc01381ed031203bc014864f0cb2007400082030322035c0118035834e276c03989ce8047007400c800900460c6c0c4819d034a4e0c3e984011099008e0d38aad155e4f645494019948e47741b381a71efa5c8c1cd4001804e03bc014801d0cb2002409981ed004600040708019138a02ec52340198cb2009c0f68115041a03e48bd89ed13ca279c09189f28003009c01486590012006422a8401004601dc00081151a01000601380290cb2) (ReplayFast.packedGroup 5 0x3e00489da801b00244ed800d001e1ddc00981f328b9004e00683692302003e007811513b9003e006800313ba2714088820d045227241c489d4801b03bc4e740098002000c01380ef024a063c0de89c7139e00240e4868912b20cccbdd897b291a468400589c506ca0c6cb838a3b1696285a005c003004e154a004c18f138e000c4e980ef004e06f49d787dd2266273ca1889dc8007000c099800100121b04043800d00060024072800b02661b048e1937f00025f8c1fc8096801b000c00480e500164bfc0078133001a03d49bf930100025f8c1fc81011d25002e004800100065f8c36284148013000400180e500124b7c613807480130cbc001803101ca01141f8861902f602fc017400381de00040998003001205ec0b8800b11425f8c0dd8013080a4fac20192eb184e003436381c90d1a507c00d82150dc252bc4418133021212bc63d4013801205ec000800301de002cbf181bb0026005400c801b1142005a00dc9832679005e0998109044e005a00cd7e30d1a4bac365401788fa271200ac4af0002000c09980ef001205ec00597e30026028c065811b037605c408480352066185423f86790bce0c0c04040138266042403081bb238604cc01a825b138e10d4b90400b801200040bd805a801303bc004800b00260004bf192df003d004e00a8013060a00040998039021100560058013060a011400a820300021c841f980150012004c18280950006080c000872d02b2091c3468679001611fc02283e90122068c0998127002e60a4b7e814f051a02b400d863b0d9e0064164816f16c500660518502802f005400480130406000400b95cb2562190c1124017802a00240098305012a000c10180010e5a0564123868d03c605d405640158016004c182804502660fc430c80591c81004e00486510016000c0008015270a470c1018bd7002608fc92a814f002e48c2009c003001219440058015270a470c5eb81c90406084c00c813300020084163958d03221ae400e8cf3258645c407c8e7b0026005cb5a80fc803b271c92a8e7b22ae52ba00ac019002a002409980030446008c282825b003a031453080910135008e00c80218d7e01ba00ec1330a0a060a00cc00b000204cc084930105e2080c0b78175002e02e200ac00b0012000c00c801d043e4a8c00a401d80c60aec20b84231cad006600c801d1ca6107c6b9401d8862105c6b840199cb6395420d8d74802b002c0048001026604240018223044a4c04178820302de05d42aa8017002a267c72a4015882e1542005c00104ee0102004c001001609dc00481330006002c023803b00b1002e0058009000204cc00a8019003a))) (q (ReplayFast.packedGroup 4 0x2400380ff004e04940c780e31cc5001600580050676000c0778009000e009c55785ad0e220e441c78a71152600345568951154e015c3758b4b0d2a04ecab88a83060e297417a833c801b000c0778009000e024407f80270019001600580ef001200143ee9133280a2aba006c18f0d120ccc4bd8a8310b22a9a002c00b001a002c00180ef0012001c013946b06e248145568aa71dde0012006c00301de00240138aaf14ba063c556940512a222dca2f8aa68017002c0018009000e063c1b38027000a0034535800f14aa0c6cacd8cdd103216342c8915101823bbc562400f824a000c004800701fe009c0528659046e45ecb5786891275003600680088017000c0048007004e0d9c005800d14aa2b6418d83ab1032454489b95a927ae2b144a880c0801b0d9c034400b8006002401380a50cb2002c0dd801f060e0c9c19691dd06ce5c1c56c8ead1521002600080ef02660422003c1330006009c00680a50cb206ec00489d3001e044408a8229271a00440718d590006009c0dd8001000e010c01e4011841a000c32c80a5004e09a40ae400f801e2772004c009001a003c0018659004e02940dd83cf01de080c14e8010801f003c0778013139e24644ea4013801e000c0068659004e02940dd80ef07ba274c4e7838b184659944e391251395) (q (ReplayFast.packedGroup 3 0x9c00084b3001a2ab4046884714e2003c61f8e610e5a1c8419e8a83249e1bb472f400f800a000c0778009000e002c2df8aaf0e222a94259800d155a03fc01380011a622cf40078ebb088a55cc0b7866b0b560a22007c005000603bc004800701fe2cf4698800f001616fc5578aa509660034046884714e202f4119802700021cb4a7f8399148e468c1ea82790d721a2c22982ed18c205ca007c00301de002c0048aaf0b5a00145528461000e16fc38884b3001a2ab43a98375010a2a9c09a808d108e29c407f80270002097c73190ff21ea28b415e818b1a622cf439688b70a3614648d08ebd11d205b43bc400d8006) (ReplayFast.packedGroup 2 0x180ef0012001c0138001040608340de800514fa2b0cade8aac800b000c0008111022a08a410682030012001c0d3800519fe22bc45887b30f6a474cad48a74800b002400081110006045411481a7040603bc00385bf004a2a92000c009000603bc0058aaf0e22001455280070b7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38785 : (runProg 6 (evenMask 217) (s38785,get4 s38785 0) p38785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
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
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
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
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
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
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h39 h60 h64 h76 h79 h80 h88 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,Z7620,(R u1 Z3 1)⟩,⟨Z999,Z4811,Z999,Z999⟩,⟨Z1800,Z5856,Z1800,Z1800⟩,⟨(R u49 Z2528 49),(R (R Z6889 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z147,Z3767,Z7707,Z147⟩,⟨(R Z1199 u88 88),(R (R Z5235 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1957,(R Z6266 u108 108),Z1957,Z1957⟩,⟨Z2770,Z7082,Z2770,Z2770⟩⟩,⟨⟨Z354,(R (R Z4209 u15 15) u79 79),(R Z7818 u108 108),Z354⟩,⟨Z1410,Z5366,Z1410,Z1410⟩,⟨Z2171,Z6512,Z2171,Z2171⟩,⟨(R Z2993 u124 124),Z7249,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4506,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),Z5592,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2330 45),Z6737,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3242,(R Z7494 u108 108),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R (R Z7649 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z1035,Z4852,Z1035,Z1035⟩,⟨Z1828,Z6008,Z1828,Z1828⟩,⟨Z2575,(R Z6964 u108 108),Z2575,Z2575⟩⟩,⟨⟨(R u76 Z185 76),Z3866,Z7733,(R u76 Z185 76)⟩,⟨Z1321,(R (R Z5257 u15 15) u79 79),Z1321,Z1321⟩,⟨(R u39 Z1983 39),(R (R Z6403 u24 24) u88 88),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u39 Z2807 39),Z7118,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4235 u15 15) u79 79),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u76 Z1442 76),Z5401,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2199,(R Z6568 u64 64),Z2199,Z2199⟩,⟨Z3042,Z7281,Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4600,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,Z5646,Z1606,Z1606⟩,⟨(R Z2381 u78 78),Z6809,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3318,Z7512,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,(R (R (R Z7667 u24 24) u88 88) u108 108),(R u65 Z63 65)⟩,⟨Z1101,(R (R Z5194 u15 15) u79 79),Z1101,Z1101⟩,⟨Z1847,(R Z6074 u108 108),Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z6989,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3955,Z7756,(R u14 Z256 14)⟩,⟨Z1352,(R (R Z5280 u15 15) u79 79),Z1352,Z1352⟩,⟨Z2048,(R (R Z6450 u24 24) u88 88),Z2048,Z2048⟩,⟨(R u120 Z2878 120),(R Z7153 u108 108),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u14 Z478 14),Z4292,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1484 93),Z5464,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2241,Z6612,Z2241,Z2241⟩,⟨(R u60 Z3066 60),(R (R (R Z7336 u24 24) u88 88) u108 108),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z930,Z4704,Z930,Z930⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5710,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6827 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3359,(R (R Z7567 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3729,(R (R (R Z7686 u24 24) u64 64) u88 88),(R u1 Z100 1)⟩,⟨(R Z1147 u88 88),(R (R Z5213 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6190,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2713 113),Z7014,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z296,Z4024,Z7782,Z296⟩,⟨Z1382,Z5322,Z1382,Z1382⟩,⟨(R u109 Z2110 109),(R (R Z6480 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2939 113),Z7216,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z548 76),Z4416,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1500,Z5532,Z1500,Z1500⟩,⟨(R u109 Z2313 109),Z6664,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3181 u64 64),Z7371,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z970,Z4785,Z970,Z970⟩,⟨Z1751,Z5768,Z1751,Z1751⟩,⟨(R u113 Z2511 113),Z6850,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3454,(R Z7596 u64 64),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R (R Z7635 u24 24) u88 88),(R u1 Z15 1)⟩,⟨Z1009,Z4819,Z1009,Z1009⟩,⟨Z1815,(R (R Z5982 u24 24) u88 88),Z1815,Z1815⟩,⟨(R u49 Z2532 49),Z6911,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3794,(R Z7712 u108 108),(R Z163 u12 12)⟩,⟨(R u29 Z1266 29),(R (R Z5240 u15 15) u79 79),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1963,Z6284,Z1963,Z1963⟩,⟨(R u120 Z2774 120),Z7099,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4215 u15 15) u79 79),(R (R Z7822 u64 64) u108 108),(R (R Z374 u16 16) u24 24)⟩,⟨Z1414,Z5373,Z1414,Z1414⟩,⟨Z2182,Z6534,Z2182,Z2182⟩,⟨Z2997,(R Z7264 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4526,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1555 29),Z5601,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2334 45),Z6766,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3261,(R Z7500 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z35,Z3635,(R (R Z7654 u24 24) u88 88),Z35⟩,⟨Z1039,Z4861,Z1039,Z1039⟩,⟨Z1832,(R Z6028 u64 64),Z1832,Z1832⟩,⟨(R u49 Z2587 49),(R (R Z6974 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z194,Z3875,Z7738,Z194⟩,⟨Z1329,(R (R Z5262 u15 15) u79 79),Z1329,Z1329⟩,⟨(R u39 Z1999 39),Z6410,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2820 120),Z7125,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4248 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1450,Z5417,Z1450,Z1450⟩,⟨Z2212,(R Z6576 u108 108),Z2212,Z2212⟩,⟨(R Z3046 u124 124),Z7311,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z906,Z4616,Z906,Z906⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5658,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2385 45),Z6813,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3325,Z7517,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,(R (R (R Z7671 u24 24) u88 88) u108 108),(R u65 Z67 65)⟩,⟨(R Z1117 u24 24),(R (R Z5198 u15 15) u79 79),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1854,Z6086,Z1854,Z1854⟩,⟨Z2628,Z6993,Z2628,Z2628⟩⟩,⟨⟨(R u14 Z264 14),Z3986,(R Z7767 u64 64),(R u14 Z264 14)⟩,⟨Z1356,(R (R Z5293 u15 15) u79 79),Z1356,Z1356⟩,⟨Z2069,(R (R Z6456 u24 24) u88 88),Z2069,Z2069⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7160,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z495,Z4322,Z495,Z495⟩,⟨(R u93 Z1488 93),Z5476,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2248 60),(R Z6630 u108 108),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7343,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z934,(R (R Z4770 u15 15) u79 79),Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5720,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2471 80),(R Z6832 u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3399,(R (R Z7572 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3738,Z7692,(R u65 Z115 65)⟩,⟨(R Z1169 u24 24),(R (R Z5220 u15 15) u79 79),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1920 u103 103),(R Z6208 u108 108),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2731,(R Z7019 u108 108),Z2731,Z2731⟩⟩,⟨⟨Z300,Z4042,(R Z7795 u64 64),Z300⟩,⟨Z1391,Z5339,Z1391,Z1391⟩,⟨(R u109 Z2122 109),(R (R Z6488 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2957 60),Z7224,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4430,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1504 29),Z5549,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2317 109),Z6704,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3197,(R Z7378 u108 108),Z3197,Z3197⟩⟩,⟨⟨Z982,Z4789,Z982,Z982⟩,⟨Z1755,Z5796,Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z6860,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3488,(R Z7604 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R (R Z7639 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z1018,Z4829,Z1018,Z1018⟩,⟨Z1820,Z5990,Z1820,Z1820⟩,⟨(R u113 Z2552 113),Z6924,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3813,(R (R Z7717 u64 64) u108 108),(R Z167 u12 12)⟩,⟨(R u93 Z1287 93),(R (R Z5246 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,(R (R Z6354 u24 24) u88 88),Z1968,Z1968⟩,⟨Z2778,(R (R Z7107 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4219 u15 15) u79 79),(R Z7830 u108 108),(R (R Z379 u16 16) u24 24)⟩,⟨(R u60 Z1420 60),Z5381,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2186 u108 108),(R Z6542 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u60 Z3005 60),(R Z7271 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4546,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1568 29),Z5607,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6795,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3294,(R (R Z7504 u24 24) u88 88),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),Z4869,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1836,(R (R Z6056 u24 24) u88 88),Z1836,Z1836⟩,⟨(R u49 Z2591 49),(R (R Z6979 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,Z7743,(R u65 Z227 65)⟩,⟨Z1341,(R (R Z5268 u15 15) u79 79),Z1341,Z1341⟩,⟨(R u39 Z2032 39),(R Z6422 u108 108),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2839 u103 103),Z7137,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4254,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1461 u124 124),Z5434,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2232,Z6588,Z2232,Z2232⟩,⟨(R Z3050 u124 124),Z7321,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z921,Z4656,Z921,Z921⟩,⟨Z1639,Z5673,Z1639,Z1639⟩,⟨(R u109 Z2409 109),(R (R Z6819 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3333,Z7533,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u65 Z71 65)⟩,⟨Z1138,(R (R Z5203 u15 15) u79 79),Z1138,Z1138⟩,⟨Z1863,(R (R Z6122 u24 24) u88 88),Z1863,Z1863⟩,⟨(R u120 Z2661 120),(R Z7000 u64 64),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z277,Z4000,Z7773,Z277⟩,⟨Z1360,(R (R Z5301 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2074,(R (R Z6464 u24 24) u88 88),Z2074,Z2074⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7179,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z505,Z4342,Z505,Z505⟩,⟨(R u93 Z1492 93),Z5489,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2256 60),(R Z6640 u108 108),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7347,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z954,(R (R Z4774 u15 15) u79 79),Z954,Z954⟩,⟨Z1723,Z5733,Z1723,Z1723⟩,⟨(R Z2482 u108 108),Z6839,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3418,Z7578,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R Z7696 u64 64),(R u65 Z125 65)⟩,⟨Z1190,(R (R Z5224 u15 15) u79 79),Z1190,Z1190⟩,⟨Z1937,Z6224,Z1937,Z1937⟩,⟨Z2754,Z7025,Z2754,Z2754⟩⟩,⟨⟨Z332,(R (R Z4195 u15 15) u79 79),(R Z7800 u108 108),Z332⟩,⟨Z1400,Z5345,Z1400,Z1400⟩,⟨Z2145,Z6496,Z2145,Z2145⟩,⟨Z2965,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4452,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5567,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2321 109),Z6722,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3207,(R (R Z7382 u64 64) u108 108),Z3207,Z3207⟩⟩,⟨⟨Z986,Z4794,Z986,Z986⟩,⟨Z1761,Z5806,Z1761,Z1761⟩,⟨(R u113 Z2519 113),(R Z6866 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3496,Z7608,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R (R Z7643 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z1025,Z4838,Z1025,Z1025⟩,⟨Z1824,Z6000,Z1824,Z1824⟩,⟨(R u113 Z2556 113),Z6957,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3854,(R Z7722 u64 64),(R u76 Z178 76)⟩,⟨Z1304,(R (R Z5251 u15 15) u79 79),Z1304,Z1304⟩,⟨Z1973,Z6388,Z1973,Z1973⟩,⟨Z2787,(R (R Z7112 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z386,(R (R Z4228 u15 15) u79 79),Z7840,Z386⟩,⟨(R u60 Z1428 60),Z5388,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2191,Z6556,Z2191,Z2191⟩,⟨Z3018,(R Z7275 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4570,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5620,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2358 109),Z6803,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u120 Z3305 120),(R (R Z7508 u24 24) u88 88),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R (R Z7663 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),Z4887,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1840,Z6064,Z1840,Z1840⟩,⟨(R u113 Z2605 113),Z6984,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z244,Z3884,(R Z7749 u108 108),Z244⟩,⟨Z1348,(R (R Z5275 u15 15) u79 79),Z1348,Z1348⟩,⟨(R u39 Z2039 39),Z6434,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2871 120),Z7146,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z455,Z4269,Z455,Z455⟩,⟨(R u29 Z1474 29),Z5445,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2237 u108 108),(R Z6602 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 Z3056 60),(R (R Z7332 u24 24) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z926,Z4676,Z926,Z926⟩,⟨(R u80 Z1651 80),Z5679,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2440,(R (R Z6823 u24 24) u88 88),Z2440,Z2440⟩,⟨Z3351,Z7552,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3715,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u1 Z90 1)⟩,⟨(R Z1143 u88 88),(R (R Z5209 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1868 u108 108),Z6180,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2673 120),Z7007,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z289,Z4010,(R Z7777 u108 108),Z289⟩,⟨Z1369,(R (R Z5312 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2083,(R (R Z6472 u24 24) u88 88),Z2083,Z2083⟩,⟨(R u113 Z2927 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z541 76),Z4362,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1496 93),Z5516,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2299 45),(R (R Z6651 u64 64) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7363 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z962,(R (R Z4779 u15 15) u79 79),Z962,Z962⟩,⟨Z1736,Z5745,Z1736,Z1736⟩,⟨(R u113 Z2507 113),Z6845,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3427,Z7582,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,Z7702,(R u65 Z129 65)⟩,⟨(R Z1195 u88 88),(R (R Z5229 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1948,(R (R Z6248 u24 24) u88 88),Z1948,Z1948⟩,⟨(R u120 Z2763 120),Z7050,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z4202 u15 15) u79 79),Z7806,(R (R Z350 u79 79) u103 103)⟩,⟨Z1406,Z5354,Z1406,Z1406⟩,⟨Z2156,Z6504,Z2156,Z2156⟩,⟨Z2989,(R Z7241 u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z605 76),Z4475,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1528 93),Z5580,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2325 109),(R Z6730 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3232 u64 64),(R Z7396 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z992,Z4802,Z992,Z992⟩,⟨(R u39 Z1770 39),Z5841,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2524 49),Z6872,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3505,(R Z7614 u108 108),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R Z7622 u64 64),(R u1 Z5 1)⟩,⟨Z1003,Z4812,Z1003,Z1003⟩,⟨(R Z1812 u103 103),Z5868,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2529 49),Z6890,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z148,Z3769,Z7709,Z148⟩,⟨Z1200,(R (R Z5236 u15 15) u79 79),Z1200,Z1200⟩,⟨Z1960,(R Z6268 u108 108),Z1960,Z1960⟩,⟨(R u120 Z2771 120),(R (R Z7083 u24 24) u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z357,(R (R Z4210 u15 15) u79 79),(R Z7819 u108 108),Z357⟩,⟨Z1411,Z5367,Z1411,Z1411⟩,⟨Z2179,Z6516,Z2179,Z2179⟩,⟨(R Z2994 u124 124),(R Z7256 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4512,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R Z1552 u78 78),Z5593,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2331 45),Z6742,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3258,Z7495,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R (R (R Z7651 u24 24) u64 64) u88 88),(R u65 Z30 65)⟩,⟨(R Z1036 u88 88),Z4857,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1829,Z6016,Z1829,Z1829⟩,⟨(R u49 Z2576 49),Z6969,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z186,Z3868,(R Z7734 u108 108),Z186⟩,⟨Z1322,(R (R Z5258 u15 15) u79 79),Z1322,Z1322⟩,⟨(R u39 Z1984 39),(R (R Z6404 u24 24) u88 88),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2815 120),Z7120,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4236 u15 15) u79 79),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1444,Z5407,Z1444,Z1444⟩,⟨Z2209,Z6570,Z2209,Z2209⟩,⟨Z3043,(R Z7282 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4602,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5652,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2382,Z6810,Z2382,Z2382⟩,⟨Z3319,Z7513,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3679,(R (R (R Z7668 u24 24) u88 88) u108 108),(R u65 Z64 65)⟩,⟨Z1105,(R (R Z5195 u15 15) u79 79),Z1105,Z1105⟩,⟨Z1848,(R Z6076 u108 108),Z1848,Z1848⟩,⟨(R u113 Z2616 113),Z6990,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z3982 u15 15) u79 79),(R Z7758 u64 64),(R u14 Z261 14)⟩,⟨Z1353,(R (R Z5283 u15 15) u79 79),Z1353,Z1353⟩,⟨(R Z2056 u56 56),(R (R Z6451 u24 24) u88 88),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2880 120),(R Z7154 u108 108),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4306,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1485 93),Z5466,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2243,Z6620,Z2243,Z2243⟩,⟨(R u60 Z3067 60),(R (R Z7337 u24 24) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z931,Z4706,Z931,Z931⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5711,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z6828 u24 24) u64 64) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3392,(R (R Z7569 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3732,Z7688,(R u1 Z102 1)⟩,⟨Z1148,(R (R Z5215 u15 15) u79 79),Z1148,Z1148⟩,⟨(R u109 Z1905 109),Z6192,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),(R Z7015 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4028,Z7784,(R Z297 u78 78)⟩,⟨Z1384,Z5325,Z1384,Z1384⟩,⟨(R u109 Z2115 109),(R (R Z6482 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2942,Z7218,Z2942,Z2942⟩⟩,⟨⟨Z554,Z4422,Z554,Z554⟩,⟨(R u29 Z1501 29),Z5533,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),Z6668,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3182 u64 64),Z7375,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z971,Z4786,Z971,Z971⟩,⟨Z1752,Z5772,Z1752,Z1752⟩,⟨(R u113 Z2512 113),(R Z6855 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3455,(R Z7598 u108 108),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3569,(R (R (R Z7636 u24 24) u88 88) u108 108),(R u1 Z18 1)⟩,⟨(R Z1014 u24 24),Z4824,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1817 u103 103),(R (R Z5984 u24 24) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2549 113),Z6915,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z164,Z3799,(R Z7714 u108 108),Z164⟩,⟨Z1278,(R (R Z5241 u15 15) u79 79),Z1278,Z1278⟩,⟨Z1965,Z6288,Z1965,Z1965⟩,⟨(R u120 Z2775 120),(R Z7100 u108 108),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4216 u15 15) u79 79),(R Z7823 u108 108),(R Z375 u16 16)⟩,⟨Z1415,Z5375,Z1415,Z1415⟩,⟨(R Z2183 u108 108),Z6536,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2998 u124 124),(R Z7265 u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4528,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1557 29),Z5602,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2335 45),Z6770,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3263,(R (R Z7501 u24 24) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R (R Z7655 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R Z1040 u88 88),Z4862,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1833,Z6036,Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3876,(R Z7740 u64 64),(R u1 Z195 1)⟩,⟨Z1330,(R (R Z5263 u15 15) u79 79),Z1330,Z1330⟩,⟨(R u39 Z2001 39),Z6412,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2822 120),Z7126,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4250 u15 15) u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1451 76),Z5421,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2229,Z6578,Z2229,Z2229⟩,⟨(R Z3047 u124 124),(R Z7313 u108 108),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z907,Z4650,Z907,Z907⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5661,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6815,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3326,Z7519,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R u65 Z68 65)⟩,⟨(R Z1119 u24 24),(R (R Z5199 u15 15) u79 79),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1856,Z6092,Z1856,Z1856⟩,⟨(R u60 Z2648 60),(R Z6994 u108 108),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u14 Z265 14),Z3990,(R Z7769 u108 108),(R u14 Z265 14)⟩,⟨Z1357,(R (R Z5296 u15 15) u79 79),Z1357,Z1357⟩,⟨(R u120 Z2070 120),(R (R Z6458 u24 24) u88 88),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7162 u64 64),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u76 Z499 76),Z4326,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1489 93),Z5479,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2250 60),(R Z6632 u108 108),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7344,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z936,(R (R Z4771 u15 15) u79 79),Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5723,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2476 80),Z6833,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3412,(R (R Z7575 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,Z7693,(R u65 Z116 65)⟩,⟨(R Z1170 u24 24),(R (R Z5221 u15 15) u79 79),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1924,Z6212,Z1924,Z1924⟩,⟨Z2734,(R Z7020 u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u39 Z304 39),Z4044,(R Z7797 u108 108),(R u39 Z304 39)⟩,⟨Z1394,Z5340,Z1394,Z1394⟩,⟨(R u109 Z2128 109),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2958 60),(R (R Z7227 u24 24) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u76 Z593 76),Z4442,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1505 29),Z5550,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),(R Z6708 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3199,(R Z7379 u108 108),Z3199,Z3199⟩⟩,⟨⟨Z983,Z4790,Z983,Z983⟩,⟨Z1756,Z5797,Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z6861,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3489,(R Z7605 u108 108),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R (R Z7640 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z1019,Z4831,Z1019,Z1019⟩,⟨Z1821,Z5992,Z1821,Z1821⟩,⟨(R u113 Z2553 113),(R Z6925 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3823,Z7718,(R u76 Z172 76)⟩,⟨(R u93 Z1292 93),(R (R Z5247 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,(R (R Z6356 u24 24) u88 88),Z1969,Z1969⟩,⟨Z2779,(R (R Z7109 u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨Z380,(R (R Z4220 u15 15) u79 79),(R (R Z7831 u64 64) u108 108),Z380⟩,⟨(R u60 Z1422 60),Z5383,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2187,(R Z6544 u108 108),Z2187,Z2187⟩,⟨(R u60 Z3006 60),(R Z7272 u108 108),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),Z4550,(R u80 (R (R Z827 u78 78) u79 79) 80),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨(R u93 Z1580 93),Z5610,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6799 u108 108),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u120 Z3298 120),(R (R (R Z7505 u24 24) u88 88) u108 108),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R (R (R Z7660 u24 24) u88 88) u108 108),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),Z4871,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,Z6058,Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R (R Z6980 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,Z7745,(R u65 Z232 65)⟩,⟨Z1342,(R (R Z5270 u15 15) u79 79),Z1342,Z1342⟩,⟨(R u39 Z2034 39),(R Z6424 u108 108),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2867 120),(R Z7138 u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4256,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1468 29),Z5436,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2233,Z6596,Z2233,Z2233⟩,⟨Z3051,Z7323,Z3051,Z3051⟩⟩,⟨⟨Z922,Z4666,Z922,Z922⟩,⟨(R u80 Z1642 80),Z5674,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u109 Z2411 109),(R (R Z6820 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3337,(R Z7546 u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z87,Z3708,(R (R Z7678 u24 24) u88 88),Z87⟩,⟨Z1139,(R (R Z5206 u15 15) u79 79),Z1139,Z1139⟩,⟨(R Z1865 u108 108),(R (R Z6124 u24 24) u88 88),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2666 120),Z7001,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z283,Z4002,Z7774,Z283⟩,⟨Z1362,(R (R Z5302 u15 15) u79 79),Z1362,Z1362⟩,⟨(R u120 Z2075 120),(R (R (R Z6466 u24 24) u88 88) u108 108),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2893,(R Z7181 u108 108),Z2893,Z2893⟩⟩,⟨⟨(R Z510 u78 78),Z4346,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1493 93),Z5494,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2259 60),(R Z6644 u108 108),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7350,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z958,(R (R Z4775 u15 15) u79 79),Z958,Z958⟩,⟨Z1725,Z5736,Z1725,Z1725⟩,⟨(R u49 Z2498 49),Z6840,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3420,Z7579,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,Z7697,(R u65 Z126 65)⟩,⟨Z1191,(R (R Z5225 u15 15) u79 79),Z1191,Z1191⟩,⟨Z1940,Z6228,Z1940,Z1940⟩,⟨(R Z2755 u56 56),(R Z7026 u64 64),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4196 u15 15) u79 79),(R Z7801 u108 108),(R Z347 u79 79)⟩,⟨Z1401,Z5347,Z1401,Z1401⟩,⟨Z2150,Z6498,Z2150,Z2150⟩,⟨Z2978,Z7238,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z599 76),Z4462,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1509 29),Z5572,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2322 109),Z6723,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3208,Z7383,Z3208,Z3208⟩⟩,⟨⟨Z988,Z4797,Z988,Z988⟩,⟨Z1762,Z5810,Z1762,Z1762⟩,⟨(R u113 Z2521 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3498,(R Z7611 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R (R Z7644 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z1029,Z4840,Z1029,Z1029⟩,⟨Z1825,(R Z6002 u108 108),Z1825,Z1825⟩,⟨(R u113 Z2557 113),(R Z6958 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3860,(R Z7726 u64 64),(R u76 Z181 76)⟩,⟨Z1307,(R (R Z5252 u15 15) u79 79),Z1307,Z1307⟩,⟨Z1974,Z6392,Z1974,Z1974⟩,⟨(R u39 Z2801 39),(R (R Z7115 u24 24) u88 88),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4230 u15 15) u79 79),(R Z7841 u64 64),(R u80 Z388 80)⟩,⟨(R u60 Z1431 60),Z5389,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2193,Z6560,Z2193,Z2193⟩,⟨Z3037,(R (R Z7277 u64 64) u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4582,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1592 93),Z5633,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2360 109),(R Z6805 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u120 Z3310 120),(R (R Z7509 u24 24) u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,(R (R Z7664 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),Z4888,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1843,Z6066,Z1843,Z1843⟩,⟨(R u113 Z2612 113),(R Z6985 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z247,Z3885,(R Z7751 u108 108),Z247⟩,⟨Z1349,(R (R Z5276 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2041,Z6436,Z2041,Z2041⟩,⟨(R u120 Z2872 120),Z7150,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z459,Z4274,Z459,Z459⟩,⟨(R u29 Z1476 29),Z5455,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2238 u108 108),(R Z6604 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 Z3060 60),(R (R Z7333 u24 24) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z927,Z4686,Z927,Z927⟩,⟨(R Z1654 u88 88),Z5688,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2456 u64 64),(R (R Z6824 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3352,Z7554,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R (R Z7682 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R Z1144 u88 88),(R (R Z5210 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1869 u108 108),Z6182,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2678 u124 124),(R Z7009 u108 108),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z292,Z4014,(R Z7778 u108 108),Z292⟩,⟨Z1370,Z5317,Z1370,Z1370⟩,⟨(R u45 Z2084 45),(R (R Z6474 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2928 113),(R Z7208 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z542 76),Z4374,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1497 93),Z5519,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2300 45),(R (R Z6652 u64 64) u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7364,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z967,(R (R Z4782 u15 15) u79 79),Z967,Z967⟩,⟨Z1737,Z5746,Z1737,Z1737⟩,⟨(R u113 Z2508 113),(R Z6847 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3428,Z7583,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R Z7704 u64 64),(R u65 Z130 65)⟩,⟨(R Z1196 u88 88),(R (R Z5230 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1951,Z6250,Z1951,Z1951⟩,⟨(R u120 Z2764 120),(R (R Z7056 u24 24) u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z4203 u15 15) u79 79),Z7815,(R (R Z351 u79 79) u103 103)⟩,⟨Z1407,Z5356,Z1407,Z1407⟩,⟨Z2157,(R Z6506 u108 108),Z2157,Z2157⟩,⟨Z2990,Z7242,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4490,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1530 93),Z5587,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2326 109),Z6734,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3233 u64 64),(R (R Z7489 u24 24) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z993,Z4803,Z993,Z993⟩,⟨(R u39 Z1783 39),Z5845,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2525 49),(R Z6873 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3506,(R Z7615 u108 108),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3560,(R (R Z7633 u24 24) u88 88),(R u1 Z10 1)⟩,⟨Z1004,Z4814,Z1004,Z1004⟩,⟨(R Z1813 u103 103),(R (R Z5907 u24 24) u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2530 49),(R (R Z6905 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z160,Z3773,Z7710,Z160⟩,⟨Z1254,(R (R Z5237 u15 15) u79 79),Z1254,Z1254⟩,⟨Z1961,Z6272,Z1961,Z1961⟩,⟨(R u120 Z2772 120),Z7089,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z360,(R (R Z4211 u15 15) u79 79),(R Z7820 u108 108),Z360⟩,⟨Z1412,Z5368,Z1412,Z1412⟩,⟨Z2180,Z6524,Z2180,Z2180⟩,⟨(R Z2995 u124 124),(R Z7258 u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4518,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1553,Z5598,Z1553,Z1553⟩,⟨(R u45 Z2332 45),Z6746,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3259,Z7496,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R (R Z7652 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R Z1037 u88 88),Z4858,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1830,Z6020,Z1830,Z1830⟩,⟨(R u49 Z2578 49),(R (R Z6971 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3873,Z7735,(R u76 Z187 76)⟩,⟨Z1323,(R (R Z5259 u15 15) u79 79),Z1323,Z1323⟩,⟨(R u39 Z1987 39),Z6406,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2817 120),(R Z7121 u108 108),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4246 u15 15) u79 79),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u76 Z1445 76),Z5410,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2210,Z6572,Z2210,Z2210⟩,⟨Z3044,(R Z7291 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z883,Z4604,Z883,Z883⟩,⟨(R (R Z1628 u24 24) u64 64),Z5654,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2383 45),(R Z6811 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3320,(R Z7515 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R (R (R Z7669 u24 24) u88 88) u108 108),(R u65 Z65 65)⟩,⟨Z1114,(R (R Z5196 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1850,Z6078,Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R Z6991 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z3983 u15 15) u79 79),(R Z7762 u64 64),(R u14 Z262 14)⟩,⟨Z1354,(R (R Z5284 u15 15) u79 79),Z1354,Z1354⟩,⟨Z2067,(R (R Z6452 u24 24) u88 88),Z2067,Z2067⟩,⟨(R u120 Z2883 120),(R Z7155 u108 108),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u76 Z488 76),Z4308,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1486 93),Z5474,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2245 60),Z6624,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3068 60),(R (R Z7341 u24 24) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z932,(R (R Z4768 u15 15) u79 79),Z932,Z932⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5715,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6829,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3393,(R (R Z7570 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3733,Z7689,(R u1 Z103 1)⟩,⟨Z1161,(R (R Z5216 u15 15) u79 79),Z1161,Z1161⟩,⟨(R u109 Z1906 109),Z6196,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),(R Z7016 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4030,Z7785,(R Z298 u78 78)⟩,⟨Z1385,Z5330,Z1385,Z1385⟩,⟨(R u109 Z2116 109),(R (R Z6484 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2946,(R Z7220 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z558,Z4425,Z558,Z558⟩,⟨(R u29 Z1502 29),Z5536,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),Z6680,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3183,(R Z7376 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z979,Z4787,Z979,Z979⟩,⟨Z1753,Z5777,Z1753,Z1753⟩,⟨(R u113 Z2513 113),(R Z6856 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3456,Z7599,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R (R Z7637 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R Z1015 u24 24),Z4827,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1818,Z5986,Z1818,Z1818⟩,⟨(R u113 Z2550 113),(R (R Z6920 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3800,(R Z7715 u108 108),(R Z165 u12 12)⟩,⟨(R u93 Z1281 93),(R (R Z5242 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1966,Z6350,Z1966,Z1966⟩,⟨(R u120 Z2776 120),Z7101,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4217 u15 15) u79 79),(R Z7824 u108 108),(R (R Z377 u16 16) u24 24)⟩,⟨(R u60 Z1417 60),Z5376,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2184 u108 108),Z6538,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2999,Z7266,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4532,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1564 29),Z5603,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6793,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u120 Z3292 120),(R (R Z7502 u24 24) u88 88),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R (R Z7657 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R Z1041 u88 88),Z4863,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1834,Z6046,Z1834,Z1834⟩,⟨(R u49 Z2589 49),(R (R Z6976 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3877,(R Z7741 u108 108),(R u65 Z221 65)⟩,⟨Z1333,(R (R Z5266 u15 15) u79 79),Z1333,Z1333⟩,⟨Z2030,Z6414,Z2030,Z2030⟩,⟨Z2828,(R Z7127 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4251 u15 15) u79 79),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u76 Z1453 76),Z5426,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨Z2230,Z6580,Z2230,Z2230⟩,⟨(R Z3048 u124 124),Z7314,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z908,Z4652,Z908,Z908⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5662,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2394 45),(R Z6817 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3328,(R Z7521 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3697,(R (R Z7675 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z1127,(R (R Z5201 u15 15) u79 79),Z1127,Z1127⟩,⟨Z1857,Z6096,Z1857,Z1857⟩,⟨(R Z2651 u56 56),Z6995,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u14 Z267 14),Z3992,Z7770,(R u14 Z267 14)⟩,⟨Z1358,(R (R Z5297 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u120 Z2072 120),(R (R Z6460 u24 24) u88 88),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7171 u64 64),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u76 Z500 76),Z4334,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1490 93),Z5480,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2253,(R Z6636 u108 108),Z2253,Z2253⟩,⟨(R (R u60 Z3077 60) u64 64),Z7345,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z941,(R (R Z4772 u15 15) u79 79),Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5724,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2477 80),Z6834,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3413,(R (R Z7576 u24 24) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,Z7694,(R u65 Z117 65)⟩,⟨Z1186,(R (R Z5222 u15 15) u79 79),Z1186,Z1186⟩,⟨Z1934,Z6216,Z1934,Z1934⟩,⟨Z2742,(R (R Z7021 u64 64) u108 108),Z2742,Z2742⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4190 u15 15) u79 79),(R Z7798 u108 108),(R u39 Z310 39)⟩,⟨Z1395,Z5341,Z1395,Z1395⟩,⟨Z2133,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2133,Z2133⟩,⟨(R u60 Z2959 60),(R (R Z7232 u24 24) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u76 Z594 76),Z4446,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5552,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2319 109),(R (R Z6719 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3205,(R Z7380 u108 108),Z3205,Z3205⟩⟩,⟨⟨Z984,Z4792,Z984,Z984⟩,⟨Z1759,Z5800,Z1759,Z1759⟩,⟨(R u113 Z2517 113),(R Z6862 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3493,Z7606,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R (R Z7641 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z1023,Z4836,Z1023,Z1023⟩,⟨Z1822,Z5996,Z1822,Z1822⟩,⟨(R u113 Z2554 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3830,Z7720,(R u76 Z175 76)⟩,⟨(R u93 Z1293 93),(R (R Z5248 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1971,Z6360,Z1971,Z1971⟩,⟨Z2780,(R (R Z7110 u24 24) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4226 u15 15) u79 79),(R (R Z7832 u64 64) u108 108),(R u80 Z381 80)⟩,⟨Z1424,Z5384,Z1424,Z1424⟩,⟨(R Z2188 u108 108),Z6546,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u60 Z3008 60),(R Z7273 u108 108),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z830,Z4556,Z830,Z830⟩,⟨(R u93 Z1581 93),Z5618,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2356 109),Z6800,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u120 Z3299 120),(R (R Z7506 u24 24) u88 88),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R (R Z7661 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),Z4874,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,Z6060,Z1838,Z1838⟩,⟨(R u113 Z2603 113),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R Z7747 u64 64),(R u65 Z233 65)⟩,⟨Z1344,(R (R Z5271 u15 15) u79 79),Z1344,Z1344⟩,⟨(R u39 Z2035 39),Z6426,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2868 120),Z7139,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4262,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1472 29),Z5437,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2235,(R Z6598 u64 64),Z2235,Z2235⟩,⟨(R u60 Z3054 60),(R Z7325 u108 108),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z923,Z4668,Z923,Z923⟩,⟨(R u80 Z1644 80),Z5675,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2420 109),(R (R Z6821 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3339,(R Z7547 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3710,(R (R Z7679 u24 24) u88 88),Z88⟩,⟨Z1140,(R (R Z5207 u15 15) u79 79),Z1140,Z1140⟩,⟨(R Z1866 u108 108),Z6126,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2667 120),(R Z7002 u108 108),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z285,Z4006,(R Z7775 u64 64),Z285⟩,⟨Z1363,(R (R Z5305 u15 15) u79 79),Z1363,Z1363⟩,⟨(R u120 Z2076 120),(R (R (R Z6468 u24 24) u88 88) u108 108),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2916,Z7182,Z2916,Z2916⟩⟩,⟨⟨Z512,Z4350,Z512,Z512⟩,⟨(R u93 Z1494 93),Z5502,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2264 u12 12),(R Z6648 u108 108),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7361 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z959,(R (R Z4777 u15 15) u79 79),Z959,Z959⟩,⟨Z1733,Z5737,Z1733,Z1733⟩,⟨(R u49 Z2505 49),(R Z6841 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3422,Z7580,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R Z7698 u108 108),(R u65 Z127 65)⟩,⟨Z1192,(R (R Z5226 u15 15) u79 79),Z1192,Z1192⟩,⟨Z1943,Z6244,Z1943,Z1943⟩,⟨(R Z2757 u56 56),(R Z7035 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z4198 u15 15) u79 79),(R (R Z7802 u64 64) u108 108),(R (R Z348 u79 79) u103 103)⟩,⟨Z1403,Z5350,Z1403,Z1403⟩,⟨Z2151,Z6500,Z2151,Z2151⟩,⟨Z2979,Z7239,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4466,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5576,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2323 109),(R Z6724 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,Z7385,Z3209,Z3209⟩⟩,⟨⟨Z989,Z4798,Z989,Z989⟩,⟨Z1763,Z5816,Z1763,Z1763⟩,⟨Z2522,Z6869,Z2522,Z2522⟩,⟨Z3500,(R Z7612 u108 108),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R (R (R Z7645 u24 24) u88 88) u108 108),(R u65 Z27 65)⟩,⟨Z1030,Z4842,Z1030,Z1030⟩,⟨Z1826,(R Z6004 u108 108),Z1826,Z1826⟩,⟨(R u113 Z2558 113),(R (R Z6959 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3861,Z7730,(R u76 Z182 76)⟩,⟨Z1315,(R (R Z5253 u15 15) u79 79),Z1315,Z1315⟩,⟨Z1975,Z6396,Z1975,Z1975⟩,⟨(R u39 Z2803 39),(R (R Z7116 u24 24) u88 88),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4231 u15 15) u79 79),(R Z7842 u64 64),(R u80 Z390 80)⟩,⟨Z1440,Z5397,Z1440,Z1440⟩,⟨Z2197,Z6564,Z2197,Z2197⟩,⟨Z3038,Z7278,Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4586,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1594 93),Z5642,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2361 109),(R (R Z6806 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3313 u124 124),(R (R Z7510 u24 24) u88 88),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R (R Z7665 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R u93 Z1088 93),Z4903,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1844,Z6070,Z1844,Z1844⟩,⟨(R u113 Z2613 113),Z6986,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3886,(R (R Z7753 u64 64) u108 108),(R u14 Z249 14)⟩,⟨Z1350,(R (R Z5278 u15 15) u79 79),Z1350,Z1350⟩,⟨Z2043,Z6440,Z2043,Z2043⟩,⟨(R u120 Z2874 120),(R Z7151 u64 64),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u14 Z466 14),Z4280,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1477 29),Z5458,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2239 u108 108),Z6606,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 Z3061 60),(R (R Z7334 u24 24) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z928,Z4688,Z928,Z928⟩,⟨Z1659,Z5691,Z1659,Z1659⟩,⟨(R Z2457 u16 16),(R (R Z6825 u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3355,(R Z7556 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3725,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u1 Z92 1)⟩,⟨(R Z1145 u88 88),(R (R Z5211 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1870 u108 108),Z6184,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2682 49),Z7010,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4016,(R Z7779 u108 108),(R Z294 u78 78)⟩,⟨Z1374,Z5318,Z1374,Z1374⟩,⟨(R u45 Z2096 45),(R (R Z6476 u24 24) u88 88),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2933 113),Z7209,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z546 76),Z4378,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1498 93),Z5521,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2302 45),Z6656,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7367,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z968,(R (R Z4783 u15 15) u79 79),Z968,Z968⟩,⟨Z1749,Z5752,Z1749,Z1749⟩,⟨(R u113 Z2509 113),Z6848,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3451,Z7585,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z139,Z3764,(R Z7705 u108 108),Z139⟩,⟨(R Z1197 u88 88),(R (R Z5233 u15 15) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1954,Z6252,Z1954,Z1954⟩,⟨Z2768,Z7060,Z2768,Z2768⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4206 u15 15) u79 79),(R Z7816 u64 64),(R (R Z352 u79 79) u103 103)⟩,⟨Z1408,Z5358,Z1408,Z1408⟩,⟨Z2159,(R Z6508 u108 108),Z2159,Z2159⟩,⟨Z2991,Z7245,Z2991,Z2991⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4492,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1531 93),Z5589,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2328 109),Z6735,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3234 u64 64),Z7490,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z997,Z4804,Z997,Z997⟩,⟨Z1789,Z5846,Z1789,Z1789⟩,⟨(R u49 Z2526 49),(R Z6877 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3512,(R (R Z7617 u64 64) u108 108),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3563,(R (R Z7634 u24 24) u88 88),(R u1 Z11 1)⟩,⟨Z1005,Z4816,Z1005,Z1005⟩,⟨(R Z1814 u103 103),Z5978,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2531 49),(R Z6910 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3793,(R Z7711 u64 64),(R Z162 u12 12)⟩,⟨(R u29 Z1255 29),(R (R Z5238 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1962,Z6278,Z1962,Z1962⟩,⟨(R u120 Z2773 120),(R (R Z7095 u24 24) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z366,(R (R Z4214 u15 15) u79 79),(R Z7821 u108 108),Z366⟩,⟨Z1413,Z5371,Z1413,Z1413⟩,⟨Z2181,Z6528,Z2181,Z2181⟩,⟨(R Z2996 u124 124),Z7259,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4520,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1554 29),Z5599,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6747 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3260,Z7498,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R (R (R Z7653 u24 24) u88 88) u108 108),(R u65 Z34 65)⟩,⟨(R Z1038 u88 88),Z4859,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1831,Z6024,Z1831,Z1831⟩,⟨(R u49 Z2579 49),(R (R Z6973 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z190,Z3874,Z7736,Z190⟩,⟨Z1327,(R (R Z5261 u15 15) u79 79),Z1327,Z1327⟩,⟨(R u39 Z1996 39),Z6408,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2818 120),Z7122,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z406,(R (R Z4247 u15 15) u79 79),Z406,Z406⟩,⟨(R u76 Z1447 76),Z5411,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2211,(R Z6574 u108 108),Z2211,Z2211⟩,⟨Z3045,(R (R Z7308 u24 24) u88 88),Z3045,Z3045⟩⟩,⟨⟨Z894,Z4614,Z894,Z894⟩,⟨(R (R Z1629 u16 16) u64 64),Z5656,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6812,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3323,Z7516,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R (R (R Z7670 u24 24) u88 88) u108 108),(R u65 Z66 65)⟩,⟨(R Z1116 u24 24),(R (R Z5197 u15 15) u79 79),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1851,Z6080,Z1851,Z1851⟩,⟨Z2626,Z6992,Z2626,Z2626⟩⟩,⟨⟨Z263,(R (R Z3984 u15 15) u79 79),Z7763,Z263⟩,⟨Z1355,(R (R Z5292 u15 15) u79 79),Z1355,Z1355⟩,⟨(R u120 Z2068 120),(R (R Z6454 u24 24) u88 88),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2887 120),(R (R Z7157 u64 64) u108 108),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u76 Z489 76),Z4318,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1487 93),Z5475,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2247,(R Z6628 u64 64),Z2247,Z2247⟩,⟨(R u60 Z3072 60),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z933,(R (R Z4769 u15 15) u79 79),Z933,Z933⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5718,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2470 80),Z6831,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3395,(R (R (R Z7571 u24 24) u88 88) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R Z7690 u108 108),(R u1 Z104 1)⟩,⟨Z1167,(R (R Z5217 u15 15) u79 79),Z1167,Z1167⟩,⟨(R u109 Z1917 109),Z6204,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2720 113),(R Z7017 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4032,(R Z7786 u64 64),(R Z299 u78 78)⟩,⟨Z1388,Z5335,Z1388,Z1388⟩,⟨(R u109 Z2121 109),(R (R Z6486 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2947 60),Z7221,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z564 u79 79),Z4426,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5537,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2316 109),Z6692,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3195,(R Z7377 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z980,Z4788,Z980,Z980⟩,⟨Z1754,Z5788,Z1754,Z1754⟩,⟨(R u113 Z2514 113),Z6857,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3458,Z7602,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R (R Z7638 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z1017,Z4828,Z1017,Z1017⟩,⟨Z1819,Z5988,Z1819,Z1819⟩,⟨(R u113 Z2551 113),Z6923,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3811,(R Z7716 u108 108),(R Z166 u12 12)⟩,⟨(R u93 Z1286 93),(R (R Z5245 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,Z6352,Z1967,Z1967⟩,⟨Z2777,Z7103,Z2777,Z2777⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4218 u15 15) u79 79),(R (R Z7826 u64 64) u108 108),(R (R Z378 u16 16) u24 24)⟩,⟨Z1418,Z5380,Z1418,Z1418⟩,⟨(R Z2185 u108 108),Z6540,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 Z3000 60),Z7269,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4534,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1566 29),Z5606,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),(R (R Z6794 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3293,(R (R Z7503 u24 24) u88 88),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R (R Z7658 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z1042,Z4866,Z1042,Z1042⟩,⟨Z1835,(R (R Z6054 u24 24) u88 88),Z1835,Z1835⟩,⟨(R u49 Z2590 49),(R (R Z6978 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3878,Z7742,(R u65 Z226 65)⟩,⟨Z1335,(R (R Z5267 u15 15) u79 79),Z1335,Z1335⟩,⟨(R u39 Z2031 39),Z6416,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2831,Z7134,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4252 u15 15) u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u76 Z1456 76),Z5433,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨Z2231,Z6586,Z2231,Z2231⟩,⟨(R Z3049 u124 124),(R (R Z7320 u24 24) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z920,Z4654,Z920,Z920⟩,⟨(R u80 Z1638 80),Z5671,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6818 u24 24) u88 88),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3331,(R Z7532 u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3706,(R (R Z7676 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z1128,(R (R Z5202 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1860,Z6118,Z1860,Z1860⟩,⟨(R u120 Z2660 120),Z6998,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z276,Z3998,Z7771,Z276⟩,⟨Z1359,(R (R Z5298 u15 15) u79 79),Z1359,Z1359⟩,⟨(R u120 Z2073 120),(R (R Z6462 u24 24) u88 88),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z7176 u24 24) u88 88),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u76 Z501 76),Z4336,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1491 93),Z5488,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2254 60),(R Z6638 u108 108),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7346 u108 108),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z953,(R (R Z4773 u15 15) u79 79),Z953,Z953⟩,⟨Z1712,Z5732,Z1712,Z1712⟩,⟨(R u80 Z2481 80),(R Z6838 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3417,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,Z7695,(R u65 Z118 65)⟩,⟨Z1187,(R (R Z5223 u15 15) u79 79),Z1187,Z1187⟩,⟨Z1936,Z6220,Z1936,Z1936⟩,⟨Z2743,Z7024,Z2743,Z2743⟩⟩,⟨⟨Z329,(R (R Z4194 u15 15) u79 79),(R Z7799 u108 108),Z329⟩,⟨Z1396,Z5342,Z1396,Z1396⟩,⟨Z2136,Z6494,Z2136,Z2136⟩,⟨(R u60 Z2962 60),(R (R Z7235 u24 24) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4450,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1507 29),Z5554,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2320 109),Z6720,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3206,(R Z7381 u108 108),Z3206,Z3206⟩⟩,⟨⟨Z985,Z4793,Z985,Z985⟩,⟨Z1760,Z5802,Z1760,Z1760⟩,⟨(R u113 Z2518 113),(R Z6863 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3495,Z7607,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R (R (R Z7642 u24 24) u64 64) u88 88),(R u65 Z24 65)⟩,⟨Z1024,Z4837,Z1024,Z1024⟩,⟨Z1823,Z5998,Z1823,Z1823⟩,⟨(R u113 Z2555 113),Z6956,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3833,Z7721,(R u76 Z176 76)⟩,⟨(R u93 Z1299 93),(R (R Z5249 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1972,Z6368,Z1972,Z1972⟩,⟨Z2785,(R (R (R Z7111 u24 24) u88 88) u108 108),Z2785,Z2785⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4227 u15 15) u79 79),(R Z7836 u64 64),(R u80 Z384 80)⟩,⟨(R u60 Z1426 60),Z5385,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2189,Z6548,Z2189,Z2189⟩,⟨(R u60 Z3009 60),(R Z7274 u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4568,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1583 93),Z5619,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2357 109),Z6801,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u120 Z3304 120),(R (R Z7507 u24 24) u88 88),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R (R Z7662 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),Z4875,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1839,Z6062,Z1839,Z1839⟩,⟨(R u113 Z2604 113),Z6982,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R Z7748 u108 108),(R u65 Z239 65)⟩,⟨Z1347,(R (R Z5272 u15 15) u79 79),Z1347,Z1347⟩,⟨(R u39 Z2037 39),Z6428,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2869 120),(R Z7145 u108 108),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u65 Z452 65),Z4266,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1473 29),Z5438,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2236 u108 108),(R Z6600 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 Z3055 60),Z7326,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z924,Z4670,Z924,Z924⟩,⟨(R u80 Z1648 80),Z5678,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2435,(R (R (R Z6822 u24 24) u88 88) u108 108),Z2435,Z2435⟩,⟨Z3341,(R Z7549 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3713,(R (R Z7680 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R Z1142 u88 88),(R (R Z5208 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1867,Z6148,Z1867,Z1867⟩,⟨Z2670,Z7003,Z2670,Z2670⟩⟩,⟨⟨Z286,Z4008,(R Z7776 u108 108),Z286⟩,⟨Z1368,(R (R Z5306 u15 15) u79 79),Z1368,Z1368⟩,⟨(R Z2078 u103 103),(R (R Z6470 u24 24) u88 88),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u113 Z2921 113),Z7202,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4352,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1495 93),Z5511,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2297 45),(R (R Z6650 u64 64) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7362,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z960,(R (R Z4778 u15 15) u79 79),Z960,Z960⟩,⟨Z1735,Z5738,Z1735,Z1735⟩,⟨(R u113 Z2506 113),Z6842,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3424,(R Z7581 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,Z7699,(R u65 Z128 65)⟩,⟨Z1193,(R (R Z5228 u15 15) u79 79),Z1193,Z1193⟩,⟨Z1946,(R (R Z6246 u24 24) u88 88),Z1946,Z1946⟩,⟨(R u120 Z2762 120),(R Z7046 u108 108),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4201 u15 15) u79 79),Z7805,(R Z349 u103 103)⟩,⟨Z1404,Z5353,Z1404,Z1404⟩,⟨Z2152,Z6502,Z2152,Z2152⟩,⟨Z2982,Z7240,Z2982,Z2982⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4470,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1527 93),Z5579,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2324 109),Z6729,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,Z7386,Z3211,Z3211⟩⟩,⟨⟨Z991,Z4800,Z991,Z991⟩,⟨Z1765,Z5838,Z1765,Z1765⟩,⟨(R u49 Z2523 49),Z6871,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3503,(R Z7613 u108 108),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3618,(R (R Z7646 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z1031,Z4848,Z1031,Z1031⟩,⟨Z1827,Z6006,Z1827,Z1827⟩,⟨Z2574,Z6963,Z2574,Z2574⟩⟩,⟨⟨(R u76 Z184 76),Z3864,(R Z7731 u64 64),(R u76 Z184 76)⟩,⟨Z1317,(R (R Z5256 u15 15) u79 79),Z1317,Z1317⟩,⟨Z1976,(R (R Z6402 u24 24) u88 88),Z1976,Z1976⟩,⟨(R u39 Z2804 39),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z392,(R (R Z4234 u15 15) u79 79),(R Z7852 u64 64),Z392⟩,⟨Z1441,Z5398,Z1441,Z1441⟩,⟨Z2198,(R Z6566 u64 64),Z2198,Z2198⟩,⟨Z3041,Z7280,Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4596,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1604 u79 79),Z5645,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2363 109),Z6807,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3317,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R (R (R Z7666 u24 24) u64 64) u88 88),(R u65 Z62 65)⟩,⟨Z1095,(R (R Z5193 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1845,Z6072,Z1845,Z1845⟩,⟨(R u113 Z2614 113),Z6987,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3911,Z7754,(R u14 Z255 14)⟩,⟨Z1351,(R (R Z5279 u15 15) u79 79),Z1351,Z1351⟩,⟨Z2045,Z6444,Z2045,Z2045⟩,⟨(R u120 Z2877 120),(R Z7152 u108 108),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u14 Z477 14),Z4288,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5459,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R Z2240 u108 108),Z6608,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u60 Z3062 60),(R (R Z7335 u24 24) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z929,Z4702,Z929,Z929⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5700,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6826 u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3357,(R Z7565 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3726,(R (R Z7685 u24 24) u88 88),(R u1 Z99 1)⟩,⟨Z1146,(R (R Z5212 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1871,(R (R Z6186 u24 24) u88 88),Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z7013,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4022,(R (R Z7781 u64 64) u108 108),(R Z295 u78 78)⟩,⟨Z1380,Z5320,Z1380,Z1380⟩,⟨Z2107,(R (R Z6478 u24 24) u88 88),Z2107,Z2107⟩,⟨(R u113 Z2934 113),(R (R Z7215 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z547 76),Z4400,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1499 93),Z5527,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6660,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3158,(R Z7370 u108 108),Z3158,Z3158⟩⟩,⟨⟨Z969,Z4784,Z969,Z969⟩,⟨Z1750,Z5754,Z1750,Z1750⟩,⟨(R u113 Z2510 113),(R Z6849 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3452,Z7589,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z7706,Z141⟩,⟨(R Z1198 u88 88),(R (R Z5234 u15 15) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1956,Z6260,Z1956,Z1956⟩,⟨Z2769,(R Z7061 u108 108),Z2769,Z2769⟩⟩,⟨⟨Z353,(R (R Z4207 u15 15) u79 79),(R Z7817 u64 64),Z353⟩,⟨Z1409,Z5362,Z1409,Z1409⟩,⟨Z2170,Z6510,Z2170,Z2170⟩,⟨Z2992,(R Z7247 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4494,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1533 93),Z5591,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2329,(R (R Z6736 u24 24) u88 88),Z2329,Z2329⟩,⟨(R Z3235 u64 64),Z7492,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z998,Z4806,Z998,Z998⟩,⟨Z1799,Z5852,Z1799,Z1799⟩,⟨(R u49 Z2527 49),(R Z6882 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3528,Z7619,Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38785 ok38785)
