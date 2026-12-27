import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s37674 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506485) (lf 936826794798612494) (lf 57349)) (node (lf 59926403964941) (lf 138551552344136) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933166964805) (lf 7896017207143898185774) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 828744803063103510) (lf 16443547813) (lf 16443547813))) (node (node (lf 9195012228) (lf 3514795) (lf 8781442895090918227990) (lf 9195012228)) (node (lf 1369129474381430800) (lf 963864884028997648) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14027382927) (lf 963869282075738164) (lf 14027382927) (lf 14027382927)) (node (lf 9298226494919463764140) (lf 1130538759554515012) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220629) (lf 123156241842192) (lf 9076734923155465437220) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 774706002158518302) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881943) (lf 1144019866924679232) (lf 122610110881943) (lf 122610110881943)) (node (lf 13798732086115580952630) (lf 8707601867903835865096) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 15033958558) (lf 1135002774548742190) (lf 9076689904751377694788) (lf 15033958558)) (node (lf 16980091053) (lf 9298122870339612098590) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 1080987070233313366) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 7305649320498383061004) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3473729) (lf 9002758786880050085908) (lf 1597587)) (node (lf 130304007577765) (lf 123151745450051) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933703852041) (lf 864786791604420654) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 90166933094427) (lf 16040911015) (lf 16040911015))) (node (node (lf 11610988683) (lf 3162479) (lf 9076680872263355498518) (lf 11610988683)) (node (lf 7717969971) (lf 131953475354640) (lf 7717969971) (lf 7717969971)) (node (lf 53331750395977) (lf 9298122882434240004148) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114734831) (lf 138003205652568) (lf 17114734831) (lf 17114734831))) (node (node (lf 118209782145171) (lf 810734798842003486) (lf 7231952435987167510576) (lf 118209782145171)) (node (lf 1515577) (lf 1080959578684112926) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 1080987068756918336) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577896633) (lf 828737105206640648) (lf 16577896633) (lf 16577896633))) (node (node (lf 12148056197) (lf 1135006073083625524) (lf 936857581124190278) (lf 12148056197)) (node (lf 17114341567) (lf 7896017206044386557996) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 1130500272620437512) (lf 1843297) (lf 1843297)) (node (lf 3375377) (lf 882782499758440460) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3457353) (lf 7674737328758622568468) (lf 13221568645)) (node (lf 34637904994319) (lf 1144031961552699459) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928820162629) (lf 9298077843139431333934) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 1130511270421233712) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671480971) (lf 3342711) (lf 6789149506826970382372) (lf 10671480971)) (node (lf 64324987297813) (lf 131954280759312) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 100061195862070) (lf 14430134419) (lf 14430134419)) (node (lf 132507124990128) (lf 6789032397843495747592) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3825377289) (lf 131952335372318) (lf 7969930285327948841008) (lf 3825377289)) (node (lf 499755) (lf 8264961087021922041886) (lf 499755) (lf 499755)) (node (lf 761883) (lf 1135024762163740744) (lf 761883) (lf 761883)) (node (lf 2072701) (lf 9076689871766028861448) (lf 2072701) (lf 2072701))) (node (node (lf 15503646887) (lf 107215269199936) (lf 1062963868517335120) (lf 15503646887)) (node (lf 565315) (lf 1080969475228434476) (lf 565315) (lf 565315)) (node (lf 876611) (lf 1130500272888872972) (lf 876611) (lf 876611)) (node (lf 3440927) (lf 7674521152677973508110) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3359063) (lf 6789140491931134230550) (lf 4764917767)) (node (lf 131403384971407) (lf 139654084452478) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724033677) (lf 9372080992216517935150) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 1130533261190987832) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44533509398537) (lf 89620801110032) (lf 7305739405685070168100) (lf 44533509398537)) (node (lf 9002857885867424759956) (lf 117653516222480) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254343) (lf 8265105215404137693238) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329169461) (lf 666607518621007880) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1810573) (lf 1135014320024813612) (lf 7674737348549831868472) (lf 1810573)) (node (lf 1548349) (lf 131951999123486) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 9371909871923351961676) (lf 2056403) (lf 2056403)) (node (lf 1148555360443678910) (lf 9076861008551869251592) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 101166882275492) (lf 1135012670153392192) (lf 101166882275492) (lf 101166882275492)) (node (lf 112163408068740) (lf 131952938745900) (lf 112163408068740) (lf 112163408068740)) (node (lf 1990819) (lf 675621316220600340) (lf 1990819) (lf 1990819)) (node (lf 3391789) (lf 9076536752677232869390) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 6493929535256949604372) (lf 1138821)) (node (lf 59926403915789) (lf 963882476215304259) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874311) (lf 9371756733043346669614) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 1130517865746268182) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3309923) (lf 7674674279463350894614) (lf 9597722763)) (node (lf 12953460911) (lf 1144008871808172048) (lf 12953460911) (lf 12953460911)) (node (lf 13624729743) (lf 1144013269854912564) (lf 13624729743) (lf 13624729743)) (node (lf 69826438291503) (lf 138001997692998) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 98966046916740) (lf 16106676240) (lf 9076861023945032040484) (lf 98966046916740)) (node (lf 100617327796375) (lf 8264916051025648255006) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 1080976073640476736) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114783975) (lf 7969741112153366380552) (lf 17114783975) (lf 17114783975))) (node (node (lf 1351843) (lf 1144021519413788718) (lf 9002947964452679057476) (lf 1351843)) (node (lf 4362592303) (lf 9371954882630858309662) (lf 4362592303) (lf 4362592303)) (node (lf 8523604055) (lf 1144046261109768278) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 9002749775282748817420) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 9002803822876323872788) (lf 1409359877)) (node (lf 130303739076749) (lf 16107724884) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135754527527676485861384) (lf 9298023799943902789678) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1108016365720617126) (lf 1130511269750145062) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112711552835717) (lf 3342703) (lf 7969930271034297679894) (lf 112711552835717)) (node (lf 12282388627) (lf 100060390408208) (lf 12282388627) (lf 12282388627)) (node (lf 1513254010118275088) (lf 9371954894725486215220) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 140203773485231) (lf 138004547862632) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 819742003734659206) (lf 864777994370547742) (lf 828759095439196208) (lf 819742003734659206)) (node (lf 4362543157) (lf 810734799177547806) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 1144046259633373248) (lf 6510288983) (lf 6510288983)) (node (lf 16510779576) (lf 7969876220142187741192) (lf 16510779576) (lf 16510779576))) (node (node (lf 8412526040113556504708) (lf 963870386754863158) (lf 972886378143219782) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 9371756731943835041836) (lf 12819226783) (lf 12819226783)) (node (lf 123709890961617) (lf 1130517864806744072) (lf 123709890961617) (lf 123709890961617)) (node (lf 3490065) (lf 7969930265536739541004) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 7969930269934786052116) (lf 11074183301)) (node (lf 61026049777679) (lf 131956429316192) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 131953072963630) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 96764002959387) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 3375485) (lf 747687705076613156) (lf 11745222791)) (node (lf 93091568007182266614972436) (lf 5637734416) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 64327403610181) (lf 1135007169977581622) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 7969624018563054534664) (lf 7986913395) (lf 7986913395))) (node (node (lf 1261038683465875464) (lf 1134993975838007326) (lf 972874283515314224) (lf 1261038683465875464)) (node (lf 94905178124558540946620442) (lf 864777994706092062) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 680011) (lf 1144037459110920264) (lf 680011) (lf 680011)) (node (lf 114852565098911132447113276) (lf 8781587002582412951560) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 127005338427527) (lf 105564055699520) (lf 9076861048134287851600) (lf 127005338427527)) (node (lf 1614019) (lf 1008900880974020652) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 1130512367516958732) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 9076473702282449567758) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3539287) (lf 738672809240461334) (lf 11208302727)) (node (lf 8781505959783715651750) (lf 783713199668314128) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 8264961099116549947444) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823917) (lf 1130537659237564472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10035389090457605750792) (lf 100066497314832) (lf 7305793448880598712356) (lf 10035389090457605750792)) (node (lf 1499191) (lf 139646433132560) (lf 1499191) (lf 1499191)) (node (lf 65427317907527) (lf 1080987068085829686) (lf 65427317907527) (lf 65427317907527)) (node (lf 16443662517) (lf 6124994647185017716744) (lf 16443662517) (lf 16443662517))) (node (node (lf 10551960965571011592206) (lf 819750800632234030) (lf 7969930289725995352120) (lf 10551960965571011592206)) (node (lf 4094074925) (lf 7896125284738862252062) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 1135039061183922252) (lf 6510321749) (lf 6510321749)) (node (lf 8523849825) (lf 7969633027961332547596) (lf 8523849825) (lf 8523849825))) (node (node (lf 101166882259080) (lf 1144019866924638272) (lf 101166882259080) (lf 101166882259080)) (node (lf 1630279) (lf 1080981569856520236) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 828743699054944276) (lf 7852597349) (lf 7852597349)) (node (lf 3522861) (lf 828740403741523982) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 9002686729286012026900) (lf 1138823)) (node (lf 90673421238059478307651596) (lf 131955086164035) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259986953) (lf 819750795330633774) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 1130533258909286422) (lf 7986864231) (lf 7986864231))) (node (node (lf 909820592747806859) (lf 3228009) (lf 8781478923887937257494) (lf 909820592747806859)) (node (lf 16174686381) (lf 1008901980485435408) (lf 16174686381) (lf 16174686381)) (node (lf 16040845455) (lf 1080976072835170356) (lf 16040845455) (lf 16040845455)) (node (lf 1648386740300070958) (lf 1130538759688732742) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 3691241495) (lf 138551552344080) (lf 7674728331454972461094) (lf 3691241495)) (node (lf 135802505322647) (lf 6641611579735509680158) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 1008911876090396736) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 7305703361494888349704) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351717) (lf 918833285130903604) (lf 8781623064364780814404) (lf 1351717)) (node (lf 4228309023) (lf 7084333445201925619756) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 9372081019704308629600) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 7674638245168773726220) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 8707691946493453205524) (lf 2483134469)) (node (lf 8707709976289488486540) (lf 139646433132611) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679563) (lf 1008901980485648430) (lf 1679563) (lf 1679563)) (node (lf 197919140266056) (lf 137999850209318) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 25840603766799) (lf 3277173) (lf 9076734915458884042774) (lf 25840603766799)) (node (lf 1482805) (lf 131953609588752) (lf 1482805) (lf 1482805)) (node (lf 15101206733) (lf 864791188845625398) (lf 15101206733) (lf 15101206733)) (node (lf 16040911023) (lf 1130537662727225452) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870386419851398) (lf 89620801552414) (lf 7305793455477668479024) (lf 963870386419851398)) (node (lf 12953526455) (lf 1080962877219045406) (lf 12953526455) (lf 12953526455)) (node (lf 5973385289) (lf 1135019264605519944) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 9002893888271801679880) (lf 2056315) (lf 2056315))) (node (node (lf 10847144912193109418018) (lf 1008913531129298998) (lf 1062958370959196230) (lf 10847144912193109418018)) (node (lf 1581121) (lf 8264961094718503436332) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764496) (lf 74775045931016) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375385) (lf 1107962482066784268) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 9002983966861419020308) (lf 1006706695)) (node (lf 91277957943850287122137102) (lf 1144037461594194016) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939107644646129676) (lf 1080981569990737966) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792429613) (lf 1130538758212337712) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 26939175854093) (lf 3473789) (lf 7674638258362913259556) (lf 26939175854093)) (node (lf 134702322573461) (lf 138546787188752) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 8265060179407863906358) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 7969633025762309292040) (lf 16577880275) (lf 16577880275))) (node (node (lf 1261056277933621256) (lf 1144021518340046878) (lf 9003074054247129382960) (lf 1261056277933621256)) (node (lf 2056381) (lf 8265006123018195828766) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 963882476215369804) (lf 1827037) (lf 1827037)) (node (lf 1139548161054572732) (lf 8707836055084459556872) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 11208532105) (lf 963877535526600768) (lf 9076861052532334362712) (lf 11208532105)) (node (lf 1613893) (lf 918828887621337132) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 1130500273023090702) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 7231862345302922264590) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3473755) (lf 6494001593950499291158) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 86867055984656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 864790089333997620) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 936856482887630916) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 82814444134824463330082835) (lf 105557613084688) (lf 7674737337554715590692) (lf 82814444134824463330082835)) (node (lf 65424767508519) (lf 1144031961552699408) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151174) (lf 1144046258962284598) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513980596) (lf 7674521149379438624776) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12819095703) (lf 963865988708352046) (lf 1107986671322595384) (lf 12819095703)) (node (lf 12953559221) (lf 9371864810638310735902) (lf 12953559221) (lf 12953559221)) (node (lf 8389369941) (lf 1135024762163740756) (lf 8389369941) (lf 8389369941)) (node (lf 211114689265760) (lf 6493929530858903093260) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 11745468587) (lf 117653516124195) (lf 11745468587) (lf 11745468587)) (node (lf 12027736542807803314182) (lf 9298167914032467279916) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693637) (lf 1130517865612050452) (lf 7315693637) (lf 7315693637)) (node (lf 3457327) (lf 7305793436785970806798) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 7305649324896429572116) (lf 1204363)) (node (lf 130304007577771) (lf 1144026466477916236) (lf 130304007577771) (lf 130304007577771)) (node (lf 57730333745221) (lf 9297978763947629002798) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 792723697592205339) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740152582149) (lf 3506539) (lf 7969876227838769135638) (lf 24740152582149)) (node (lf 1466419) (lf 864790088797028368) (lf 1466419) (lf 1466419)) (node (lf 1071978771065159822) (lf 131953475616820) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507192090799) (lf 138002668781648) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47830836371475) (lf 774706001822973982) (lf 7969885243834116915238) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 7527055295275178770462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 8265105220901695832128) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323383) (lf 7231952413996934955016) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10773348927598900822020) (lf 1008905279020490804) (lf 1098986069003403332) (lf 10773348927598900822020)) (node (lf 8523341855) (lf 9297942734051098345516) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 1130484879457419272) (lf 14967038111) (lf 14967038111)) (node (lf 3195149) (lf 7969822179145682452492) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 7969876226739257507860) (lf 4630814725)) (node (lf 26941189349415) (lf 131955757334595) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663115) (lf 918829987132964910) (lf 1663115) (lf 1663115)) (node (lf 7449960523) (lf 1130538757541249062) (lf 7449960523) (lf 7449960523))) (node (node (lf 9961448981879765196810) (lf 3228023) (lf 1071939182069088278) (lf 9961448981879765196810)) (node (lf 64324987412517) (lf 918839882200645648) (lf 64324987412517) (lf 64324987412517)) (node (lf 131956429430988) (lf 8265006136212335362102) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192107185) (lf 5460866824533992112136) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5972877333) (lf 1008893184392323102) (lf 8707746005082144538672) (lf 5972877333)) (node (lf 12953526453) (lf 819741998432305182) (lf 12953526453) (lf 12953526453)) (node (lf 778333) (lf 138546787287112) (lf 778333) (lf 778333)) (node (lf 2072827) (lf 891787499989942280) (lf 2072827) (lf 2072827))) (node (node (lf 12282355879) (lf 1144014371850010678) (lf 9076861042636729712710) (lf 12282355879)) (node (lf 12953575601) (lf 7527136367765052981292) (lf 12953575601) (lf 12953575601)) (node (lf 827459) (lf 1130537656016338952) (lf 827459) (lf 827459)) (node (lf 3490073) (lf 6051207674188580175886) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543626759) (lf 3424597) (lf 9076861015148939018260) (lf 1543626759)) (node (lf 97318524477583) (lf 138554572243011) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886871749) (lf 9298167915131978907694) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091627) (lf 1130517868027969592) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44533509398543) (lf 3473791) (lf 8781442902787499622436) (lf 44533509398543)) (node (lf 134702859460757) (lf 1008918473160097808) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974708232082422267924) (lf 1008906378532257846) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007157) (lf 7231790284410349322248) (lf 2007157) (lf 2007157))) (node (node (lf 1220749) (lf 1008900880973979692) (lf 7969876246530466807864) (lf 1220749)) (node (lf 1466539) (lf 918821190503039006) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 1144026463994544204) (lf 1827027) (lf 1827027)) (node (lf 8523800687) (lf 1071931485487693832) (lf 8523800687) (lf 8523800687))) (node (node (lf 12416589989) (lf 1008913531800387648) (lf 12416589989) (lf 12416589989)) (node (lf 97926681079912863791333380) (lf 9298077842039919706156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1130517865209397262) (lf 1990891) (lf 1990891)) (node (lf 3260711) (lf 738668411193950222) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122313) (lf 3408225) (lf 747680008495218710) (lf 1122313)) (node (lf 35737416622097) (lf 1134993975837704208) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040730827) (lf 8265006135112823734324) (lf 16040730827) (lf 16040730827)) (node (lf 9298240007368016167116) (lf 138001863475268) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12013723795) (lf 5637693456) (lf 936838889426518052) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 138554572242960) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748167) (lf 963875879145504832) (lf 119311441748167) (lf 119311441748167)) (node (lf 13798732086116386390102) (lf 9076473698983914684424) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 999903581552427150) (lf 1008901980485607470) (lf 891820485338775620) (lf 999903581552427150)) (node (lf 12685058221) (lf 1134993975838146590) (lf 12685058221) (lf 12685058221)) (node (lf 1843421) (lf 1144037459110920276) (lf 1843421) (lf 1843421)) (node (lf 3195139) (lf 6125057699778824273932) (lf 3195139) (lf 3195139))) (node (node (lf 15772016811) (lf 16106717251) (lf 15772016811) (lf 15772016811)) (node (lf 14430036103) (lf 9372080991117006307372) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 1130538756333289492) (lf 16443613413) (lf 16443613413)) (node (lf 3375413) (lf 7674737325460087685134) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 90119) (lf 3522869) (lf 972855591817641998) (lf 90119)) (node (lf 26941055082509) (lf 139646433034307) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 8264952088618760306734) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 1130504671606538262) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3539297) (lf 9002803823975835500566) (lf 1138699)) (node (lf 11879702701) (lf 1008900880973791248) (lf 11879702701) (lf 11879702701)) (node (lf 16040845521) (lf 1008905279020531764) (lf 16040845521) (lf 16040845521)) (node (lf 9298240007367613317292) (lf 1130517868967493702) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5704687637) (lf 123151745310736) (lf 972867686445547556) (lf 5704687637)) (node (lf 93696104730988573316399126) (lf 7527046288075924013086) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415303) (lf 918839882737614912) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783987) (lf 7231871349203642138632) (lf 17114783987) (lf 17114783987))) (node (node (lf 303139) (lf 1135002771931029550) (lf 7969930296323065118788) (lf 303139)) (node (lf 2072765) (lf 9371909846634584522782) (lf 2072765) (lf 2072765)) (node (lf 6510338135) (lf 9298167937122211463254) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 7674584201973245181964) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 6789194534027151147028) (lf 7158066364012550996100)) (node (lf 103915728511117) (lf 123158389325908) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874249) (lf 7896071250339426730030) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 90168208719908) (lf 16577781959) (lf 16577781959))) (node (node (lf 13758472331) (lf 3244399) (lf 7674737329858134196246) (lf 13758472331)) (node (lf 12282405043) (lf 1135006070465789968) (lf 12282405043) (lf 12282405043)) (node (lf 44535388905489) (lf 9371909858729212428340) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735727) (lf 1130533263338471512) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615985488007) (lf 819744752982736926) (lf 7305739412282139934768) (lf 100615985488007)) (node (lf 35737953558581) (lf 9297942726354516951070) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 9298167925027583557696) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577667257) (lf 8781478916191355863048) (lf 16577667257) (lf 16577667257))) (node (node (lf 15369412773) (lf 1135006070465912884) (lf 8707800060372300988486) (lf 15369412773)) (node (lf 12819292335) (lf 8264952087519248678956) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 1130504670667014152) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408145) (lf 9076680866765797359628) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3375437) (lf 7969885233938512265236) (lf 10000375941)) (node (lf 61026184060943) (lf 131956428505123) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388872717) (lf 9371864819434403758126) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 1130512369932877872) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222795) (lf 3449251) (lf 7231871364596804927524) (lf 11745222795)) (node (lf 93089501971846011145191444) (lf 1135012667535654928) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309182611) (lf 963870381587365942) (lf 16309182611) (lf 16309182611)) (node (lf 1085498367919390896) (lf 7231754255613330292744) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972860937) (lf 131951999082526) (lf 936845486496284720) (lf 5972860937)) (node (lf 516147) (lf 1080963976730689566) (lf 516147) (lf 516147)) (node (lf 778323) (lf 1144031961552699464) (lf 778323) (lf 778323)) (node (lf 8389566573) (lf 7969930263337716285448) (lf 8389566573) (lf 8389566573))) (node (node (lf 15503515783) (lf 918839888039215168) (lf 1071971067906293840) (lf 15503515783)) (node (lf 581699) (lf 9298023798844391161900) (lf 581699) (lf 581699)) (node (lf 942147) (lf 828739301008433164) (lf 942147) (lf 942147)) (node (lf 3473695) (lf 7969669057857863204878) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3408215) (lf 7231862349700968775702) (lf 4765048839)) (node (lf 105015105872015) (lf 1144052854756982908) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960662733) (lf 7084369478396991160372) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307900154029) (lf 1071957873766367259) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10035244958226898321416) (lf 86865915133968) (lf 7674674287159932289060) (lf 10035244958226898321416)) (node (lf 9002839869819446395028) (lf 123151745450000) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1080981570527608886) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936101522781798452) (lf 8707529810309797806088) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 120958896734348) (lf 1144008874291871788) (lf 7969885253729721565240) (lf 120958896734348)) (node (lf 4362575925) (lf 1134993975838048286) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 1080987069562224716) (lf 2056395) (lf 2056395)) (node (lf 1148555360443547838) (lf 6051171644292049518604) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 96768164659336) (lf 1135012667535679552) (lf 96768164659336) (lf 96768164659336)) (node (lf 1026932878448541828) (lf 1135001672419541036) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8929278100447367282850) (lf 1130485979774369812) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440941) (lf 6789194530728616263694) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 6789077440436839301140) (lf 1204357)) (node (lf 90671650296583557193433100) (lf 1008918477656555596) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535120453641) (lf 7084369475098456277038) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 972859991139221526) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476770955) (lf 3342691) (lf 7969822184643240591382) (lf 11476770955)) (node (lf 16174686383) (lf 864786790262095888) (lf 16174686383) (lf 16174686383)) (node (lf 16040681615) (lf 918833285667848244) (lf 16040681615) (lf 16040681615)) (node (lf 1648386740300103782) (lf 1130533262130511942) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1237015) (lf 16107724816) (lf 6789194543922755797030) (lf 1237015)) (node (lf 135801968418983) (lf 1080958479172468766) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 9298077853035035983936) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783959) (lf 747672311913824264) (lf 17114783959) (lf 17114783959))) (node (node (lf 1368227) (lf 819754099167117364) (lf 9076734940747651481668) (lf 1368227)) (node (lf 4362592287) (lf 1135039058096914462) (lf 4362592287) (lf 4362592287)) (node (lf 6376054815) (lf 9372081014206750490710) (lf 6376054815) (lf 6376054815)) (node (lf 3383707) (lf 9076536751577721241612) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 7231952420594004721684) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 138549404860500) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 9371810776238875213870) (lf 1663051) (lf 1663051)) (node (lf 197919140266084) (lf 1130512369261789222) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 13758734477) (lf 3482023) (lf 936831192845123606) (lf 13758734477)) (node (lf 16308953267) (lf 918834384642424848) (lf 16308953267) (lf 16308953267)) (node (lf 1513262256791060496) (lf 1135039059573309492) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16040943791) (lf 138004682096744) (lf 16040943791) (lf 16040943791))) (node (node (lf 963857191810515078) (lf 878307491057238046) (lf 8707691961886615994416) (lf 963857191810515078)) (node (lf 106115288719541) (lf 7527082316872943042590) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401673) (lf 9372081002112122585152) (lf 5973401673) (lf 5973401673)) (node (lf 135256306548920) (lf 882780300735184904) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1368103) (lf 963870381587324982) (lf 8707836089169320017990) (lf 1368103)) (node (lf 17114325167) (lf 7084369473998944649260) (lf 17114325167) (lf 17114325167)) (node (lf 15101305049) (lf 972852292208517128) (lf 15101305049) (lf 15101305049)) (node (lf 3522833) (lf 8707800028486463782924) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3490125) (lf 936830093333495828) (lf 13221666949)) (node (lf 91276186993368266130636814) (lf 1135030262339436640) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344237589254090412032012) (lf 1135002771931168814) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478797) (lf 138000521297968) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11745353871) (lf 3391869) (lf 6789194542823244169252) (lf 11745353871)) (node (lf 93091568025196665124454420) (lf 117653516124176) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972254741) (lf 1144014369366540342) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 6493893499862860808200) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261056275651919880) (lf 1135014319085289502) (lf 8707836077074692112432) (lf 1261056275651919880)) (node (lf 1564861) (lf 7527136360068471586846) (lf 1564861) (lf 1564861)) (node (lf 679963) (lf 138554572243016) (lf 679963) (lf 679963)) (node (lf 139104664527037) (lf 9002947931467330224136) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8486322024707295297670) (lf 105558753960000) (lf 1062968266563846232) (lf 8486322024707295297670)) (node (lf 1630403) (lf 131952938647596) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 137998105378828) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 6125057700878335901710) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 8781388851895389683734) (lf 13355786375)) (node (lf 8781442908838841073806) (lf 819741997224149008) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132676) (lf 1080963978207084596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091597) (lf 1130538758749208632) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10035389090457605734408) (lf 100060054863888) (lf 7674728330355460833316) (lf 10035389090457605734408)) (node (lf 31339772796967) (lf 1008923970718318608) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232641372183) (lf 9298167919530025418806) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549861) (lf 6789077433839769534472) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551960982613777399830) (lf 878301994572759086) (lf 936849884542795832) (lf 10551960982613777399830)) (node (lf 8389107765) (lf 8265060166213724373022) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 1144046260438679628) (lf 6510321741) (lf 6510321741)) (node (lf 8523849793) (lf 5534689831825006821388) (lf 8523849793) (lf 8523849793))) (node (node (lf 1400875) (lf 1144021520621748288) (lf 1400875) (lf 1400875)) (node (lf 47833655336967) (lf 9298122878036193493036) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047258181) (lf 1130504671472320532) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 8707691943194918322190) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 6125057704176870785044) (lf 1204359)) (node (lf 90673421238057828838834188) (lf 131955087138892) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933703852101) (lf 7896026214343152943150) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 1130534358420930582) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 3260777) (lf 9076626829067826954262) (lf 1155085)) (node (lf 132504104607917) (lf 131953072652304) (lf 132504104607917) (lf 132504104607917)) (node (lf 1071978771065159878) (lf 9298077846437966217268) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13503584176538450182190) (lf 1130522267685158992) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 5838725143) (lf 139648916504592) (lf 7969876236634862157862) (lf 5838725143)) (node (lf 135801968320663) (lf 6715398556030482104350) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 131954280923200) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 7674638242969750470664) (lf 16577650871) (lf 16577650871))) (node (node (lf 29140078338053) (lf 98966985932852) (lf 9076770969544670511172) (lf 29140078338053)) (node (lf 8523341879) (lf 7895990184446622285868) (lf 8523341879) (lf 8523341879)) (node (lf 17114603743) (lf 1144052859924365436) (lf 17114603743) (lf 17114603743)) (node (lf 3326217) (lf 7969786150348663422988) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 9002839851673342902292) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 1008923975214694486) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 131953072865326) (lf 15772262603) (lf 15772262603)) (node (lf 197919140249672) (lf 1130533259983028262) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 81604190059559036492267526) (lf 3309941) (lf 972859989864153110) (lf 81604190059559036492267526)) (node (lf 31339638579237) (lf 1135007169977434128) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948557) (lf 7527136373262611120182) (lf 16174948557) (lf 16174948557)) (node (lf 17114718383) (lf 1130538762238869612) (lf 17114718383) (lf 17114718383))) (node (node (lf 7896026205551422750854) (lf 86867056287774) (lf 7674728336952530599984) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 9297969747952281223198) (lf 12953526455) (lf 12953526455)) (node (lf 6510288969) (lf 1144026463994478664) (lf 6510288969) (lf 6510288969)) (node (lf 1024123) (lf 9076680864566774104072) (lf 1024123) (lf 1024123))) (node (node (lf 10847144907794593103878) (lf 131953610481718) (lf 1071965570348154950) (lf 10847144907794593103878)) (node (lf 4362543153) (lf 1080963977670213676) (lf 4362543153) (lf 4362543153)) (node (lf 843877) (lf 137997836943368) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 9076861010750892507148) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543577607) (lf 3293521) (lf 1062930883168501780) (lf 1543577607)) (node (lf 91277957943849737030778894) (lf 1144037459110920259) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114897932) (lf 9298122879135705120814) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 882806686598234139) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361898509) (lf 3383707) (lf 7969786163542802956324) (lf 44531361898509)) (node (lf 101716973625493) (lf 139646433034256) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632900) (lf 1080976072969388086) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 639585920856735752) (lf 16577880243) (lf 16577880243))) (node (node (lf 253979) (lf 864785697394393132) (lf 9076861030542101807152) (lf 253979)) (node (lf 1564851) (lf 1080969474288910366) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 1008918473160163404) (lf 1810643) (lf 1810643)) (node (lf 1139548160517701820) (lf 8781623031379431981064) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12416589991) (lf 1008911876090232867) (lf 1108015258624950376) (lf 12416589991)) (node (lf 46734412161093) (lf 7896125292435443646508) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 1130504671069667342) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 7305649321597894688782) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 7231871356900223533078) (lf 11208417415)) (node (lf 1450033) (lf 963857187447488528) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 7527136372163099492404) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 1130517868833275972) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10134659219) (lf 107215269134352) (lf 7969885242734605287460) (lf 10134659219)) (node (lf 30239992635415) (lf 131956428505104) (lf 30239992635415) (lf 30239992635415)) (node (lf 103366625961301253300994070) (lf 9372080996614564446262) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 7969669054559328321544) (lf 2023543) (lf 2023543))) (node (node (lf 14966579351) (lf 963865983540813870) (lf 9076861034940148318264) (lf 14966579351)) (node (lf 12953559213) (lf 963857187447930910) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 1144031961552699476) (lf 8389369933) (lf 8389369933)) (node (lf 211114689036352) (lf 6789077436038792790028) (lf 211114689036352) (lf 211114689036352))) (node (node (lf 11611234443) (lf 117653516124227) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 9371954890327439704108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 1130522263658627092) (lf 7852564549) (lf 7852564549)) (node (lf 3506479) (lf 7674728318260832927758) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 7674584206371291693076) (lf 1335435)) (node (lf 130303739125925) (lf 1144026463994478659) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933166948361) (lf 9371765740242601426990) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 792723702625468452) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217707533) (lf 3195245) (lf 882787997316579350) (lf 42334217707533)) (node (lf 3691421747) (lf 918833285130780688) (lf 3691421747) (lf 3691421747)) (node (lf 1071978771065127054) (lf 1135006070466052148) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 140203907735783) (lf 1130533262801600592) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 47832447049751) (lf 783713201077731358) (lf 936839988938145830) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 783713202218582046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 1080981571198697536) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310192311) (lf 7305739390291907379208) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12148121765) (lf 1008913530995081268) (lf 1107993268392362052) (lf 12148121765)) (node (lf 12953575607) (lf 9371729710346070769708) (lf 12953575607) (lf 12953575607)) (node (lf 2089183) (lf 1130485978969063432) (lf 2089183) (lf 2089183)) (node (lf 3244301) (lf 8707691942095406694412) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 882786897804951572) (lf 9463472261)) (node (lf 26941189349391) (lf 1135024764781297750) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679437) (lf 7896125293534955274286) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261412394) (lf 828759092217905179) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9961448981879765196806) (lf 3252619) (lf 1107967979624923158) (lf 9961448981879765196806)) (node (lf 31339638464533) (lf 105558753935376) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 1080969475899523126) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 5534653800828964536328) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825393673) (lf 1008895937332641822) (lf 7674737344151785357360) (lf 3825393673)) (node (lf 1515701) (lf 7527091324072197799966) (lf 1515701) (lf 1515701)) (node (lf 761939) (lf 139646433132616) (lf 761939) (lf 761939)) (node (lf 2089211) (lf 8707754990291166740488) (lf 2089211) (lf 2089211))) (node (node (lf 11745419399) (lf 1144014369366499382) (lf 972891875701358672) (lf 11745419399)) (node (lf 12953559217) (lf 864785692092792876) (lf 12953559217) (lf 12953559217)) (node (lf 876647) (lf 1130538755527983112) (lf 876647) (lf 876647)) (node (lf 3522841) (lf 6124994650483552600078) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617368583) (lf 3473749) (lf 9076897043945958047764) (lf 2617368583)) (node (lf 131403519221927) (lf 138554572824700) (lf 131403519221927) (lf 131403519221927)) (node (lf 112713566560397) (lf 9371954891426951331886) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 1130522266074546232) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 26939175837705) (lf 3506559) (lf 9002803831672416895012) (lf 26939175837705)) (node (lf 134702322458773) (lf 131955086163984) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726246480931749908) (lf 131953609834550) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329415253) (lf 7305577260705321746440) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1548437) (lf 1008913530458210348) (lf 882806689014251576) (lf 1548437)) (node (lf 2056371) (lf 86867056328734) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 8265105227498765598796) (lf 1827019) (lf 1827019)) (node (lf 8523800639) (lf 1098953083654569992) (lf 8523800639) (lf 8523800639))) (node (node (lf 11879620745) (lf 131954281570368) (lf 11879620745) (lf 11879620745)) (node (lf 97926681115941660810297348) (lf 9371864818334892130348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 137998239596558) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 8707601871202370748430) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1140924423) (lf 3440993) (lf 8781397859094644441110) (lf 1140924423)) (node (lf 35737416605713) (lf 1144001175226662928) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027415695) (lf 1080969475765305396) (lf 14027415695) (lf 14027415695)) (node (lf 9298240007368016167084) (lf 1130533261996294212) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161207443) (lf 117658683621392) (lf 8707800041680603316260) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 139654083887120) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415315) (lf 1008911876090298432) (lf 135804250415315) (lf 135804250415315)) (node (lf 13798732086116386390070) (lf 6493992579054663139336) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1581215) (lf 1008913530592428078) (lf 8707755023276515573828) (lf 1581215)) (node (lf 1548469) (lf 1144001175227105310) (lf 1548469) (lf 1548469)) (node (lf 16980353229) (lf 138554572243028) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 6493992581253686394892) (lf 3219847) (lf 3219847))) (node (node (lf 8633859947400709554314) (lf 16107724872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127008023044231) (lf 6715425586424339398702) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676933) (lf 1130494776001740822) (lf 15906676933) (lf 15906676933)) (node (lf 3391797) (lf 7969885230639977381902) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 1107963581578412046) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 139651063988296) (lf 59926672416805) (lf 59926672416805)) (node (lf 40136939708425) (lf 1080962878292787246) (lf 40136939708425) (lf 40136939708425)) (node (lf 1099008066820014244) (lf 1130511268676403222) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1006739467) (lf 3162467) (lf 7231952421693516349462) (lf 1006739467)) (node (lf 106114751783085) (lf 131952938418192) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040730767) (lf 131953475518516) (lf 16040730767) (lf 16040730767)) (node (lf 1957999) (lf 972886377069330459) (lf 1957999) (lf 1957999))) (node (node (lf 12147925139) (lf 123158389325840) (lf 8707836070477622345764) (lf 12147925139)) (node (lf 101717107859607) (lf 774706002963824670) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 7896125303430559924288) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880279) (lf 7305658325498614562824) (lf 16577880279) (lf 16577880279))) (node (node (lf 319523) (lf 1135014320159031342) (lf 936856481612562500) (lf 319523)) (node (lf 1564735) (lf 1080987066475216926) (lf 1564735) (lf 1564735)) (node (lf 8523620447) (lf 9371954913417183887446) (lf 8523620447) (lf 8523620447)) (node (lf 3482023) (lf 7969732107153134878732) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 3522881) (lf 7969786154746709934100) (lf 1089541)) (node (lf 130304007577741) (lf 16107462740) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333745161) (lf 8265006131814288850990) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 1130500274633703462) (lf 16577781927) (lf 16577781927))) (node (node (lf 11610988677) (lf 3260783) (lf 7969885235038023893014) (lf 11610988677)) (node (lf 12148170899) (lf 1144013269854748688) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395921) (lf 1080987067951611956) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194287) (lf 1130534362850115672) (lf 16175194287) (lf 16175194287))) (node (node (lf 118208171532423) (lf 819741998096760862) (lf 7674674293757002055728) (lf 118208171532423)) (node (lf 3825655861) (lf 9371729702649489375262) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 9371954901322555981888) (lf 5973401685) (lf 5973401685)) (node (lf 16443449529) (lf 7305793433487435923464) (lf 16443449529) (lf 16443449529))) (node (node (lf 15369281669) (lf 1144013272338382900) (lf 9002947965552190685254) (lf 15369281669)) (node (lf 12819292319) (lf 1080962878158569516) (lf 12819292319) (lf 12819292319)) (node (lf 15101321433) (lf 1130511267736879112) (lf 15101321433) (lf 15101321433)) (node (lf 3440913) (lf 7969885229540465754124) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 891794097059708948) (lf 11074117765)) (node (lf 25841409253391) (lf 131956429054048) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 963865983540953134) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 1130517867491098672) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911367) (lf 3187075) (lf 7305658340891777351716) (lf 96217938911367)) (node (lf 93091568025198314593337380) (lf 1144019866924613648) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1089988771729391762) (lf 1008906378532159542) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 132507124760752) (lf 7305541231908302716936) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5973155861) (lf 131954482855966) (lf 8707800048277673082928) (lf 5973155861)) (node (lf 1007679) (lf 9297978755151535980574) (lf 1007679) (lf 1007679)) (node (lf 778315) (lf 131956428505160) (lf 778315) (lf 778315)) (node (lf 8389566557) (lf 936823496263729160) (lf 8389566557) (lf 8389566557))) (node (node (lf 100617059360903) (lf 918839882200670272) (lf 1098992666073170000) (lf 100617059360903)) (node (lf 614467) (lf 9371810775139363586092) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 828739305504964620) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 675618016410648590) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 7305649325995941199894) (lf 9597689991)) (node (lf 131403384938639) (lf 1144052852273938499) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 819754093060210740) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091621) (lf 1130534360702631992) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10035389073414974177288) (lf 95668450738192) (lf 828752498369429540) (lf 10035389073414974177288)) (node (lf 9002857884217955877012) (lf 16106815504) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 9298122883533751631926) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724904574675183108148) (lf 8781316786604770230280) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1302559) (lf 1144021519279570988) (lf 891813888269008952) (lf 1302559)) (node (lf 4362575917) (lf 1144001175227007006) (lf 4362575917) (lf 4362575917)) (node (lf 1126021967398977738) (lf 9298167931624653324364) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1148555359906676926) (lf 6493893502061884063756) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 101166211170440) (lf 1135014321366990912) (lf 101166211170440) (lf 101166211170440)) (node (lf 125357547602052) (lf 1144008871808499756) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876069) (lf 1130494775867523092) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 7674638246268285353998) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 7674521155976508391444) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 1008918473160097859) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333745223) (lf 819750794525327406) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 1130522263792844822) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 3178857) (lf 828744801788035094) (lf 11476787339)) (node (lf 132504104607919) (lf 95662343831568) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966907023) (lf 7896125296833490157620) (lf 14966907023) (lf 14966907023)) (node (lf 1648378493627318318) (lf 1130534361642156102) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 3691175955) (lf 138549404860432) (lf 8707655927592038826022) (lf 3691175955)) (node (lf 105015642742935) (lf 9297933719155262193694) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 9371864829330008408128) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783927) (lf 6789194527430081380360) (lf 17114783927) (lf 17114783927))) (node (node (lf 1400995) (lf 864790095440904244) (lf 972885278631592004) (lf 1400995)) (node (lf 8523358271) (lf 1144046257351671838) (lf 8523358271) (lf 8523358271)) (node (lf 8523603999) (lf 1135039062526099552) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 6789149493632830849036) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 7674674278363839266836) (lf 4630585349)) (node (lf 8707709976289488486564) (lf 138546787287107) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7181279307) (lf 95663149350958) (lf 7181279307) (lf 7181279307)) (node (lf 1621353597059760200) (lf 1130517866820010022) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 918828891447050372) (lf 3195253) (lf 8707800033984021921814) (lf 918828891447050372)) (node (lf 16308920467) (lf 963870381587218448) (lf 16308920467) (lf 16308920467)) (node (lf 1513262256791027728) (lf 1144046258828066868) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17114718439) (lf 138005084799080) (lf 17114718439) (lf 17114718439))) (node (node (lf 963870386419851410) (lf 86866250981406) (lf 8781478938181588418608) (lf 963870386419851410)) (node (lf 12416639157) (lf 7896017198347805163550) (lf 12416639157) (lf 12416639157)) (node (lf 53332287332425) (lf 1008918473160097864) (lf 53332287332425) (lf 53332287332425)) (node (lf 16510550200) (lf 8707745983091911983112) (lf 16510550200) (lf 16510550200))) (node (node (lf 30239724199943) (lf 1008906383028650038) (lf 8781623065464292442182) (lf 30239724199943)) (node (lf 17114325151) (lf 7527091331768779194412) (lf 17114325151) (lf 17114325151)) (node (lf 15101305041) (lf 1130522262853320712) (lf 15101305041) (lf 15101305041)) (node (lf 3358995) (lf 972854492306014220) (lf 3358995) (lf 3358995)))) (node (node (node (lf 13221798021) (lf 3539277) (lf 8707800032884510294036) (lf 13221798021)) (node (lf 91277957943850287122169894) (lf 1135030259721961539) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827885064449117683724) (lf 1144009971320127534) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478765) (lf 1130533260654116912) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 783713206178758790) (lf 3416479) (lf 7231916400593078714404) (lf 783713206178758790)) (node (lf 134702591025331) (lf 123151745351696) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610133) (lf 918834385179476022) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662547) (lf 7231763262812585050120) (lf 16443662547) (lf 16443662547))) (node (node (lf 1261056277933637652) (lf 1144003926154002462) (lf 1062946276331290672) (lf 1261056277933637652)) (node (lf 1548467) (lf 864777995511398430) (lf 1548467) (lf 1548467)) (node (lf 614427) (lf 139654083887176) (lf 614427) (lf 614427)) (node (lf 1139548161054703836) (lf 9076734907762302648328) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11879637157) (lf 963875884313002048) (lf 1071975465952804952) (lf 11879637157)) (node (lf 1663171) (lf 1135001672419442732) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 1130485979371716622) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 6493992582353198022670) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 9002749780780306956310) (lf 10134610055)) (node (lf 8781505959783715651726) (lf 864777994168942608) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8117504253868195217548) (lf 9297978767246163886132) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091565) (lf 1130512371275055172) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1204243) (lf 107214597963792) (lf 7969876235535350530084) (lf 1204243)) (node (lf 31339772796951) (lf 131955757334544) (lf 31339772796951) (lf 31339772796951)) (node (lf 65427317907479) (lf 9371954895824997842998) (lf 65427317907479) (lf 65427317907479)) (node (lf 16980549813) (lf 7231799291609604079624) (lf 16980549813) (lf 16980549813))) (node (node (lf 10551960982613777399822) (lf 864786796906020910) (lf 972878681561825336) (lf 10551960982613777399822)) (node (lf 8389107757) (lf 1080976071358775326) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 9372081008709192351820) (lf 8389402717) (lf 8389402717)) (node (lf 8523620417) (lf 6493920523659648335884) (lf 8523620417) (lf 8523620417))) (node (node (lf 3154485291) (lf 112155286896707) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504451858498) (lf 9371909854331165917228) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047258149) (lf 1130511268542185492) (lf 7047258149) (lf 7047258149)) (node (lf 3408175) (lf 9002839848374808018958) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 6493992585651732906004) (lf 1335431)) (node (lf 90673421238059478307602444) (lf 1135019264605519939) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874309) (lf 8264961095818015064110) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 1130537656955863062) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740152582155) (lf 3309929) (lf 7305793441184017317910) (lf 24740152582155)) (node (lf 16174817457) (lf 1135002771930857488) (lf 16174817457) (lf 16174817457)) (node (lf 999913480043151502) (lf 9371864822732938641460) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 140203907735787) (lf 114356189265947) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5838659591) (lf 139646432993296) (lf 882796793409601574) (lf 5838659591)) (node (lf 7010591510958326464662) (lf 7084333437505344225310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 1135012667535818816) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310421687) (lf 7969786148149640167432) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 55528894341157) (lf 963869287243235380) (lf 1062957271447568452) (lf 55528894341157)) (node (lf 4228243487) (lf 8264925065921484406828) (lf 4228243487) (lf 4228243487)) (node (lf 1827031) (lf 137999849668635) (lf 1827031) (lf 1827031)) (node (lf 3358987) (lf 9002803818478277361676) (lf 3358987) (lf 3358987)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 7305793440084505690132) (lf 2483200005)) (node (lf 8707709976289488437388) (lf 1008923970718318659) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 1135002771931070510) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 1130534359494672422) (lf 1925227) (lf 1925227))) (node (node (lf 9961376916589078724614) (lf 3162487) (lf 8781623039076013375510) (lf 9961376916589078724614)) (node (lf 64325255864371) (lf 1144014369366392848) (lf 64325255864371) (lf 64325255864371)) (node (lf 16175079633) (lf 864791189650931766) (lf 16175079633) (lf 16175079633)) (node (lf 9372026984762366017710) (lf 1130537662861443182) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1543675913) (lf 963859941058854942) (lf 7969876242132420296752) (lf 1543675913)) (node (lf 1515703) (lf 9371756724247253647390) (lf 1515703) (lf 1515703)) (node (lf 15101272279) (lf 123151745450056) (lf 15101272279) (lf 15101272279)) (node (lf 1040507) (lf 7674737322161552801800) (lf 1040507) (lf 1040507))) (node (node (lf 10847144912192639614982) (lf 131953609695286) (lf 1098987168515031110) (lf 10847144912192639614982)) (node (lf 11806208975238779568176) (lf 9371765739143089799212) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876645) (lf 1130533257969762312) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 6493920524759159963662) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 1098959680724336660) (lf 2617319431)) (node (lf 97318524510351) (lf 1144037463741677664) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724082885) (lf 9371909855430677545006) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788191944845590604) (lf 1130511270958104632) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 26939175854089) (lf 3408255) (lf 792723701350400036) (lf 26939175854089)) (node (lf 134702591025317) (lf 112155823800336) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762089264516544363790356) (lf 9298077847537477845046) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16309182643) (lf 5534689829625983565832) (lf 16309182643) (lf 16309182643))) (node (node (lf 221203) (lf 918841537910636588) (lf 7305793459875714990136) (lf 221203)) (node (lf 1564843) (lf 9298023791147809767454) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 131955086229580) (lf 1810635) (lf 1810635)) (node (lf 9335178535360133824700) (lf 9076770936559321677832) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11879637129) (lf 1008911880586788928) (lf 9076870070726705397868) (lf 11879637129)) (node (lf 55531042086981) (lf 8265060173910305767468) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892547) (lf 1130511268139532302) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 7674584203072756809742) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 7305658333195195957270) (lf 13355901063)) (node (lf 35737416622125) (lf 1008893184392282128) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898083468) (lf 864790090139303988) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307497500845) (lf 972885277557686299) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013707411) (lf 10939334672) (lf 891802893152731172) (lf 12013707411)) (node (lf 65424633258023) (lf 1135030259721961488) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151126) (lf 918839882200711232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975162455) (lf 675614717875765256) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12819095695) (lf 963877534318641198) (lf 7674737355146901635140) (lf 12819095695)) (node (lf 1581245) (lf 1008893184392724510) (lf 1581245) (lf 1581245)) (node (lf 15101305037) (lf 131956428505172) (lf 15101305037) (lf 15101305037)) (node (lf 211114554818624) (lf 7231799293808627335180) (lf 211114554818624) (lf 211114554818624))) (node (node (lf 15772000427) (lf 117660831105096) (lf 15772000427) (lf 15772000427)) (node (lf 12027736550504384708614) (lf 1135039059036438572) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564517) (lf 137998642249748) (lf 7852564517) (lf 7852564517)) (node (lf 3178801) (lf 7969876223440722624526) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597579) (lf 3408193) (lf 738671709728833556) (lf 1597579)) (node (lf 130303739125901) (lf 1144026468625399884) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259970569) (lf 864786790799114286) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 1130500274499485732) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887652990688889487364) (lf 3244397) (lf 8707745990788493377558) (lf 9887652990688889487364)) (node (lf 3557187603) (lf 963869282075574288) (lf 3557187603) (lf 3557187603)) (node (lf 1071978770662473870) (lf 8265105214304626065460) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194343) (lf 1130534362313244752) (lf 16175194343) (lf 16175194343))) (node (node (lf 100615985488019) (lf 878297595452440606) (lf 972868785957175334) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 7895990176750040891422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 9298122889031309770816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372058511608756486326) (lf 7674674271766769500168) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 11611185285) (lf 131953476263988) (lf 9076861041537218084932) (lf 11611185285)) (node (lf 12953575599) (lf 7084360466799689891884) (lf 12953575599) (lf 12953575599)) (node (lf 1826975) (lf 1130493675550572552) (lf 1826975) (lf 1826975)) (node (lf 3162383) (lf 7305793435686459179020) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000343173) (lf 3375433) (lf 9002893894868871446548) (lf 10000343173)) (node (lf 26941189316623) (lf 1135024762163740739) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921925) (lf 8265060175009817395246) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960235) (lf 828759096714264624) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448981879698046982) (lf 3277175) (lf 9076861016248450646038) (lf 9961448981879698046982)) (node (lf 64325255864357) (lf 963875879145439248) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 9298023804341949300790) (lf 5839167571) (lf 5839167571)) (node (lf 132507057660081) (lf 6124949611188743929864) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5972877321) (lf 1008893184392585246) (lf 7969885249331675054128) (lf 5972877321)) (node (lf 1581241) (lf 819741999237611550) (lf 1581241) (lf 1581241)) (node (lf 761931) (lf 1008923970718318664) (lf 761931) (lf 761931)) (node (lf 2056435) (lf 8781541966586139164680) (lf 2056435) (lf 2056435))) (node (node (lf 15503581351) (lf 1144021519950659638) (lf 8707836094666878156880) (lf 15503581351)) (node (lf 12953526449) (lf 7896071249239915102252) (lf 12953526449) (lf 12953526449)) (node (lf 942183) (lf 1130485979237498892) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 6493929531958414721038) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3490133) (lf 6125057705276382412822) (lf 4764852231)) (node (lf 131403519221903) (lf 139654084190334) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510062301381) (lf 1135039059170656302) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057873069) (lf 101162049536027) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361882121) (lf 3244417) (lf 9076590807967389319204) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 1135019264605519888) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400518164) (lf 1135007169977679926) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 64329148440629) (lf 7674512142180183867400) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1810581) (lf 131952939393068) (lf 8781532985775163473976) (lf 1810581)) (node (lf 2056363) (lf 963857187447832606) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 1080981572004003916) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 1107960283043528712) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12416491657) (lf 131954280783936) (lf 12416491657) (lf 12416491657)) (node (lf 125907840311429) (lf 963864884029325356) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925283) (lf 1130534357884059662) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 8781388847497343172622) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4899086345) (lf 3473761) (lf 6789194535126662774806) (lf 4899086345)) (node (lf 1369129474381430828) (lf 864785690750451728) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14966988999) (lf 9298023803242437673012) (lf 14966988999) (lf 14966988999)) (node (lf 8855504637150434525356) (lf 1130534361507938372) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161436819) (lf 117653516083216) (lf 8781587017975575740452) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 1144052852273938448) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 131954280824896) (lf 119311441748119) (lf 119311441748119)) (node (lf 13798732086116386258998) (lf 7305649318299359805448) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1843359) (lf 131953073610798) (lf 8781541999571487998020) (lf 1843359)) (node (lf 16980091061) (lf 8265105202209998159902) (lf 16980091061) (lf 16980091061)) (node (lf 1810637) (lf 139654083887188) (lf 1810637) (lf 1810637)) (node (lf 3293443) (lf 6789140486433576091660) (lf 3293443) (lf 3293443))) (node (node (lf 1417261) (lf 138549404860488) (lf 1417261) (lf 1417261)) (node (lf 1035945575395639430) (lf 7084360467899201519662) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 1130500273559961622) (lf 15906676901) (lf 15906676901)) (node (lf 3424565) (lf 891790798524825614) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 1106053) (lf 3408183) (lf 9076861011850404134926) (lf 1106053)) (node (lf 59926672416781) (lf 112155823800387) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933703852103) (lf 9297969756748374245422) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 1130512368188047382) (lf 1892455) (lf 1892455))) (node (node (lf 80396297311661228071944203) (lf 3195235) (lf 7305739397988488773654) (lf 80396297311661228071944203)) (node (lf 132503030849709) (lf 1135001672419213328) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040681671) (lf 1135006070465953844) (lf 16040681671) (lf 16040681671)) (node (lf 69826438324271) (lf 1130522267014070342) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12147925125) (lf 16107462672) (lf 1107975676206317604) (lf 12147925125)) (node (lf 135802102669463) (lf 7895981169550786134046) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 8265060184905422045248) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880247) (lf 7674593206973476683784) (lf 16577880247) (lf 16577880247))) (node (node (lf 417827) (lf 1144009971319988270) (lf 8707800059272789360708) (lf 417827)) (node (lf 4362592311) (lf 9298167906335885885470) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 1135039061855010902) (lf 6510338079) (lf 6510338079)) (node (lf 3514795) (lf 738667311682322444) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 3547567) (lf 8707655917696434176020) (lf 872488965)) (node (lf 130304812884133) (lf 16106815555) (lf 130304812884133) (lf 130304812884133)) (node (lf 99135164195684672269221896) (lf 1080969475362652206) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 1130504672680280102) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758472325) (lf 3285391) (lf 891795196571336726) (lf 13758472325)) (node (lf 16308936883) (lf 864791188308672528) (lf 16308936883) (lf 16308936883)) (node (lf 53331750363153) (lf 9298167918430513791028) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718443) (lf 1130538760896692312) (lf 17114718443) (lf 17114718443))) (node (node (lf 118209782210711) (lf 864780749256523806) (lf 7969822198936891752496) (lf 118209782210711)) (node (lf 4362543159) (lf 7084360459103108497438) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348809) (lf 1135039060378615872) (lf 53332287348809) (lf 53332287348809)) (node (lf 16510779608) (lf 7674728314962298044424) (lf 16510779608) (lf 16510779608))) (node (node (lf 125906229502117) (lf 864791194952532022) (lf 9076734941847163109446) (lf 125906229502117)) (node (lf 17114325175) (lf 9297969755648862617644) (lf 17114325175) (lf 17114325175)) (node (lf 15101321425) (lf 1130512367248523272) (lf 15101321425) (lf 15101321425)) (node (lf 3457297) (lf 891789699013197836) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221601413) (lf 3440973) (lf 9002902902068126203924) (lf 13221601413)) (node (lf 61027123585063) (lf 131956428505155) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928551661581) (lf 1008901980485746734) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 1130522265537675312) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671480967) (lf 3219847) (lf 7674593222366639472676) (lf 10671480967)) (node (lf 93091568025198314593337364) (lf 112155286896656) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158341) (lf 131953609736246) (lf 64327135158341) (lf 64327135158341)) (node (lf 132506990543024) (lf 7674476113383164837896) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 5973155849) (lf 1134996726899245086) (lf 9076734929752535203888) (lf 5973155849)) (node (lf 417835) (lf 9371765731446508404766) (lf 417835) (lf 417835)) (node (lf 1007711) (lf 1135030259721961544) (lf 1007711) (lf 1007711)) (node (lf 8389566525) (lf 8707800026287440527368) (lf 8389566525) (lf 8389566525))) (node (node (lf 127005875364007) (lf 918841539252813888) (lf 1107999865462128720) (lf 127005875364007)) (node (lf 680003) (lf 963864884029227052) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 1130504670935449612) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 8781325797102559870990) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 7674584207470803320854) (lf 10134560903)) (node (lf 7010555477762724118670) (lf 1144052856904466556) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960629957) (lf 7527091336166825705524) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823949) (lf 1098979471933243419) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10035389090457605750796) (lf 98966985670672) (lf 9076626836764408348708) (lf 10035389090457605750796)) (node (lf 9002857885867424645268) (lf 138546787287056) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003799) (lf 9371909859828724056118) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980549875) (lf 9076464691784659927048) (lf 16980549875) (lf 16980549875))) (node (node (lf 10551816850382935736334) (lf 810743601377476654) (lf 9076689898154307928120) (lf 10551816850382935736334)) (node (lf 8389140541) (lf 918821191039942686) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 9371954907919625748556) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 7674485122781442850828) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 101166882275464) (lf 1144019869408149568) (lf 101166882275464) (lf 101166882275464)) (node (lf 1026932878448541828) (lf 8265105209906579554348) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315726437) (lf 1130500273425743892) (lf 7315726437) (lf 7315726437)) (node (lf 3506477) (lf 7969786151448175050766) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 7969669061156398088212) (lf 1597573)) (node (lf 90673421184014633310388236) (lf 1008918479804039244) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933166964745) (lf 7527091332868290822190) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 137998776467478) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 3211625) (lf 8707691947592964833302) (lf 13624270987)) (node (lf 12953460909) (lf 963865983540641808) (lf 12953460909) (lf 12953460909)) (node (lf 16040648847) (lf 8265060178308352278580) (lf 16040648847) (lf 16040648847)) (node (lf 1648386740300103726) (lf 1130537660177088582) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 5838659603) (lf 138546787147792) (lf 7305793449980110340134) (lf 5838659603)) (node (lf 135802505322663) (lf 9371720695450234617886) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 963875879145603136) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781975) (lf 7231916385199915925512) (lf 16577781975) (lf 16577781975))) (node (node (lf 1466531) (lf 918833290969448500) (lf 8707836088069808390212) (lf 1466531)) (node (lf 4228309039) (lf 9372080983420424912926) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 1144046261780856928) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 6789194529629104635916) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 7969822183543728963604) (lf 1409392645)) (node (lf 8707655931444491223180) (lf 139648916504660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5167996939) (lf 963865983540854830) (lf 5167996939) (lf 5167996939)) (node (lf 1621353597059760200) (lf 1130522264866586662) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1171471) (lf 3228021) (lf 8781587010278994346006) (lf 1171471)) (node (lf 8929043885775664726162) (lf 1008906378532012048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396644407632368042000) (lf 9372080995515052818484) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 140203773452463) (lf 138005219033192) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963870385950048390) (lf 918821190502998046) (lf 9076626843361478115376) (lf 963870385950048390)) (node (lf 12416639157) (lf 8264952079822667284510) (lf 12416639157) (lf 12416639157)) (node (lf 6510288981) (lf 131955086164040) (lf 6510288981) (lf 6510288981)) (node (lf 16376332472) (lf 8781532959386884407304) (lf 16376332472) (lf 16376332472))) (node (node (lf 10846928735012479320070) (lf 1008906378532118582) (lf 9076770970644182138950) (lf 10846928735012479320070)) (node (lf 9371810785588483047582) (lf 7896026213243641315372) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101272273) (lf 74773770231816) (lf 15101272273) (lf 15101272273)) (node (lf 3391763) (lf 8707836057283482812428) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1105927) (lf 3178833) (lf 972858890352525332) (lf 1105927)) (node (lf 91277957943850287122169870) (lf 1135030264486920288) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 8265105211006091182126) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429645) (lf 1130537658700693552) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9346855575561) (lf 3441021) (lf 7305703376888051138596) (lf 9346855575561)) (node (lf 134702322573477) (lf 16106717200) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327672045637) (lf 7896125297933001785398) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662515) (lf 7674485120582419595272) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261056277933637640) (lf 1144001175226966046) (lf 1107982273276084272) (lf 1261056277933637640)) (node (lf 1548459) (lf 7896071241543333707806) (lf 1548459) (lf 1548459)) (node (lf 104576584825608356753915930) (lf 1144052852273938504) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1139548161054703804) (lf 972852293282758664) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12416508069) (lf 963875879145463872) (lf 1108004263508639832) (lf 12416508069)) (node (lf 1728707) (lf 1144008871808401452) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 1130494775464869902) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 6789140487533087719438) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 9076536757075279380502) (lf 11208351879)) (node (lf 8781505959783715618958) (lf 86866250678288) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707800064226900869260) (lf 9371765743541136310324) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057627309) (lf 936856480001851419) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1543675923) (lf 105564055535632) (lf 882795693897973796) (lf 1543675923)) (node (lf 31339772698647) (lf 1135024762163740688) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 1135039059707527222) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547829) (lf 7305586267904576503816) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546511) (lf 95668451049518) (lf 9076770962947600744504) (lf 10671546511)) (node (lf 11658900736126696718380) (lf 9298077834343338311710) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 6241820749) (lf 131955757334612) (lf 6241820749) (lf 6241820749)) (node (lf 8389402689) (lf 7969660049559096819724) (lf 8389402689) (lf 8389402689))) (node (node (lf 7181033515) (lf 5637734467) (lf 7181033515) (lf 7181033515)) (node (lf 12027664485213765386246) (lf 1080987067414741036) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852630117) (lf 1130512368053829652) (lf 7852630117) (lf 7852630117)) (node (lf 3440943) (lf 9076626824669780443150) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1597575) (lf 3277117) (lf 7231862348601457147924) (lf 1597575)) (node (lf 97318390292621) (lf 1135019269370642508) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120437257) (lf 1080963977804431406) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 1130538756467507222) (lf 7986798663) (lf 7986798663))) (node (node (lf 42332338626571) (lf 3342697) (lf 7674728322658879438870) (lf 42332338626571)) (node (lf 1080969475564880044) (lf 1144009971319816208) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1071971074081079438) (lf 1008905279020630068) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175194347) (lf 114357464531024) (lf 16175194347) (lf 16175194347))) (node (node (lf 5838921751) (lf 139651063988240) (lf 7674737338654227218470) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 783713201413275678) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 1144019866924777536) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323415) (lf 792708308187611144) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10773348923200854310916) (lf 1008905283517022260) (lf 1071964470836527172) (lf 10773348923200854310916)) (node (lf 8523341871) (lf 1080959579623637036) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 1130481580922486792) (lf 17114587351) (lf 17114587351)) (node (lf 3490059) (lf 7231952416195958210572) (lf 3490059) (lf 3490059)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 7674728321559367811092) (lf 4630683653)) (node (lf 1433647) (lf 131955757965398) (lf 1433647) (lf 1433647)) (node (lf 1925323) (lf 1144009971320029230) (lf 1925323) (lf 1925323)) (node (lf 7449976939) (lf 1130537658029604902) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448974183116652550) (lf 3211639) (lf 1062931982680129558) (lf 9961448974183116652550)) (node (lf 29140480991253) (lf 105557948629008) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353741) (lf 7896071254737473241142) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107217) (lf 5239505895649074839560) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3825393685) (lf 963857187447791646) (lf 882802290967740464) (lf 3825393685)) (node (lf 12953526453) (lf 7084369466302363254814) (lf 12953526453) (lf 12953526453)) (node (lf 15034163414) (lf 16106815560) (lf 15034163414) (lf 15034163414)) (node (lf 1007723) (lf 7969885227341442498568) (lf 1007723) (lf 1007723))) (node (node (lf 88859811120685952352403462) (lf 1135007172595253302) (lf 1107994367903989830) (lf 88859811120685952352403462)) (node (lf 12953575609) (lf 864785691287486508) (lf 12953575609) (lf 12953575609)) (node (lf 942181) (lf 1130534357481406472) (lf 942181) (lf 942181)) (node (lf 3473689) (lf 9002677718788222386190) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 1107966880113295380) (lf 4764803079)) (node (lf 131403519221931) (lf 138554572562556) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306155323595) (lf 1080987067548958766) (lf 130306155323595) (lf 130306155323595)) (node (lf 13429720636300764741676) (lf 1130512370469748792) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 44531361898505) (lf 3441023) (lf 8707655926492527198244) (lf 44531361898505)) (node (lf 134702591025301) (lf 963882476215304208) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632852) (lf 9371864823832450269238) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 6789068426640514777096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 221195) (lf 1008900885470511148) (lf 7674728341350577111096) (lf 221195)) (node (lf 2056383) (lf 9371810767442782191646) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 1135019264605585484) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 1062924286098735112) (lf 2089087) (lf 2089087))) (node (node (lf 12416508041) (lf 1008911876090257472) (lf 9076897092324469669996) (lf 12416508041)) (node (lf 97926681115943860034904130) (lf 1080976072298299436) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 1130512367651176462) (lf 1892515) (lf 1892515)) (node (lf 3227943) (lf 7969732108252646506510) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 7674593214670058078230) (lf 13356032135)) (node (lf 26941189365777) (lf 131951998779408) (lf 26941189365777) (lf 26941189365777)) (node (lf 14027415751) (lf 7896071253637961613364) (lf 14027415751) (lf 14027415751)) (node (lf 139104127393965) (lf 1130522266879852612) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161191059) (lf 112161125400592) (lf 7969930278730879074340) (lf 14161191059)) (node (lf 65424633159703) (lf 1144037459110920208) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215052822) (lf 105558754000960) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826975031351) (lf 8781325793804024987656) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14966841503) (lf 1008901984982138926) (lf 7969885260326791331908) (lf 14966841503)) (node (lf 16980123837) (lf 131951999221790) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 1135030259721961556) (lf 16980386013) (lf 16980386013)) (node (lf 3187075) (lf 7969669056758351577100) (lf 3187075) (lf 3187075))) (node (node (lf 11745452171) (lf 16107462728) (lf 11745452171) (lf 11745452171)) (node (lf 15503909063) (lf 1144046258291195948) (lf 15503909063) (lf 15503909063)) (node (lf 6778560549) (lf 1130533258775068692) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 882783599270068238) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 747678908983590932) (lf 1335443)) (node (lf 97318390243469) (lf 117653516222531) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333810761) (lf 7527136368864564609070) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911047) (lf 1130517866685792292) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797105876965343236) (lf 3309933) (lf 8781532967083465801750) (lf 9887797105876965343236)) (node (lf 7717953587) (lf 1008905279020367888) (lf 7717953587) (lf 7717953587)) (node (lf 1712209) (lf 1080981570393391156) (lf 1712209) (lf 1712209)) (node (lf 132507192058031) (lf 1130538760359821392) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118208171532435) (lf 810737553727979550) (lf 9076861025044543668262) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 8264925058224903012382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 9371909865326282195008) (lf 1777753) (lf 1777753)) (node (lf 16577896665) (lf 7969822176946659196936) (lf 16577896665) (lf 16577896665))) (node (node (lf 15369347237) (lf 131953475477556) (lf 7969930297422576746566) (lf 15369347237)) (node (lf 12953575583) (lf 7527082324569524437036) (lf 12953575583) (lf 12953575583)) (node (lf 17114587295) (lf 1130494775062216712) (lf 17114587295) (lf 17114587295)) (node (lf 3244303) (lf 7969876222341210996748) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3424585) (lf 9076680871163843870740) (lf 11074084997)) (node (lf 61026184060967) (lf 1135024766928781398) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551710789) (lf 1080976072432517166) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 1130504673351368752) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911371) (lf 3309943) (lf 6494001601647080685604) (lf 96217938911371)) (node (lf 64325255864341) (lf 1008911876090232848) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 9371810780636921724982) (lf 16309215443) (lf 16309215443)) (node (lf 132507124990160) (lf 6493884492663606050824) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5973155863) (lf 1008913529518686238) (lf 891809490222497840) (lf 5973155863)) (node (lf 499763) (lf 7896026205547059920926) (lf 499763) (lf 499763)) (node (lf 1007709) (lf 131955757334600) (lf 1007709) (lf 1007709)) (node (lf 2056427) (lf 9002902895471056437256) (lf 2056427) (lf 2056427))) (node (node (lf 12282290311) (lf 105557948653632) (lf 9076770976141740277840) (lf 12282290311)) (node (lf 869299194305118384) (lf 8265006130714777223212) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 942187) (lf 1130494775330652172) (lf 942187) (lf 942187)) (node (lf 3408159) (lf 6789077437138304417806) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3539285) (lf 6493992586751244533782) (lf 2617434119)) (node (lf 96218744414351) (lf 139654083887171) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323589) (lf 1144046258425413678) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 138001058168888) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44533509398541) (lf 3277185) (lf 7231952429390097743908) (lf 44533509398541)) (node (lf 9002857885867424759972) (lf 1144026463994478608) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1144014369366638646) (lf 1761367) (lf 1761367)) (node (lf 68727329300565) (lf 7969660047360073564168) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1548429) (lf 1135001675037114412) (lf 9076680890955053170744) (lf 1548429)) (node (lf 1126004373065187498) (lf 1008893184392626206) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1728715) (lf 9298122895628379537484) (lf 1728715) (lf 1728715)) (node (lf 1148555360443678942) (lf 9003074032256896827400) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12416589961) (lf 131954483134528) (lf 12416589961) (lf 12416589961)) (node (lf 125358017388738) (lf 1008900880974118956) (lf 125358017388738) (lf 125358017388738)) (node (lf 1990851) (lf 1130537656418992142) (lf 1990851) (lf 1990851)) (node (lf 3375405) (lf 9002749776382260445198) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740205138888510980100) (lf 3490145) (lf 7674638250666331865110) (lf 9740205138888510980100)) (node (lf 1369121227842879504) (lf 94563637493776) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16040730823) (lf 9371810779537410097204) (lf 16040730823) (lf 16040730823)) (node (lf 9298240007368015970476) (lf 1130537660042870852) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 945853788350218387) (lf 117660831105040) (lf 9002947946860493013028) (lf 945853788350218387)) (node (lf 93696104703966975552176150) (lf 6420241643651337650206) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881991) (lf 1135012667535720512) (lf 122610110881991) (lf 122610110881991)) (node (lf 13798700558169410289718) (lf 7674584199774221926408) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1843393) (lf 131953072824366) (lf 9002902928456405270596) (lf 1843393)) (node (lf 1548461) (lf 1080981568916996126) (lf 1548461) (lf 1548461)) (node (lf 2072797) (lf 1144052852273938516) (lf 2072797) (lf 2072797)) (node (lf 3318163) (lf 7231862344203410636812) (lf 3318163) (lf 3318163))) (node (node (lf 59926403964965) (lf 138546787188803) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453701) (lf 7527082325669036064814) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 828744798566572054) (lf 16443547845) (lf 16443547845)) (node (lf 3473717) (lf 7969930266636251168782) (lf 3473717) (lf 3473717)))))))
set_option maxRecDepth 524288 in
private def p37674 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x99a9b0c03b01014d7e17781b4a6bb157c289535b8792011c2345359a64a4c6c960535788621262960c1852581195e31b86568d171d64345535580ae4af29a9c3c305ee4be4999931ba63620e2234c46907c54d462848564a69f05bc09653298b2a1592309d3290fb9095630992ba8433095410c808d03f54d3622c8564a697015c95d53498e06178a187c05726490c2e185830f06bd4d1e0a0901b02de4b5a945c8191181221e46388870b8920be09a90668e9719e433e874b25151dfe3bf882ea68b231445a534380964b329a0c83525794cfe0c2805525831864960533d878200b41ed533b89be0ba409752ad8c364a92380c1f906bd1bf6956882a8b7b1c042de86fca67300b49855337830a186417b81b4a66b04ec8335333830a186c0da5331919a21e42d1532f82de3f52996c23d03654cae03f814325f6056480d5329903220ec95e5327828e438a992c3c30c2e13841f95323a3c606ca967d2cf218e419c871932185de4c7e8f182e6a5fb13bc36486fea3c74bf43ee4223800e005c8f142178446085c1af531d85ae042298dc8750fb54c662ec86b4a62f179c31745018a0213f42b25315a61e18ba989c62f26234aec987d29111194c3611f81b2a6170f042f984c907b54a663c9881910764aea1f7c3c307dd146e1e592988a3314642ac851aa6131b2c2ff85e2a60f132c1ed530580d20202981c5ff25354c061e491e2a5ff0bdc17352fd9032225c31552fb8056009c7c152f98c2e13bc1f952f790ea1e4218ec62300d60ff218dc31b06a60c7297ac03b25914a1e0c1928685cf061417352f3825e002c04052f1830a0bc40da92a70c614bbe3eb92ed91761e7a975c5df0ba648fa974c00b000e04a2973c00702550b9e307805f03690b8e173834d05c54b962cd86a10ebd48761d5921c82630d9c1b18365174d04b60988013025949ae386926a8d0710c424a467f8d06172433f52e391a21f9645587e48fd3209c3f452e18c1a18ba96fc1ed049d4b7630181a8a5b70c4c18381e0a5b30e8c18a52d781e604aa96ac5c70b921ad2969c7ab089a209c42652d19032225a967c60d0c1e445a966c0f302114b2e04480cca593022405652c78316072e31281caa58b0bf446b880991862022456c8c711594b0e0c681f300454a9602b92a4a5830bc40da52bf802a178a95ec61b25770f0c1f852b98786018c1f952b78f9e22c645388b0a56b062c31085e2a56722143c652b181f613f426252af8b221252956c8c70f1d1fde45d87f6a55718b4954c1b3254f2214446485390ea214a3fac8c50fe9213e948884ea54b0f0c1f892a380fe20cc462878ca543108c2048da6a53f233c42cc8c310b14a760668494a5370f2494cc04107c94a5e2f1873d252b1b442b2529380960f921ecc3c107b14a464628832832f060c0cb528f80ce0202944c73d25114a361e085eb082a0f62945c21906bd4a263668564a50f0aec2f6803503314a162f584190c5d1d962cf83ad0ec91c6e25280e68a7b1cec2cb871b0ec5114e0a98391022205aa226c44d0a7a114a941c73b07421d92940c58b02a6044c0b4927f89ea49f63c187c0a4f734846c7876b1b191d4e2bd8752a4f310dc39f859b0d4e1d941aa8646a4ef1ce43a887530d9617e42f15275851a1b023bdc04b07c11de6002877b0ef149ce39d87030ec6156436b47b591861ed2938c3ab0ecd49be2f68196a4db0f2c91f526b874e1d82934c6090c61097e046825f0199499e37f85b70c5d49960b7925b026204ac1d1825501f203ec1af8489091a0eec2b292638af20602930c2ab06bd497e1518316a4b705bc92d80cca4bb012c084525b803204aa92cc8c51119495e079812e8ecf1cec3b3525587920f92929c3c90312013401152518baa171c1f2524f8bf6119c1ef524d8bf6119c1f348b3911a228646288a08eff1dfc459524b88ee11f42858564a4931f2c44752478c0601341f1524590ea20ba921c15d0ac949060b78129003203323e5c8c70f9548fe28283fca47b03d41af523b81e648e602482db021148de2b2835102c548d62ba8431096211b2918c76917e9488e24092308f7b488c3de52338e761d92918c47f04d948be39d81cb0c4218943b3522d8316072a915c0f9025148a60798128a44f07c4141826ca44b032c136522391a621da910c0cb243f07c4136521d8e76166c3598764a437062c31381caa43305f45b6489d8c9208323cdc8bb0f35200e45d889c8f131e2440148dd9176237290bc37d242b1ce43a94867918e20aa430c8d310c11f8646687e090cb220443347838f062192909c8671102202a908c289077d1f4641788750fa1483e19e872c8ec31cec3b0520d8c5e482e41588c7111d48261c683971839481e31e867aa40b1ff446188cea40707c41345201867e0bf28ffc35904e147f60c6818f06bd47ee0f88230a3cb2b3c13d8bca8f171e2c40282fc8f530e1c8f247858f0a1e9c07347878f0e1ea28fcc19b06f208aa8fbc2c7103a1fee46687faa3eb0f341e78564a3e712f427a51f183e20de41af51ef897615928f6c4c50ac947ae1bc91e9833608ca8f3c389070e30328f2c29b05f9478e2ff83e4a3c31f24442c8c50fa520963c488248eef1ddc44285c48fe322ac3f847eb91a61faa465c8cd1195477e40d91dd91a61ef23e2c8810f89476e0a98587071605aa8ecc4370925) (ReplayFast.packedGroup 6 0x3bfc87c825f083a43ac1e4842521ee104487880b321a2387c1f8850f00961dec1f285cb0b8e17fc87f882f09be140c282910120ce182c99a86c90dfe22f445387d905ce4992417d1ed0a6d143e1f88eff21f2097c20e90eb0792109487b841121e202cc868850f0a0a01d40e983fd218e181c41787dd1032225c39290ff10af17a4315482f879201d41fe861f21fa061430381b503660ba41248791a65e04b2287c82f1dfd0fc677f90f904be107487583c9084a43dc20890f107e2012c1f285c726fa419c282939c87e34e0477f43e7919a215a12fceff2526431c02a90f92526431c307924d079627d426f83f121ee3bfc9d5901b271e419c28585110a1e01d4880825f05d248a498390eb0f220f9a983d0f9250a1e4644a88750f224ea2949d3af264d499e1e085eb260d49364fa84df07e243dc77f90f921e20f0c306805707e620e443a88950286406c97092850bca43ac87dc3c925250f9e02590f91c3e18bc98b85e521f60f9c926934c93eb0fc487b80b321a23bfc87c93272742499c880860b272203cc4fa807503a6495c86382e9030a01540da87dd1032225c9d349f5a72243e493391010c164e8499383f121ee3bfc8788057264a138441c89f510ea0cd444a9257250a18bc00390eb0bca0f929c8ceff07e24e4487b5267a7424c9c77f83072756406c92b804f00ea01b48788fd524ce4e8a9d5c3f121ee050c77f53a1a0ce4e3e1f890f7027a3bfa9bfc3c327414c9e1f890f7264e3bfa9bdc4370cf14d7e944856501f61312984d0f90c5e4c5c2f490fb21fe4c2431e8469a4d243f21f8c0b321a23bfc87c83f108d2137c28185052202419c029813b21c64cd412f9264a66b0bdc93244698166434477f933508d20154932c1d3218d11a699a83f10166434487c8e1f08d2419c03a935f2202182c9328fd50e4a43fc2f4862f111a23143e993470c4e187c86390fd26e3061412481b2a68f01d49cb43db87820f6a234d33521f24d1c863860f26be440497f87dd1032225c234862ea6bf1c8c99a5355890e15929a3d3af266b3bfc8719335009e014c0289067268e3f5299ad0e326fe0fc403a933527563bfa99ac3f107963bfc99a804f00aa4d5299ac3f107961e4443a87db266a01d4995910125824d56863862707f94cae311938ea5f706140da48c1830a183c9af43f19dfe43e487883c30c1a015c46083f109be4eb41f944698bd24dea10cc64104310fc68788eff00ae4dc483393b1218e4cac1f88eff00ae04b49aa883910ea225423492fb265d4d569aa8efe88d343e497085eb21d6011c23443f1a1f218341e182e907e24cca995d32b21e14ec687888c1275f02cc0e990d0a6e34dc488090f111823bfc02b83c321f24be49d6c83910ea2254921937b8e4a43fa9b8d0f10e4623021f8c7dd10320fc2460d0e31dfe015c87c860d0786079446084df07e620e44198875118a225445f878d26f6419c283807322020504970901b0b6e1bfc0ac82e925f64dc2460c1e521c63bfc02b937f00e6230440c87932757050480d92d7275305bc7ea93a382b24bee7c192fb273f033c03f43f190760fc20e5c07303160c4c0e54469879243e430692e1262e179423490faa6573bfc02b92678f262064460c83b21f21e7630692ba84bf183c0c281b50fba206444b88c124cd02ce9cf8eff04be4e8c26f932b21e20f2c87c842504e6078c0c58077027a419c28883052202486c30582370286406c079922902ca05bc7ea805101aa02cc03f815925f502ce87c87930f1a206446288970f3a4a1405990eb0106012c01153958b6a18b2995d0f9084a0f0c306805707e620cc46281430f1a406c9ca932aa74f4a1431790eb0bd243fc16b925ca74b030c01153a39dfe097c139939f03c64e4409e906700e60c1492b53a189c60fca9cfceff264e097e12f90f6a61b0614986539d80ea0ff28f6c57507fa004c218859123d94e6e307932ca66b4cd477f53998bd61824316533181b601fa988d33110ad490e2f492e0916b183498846f9911a231441983f084bf3bfc87c827303c607a43918725066a440487f860b0bd218ac4468895118a21d4419879104be43c403b862721f2440430585e90c56223446288b50d92387c9cb84df09fe141427c86f920ce1d6409a90fd2036121c921539787960ff212fd0f90c160f0c208805707e64be426f906700e604bc079825f203548ae10e835e84bf015c87c8411060a01cc70f802900fe035406d8fd51f0605bc920922b04be098c0af835ea72b036c0ac8f82a5a31e4c968862ca6a31acc938450d8a1a4d429c9c7dd0b8a206444553918286406a246c48d0ac94e3e1e580750a220ff29c6c06b0101226e463889aa7174e0c875449b8862159224bc4970ab6126a9c4c5f309a21b92451c8bb1145195e10385f1088e195a3fac7f504fd20be417901a8503061414053878d1a22a63ee881911514e069c090e2a70b05bc0955383808202029c0c1412035203e469880f06914dfe833937da1c64dee09d8efea65b06149965379822e0fca9bbd26303024dd62c885b0a6e70bbc9995371a65e48a29b5d36b01014dbe97780b6a5171bfc94587dca6db1c4c18d536b807a04dc80d5369a1ee051480d9367807a02029acc06326b1184e031861325814d963898518a68320ac463806326810a060d982810feb1fd43e95363869e)) (q (ReplayFast.packedGroup 6 0x183495d884f0959440602d823d03664bbc05d50ff9dfe388e98d90669c434bbc0d749f188864a32274c72f0d961cb21b0c40907fe43ba120c05d21d502de8718efe805f0f0c08590d51fb2388471191071f0e407402e8617010a00bc95d883710764bb405b80b5047609040b2812b01da1e040c389f109d205ac3df879706c2058a87ec71d0d961cba87cc5590abe125287bc443006617ac906928ca1e302dc97781b29187230c8798409220543ae77f861b047a438e41d9309036522ee2a888ba91bf164434148d3a03a102480c48cd8c6e4e1a463c8a30d19230e20f840721e922f631393969177155424a474b8bf21d2a455d1f526bd229e03692f29133183c978488b8c1e48fa417c60f105d22260369240910301b492d487f831648ba173c3c905cd21d6206924290e7018c9a9487187864be2437c06326e5209e0c1926e82cf054c0b3416d82a605b23a4c7330e9106660c1819887af0f041eb47a986461ea20b5c15302d505a60a98168836f06140db41af830a06ba1f9c3c307e506ce0c281b2836306140d8475d8e6a1d721fac3c307e92036413880c8f8f209c3e347bb904e1eea3d5c8270f551df6440877c90bb220443f484b9102217240cc88110951ee644087b88f0320643c0479390321e4a002c875000920e643a8838909322ac4244841915621023d3c8ab0f4d20fe461883e8ffb230c3fe47af919a1eba3cbc8cd0f2d1e564668794908b2334422481191a62042078c8d301e1021e4698086900b234c402436f914e0dba436c8a711bd21ae45388bc90a322ec4284799918e1e6231dc8990c75171644585c4902f22242e2454f90e6153a40ac86f0a9d204e438854e902321ac2a747af90da153a1b7c81706dd0d2640a83488f5b204c1a4479790220d22078c7ad01e11e563d780f0810f1e54043477d8f2e021a002c77d00091e063c08004a1a3176433d425580ba0952863c07525d5419e0319332863b0f2c18e430f881e0c3a80dc18925b90f3e1e792b09fab1cec9724eff80c64af23a9c7390ea51dee1e4877a9c3f0f24927482b80ea49b236bc73d0dad07ee0c681fa8ebf1cec3af47638e761d8a0d4c18903510f861e483e08c8f1cfc32347518e721d423a7c7390e9d1d3639c874c855f063c15744c5879e13123aac7390ea90f8e1e483e287bf0f241ef47dd8b364d4210cc18d043114f61d3853c8ecb1cec3b2479f80ee486a1fec3c9248d0b9e23083e285b30d641aa8316846b225431840b385b2137c17390f1016608d403390f9265e4cec1f6c60d07864c541f642d9846a0b9c87882d900c6431c059806725e606e4059823505ce43c416c805d1faa019c92d42e785ce02cc11a81d721c6189c1e5806707fa14149b442e7a18e1e7c87190f90c1e06141e580b3046a019c17390f7265e14141fe92f30c3e077c17490fd1c3e4342173d0f90c1e02cc3ee848f21fa499c8758419250a3bfc447901b118e20ac0ef82e721a2000494947dd8fba3f523cfd0c7079602cc11a806720ce0c741fe91010c3e43f43cf8fd50102002c9c247dd80b602cc3ee90f90c1e06140ef90d1047a4c8a833c2350a0a43dc87c90c70c1e02cc0338081008200f4875901b1f07106477f4e1f847e478c0d8479f816608d4033805b04924b043eb88bb0f3e0204005803b02563e0c0b293268fbb02cc87c85e90bd643fc98e90ea85cf08d407980b3007a1f720dac60f030a143c0da42358166419c17380691c3e4dac871422f845e0d3c11a534d8aaa126298ec5ff0a354b3e35286c2a5571db46564e1f8166075c173d067218e0b9c87b81392036017c16c80b3112f00f49c647dda6164c7487f42e78166017c16c90f90c1e1e4488082f705ce1f7440c8897265e18ac87c48c58d4a1b123e9c03d26091e461e58503063911a631e8678862305940c042d981661f4c87b879105b2406c0a281df21c50b6605992cf20ce019c87c90f10fa643dc206934d0c1a387c01e80f326f217a42f590ff21d60f2408482d705b2438c9ac92ab22022314446831123fa11a2188c31102e204a29bcd2cf20ce03cc059806721f243c43e990f7081a4d3492cc60d255649649705327810a02f23c8d0f921e21f4c87b840d0c1a4c9c3e990f7269a43e486892cf20ce43c420681850c1a0f0c3c85327918a223431852cfa1f243c43e990f7081a4d3409f883326a6438c2f491010e4243fa3e9d2cf0e46440405990f921e24c9c20190eb00824cbc9a6860d0c56223446287d325fe4df29adc5fb26b520ce0c2860d07864b8444688c50fa620cc9bc81b4a59f4d340d590f1016643e48719327080643ac02092cf203604dc9bed28f20cd4b3e059932f21f24aa4967534da1f243c405990c700d24c9c99dc40327154cd60b780cca65f02cc87c85e90bd643fc98190eaa64f43e487886f98c1a0f0c37c8630a61320643ee4469a1f2103430693090c3a11a2983c3a903014aae0c283c30fa620cc0da933b07e54aa601e928ea5270614934823f255149c62188470a4cf02cc932c041249b0194040523f830a08fc95547918fa620cc0da81b307e60ba411e84df0f2147b62cb92709dff00dc942920b24cd27d63798728905f4b04287d2a70c5d0fc62af851c87cb167412fc431092502ce77f90f904be1074208842521d643c487b83c90166013c02a8053218e419c313923e8167) (q (ReplayFast.packedGroup 6 0x4192809d265233a076c88491d320c6077c8b981d5223e4934809803d2392416494387c91ec64182832d0612391418e307905ca0c312048dc505d83aa447a80ec461097140660ed91090bda18ba80bc48f23a9404e01d90f71f6511d640382fc88df11bc2aa84749fc3186c031823f016d0d863068409257620dc9488851111a0d82132c2651fbf188491644c38e3a130c36980fe9fbb01849bf4fdb8dce178a10ec21d1fb319040454fd787360efa7e9c5b50d193f4615182dc9f9f05641714fcb83f2178a05dc5590abe126205cc3b10621000e05d800301711a36121868c9f73174433c4f8b8b3a05e2045c08b03f53e1e93181629f0311049464f7f886211aa7bec05f11813de61bf81629ec74a4477f4aa98da213124f8c60d106b4aec948888d248d1e6e0b08564895f4a4444692e08503219c4478630816b17ac0da402f816600bc14080b50f363ee403488bd1fa601840ea8fd91f9a1834318888f111a2244433929110a20fcc2718fd726c23d8c06f89f11fa2010429b83e10b4210ec257479b816600bc14080b51ef2016403488bd03aa3df43cd90d50c1a4d8495d8f7b106a4a44433888d13e243349818aa89efb1e6c86749f1806627c27bcc069117a419402e92ea91d717cc1ed479b81b223aa319c63316ba04446614633822e044c59c40b5816a00bc7e582811fb218cc7e6879b0165231e97d931b07e51e6e7dc879b1fa6183c4638eff01be4a447b1888d248e18b47e885e726b63f6a3cdc06b0f35388608b83f2918f23ac7dc479b8c1e017c18e92431fc23f7497f823f11161f5c2da88c68c6702d47ec802f05023ee47e586331fa6077c96e8fce8c67017c18e8fe11132077c7e740b58c660a0401780b3016a43ac0f0879b01b2435486790bf0c1a3bfc439929121ba22343908aa9a1b6213e2f4862c8f3723ac8754361895218b421d92ee816b18cc140802f0f36077c140802f016623ac05a803b010200444758059092e2aa4710859d02f21a0c24a83a9075a02b4321815905221ad41b086070c3a4aec41d9309109e21bc43990e69c432d7408b815906c243fc427c84f21810d861b090e09553059408980b1155230ba05ac0d3016a3e0496e8f7c95530a24141818111be02b23cdd06520d241749728efe8c6701ac9cb860724860a0401780b30c662aa40ef879a955301ac92193970c0e18cc02c831d06364d84040804114d6034c05a8f871efe3e2c9378f7c94d72b2c08b8aa88f3701ac040803b0f3623ae565811702262aa453788d38b3a0e940bc4633a0d24174835805b049206cc3eb8885114622349ca868c850302cc14086331f9601a445e923e8c6700bc1408fb9016648fc7ec921b063a183c9818fe11fbe0bdc2f4931e86c304dc80c4281850201a445e863301660d840208537203a0f82427c137202512ae71080ba8503213c0598a6b005e3de446981df00b248bc11e906103661f5c42887f701b20d8402080810022405c04288eb050209fc1d881fd015a10ec8808165030216842555017a0c2036480b50618c1e186c87a4a6ba18a102486448d38166213c319836126060104017808114d6234c475501d8b4a1a0a469d2411ef205644694a6ba4823de417780d320c2407429b817d158e29aa830d24111a704dc469501d802604240ad82a305bd2b1e0898aac91d73e1c2048f80909f02cc017806b24864e5c3038ac700b223ac2e381df26c24a6c427929301b202148839017847a43c2563d06320d24174835930300b6092483685e923c606ca475c31d00d6490c9cb8607158e0c6c9b0808126ce009402091072526034c04288eb01de407420a9016958f4184831906920ba41ac563930300b609240db906d110a17a4461c88d0c5518ce05988c30c664bc6020938ca5df17941f152eb8df241a2972d30f0c6143ae82e805b20ca43ac82f52dd85de43fa95ec2a501fd418e834841520c54ac6218846ca4df17ac4174633a4de43b420a91028c6318cc2d98630a41717ec93850df8b3e05e2861c5930b6141be21a80909ef341a4204906491d7016c7bc88eb20c20bdc8734f7980b623ac563c2ef05e241ba475c18511d64bec00287da8f3703640698f7a805f4a3c01d8041004a002c03380b3025604bc0b282e92562437c0178fd91fa63d8c7e8860d241500be86f80b300ce4a3c020803b001604ac0b2812f05d24ac401e879b21fe02d42ce88bb0d0600ba05ac0d901a63dec0ea8f78805f019c17492b121fe017456390c303aa0c4c017860d257620dc94892ed111a02d404292471efd430e7bc844321851e6e01290f51f0243a40698085088627c4416879b013d437e0598067251e010401d800b0256059409782e925620e9401e8025272e4cac45e92430b3a181c24c85550862437c7ec8f631fa2482e4f8920b248d437e03382e92562437c0698f871ef23dfc02d92fb254e491a86fc06705d24ac456392bd066a437c2218f7ca57b0c8418b834d02c54ac690d929301a60214958836186c243d420a90e8a5634e5c45e8607220e016c97d87d725da02d2949cf87082a3dfa937c41f082643ba936d2470bd600dc447886707b5499e19a812ca4b7016c9cd524f8c1e06ca923c5eb0c59490e30f9396a483439420490e0a47f3f642048fd2a45f433c20490d4a4373f6420a8fd0a20f432420a90c2909f435420a90cc895b) (ReplayFast.packedGroup 6 0x37406791c9200e209c446926884b309fc02c8f6100f63ecc013805304b2442411a807f0276036c917423584fe47548e9860925ee08d244bc603009a4952413d29104fe47548e9860909024aec8dc4259a3a6475413f85ed0c1201647b0807b1f66014c44b91c904b246e431683c30306014c013888f111a22543e5929125ee209c1f9807f021e02543bc4897804e182406e883484b301647b0807b1f6609648e985ed00b23d84029827f00f63ecc01391d50c1220d6968807e84ff09fc41a90bc84ff01ec7d991d300b23d8421191c9082246e421291d104fe475441586270902447c8038055049202149b79106906b474c02c8f610846472420891b9084a474420e919d1d6604d482c85af0ef614dc22a845d09ff13fc27c856484ff01647b08259819e225a03dd1d300b23d8403d8423083a47248ce8047202501ee8e9827f221217b48ea860900f64b447e9407b80b23d84027805300aa014403d90bd223e401c41a91b902de4b2c12c8481247d3f4e8628835237201647b0807f1fa6454c06a80e120c13f4e8e9827f221217b441a91b923aa182402c8f611fa6472406b862d200e2234038888502b241640a0906b22e64b2c0e9921a9fa720d48dc80591ec23f4c85e815920b2050c8e885af0a0a14da7e9c0591ec204d4836427fa18a01647b0815920b209fc80380511fa601fc0a080d5245f45cc0ec91529fa709fc80391d523a618243c692f7245e228444a91531fa618b2835c0591ec204d4835427f808a20d48dc83cb031201c4044802302b2416402c8f611d6649048a9821f259215f424680fb04fd490624091c900b23d8413980e1247f1b0c567522f80b23d8402891d323aa1e3444281cd223e441e124924ea18b01648838f60906b01647b0805723aa474c30490c5008e20d48ce521b846e493c88f50c580b23d848629107805241b2862d107233a431480991c8a18b01647b0805723aa474c30490eb254a17b4070910922a607648625107a3a617ac02c8f6100ae4754875c6092625439e025930085cf011c17350e1805a4a92409c44f1092204a80bc5f5202d1236244848c8d231854986468f857a43822ddc68f0b761a42871c14122e543862fa8198a1930a8c18c50c5a2e601647b090c1828241b60ac9058a0d705bc85e50698c2a015406b824900fe4acc0d9506582864742830d1c9112f1204803427f826a42f202cc05904fe46e4287c06b26c109fe13f860d23a509fe8e980590076225c8a9906504fe01a4032911f200e496c442888d158e47242878403233a404e23083e08a1f225c8a9906504fe01a488f8065200e143c92d427fa6c2016602c917303ae447c44b915304fe42f402f91d30c1e07748848fb30062080c41387c9110a4cb480381b3047e47543e5888f20ca123c8dc9069158f1024316427f84fe3eca3e6c851095109fe02c9173112e454c0ee81d72212474c88f85ed0406183c80b87c90f9a1f2c44287f7111e496c8038ac72392037c316827f0812404a563cac720c1016602c91d2a02f00c41018196857700dc15d8198958f018c033889722a60204012803f007644247d98203032e1f24442929120ce0ba445384df07e912be02f82ef25f5016644b9153095e447c02c860f158e46e4832862b111a221492d9017200e017c24790bd23aa141411f81b105d2229a832c5eb0bd2467498191d6a02f183c92d81b3200e08fc80b4ac7895e447c3078063158e467498191d70bd2478c8364ac7895e447c53fc0630c1e17ac201931294d7216440a44af83a2442425782bb0fa64162257d1d3260a010401f919d221217ac01c8a6b033246e43e5888f0c6218ac20a8609095d29ae01c84030332492497047d1a65a4a9c94244cb912a18c202cd1d1112e454c02c8025008200fc01e803b233a442482c8fb3045e132c10187d1158e401c0688a7e80b34a3c02c44afa0d6472202cc059237201ac53593611f65016685e9065200e01648e884e32182447c8e981d10c1a103488483f30bda12ba860c4e300b2225c8a9823d23a6186c20690e307e541a624291c8a0cb29ac7d9806526c1404e11f9017237129ae85e91d114d6404c803505d807e0202809c0652025406601f822e8fa317dc0cb87d107b52b1e209840120c929ae44b915301a202bc04990bd23a229ac80c90bd20ba04fc295917314e60cd40888ac6a0bb2b2c0898a6e94d742f48e8905d20d204fc535833522e541a644b91531f160d2c1aa83a9073e08c42958a81157a09d4547505da17a474480cc51900d6404e040803d02724162460c3550461225e82e88c1112e41640ef81db23a645cc884860f250e492480c48c1a026401c02d889720b241a40ef91732182467401b81db221217dc15d81990f9222148e9860f1182100c0d990bd23720924415861f23a9430686081db2211430644b905903be45cc98191d7057e404c803805b006a17d40cc87c9110a474c836d3831182019c85e5069a0d24724809900700b6225c82c91d123a6103430791b903be076c8b99109250e1f2444281b3049241ae23f91d4a0d3474c204841523724bc48ce4897a0d2225c8dc5069a026401c02e803d03aa447c9b381df00ce076c8b990bd23a6442443785ed0faa1f2c8318409080647248ce930123ae0f8415e8461033200c47d9506385de06d2809d1d324ca467480984150806)))) (q (q (ReplayFast.packedGroup 6 0xff23bfc77f27114f7e0868778a7bb015403f50f7882a43da878c2490c2a43c29edc58d02d94f663119396a7af20741da53d58fca2082256c40909594f4e19c83be8feb08fc3fa8690a7a321dc2d153cf8c360fd29e6c33d077d4f2e1d989c0a77317ec02093b8a7930f2c249529f82064a7a9e3c6e70ea14f165498ac1278709d454253a780924e9a951c05725460c3a445c06311154f0602b83f2a77f18f495a53bd8c1618ba9ddc5fb2773117c1f153b78ba21a029dac7db10720fd241ac0570bce10443068834a48b111c20e83d88dfb0f6437e807e913f227c92283d8a767223c3154169822605a29d8c65b0cce178a9d7c3830afe4e0490a86e727414eb6404881e8c871cfc3218564a75706340c58266a753047c0928022a74f0b6c9b953a383ee09b29d0c6650cb2178a9cfc5830b0a347a9cec431272a11aa9cdc7ab11054e562ff90e724aa08560538162841f08541a0820ea72302bc24e43f18b2a0fc424e535789664d5a9c7c43108e54e2e8c28f45080a468294fc5710dc21d2494f937ea70f13fc24a538187061d429bfc4bd0a4a135a91fc57f247d4df61b2827526bd4de62ec86f0a6e718040d4536f8b2a0fe424e426f8e16165c3b1426b84de0d54135536b8e163f523eec70b0fb94da60389396a6bf07b410853538cd611aa9a8c1b906354cbe351932e902715bc409534183720b64134533b904a153a999c593265f0eac91953278aee4852991c4c101fd4c7e1fc8682a63b0ddc90a5319a65622f418b530d88720242984c09304154c162e993188da71b4c41952f9901e1f7c10652f3a40a093a977c59b25054bae3868762a5a31cd43998d4ea5671e5c40382f8a40b1f143f942c5a40a0b12952c1ab03c14a6630085fd0ea94a4e14d832524df0b1c3fc8801101e212c2a584d6a493194c920c5730e9148fe1c19214a3af1f843fd91d6a45f0d0c163521b87a2484e08084d4a3af08441a382c6a3ab1bb43a845438a86135a0e2c1c525b1474e334865d0bc5474631e85f90cf142f61c090bca393066c16e51b985460b8221ec43d09a546762fd9254a2e7042c18d5153837e0c5288fd21305f944261c085770ea1438e40487c0a17b15dc82c507583360b7a836c3f70bc541ae03780229dd3172c774506584720bea82cc66d2429407690282c69fa70d541164fb38a8a113a7b0c85909a53c1614d880e90cb219446d4ee98bb219e2463c1b904cd1c6e04d80b104ee05b438d83058f4e1f0a04fc09f060a018c0308ee8860b027c782805f1ddd027e029805500ae41d203dc61b0365016604f807b00b23d8418280571fa50c1604f807b060a3f4a419c0f5055d0c168e9860d00b23d842088305004a00b48ce802920b2009c7d992bb00b23d848e984110c1a20e444a88332212180c8e9884f20390c1602c8f6123a61044306883322124a64182426580de0992182c0591ec201fc463915301c20c148e448c7813e01647b081d9039a45cc88f813b028242f482c806d118d20ce8e985ed20ca46e4835809f00da42f4037911f00b23d842088057106541ae02c8f6123a641948dc84110c1a00ac04f807b090a4a948e480dd01c23ecc8a9808904ba03340ac906b20b1419604f848f00f5404e12787f10f59401e2c987629fa7123c8dc48eb89a223aa463c0f30c3601647b08055013e05bc9c2922909be0ba4463430580f6121404f42598c060b9a04fcfd300b23d84803805120264674016906500fe1e34948878f0f320c1412c911f02b23ecc042809f0886472403d847f20d9419680380591ec2033c8324fd3a026467403d80591ec2105c2028fd2a1c3203c3ef8210a027404c832cfb302b20c1280ed1d705b606a405583e2a027474c182804b00b23d8480380cf010a009c028807b07c210ec80e878f202601fa80ec0591ec2009c3cc809e860b01647b0905921c601647b0905920ca474c870915300b23d840148259223e401c03d8305019e035c7d991c90b5e1aec80e919d083a17ac03d84b908fe10ec8dc934107b10c168e990e122a6096488f860f00b23d84014900700a20c1403f92f7112a18b42f681d92211438612c911f00b23d84014900700a201ec06a925b0fb64bdc03f81350286104485e91d12372187c415506d9dfe46e212cc25923a541861af86cf8d9e0aba413c59b0ec50c1602c8f610822209c8dc4259a0c246e441380591ec2401c028825922a60354836919d005a0c12862c86309e141b683091b900b23d84803825922a60354028906ca183011c1f0506d904e01647b0906d060b0c1403f506d80b23d84012802b20da4422830c0591ec209648a9900701aa4304830919ca183183402c8f61082209648a9900701aa4382830c0591ec201448308897221141b63019254904f01ec02c88271ec141863068411005617b441a4eb383f60d7a322c64503f509668e9807b200e01647b082591d66404e21184111fa7472423f91b89d6701647b082351f66074c860917284b301ec02c8f61200e014412c91b9060a209e211847f2391132e1d38762860b4bdc265427f81ee131212cc78d252201647b084110f3908d60138051273d01ee11a8259217a01647b0807b009e01540288057223e401c8dc830523a205bc13f43058a0a22f213fc0591ec2050c0a3905922e60c14914407b84fe01647b0807b1f66009c8e991d500fe) (ReplayFast.packedGroup 6 0x1d9434a93f6a9ef10c444b8472a9eb07e4a4a54c19c7a38eca6082dca9e750d49ead3d526f953c6336923ea9df47d493b54ed83420b72a37c1a105c509960c882de8397072c132946ea9d7166c9ab54e98cd61d4aa73c59b0d424feaa72c1b9062d538e2be8d671af2194c04d94e189460f4c226506b86a60d6483554df8d4a537625986c4a9b7167435280cb26ad536690e927aa9af063ca4954d586a60b72a69c73f03ea0d7aa68c379034e1bbc16f548f82a647743f5948f101d533e1e98819089953362ca9356a9071634a4154cb81824d5a21ac43501d153263868826a6130dec39987e10f2e513414c93091ac5529e1d6859f0eca506c93982650c3a529c0d181e090ff21fc62b471981561c62a63c59b24654c2616e857d03224c240b147858f0a1f0aa62c0e70f0e1f9a060c0c7018152b6a5683b4a9870a440cd81e0a9830a6440754bf872a05b29d2c0c9274952f612594bb868e0c0aa50c0c5294108560838214a973078403481e8a96f064416e546781620e54a3354b5a596001c96454b38b361a8491954b1820a041c01154af874e0a8c939926b0e1a524429e86950d36506c18b8319257e4ad4010812aa95b477c0b354ab89a249b20dfc1bf258521fe0588b848183030401141cb839621fc03790dea89f33a4a4c944ea95309e462b426584ca21fc03981788f17521c1b394971b0233a462b9499022e07d413c83b506be206c14c878aa94f1a9ca4b54a586b20d3c7e554a386b20d3c16f54a1817e008aa4fcce102262d02a4ec2a70dad1dfe3bf8036a9371ee44115499864e33a2a4bca451492178a939c2a70dd249ca8f6c70b23d9525621b8646a9270a9401154918dde1ca2a47c24b05e6059aa46c57111961d22a45d1dd02d91c662be816288670d7c21985648e2b1c6438a44358f0e208a219c433086a07ea7e5d1fd1f960d7aa44c27904f62e52a43c389070e305290fc3ab243d5216153835ea90702c40b65455a8aa0b929e4c3cd279152068fa92c2a8ff477c1da547d803204baa3dc6d10bc551e6057810b1f1551de2cd875ea8eb019486f5473811a07eaa38c27b17dd51be2cf83ad0ecd51b635785e28e2b1c542f1546ba82e0602a26c653289951a68f092faa8cf162c0b6546586fe02ac118541181625042a31c81b0769518635182870d81517e0b08f9aa8bb046c2c5816aa8b7157c2355459812649c2a2bc1f7118d071e2f19451038e0c5aa2ac3590465514e39f864106bd514638387110bc5513e08b82fd053241d2a26c09b0421512e24f807901d5512612787eb1035511e34b869d0bc5511604980e2a887066c0f454418b2a1262a1fc379050e069c0f8822ca8731a6434f85e28e370e5438d47d18c1e1f42255c05b09550c062018300a41b109490650f180b643c2256c0d909594a8e20792a2a1d710248754ac78c1a2b1a4f8c40313e150ce2ff9432a41710c49055429850e50a2a0ec58328394fa62f493bca78717d49f4538584f24f0a94fc36b253d05a62c58168a0eb0de483a532d80da4e12883c055220d1cde02d932c81e30554078463b8e6e18ea3cac1550f291df60ab877c810f055c0435431850650faa11c591287150662c89422a82b0df4a0c54038b36505299cc575280501ee031807a91d7106c99c4037806e23aa924c36d249121c60308870a7db1674a1853eb8bfa4fb29c0c5ff27d54c9e1bb9326917b15fc9c0407780ee22f280dc04d203550fe1d586af037a480aa1ec3fd26b608aa96cc1b925b150ee38387112761132e2c984caa87310c42588498a86f15d425b85b0a86b0d9413d83b4a8670f7c9cac57d272950c61d480cb02f150be8a0813d20fd50b63118509272d482e905846ca85707c41bf822b014a028401181bb03c141ae152906aa85306f434f9202a3b704448ed54278d461d92a12c12711a5508e2ba84b10b6149fe93f816aa84305b418280e8a83f162c089816aa40348041da541d8a4247ca463c3a3118d506e2cf83ad0ec55066376874ea82f1a843b2506b84d209b4044906aa82b1ab4384875ea8271a8425a86bea80710c42588470a3df0e84a018cfb0af247baa08c11102cd502e25a85b0a3df0e848f7940b280633eca07c593281b1c2c3af51efa8160e84a018cfb0b260eac60e83ad16922adc05883a719620e1467c858b023605b43e0878323de33f47ea85b10de6147c27a84bd19ed4a0603792c6a3df0eb41d08b490756307455b80b119f20e9c658811b280633ec2c9873b0b5e04b43af86f3281a3f0c940847b23dd50362928cf6a8170e843508cfca81314d42d853fba7f61262a03c04b2339501633b8752a8070eb41d093fea8031a9c2f153ff8b4206029fec4b324e14fee965807109254fe61d586a30ec14d263849348a7ef0eb42cf87650ec61a6c9a453f585ba041496153f3986633f413c8acea1bf0eb486f53f1868e0e1c17583b4a7df0e1c13a81ed076a0d24175c2eb04954fb6022822903514efe218856508ba1262233c45908ce15921edc5f9277d0c0630685eb25c200b4447888d10ce4a441ed852527810bfe180834305fd493e02a924ea41b17ac9069338a7d7012c1f153e9858206629f3c5fb08be0f7a099c06d02654f9618c879e816f018c05b53e3807217dc0cb52bf802e4afa05bc61b016d02a633c80a90cf50aee2fb82baa7c317ac1ec538988be)) (q (ReplayFast.packedGroup 6 0x54025eac09302f62c244ab895b0db209cc06d80df077e0e6c5d8811117aa15f49d8816302024e9c0a581e10a3e554a5eacbf10ae219245ea8bc92b5314c41e984d30a921122ac4c1e103d201a49164303a73a05ecab981bf17e6542c3e187a7161202c44ad92f30606038c073829500f2127c0f386c50dd20f6a181d39d06f605ecab981bf17e6542c3e088090f861fc43d387bf11962c240588bf125e617e432486d904e60efc1cd8bb102222f7c2b8874906820cfca46857d2b12058c9d381e10356094c3ac8302ab13255c4ad84652b0a1b12a46c6810c7a1b1424f958901c94bceab895af012605eca46809b25e656b45b552f3852a4e74a4695a902f64bcaad8d483282233b2979c0b103da55cc36c86ef0dd256cc36095b10d0a4bcaa46c1bf052a5232ad4d39d037e09ccad455af852a56baad8d48314a22954ad555afa73a0dec0bd95750db206fc37786e92b5e56c4abb95b383da1b04ad995831496293ca2355b39416283ca2355b1aae62c245f980b129061f0c3d380e7093e1b1aad7c1bf2b5309dca46c95b12ae56a29cecc59273a19240df8b9506da0dec0bd8295163e1b64aba83bf18b60e6c60a950f188e52343df539d837e2e549ce8093013630f4ad6c57d27f94e76ab88c5b052a4e72ad5d5852b294e76ad581bf172a1b641bd83bf02f60e6c58f8c152a1e1efc3e188cb0f4e492461e857d186201f4075849f273956ae4bd897704e656a6ac286c0ab4f084487087e70a9a569640c844eab4709e413b8bbeab4306ac18b559f83460b7aacec1a303c9099614c82650415566e28f872eab330a64151880f071e32e2acbc95b12ae5002acac4b30d7d564e0609586aad712ecab555918e7647f4abd558f854633aaac6ca4f2af5562e0f280790295562603e8bc8ab0f16749ab95858dde1ba4a23558386da4924971944cab0316749ab557fa88e4d5aabec38f072e33b2a9ec39523ba1fac0b6824f0b0254f2abdc6ef0dd25002abcc27717dd55de25986c685d71efc3e187970fe20baaabac3a1077d55ce1ca8397171155c61d094b2aadf17fc23555698d361d820dfc1bf2ad222f2a5cc0a1044a52e4011556d8b3e47d2ab5c3e709ad55a637681beaacf192491f5391908a1e9c22780e708564e42ab2c44f2ac7152426b5561897a49fe2c5927eaabf07c4141822caa87550c127548182e6048c08e9480a3bf477ca4154ef8e72506c3b2859f0c3a53baaaec37905b608a40b15531873a0efa915c379051e0cdc1df819b066e0a3c1bc835306aa54c2166c73906f215fc45e923f05ae0b349158162aab70f8c1fe8047045555661ce8285077d55461bc94050e725542aabc16f093955462bf88bd247e1984112874b05a2058a8f5c6210d691c562cd92330ec61a9c38a4091814202427f2d1eb0f8106fe0df8fe507420eb40c04fe5aaa23f94148927aaaa30cecaa881be9fcb06fc1db81bf1fca55461aa835306f25542a4ec4bf0e0a1ba4a4e5495a3a652542f15551833654c27f2c3b9037f06fc90e8fe52aa20602aaac4bd24fd5546aa881bf03e254247f2927aaaa718943965551837e48747f281bf050e49eaa8ad1dd02cd544603993ec9fcb0ce47f2547588063cd27f2c1bf050a3f929fac2a3062947ae3da814e837f0cec0df4f6580ce51d20dfd3f503024fd48f5819b03d254540df89d513b254440cd83791ec9524e0608f8aa7eb47ac7f2c379077d3d96a4991f906b24fd2765cecb1eca03747f2554f8aa2155424e4ebf9d963afc0698f12aa9b10c424e554b9fc6222483e551180ce5442a8ac19b06f254528f5c33b23d51ede07487a70f6d55261af85630121551e00480ccaa8b13142b252ef8d0a4bbaa00c59b2806500491955438f0e1fcaaa0c2a501fe15841af553f82de02428f5c28f030247ac147829124f6506c38681caa3d70a3c0c081bf051e0a4493d89d513b2066c0f283790f16066ca0d870b23d6530486f51eb83360194a4991eb29f2041408380c0aa7b1a149195493814a524aa9dc07d19f55306a60953980ce04baa9bc03b045554d60658266aa670f9c3d9549386f20564050949305b954c616e815923f154be7c98f15019e3f9aa96c1e903c201a49634fdf80d23f7a0dfc3b12a2e06fc6c6552ba9a6178ca2881c1062d454e0919152a9b30bf4a27c8050f611e2e386941a837f545ca6c951706f2066c3c582a3065a0b74083810524f61cec1d3870d14920d7c0df83168f17545ca4c94872a2e52a41b38379076a206c402927b0e760cec0c083ad2836500c93986f30e161e2c6c086ef289d54a62988150aa4f0a1c0f89508a87f19a4a1f5525830254261d49508aa47029411551f38a4a47caa90c7eb100a0934a8fc75905f5547638981270631546e08882fcaa3301e40f155178522066c1bc833b298607a403480812a2b029401e91f906b20b72a89c4a301d154460328f8aaa1f163422941ef83de1a1c12652b7815615f493846e5a56e1b920e5c59f075a072aa86cc59170e504467554c1854a03cc16e512b8fca1f0a0ffd12b219607fca60550b9612520c5ca55098d4a4892a83c37d29d1533e3f384a3299d51662599458aa0b0d041da550380f207a2a5bd4b70415540624f9420a9ff1bcc342875ca9fb1bb445e54fb8126026c0b1857d1ac953e637781a305c547ae3b2941b269207d431e91eaa7ef) (q (ReplayFast.packedGroup 6 0x61c9718a4f14963fbc0df88c304a20dec9ca857d25f2061c9ca8a4f149606fc9cec0a702b20decac395ab2b2605d40b78fd92a814e566bb86ef1a46293c52583970db206fc49c837b1aca026c2ce9585272a4e7435f86490d024df439f8641086e1f9c3f084990f0e2074057817502de038ca1a835f028204ec1688f6aa73b359404d8d770dde348c5278a4b0db206fc49c837b0b3a56149ca86bf0c923f64340937d0e7e10dc3f08499103a05d4a1a835f064e563a9cac56f093e351c03e853107a603ac3d1884507ce112c2a484d2a6130dec0498159296d4b8e0df81871272230c7f7825124f61b640f6958325c61dac1bd89d913aa341c2be92f982c6041c0829592a5c7024c3b586d903da560c4ec89d51a22341c2b891530c9256aa8a9c36d04224b8c3a44fef98b23fbc62d508f874a454a7f7c1870ed63092132c7e104ca1e5a724c1ed12721efc3e187e10f4e1fc4073824f093e1a1435f864904224df41b68d2297ab0bb4a4149f58db227d249cd4892b463092461c187030114e66c895831acd09465df820f97e21dac5f94187a9fa0dec0bd88c307420efc13982510a7207b40c38b8701620e542cd92830d0a093c3f987c528ce543429e8d82830f083c0bd8b85041e230c128853906da1ccc0f68153072a24e43df87970532094429c81ed06da0dec46183a1077e09cc10781871c9254f43ef944d0e760b7c1708bd502ba056432494f71ac539260bd887e82d347740b44bd585be0d7c0c881eb04192e562c585252aa909460df837b11860e841df8273030e05ec5ca8b0925de09441ca80b1037e256c39d91fd05be0d7c0d181eb049e1fcc38a87c528222ec2128c1bf172a2c241ca80b1054e0a8c5d894110f861fc412881ab037e2e545848395176250443e087b50222566cacb81a329f20404ac548c3841e36340bd820f170a05ec10781870a7255cc0df8bef02a607b413b836d0e660dec6c794830f7e1f849848797289a05640ae82991ac60b7c0c8889d29ed14e61078c56830f0dec0c3873b074247f4ac6837b02f6083c0c383a10a721cec8fe88c317aa24fc1d0957a97ab1b641bd83a1077e09cc0f680b12a7a21541ca815306da24e43df87c326121fc4080824f1aea1a142b8928326fe165c6c04939872a5044a338ce90a7a3602461c37b074225ecac8453986f60e8439d91fd037e256cabd4303886255ba0c3c20f02f62e140df817b041e2fbc62b83031b1a02c4ab981bf17de07b413b81530db20dec1b68187054614e43df87c307ce1fc412581ab062e4c240808d750e2615c49bf8d808a73520c6c7418797de0db439980b12ae607b413b81532b6233a43df87c302220bac3cb87f10532061c150824b05ea14e42fc94530cf514e613b81ed2ae6093c342824b0c2a1b64ac188c3111214e2461d08f0ca2193452388872766423229ccfbf1fde04b42ca85112a9a358a181cd8d02f655cc1cd95b1016207b413b81530e660db4674811105d60ee4aa5420faae2083a176c7c50691083e29c830306f605ec5ea8649041e2c7c5c38b89127a24e413b81ed2ae61ccc1b68295077e0d4c1cd82df05c22d045ba8191020215c410687e511a21d2436f86db0e5e147c0f7807d16bd084e34286c483df07b410687e30f6a1f7c3f5815102960bbc176824d03de4be4344877711863922107cbd50c9214e4181837b04260a541df8353070a0e6c16f82e1032204049ca81ed016256c43df87c30fc21fc4106820f049e0db404d868529ba35929cacc5b182a163408884530e5e1f0428f87b5029601f461852f386da1e5a109cbd50c9214e4181837b04e609dc1df8c5918b60d4c1c2839b06da163416f82e1182a1cbc394819102020444229851f0de61efc3e087e10f6a20240a5807901b6079c10981ab29752f56181837b02f62f5449d893f052a0efc1a9835705be0b840d1815d0e521b043639295a88e120c23c929497ab0dec0bd83030a724bcc5ea81ed2ae602c414a83bf073656c43e187f1049e1a143604bd586f60c0c62d858d07320a541df839b17a94bce1398277077e2c7c62d8385073616345eacc150e52114c36086f30f8a1a1446d875c8a7355c40df8303172a0dec0bd8b09072a02c45f9950b0f861f043f887b5101214e414a83bf06a60e6c1708bb10202044439787290a3e1bcc0a594bd00f206ac0f345398a7206fc5ca837b02f62c241ca8bf32a161f1446d87c10f6a1f0c3d3858d060602c413983bf06a60e6c16f82e11762068c08081110e5e1ca428f86f302961d7406d868529ba523229cc1bf172a05ec584839517e6542c3e288db0b1a0c0c14a86c129fe1ca2181d57125e619249ce86d906f605ec181827703da14e45c3836d2b062dac2be8bd511a21f94108809309664e549584bd58db21d242b88b748a730dec0bd939d037e4bcc324830303da09dcab986d9016214e4049809b052a0efc1cd95b10f7e1f0c46587f1049606ac5ea857d02c64e9c0f04bd59aa635942b8836d0e9114e605881ed04ee55cc29c8d9129060a543df87c30fc21e9c3f8820f01c6092c0c881ab2a3114e61b682110fbe1f948ee88d102da14e43a44303a73a0dec0bd957325e619240df86d917e22c245f980b12a1616343df87c30f8221141f388cb0fe21ed41818bdf0ae21d241a086e917aa092c12781ab0d0a0a540f386c500f2) (ReplayFast.packedGroup 6 0x644363944b03d151b636c8728a43f1acc90f53ad8a3e1bcc39647a98f524eb41da545d87225172a2bc76b1951438e08d858b05fa438c0b553f5851a54c29edc7fd0f814eaea878d8ea71f1c3c1fb8628a6132d440888cb8a60f1aa4a36506f819616748fa939d20de19f431f84b90931481e2ce91f5240d49b61b28210823b53f408e52258c7e1272903c28b075254240ff81bd2949442e0088007015941be9f6859d086212742b2850b11553e3e2c6839902d50b3e1cc93da84bb4ba494741878d4a4d5a08ec2cf1f1e061c12e811d0f160a2c93d506b9b721d0c6da4f8f859e06027b2c6531ac50976167837b030204740c3828b06760ea493d873b24e609bca0d87650e12096c12e82570d52437c1af82a52a7204bcace92be88c707dc051906e85a30e1c1da42cf830e0a2408e41ff819605ca0e4d4711a41047619d811c838b045c0888b7c82e71a941354149860a059a08ec18706f649b40a482a307461c0408e8a4b149e06049d98172823b49b40a48187023a06040b9921d039105ce0e282a3037e0e8c1bd82e1020e04140ae815903fe4b640b78173118e0d748fa41ff804652840fb95488393071423182a306f60e8c38093b2838b0e8c0c593ab02de4fd208ed26d029204740c341bf8246071208ec2a313b2275496c8e5d0302423c0b7811d28ae008a0a4d26d030e072493d86b3037e061c0e48f6517e249b46918ceb070e51c41b28327286a206c0a481ff054e293c525930728dd07fe1bd82d1059e41ac0ff4149a4da3d946918ceb070e06fc5f88327286a207c3da881d0fc20724a388e3b1c7e38f40c08365149e292c983837b030e0d7c0f581f70f2e4c247c794fb0202041c08294a100463f8c0678f0d029201a4179910a9ecb4c1c93681871eca060490386b306b248940c35207a4da072493d506ba996176c168818f06f619fc2fc857d042a481c83581629ecb0724983926d06f6061c0df870103023484a3894bd05c20b7c083810502ba05640c49489293249ec2cf91f5112e3d94a50938f09723afaa5ec1bf28e2061c1bd86d917de52641af81eb2b0649ec2cf82510eca1abc37786e929795266a4c8e3ea99717e433d41c983920d649369525030d0726983926d06f6061c0df81c91496293c5f88ceb1a460e1c1b2827b03020c9c71f943506be207440f81eb0fc21ed49848f8f1aee53ec0808107020a52847f180cf02a214c46a341c9839248740c341c9a60e49b40c3818103921a9452a837b05be06241708105020e061ca5093a304d6544401141c9a4da061c37786e929760722a5ec7010bc63f2c4ea89ad04f60c9c71f54bba96e2954a1c54b793aa529e3b58a50839349b40c0818706f64c1c38081bf039229564ec84638ed629520e4d48d0dd21bbc1bd85e30d821b14340846508c608540b1810529424e8c13581c900454c1e9369307030d52360c6818b04d152262fe867aa8df52241ac82a504da4e94083946ea9130dec72e870105c20b7c08281a3274a178ca42c1bd04d5514e37b875ca7670a8c37786e9038d1c0639f8700a73b1aac35885e2a72b174433d52eb82460474011526d830e0dc4a98506d8e7a5212322c37d23a9023604686449fdf30945df8d2516a255f4a4180b11c913f3e8fe8f9a9d9753640a74ebf9d7e3b2c06780d71f213e6e2bf923f29de18f43b24f659eca020210ac57d06f608520c3c33b030d398e26085649cbb0dec08394ec9bd306ac18a48c38f821ed40a6489d8db204049bf48198932125c21b906c8fcf0e94a8e47e39416283c011453989661a0a128d1f50afa283a0f7cb1f18b6543c60a418783de061c0c0878b037e061c0f78251052e529c0c04265874e4baa128c18728d607bea7e81bf030e24e47f7825103de3644692927b037e2fcc0f683890a7235241b38733037e2fcc1bd83b5103a1f844228265289a538c0498d6702c612cc9fe9407256114e619387e719d907be0c3927b11863fbc12881ef037e061c49c853906ca07b41cb873506f616743b58a4b149e20641da881d0fc20994049809b29f63594083810502ba12cc3f180c124160a9cabf42658fc20dec132820b1b8606447e74819864e33ac3f3c7290e5e1c4c29b47e38afa0dec16f9309032222749fe41ef9fde230c128818713aa276469181bf127214e40f787e30b3a348c1b689d513b207b439a893906f6341c04d944d0ca61f7c3f38107020a05640608dc31f1e3e6cacc86b90d7a0b7c24c81a3086e1a023f3c1ed06da24e4a2687e710321f7c32995830ae6026c4ea89d9072e1cd417182e103460a6415395992b4e511c2a68de90946398c22884d10d1249b472e41ef93aa27640f78d070fc712cc2be837b0fc6041c0ac92f9a7fa3af68ce92b08fc7167417182e129f2068415382a5288e532a0f7c36d03da0e5c39a809b0ae6194c0f782990dbf569c2518cfa83df07b41b6944d0fc61ed43299583013627544ec837b05be0b846888049020204140ac86df0db603040f78cb9074a5094a498d1902161494a9d814a83df0644397851f03de076c0e6953b1d794b8e03a812e9d7b052c1778ebc83df275c4e983970e6a54ec0f74539977e1dac5f84251830e49ec36c81bf030e24e44618fef04a207b497185390afa2954528837b25f24b8c0c38fef037e24e446182510db207b429c8a5514a24e72971c18724f6))))) (q (q (q (ReplayFast.packedGroup 6 0x4fac885936103d106b614a833d06ea05eca8c952529ee04740d68ca91b22316c5c48ced0e660dac058941102a60aca0d6c2ed052a0cf4abf8375279a0d5c1aa817b2a325494a7b811d035a1ca439786f32a5a06440cf82530c9219bc9f5834102c6159c165858d03de1efc3e087c50ff6232c40488db0eba1a14164899b0a6e1c3c382949485930b2428086cb85360c94a8d450199d61b8466c434185da0dd414a95192a4a0cf40d687292a5a067408e8341002604221a0d2c726ce079a165cb2f170e4a943708b7484a708c436086c702c2120c8fa9294835b0bb414a833d2afe0dd49e6835706aa05eca8c952529ee047436c87ad0a02192433792a50b1a07bc3df87c30f821f143fd884507ce232c3f887b511b60b2c2e986cb09d2562428f819127d606b40b185670592300c6538c69191e325c058874902220d0492086c50d0a094c3ae81ab05e2079c03c814ea483127cad48c8285930b247e281031aed3f161b58748835b064436c810124720b2400c801301e6300c6538c69191e325c066922d016204442b984dd1f923eec7df8fc507a606b444c42cb823a0dd414a95192a4a0cf43d686f08593490416582c906d6554a920c33f053633ac9208cd0a54b2cbc5c38b4116d60dac192829b0ae61d2446787fd058e040c5ba450184621b04363816108f24a94241928885db0a541ba817b2a325494a7b811d0a022fcc6548d9118b62e24676836d03da1ccca08815305360bb2280c295067a0dd40bd95192a4a53dc08e87350a0216340f787c511b64b6439486f30eba1a1436093512a5a06a4003803f258e079a9a8c5c70bfa562296cc375052a5464a92833d023a1eb496c935126f21a029a8c29506ea5464a92833d0f5a15f437885d32b124fac9d3816283df53dca4181eea5b30a5436386c106ea5464a92833d02f604743d692d90aa6154437885d30d9613a4ac4937308fe4ba428e8536a5b30a541ba95192a4a0cf43d686c70d8255fc9e68357023a4a942e99589274e4dcc0228162a54b511c24191f48f5b171c30095888a0304745978b8716122c7c5a0836b03da09dc14d83251c761eb43d387e526a251345b584b30d8a449434280d320250ae604a82b90a0206027f6d39d2b1d3fae19a92d88a030e0c280828f2a3222f436c811d2a4a0cf4a7b8ca5170a33a49d58d7505360c9408887bf0f82040c3fd880905924a9417c4781a8de0b1a280c3832a4a14043c04fe9897251023c0c7811b1d3f663df87fb058d3d967ec81fb02c6315e004801902111e0608e8ca519d20a6c3c045019b1e0e0c1cd8739117a0cf4a92923f0bf215fc280867d0c820d7c14c8780948705049bf487f8136569a3c0c735023a2fbc62b887f194a2e141b481ed2ae60b3c0a982ec8a0317e432f8a490e7247f4a288fdb03821cb418d8537086214023bbc0a502c5171628f953b02a10ae60bd8d20856b0cd40e081e703c200fc0d44095ab7249ec1ba8b852a4a0cf404a828f077e54641c28d8d02a604743998c57194a33a405895b106d60ace14d8111064a1efc3e0879710120be411c954a812b36341598f650cfe0dd4a928c572ae62fbc0f6836d023a3294399950d067a2e140a98d63012a026cac1945f056a4382159c57d012902663df87c30f2e1fc414c95a1049502565c283752a4a315c058957317de07b41b6811d194a1ccca86833d02a6363c5218a4729061efc3e187e10f2e1fc414c829b053e0a74127824b19d21a2434381ab07360c5418b871311020ae4a2582b30126026404a820d02c6194496b85c5009e1e0215cc29f05320db46e9835f0eee3fac10686410572532c7f647778ca21ddc446862b1fd156e60bd927a85b30cd4a2882d8ab6f4a243784f659eca2fba9e3c381278d56d6191947eab670cd418b55af833e08ba832c38f100a419440747a986461ea2ad6c19f03c156ae115863d0bfa19e26f4c01b002a03321a3c347053237a412555a386460ed2acec32505f9566e1b9828f2b253c161c78f04ab270e849e654bb833a528234cc3352b1e0e8c0dc828324f61a640f0819f28a2564ca5d55998daa1304157559782020b0aac9c2ab062d56460f88263037a0ab48e9534d8aa24d32ac7c28303720e8c90152c58726514c37b8117258943f687e872c855b1cf4156835eab1b0dcca9254538b12514aac5c6c7090a1b02ac3c32319d55616148866f2aed50161c09404aaff06240c581e0aafb12147c5557ba96e292aabcd4a91a4154f6a9e8ca4a8e30d1c14c9470aadf0dcc1479518aaab171c35a5553864a33aaaa6c387071a33b2100c201101d55269a486718af619c2aa0c32319d105ce0578172a9330784a4c81e6aa7b0ca4690553186ee54961ce8289279954761bb87508ce319c4375874c9fb715ec3a987510cbe19c47ed55198736544619883beaa1b55e462b550b83820c6aa80c57b0cd64ff2a7fc389072e3492a7dc295279953deabe8c150726316aa77c6b304d153b61cc858d05120e740dc833129da1f1446d83bf069a0d3c18b94ff04d153b6198828907321634167816b015e042ca71c8c706b24b62a64c3a7299153661918ceca97b0c941948cb884c30e1ca1a408d84c20232a4cc03f26e551c618b81ab0499512e1a382b304154d4613b81ed0416512c10842d983720b649a8816f118d4a960c892a4a8df1ee4400544b8c92) (ReplayFast.packedGroup 6 0x196c93880931fdd196e2ca857d086249c405380a327520d041ab85650982030498f802289ef0c8408e8c7905360e4c27b86c10d8a127c15982fb8cde341c2b98649023a31e41b5829b13aa276467d953b05f634642e286510e4e1b643a488cf11a2216442495a91a211946382870f23a50ace49c82b289ef309408e8c7906d60c8414d83930e6a09cc1488bbf03da0acc3f78d070d32167435f8649023a31e414d89d513b215f432d86670862124c14f84f71a3217141fb872725124ec2159cc25177e07b408e8c7906d61cd432841f993aa276408e82b3051607e445e923f275e19b40de949883f30acc35281f88f031fec37ac103058d171608e8c7906d6344437081030f0217120fcc2b3051627544ec86c103f206041bf828b0752489c9019591297650aa0fcc28b0d8207e40c046dfa2164d8217dc3930dee045c2958eca83f30a2ca8481ff27da536c0fc81bd0d02172c2fc87290e5e141c38e42b3823a31e465c829b1a4a0e4c39a8c2505660e0c91f94e90c9219b46888d07177e24e42b7809b06d207b436f42b38566060215bc23905f10ace69282b31a46047463c8cb905360e4ca5e82fb0d0a0adc1bf86f50cde341c35b869d2b12086ca1e8cfb1a22128c1e991568deb32e463c94bd1a4a0a6c34292c51a3227544ec86c70b32562c34e847f08f256240cf819d288e1c1425f851d024a047c9d492c301210ade08e8c7906d6309439a8bbf12720adc0f68e3b0d8e4494809864901a6438217dc11d0566348c36086c5056e0dfc3378d070ae632e463c94bd184a33eca9d86f50f5a0bec67d85730c920dac14d87351c3e344437083d30e921d64729906511911eb679193b922ba0f4c68842fb8c920dac14d8393047e0bec39486d90e922324402951e85f70a6c379952d05f606449f5880702c61fecacb46f5a25244b47868759277244bc89084190806449c3c89122856f0adc2598d068567047463c8d2306d6309465c829b07261cd41488bbf03da0acc34ccb5102a62f52328c49f0966341c2b9865310fd0ace08e8c791a4632e414d82b7297a341c2be84b305661a1435c92c51a3216642be89d513b231e4218869d0d2e4ff423580a701464ea41a083570aca344425f84c10dc2040c2f181090bfe40ca1a0c5992926056415ac4c101fe0d6c2b242b38d7e199c32d89d513b216742188493053e56dc394429f8c464a5a126c2b9035a27544ec811d18f2349419a824d070622f491f93af29d21bac324866d1a221c440e08d07056a2efc14f872d0636026c13986b906d2309428f810b0c5207b41f48505042234643ef8589097a2184279424d857206b44ea89d9023a348c1268699053f0cd414581b903ce078401f81a90bfa0aca126c2b9035a09340c08d23023a0a7c68382b706fe348c19a89d513b231e41a086490cba19a4a28872911b21eb2219c03f251d0d061d283350d821b1c1a094d30fce10cc2a5c5370e5910ce1d29451033e4b6cabe434186b20aac116819f288d0c0e1ae88aa856f30945df893903da235214fc9d513b2047463c95770cde196c33382b50bc60aac46b424d88660d2c15c81ad184a0a445df81ed04e653fc08e8c791a460dac19a8d250e6a27544ec88d51a0e15f41268b5102a602c4a418e490132024ca1d93fc849b0ae40d6834d023a31e446b82b9035a0cd41a687e71a323494612827305222efc0f688d51a0e12cc2be834b29fe047463c86bf0d0a093437a858903da1cd4394872f0de6147c2a5424d85720a440d68d25184a09cc5df81ed066a235468384b30d7e1a141a687e71a3216241a594ff023a31e41b583410fc20a7c126820d056e056c818424d857206b41398291177e30940f688d51a0e1944326824c853f15f45df8c7928b2512a126c2b9052206b46928c25177e07b425986bf0d0a0cd43f38d190afa53fc4ea89d913ae274c08e8c79053e56cc379824d0a3e0c0c3974433857206b40c082b9035a0cd4691827305222efc61281ed11aa341c4ea89d9023a31e4219943b0cce1ca446b88d985561bc246bc6490f5b0cd43f387ac91ab047463c87efab061b8468847d3894603aa219c2b9035a047463c83350afa12cc35f84330dea1ca438987ad9a3213de94f8d1088670ae414881ad1a4a30941398bbf03da12cc35f86850afa0e94a7f811d18f20dac19a873509ee10cc37a87290e5e1bcc389851f1a3216242a5c75d11aa235c46c82530f061fc42a5824f28f213d237ac9d513b20c0a280c10326fd10ce1d28bbf184a0a643f38d190b120d043f0944b012611c42af855b0ac610ca27bc2b9035a0a445df864d0ca23094a7f811d18f20cd469287350a021ca439786f30e26147c68c8589049a5654342875d11aa094c3a18e66849b34642c483a5184a0a445df81ed04e60cd417489d713a6047463c82992b2a1a1414f875d062a235c46c810b0f6a1e0c3f8814f09ee093403e90fe8a030ae40d6857d13aa2764aca86bb06070c0c2ce84312512511a14fc589053e0a6413983350356073412687ef0fe21ed446c875d0de61bd418c872d110e042c28f888f029a18ac15b90e4868323543f6875d0de651c2176c4b308d50b2e3e088090d950b261c8839919d90ace35286c084a707b41b4879683df19bca3241ad86ea0a5408e833d035a53a42bf88bd247e19b40f78163274e07a43e981e083df)) (q (ReplayFast.packedGroup 6 0x21fa9e1c035278553d635594f4a7df1fcc9f7525980c649629c3c595270d475e1b491d6a63301d498c54d786f652c4a6b82e4aa2314cc2978cf6aa1b0e4c60554ff87220e6460d54f9871a0e241c38c1aa9ef3ca420a8f4ea9970b7c87382dca97f4f2401154bd8c461c72a5dc5850b0e160c5c154a9a8964952a4fc5850b0e29eaa4ac38b283d4b5e03992d6a90702c4a5f4ec79d7e035406880d91d8d51f61d7835ea8f715742b184989d6f165428a40df81c2037c75b54418c4e178aa15d52f1ed350ac76880db1ed14396a209396959314cc5644fffa1ca3ffc0708ed0916722cc31554799e32100c78d5471a26e101489f546fa2b610148b2545fa61e0fd20d3c6ef034d449e89383e0834f069c30254598bc607d4a4a4fffa1ca3ffaa2ad31f26e73ca49b98f4ea8a73c5c78784031e21512e2e39396a857034406a8ec89f57194c7d553b784ee2f129aed35d09394eae00c800b01594e4e03e814ea6f310748c1531fa63e463420291a8a6e7100c79b531f882210748bb53098ad615a468152db95be128456952d98a5e2aea56ac56b0ad22b52963c20504063eaa95fc897240d4a9603781e6a52f15b42b48d14a52b14bc2948d0ea4f3212c411524195122a5c13a8ac4a24f013489350e3872a306a153c55121c50a96152835b054e5512913c37b29ae0b8416f81892961481e2be846a82d305a443b51ff8b8e4eda8efc009000e03328aec4a519e944be8cf91bb08223d0a896c5fb07bd44a63de816aa24f0de4023804b28a944969cb85d30989448e2b6856b1a1544862538d30a1cb035406c8f42a1c7155424950e19f2608248694835804e036c41a506f8bb207ea832c56d0ad615a46ab4ac98a5e2b22818c53300fa129c21344f18b0613c280ec01128f9404e0f695a69fdf154c36b4245872a054c1224feda806166c7f6865f24f13fb67ed954906961d8a7ecc395283d3f3e2fc867c9ecb0fdc28e4f23a3ba114a122d1dd100a203c0b3824505f13c364038af29d9717e49bc86789ccf0a6c1294e538bf21ca2724c3752a2107160e2949e85970e4416548278742209a464cde91192178a6c7c5e3001e06a26c6c0652a8e02026c0c6010de135d62fe81a8970b0dd4ac948d7a03606a42fe846a8267235409941ad86fe15fc0d6923e900f201c46b8180900f02541d08827012a235c1d0811d100e09bc3798ca519d22e146c0829b064a1fba524d587194d291619d94f893a70674a9148d7812a506c1d6826f0f16047446c817b19d2360408b88d7243a55e246cc3ad0e760e0c7e748d78de633a46908d8d06ce348465287a9870e1ea246ac01900260332468d1f528f61592464d2bf003a033243fc6730dd61d3a403d4c901291ff614d87ef8722438a38cc5f90de113de1bf871885730e4ca2942b381625082126c397290507261bb9518835b08940b1417386c60b1a04acd8f02e6047412682b3012a09340d68173057222f436c923f076204746528ce91aea0d8c27b81c90fde2e1414d93ab02063f623f7c6e70dd61984a4b81bd03e20ea4a9a44f7823a329414d83631aea22f436c838d09ed0ae645e86d905060e3408e8ca519d235d45f7836305360ae4a1a42d9809208aa126c1730762093416c47ad86c60d945d1478185523faa16cc095117a1b9c37581ad07461ce41c191fd247e05cc1d88a490f020b647f681c885b30474652836314921b9c37581b9071a0ed440d91dd05b22e1416780af273a09aa16cc6eb03720cd416c866129311e0608e8ca506c6292445e86e70dd60e8c39c838323fa06e41c68273076a206c8ee8781170a16340b582cf021602bc9ce91ff1fd51e061d18739070647f445e86e7050615fc375906f247d1a6609393ec8b8b06149c981b0835b05cc08e81ad0566025445e86d9035a17140b9465b844a0a5a2e2d4a9071a04746528ce91aea15361b1829b09ef0ed415cc78110390aceaa08ca4835b05cc04a81ad0762093608e953c835b52a408e81ac83f3477c1da41ad917a1b9c37586d9070648fc2bf8739066a0e341d88ca5149206041b18a451aea0e941da8103103a1fec163829906be54ac3208f6482e7047415c81ad18f2093465c829b1a4a07e419081730e7215fc1c188bd247e53a436c86eb0dce19243368d111a0e2efc081836901360b1c3fc87ff23ba1f94a878b51240e309449c935e82e70ae40d6824d03f2349415986a502e50bee80e8fc482e70a2c69183210d8a127c3608649023a31e41b58cb905360e4c39a84b31a0e54ec17d8573177e026c27b8b512612543c3e187c10f4e202407282f9035605ca27bc1ff2a124fb40d581eb02160be440388450f2e153422742b3823a0ae40d68c791a460dac12681f9064232e414d89d513b2349427b8685258a34642e2865b0566192434c866f0ca2341c39385730db23f1446787fd0dea344234ccc2513aa27645df893903da1a642be869d0b2a10c49d8873d097e159234ccbbf023a31e469187ef1a0d0ace15c81ad023a31e41268cb9053607e41908d2509ee1a149628d190b8a30941b583930d8e0acc1bf873513aa276434e848308fe1a5c43f85e3033e08b43d681eb0d3121fe38284bf0a251eb61bf822d045e0d540f980a5275255f232dc11d18f232e414d8d230642349434292c51a32309413982910d721aec5df81ed0fde341c2be89d513b2) (q (ReplayFast.packedGroup 6 0x1cfc39c81ae895f187c2f784c887e700046d98d9f1b364bfc442888d0c1e000431585eb0fa106be1109488813f0d6c1ab831500021cf439d809f035e36cc6cf8d9b1b76183c7be8623110a17bc38e888d1b4a140c9428dac835f37f40d78623095d06be02a83cb0e7e1cf439d81890bde178c2f28601035e23346ee871d0a060fca6eed0631c2d0fce307805520c618bc7028e151c1a0fcc44748cd8276383a1f9c86711d506be39e873b035e3abc73c871d0836140c75041af8e7a1cec212841d1d0239dc05ac5030e39027e1ad8357062a00040d785ef013e55f405a82ef8822107473640b5800223346d3409f813e0fcc6ee8db31b3e369417780b49bbb04ec1f9c73d0e76383c70b8e071c0a377438e84df07e64c3caa941af800206bc6cf8dfd827637ea0d7c001035e18746dd84af8276385a0d7c001013e06bc1778d9b1c1e381c20888b5095d373e948879c9817225cabe48cd800222a66d984030fa3225c6d241af835e1f42414c5e70c551f460008e070276369a0d7c60725f622144468001095e06bc09d8db32aa610243158da51b52179c02693bb1b6906be0008631035d12be6cd8e0f1c26104493444338ed6332a0d7c13b1b6502de0f380018e7e158c2ae8557031207440ed81dd000202dc21984af105206bc1e58623053e17bc2fe88cd08fe12044548dd31c7e389c72d8e5500b61f42466cc0b1cee105474948a9915238bc7238e0d1d4a3a8c3078f7d047e2332454c419083e38147148e411cf639f4739805f0c6e12044548dd4835f20a41ad8357062a00fc1ae873d0aba1cec2b08ddd0a2a06bc38e860307c618741348eff1b9e390c7158e071d1a3a1c177823f083e305c6098e83096e149c60a4dcf881a10247178dcf1bfa179c8f14eff9cb6103472b48298f22225c4144dfd80c621bc6fe86911c2520a66ee8829080638147148e551efa2214446871f1b9b39fc31548299bba3bfa257c433016e00042ae8561105214746e688971ba212ba77fce571c56381c7368f7d0bd6478a6e8c5af0a6d373644b81ae9817106420f8e72914f021487844c988fe39ca257c4af0812105473644af9d06100c73941af835e100c2068e76835f3a1c20c8e6c816f10cc0ed8e4b03ba397c1d981d11c62077472f8e0f05de0d5c1ae81db007e0d6c18a924d04ce392c6ed823d06a20efc605400183a2076c0ee80011c9602dc4428e5f1c6206bc2198e0e835f017c43782ef0d223a240d795971d55000605b9291110a07740ed81d106ae0d6c0008631111e219c2198315114e183c92d8dd10992017c25786911ba6399472d8fdd091e395a264c73d0aba1cec2b08e031b9a383477f8e170992381c28a80630e3a1a4430e8e1289931cfc2b1855d0aae06241e58623053e17bc2fe86011c0a384470a84c90902382277fce0d05e24d64ac34dd1a4b6183c6e88e031b9a3bfc70b82f120ce561e0d88e07047e123c7094eff8f223bfc7034dd18c1e12bc97f8e6b0f223bfc72b48a783a210cc05b92911bf620a46ee8e2b00c24aea414c03f2719184e31185110e3917164448dd2800322141ab835b1c4a38fc3078f7d1bfa18c444788670b8a0c5c72882f12582419c02d8e431ba2000428288a68003391c0008e410c06146a000c001007e3e0c9858de71c9e0b6c96645c5910a38fc7be8dfd25223bfc9958e42816f076c44680b70c62392a05bc88d105207740e886311cbe38c42e28e890c2602da96ec73f0e7a06242f785e31cf2180401b8eac816f074444686311c6220a42e28e89016e3abc2e28e8903a238c40ee8e5f03b61cfc39e835106ae1cec0c4823f047a3aac6ed861d090a4b7487f8e991c1e0ba438e93cd0a0e3a842f78e792796178c2fe86011d52132475645ef8e7e1cf40c483c90c06178a264c5ef099211041eb45c583a238c40ee81db0e7e0d742b1855d06ae155c0c483cb2b2239e42e28eaf053e1e442f28601033e3a8475684c926160f5c019843b1b964bd41338ddb047a30b22e2c1d103b60774ac88e7907820f2c7188e5f0e7e1cf41ab835b03121bcc30c82f1062e561c2f185e50bfa18047548ead0d92171475595952b2f08f42478ddaab2b38c4178861900d606c43ec886b0dfe137c92145c5847e18dc2e255879c620bc41ae83570c3e561aac8c3cb1c62397c39f835d0ac61cf42ae83570aae0d6c0c48603053e178c75783170c3e0bc4ac3c2691d5608fc6065583a62e213c7584ddd8c1a183c7154dcf9d464ee4749488bab06375c6e7888b1bb9560e948888524b638d412a8e2aaafb3a2473c84051b6539fe2f585e91cfd4f8e30d873723c24f8a7c2c2051f0916a62d484feaaf30ce49fa557795f2194c56d55538bd6100c970554b8c1e18ba1fac06109de0fd23bfc2bf0efd55261c5836305360ed4122881aa3ab0df42bb91d4aa8f0e843b153318222114c19288c2826705bc09948a9848618540d988a90d194ae60139330913f186c95c4657888e00cc44f8656aa8b1c4c65e5541aa821c4c3868d42aa83330c3858ccaaa7b1dac6a6553b97c2194c6aa45598ab216c2a9ad535159e128456d5535894e1294697552f8ed235f2a95c355077d4c462b4858326224dfaa91c57902c5547e1bb94e8aa370eac3b050e5a1ca125aa38d471083a10448984f9b87063e6aa57c32f295d530e19d94c2895b0174256487f8702) (ReplayFast.packedGroup 6 0x3a620dac873027a3abc3918ea0835f015472585ef203602dc0fe8e8910e63abc30e87f51d55037606d8dcb026a033e0ac8df48113027c19a833b1c6200046d981d91c960d741ab80891cf200b406e81b5043e08849ee80d5019e376c0d7826884430f2c0008db300aa1cfc39e81890f1e1e3443388850d223aac30f85e325ba06946f9421f88363a84282882b25c6171c00581a8836b000404f81d9066a36cc19d808901ba0f2c71880551c961cfc1ae873d06ae06240fe819f0bc6187c1348eab0fea033e06a80ce81bb36cc73c802d1c62392c744957d0c3603740da8ddb0e6e03543ed92f727b906d601692ad035f03842428e9881bb38c47258fe11d550226044901a819f22246ed40899c6202dc744804d00aa392c1ae83510112372c11893bb1d32102c95c82410f1a376c948889f09be4d3a044c0b71d1201341e4818904b2392c74c80e1081609046ed806d0112008c0798df500524ab205bc1fd0bde180c02a8e4b0c3e3aac05b8dcb05ce3a6407087f4816f17bc30f8eab03fa015472580db0fe9027e000835706b6027c05b81b50df2079c71881af062e033c7448897035e3abc17885630aae39e406e82910442087c75484731b96111c66940dd846a03cc9d3872b0a0a4b8a067c0b7036a38c437c809f0002079c0d78eaf267e1f6c97b82f106b60d5c18b805507d2037473c957d005a22646ca814109be04b46fa816f1bb6033c41840dd836a1be404f80b70002079c71881af1d5e4cfc3ed83e925ee01542f78629057e087c6e580271b2a03740678e99090a376a15fc729274e08d20d7c1af112e39e211ac1411be906be0d7871f116906be00083d1057e00b453f873f0ac60d442ae85570e720d6c0c482351d5208840d786b90d021af47558e9908da41a402293eb1bb60b84036808901e652fa15fd32b2af908d675685f314fe0d441ad8df9057e0b840798235106305646e54235805a111c1ec88310f26051c11a8ea11bb6141c99642bf8c923ab41e885630aae06a402480451bea372c23982bf09a2111c6454df9805a087c1418dcb088e0f644188793028e08d47508ddb0a0e220253fc05500021cf439d85c70c02069430181a31d5a39e49958e892afa186c6fc92fb05d229fc38e4df98faa219c01b8df3a59a37d26cac001181601fa53fc507116b051c75048999c46227a37cc1b5000236ca16dc3bf279506d605b809f00020d5c1ad8897036a367c6d2860f0bd629fc6d386f900b6365c99583171b760bc416d862a9053123c6db42db800236ec307873d0e7222344429345036208dc09984df0a0a1bfc6d686c91f0636e46cc860105b51be60008a7f1b4e183c39e873b0df2223444292c125f636ec17486128df317ac307862a836b12bc0da45c582aa055c6ca8185000912be20886310822015c45a41b5912e00040f380b7013e06d471480550c1e12bc99f8885111a22642118e73105239ec35e81ae895f39b49958e80836b1074140809f016e171437c841d1be612bc0da8e37006e37920dac41d0bd61cf439d8055036a0ba40a0882f1bde141ca5e4df38bd600b420e83d90876027c05b85c50df21cfc39c8189009203cc6f98055028e06d417481090346066c3408df91d1605641f98dc89bf31cfc2b1855d0aae0f2c971829f0a0a3a9a6f9c0f300921cfc2b1855d0aae06247158e3907960a7c0d181088df310742f5835706b61bcc30583170c5e223c4468867110a4cfc7158e3700ea23ac01b8e2f1bca141492b45c5883a17ac39e87390c021714305862f111a221499f86f88b8b180439f85630e7a15742ab8739031237cc1e5829f0b890b6e16d86f09be73a440a3871f1d0d37760a18de4905f051c0a08df28df31bc416d81411bc9171637882db095f05046fc41b3828237ba05bc09f00020d5c1ad8da31c4e02dc72a85c51cae4cac18b85ef0c3e399472f860700aa06cc2f78e5f0c0e18c42118e59271212ba2e2ce5f0002368c713805508221be205bce27016e395c72f85eb0002368c202861b00aa4c4a05bce5f1c4e027c0008da3265639ac30c835b06ae0c5c1e5841d03ce02dc30f8e65248e01540d9c88d110a06cc88382370b8902de2f586190002368c01683c100aa061439f873d0e7606242f185fd0c023984734882f0d92223c446888710ce221431b8f810366399472c82370d761ad204fc0010e7a0d5c39d835b062a027c6d18e271cbe380c30780b71cd637746fe8e55248e383472b8623027a1c742818e5a9c1b183c02a888d110a4a4471090669bfb00046d18e5f1bba015439f85630aba155c0c483c90c060a7c72b88b50002368c72f8ddd1c1a37f47344e0d8c1e213a6fec13d0e3e396a6eec41d0822395472b86230bdd02de000809f1b46389c7018e5f25fe221444680b71bba107444b8e549bbb4fa473493a7026a37aa417c5eb083a18ba05bc0b7013e397c7138e0325fe2214446860f044212be4148e6087e7009c2f39244813f027c1f984af11991f4623f8eaa895f027c257860b07e61f44318862b084610742db85e7105e0bc499f87d910d61d6437d482f9c5a38a49c48e328fa32234442933f1bf912be04f80b707e637f425780551132108c09d8e130d763822257c1af095e179c264c13b1c2112be305862b111a22142648423267e12bc71a44c99bfa015441744af883a10442578e2a835f)))) (q (q (ReplayFast.packedGroup 6 0x155c0c48db31b46369c1e586270bde178c6d285e50bfa18040cf81a31b6a36e4318888f111a226c43388ad114201746db847f1b5211ac22083d7010641ac32a408386a20d5c39c85bf01061b8c9e683291a15020e370864d173d01766d08db31b6a36942b185570e721a14304863700ba36a4361846b088232446b486e107ad0176240868d1b2d015e1ae8357259209b2013c0570002009c6d9860d112e36942f5931503121cf439f8083000200a40138db300ae225c6d280891b3617ac04e809f0bc600843ce805d265a365a04fc1bd038218846db82550266365a04ec4df07d9025e28380548113015c00080271b6601843ce40838002009c6d988971b4a015c30685c70bfa18040d281a31b72560c4478867006e36640d78061259a366a02bc0011152009e1f48001095e302c01481cd095e392c02b83e90112025c41b883b10a21e4c04180271b96096474c83fd01c210ec2544097811217bc303934a811300a425781cf1cbe015c1f48e79005a020c3c6929100ae4aec1f7861709be3abc02a88cc810700a40e68e4b039e397c6ca80db0282033c6e5406d805a223c44a886725ee4f8403f843b01b603546e392c91ba5015639e873b0c4a0c4c38e40298002027c0ec808900aa38946cf80291c5210740418e2b012e223c433806c812f17ac970406d80aa02240008d9f005238a420e809f03b238940418e2b060238bc3928e3700da2252041c41d010638bc3928e370e4638e49f4888f112a219c036d2f700d9020e1e5841d0e7e158c2ae85570312020c71c829f0c0238dc14088ea810710742f5802d0e7a1ce430593bd1f06223c6f2886705a64c2c6c08e3680db00b401b8de500920b4c08480f31bf6014c0ac807f01b636fa014c00100aa367c04f81d91c4a02241ae83510c0600a4715806d1c5a4e2417382310676406a036c55d0792062430185570e7e158c14f8e39084603840368e2f0e4a38dc1fe93e908761f34448406d81c2108c2f7861f1c6a49a44478799027a050c6fd8de501e601d416992532036056404181fd1b7e009c04e4029809a000402a8d9f013e0764712808900ae00a471680e106c100a602a809f0112076471280011b3e01b4717841107d217bc303835d06ae025c01380291b7e379423093811c6e17a443a888d25224f041878fdd09be38e46fd861d060e09a4099888a812f015404f808903b238940008d9f00da38bc04b80db1b7e05646ee409780aa027c04481d91c4a00046cf806d1c5e104402b85ef254601fc71c92f70c3a22549348e3480db180c0368e2d05ce4e246df88351c6501b63928e370bd2104402b85ef009a43ac56380e11c6a223444a861d25224bdc71c887100fe37ec0148de505a64b3202ac089013e07640008055067603c40368da501ba4a8404b8da881bb0154000808901ba22340788da700c6373a036c0550002027c0ec8da101120374446888524b6365c0788da700c61a446db81af0c3a36ec97f8d9b00da4a4444788670bd6100c99292591b5a03cc3928d99021a36e20d7c0010bde27c46d240f180aa000404f81d91b42022406e888d110a496c6cb848f000202243078055013e07646d080dd111a221492d8d9701e20ba439e873b1b6e1a4402f8d9b035e184c6dd41af813e06c437981af0e4d06c602a8001013e07646d0808901ba2234442925b1b2e183c07882e90e4636ec97f8d9b0a0a4d3a086c403006d03c60d89067047e20a46d3405580aa221444680dd8112027c44b81af01b903b620e8e7281bb183c6e6408784521a0202ac0550112027c0ec808708461074208833b01ba390404b8e4481bb496c34880dd012e39b423f8e7c812f025c80d40dd9d3a3a0c2478dd8812f01341ae83510369021e04f81af00aa027c0ec808901ba025c348925b0c1e4bec174924f046e03b407880871d6a377c2478e8f1112383470a40f180aa027c0ec808901ba025c446869124b639f46ea848f1ec639b2043c055013e076404480dd012e03b444a92f72572223c43388931cfe493c11c925b0c1e4bec1c7818506421cc41e0802d27c24cf401b84c726164f742e2827904ee021c44382a10d921b6c36e80f1085e1de4086879508e903c6110836f0691021e04f81d90112037404b80ed112a4bdc01693dd01c2223c433930b00aa39fc99e84c7099e00dc9f083c1257222b492782390d22496c30792fb030a0c842df842d043e0884324864b10161b8c14d824125fe05343d8808701e21de2120c089249e027c0ec80dd012e0c84307805525f60e3c44a92f7005a4f7414d827704f20d742b1835106ae155c39c81890d960bf40858117067a2f0c4f28b551a3a06741a0823084431ee43be93df0299087e21695a50c7503b673f954a812f183c02a81851c8217ac0d78e4f0c5e00b41e0888f112a219c97b93e1006e01fc6f3804905a604240768779012e05646e041af8e7a1ce416a8d8081bb17bc0269250816f04d46fa4089813e38c40008db303b20d741a8833b0112383c06e81af1cf2013480d80b71d12102c74c81b584b24eec11841af9b6601541e88417083655f474c8ea10e461c947578ead05ee186436492fb0fb221ac37d87590fa1037619d80011b6601540ec8e4b0e7e1cf40c480dd035e39e4016807f0f1e1e3443388850d223aac0da8e890796187c2f185e50bfa0f64754844108fe) (q (ReplayFast.packedGroup 6 0x256c128827d13b20374145890512f60e2416d832928690b6e0f68273149e09f44ec836701ba0f341e4881d0fc25134507857d05b6024c23986bd08d90b6e0f680dd079a0f24936864905d9094613e89d912b6241413d818104fa293c18a85db0b9a0dbc1ea825123ea10ec16d815d0d02409a1eac73b14a90dbe13e8a4f0b3e295213ec0dd06ea01fc13e8295067a0f5c1ea832506dd0f5614a831507aa408a1ebc37501ba256c482827727ea25ea13ec0dd052601fc0bd83b104f90f560bd893f120a0dd400b801d067a5494a8c897b019a26c491480b102220c947df436faa3226c213ec1fd056224fc4828a4f062a17341e58021002e003c2ef83c9003a288c37881090dc213dc8149047207a1f8c1e983d520aa183431688910fee09f411b80b1019a3eda1b0c66d26390d261d0826e8683003c00e951f29e202b218aca23020601fa187c38302c50c1e1958fd685c70dc417143018af61912177d479082210748aa42e78e7215fc8fa42e385460cac17042db949e194c4ad42d58676066c17142d38796005c1e6801d093e166c15fd21d25390a861e683c926a50a7e2bb9374850354ac11542598aee430a036c57900d909560678241096a27ea120c591046b15e42d842218de21cba10fc58f0a2907663b489e4839b478494340cf801e005c04080ce836b080c7d740cf87920f2c07880ce805700ac34785f5057a1f3c45886e28367185c1fa41b193be1db453041af8bb6175409995310d6903c698f840f084a106c8bc40cf81e20f2c1e480cf034b10042068f2a8267176c2ea85cd0bbe525c086ca610ed2296a078c3c907964dca070c57d23e903764038904819f3c9405ac4191e71027e2328225015902762c893c8812f1074a3a4089802e003c040408792d62474a2e826f12e9020e1b8957880ff241408e899a80db1cec2c991f480bb164ca1b40578c7a190413640558b8e174433e4053a8e2514a028c63d2aaa19e2026c5772a3900de6bd876b1a2500b6387851280530bbc6d384031b49009e18a873d0e76188c05a400186ba0d5c1ad8001005207340e7802d004e189c03b85ef009a01446d9841708363a6401b8ea080a301dc313835d06ae0d6c20e8419082a36b401b8da8809b01dc313835d06ae0d6c6d28e79084610947398e77006f488c415850327c9009e01680270002369c744841d112e39b2016c0270052073c02e8055009a395c744802d0bfa18040d281a31d163a3c04e8631111e219c01b92cd1bdd00b603680550052009c0268e890bd6073472181cf1cae017401688970106014c04381a10112025c7469399111e225443392f727c201fc09d843b009e014470380571bae05bc96540978e7e1cf495a8e431cae0d441ab83bf076623ca044ce8b0e7e158c39e85571b9211cc32b8207088e3a344aa92b4810f020c029804d004e3a2c02a80291d1217ac0e68e430e7e1cf40c481a91b1e01143108dc90cae3a32029c029039a009c02681cf1cae01741ae835100a608c2041c029004e013474481cf1cae017402a802d039a000439f87390106223c43393e1027610ec0a08e070d0237bca21819d2599020e013804d0c623a22036c04d004e017401481cd1c86036c6e481cf1cae014e0ac81b2809b062401480890346069430085fd0c4e015402e81cf039a01347258e3f1c9e393404e882b010d01360c480290112068c0d2819f0c0217f43138055009a01740e78083012e014c01481cf00ba0624044860100aa189c0d281a30106233472f405380a6027c26440539c06014c036939908fe399204fc09d0276385204ec631111e219c01b83f30276378c0ac8dbc812f396409d8e08810720ac04380831cbd021e01680831cd2396c140930a81074b344174055912e01740138029039e39b472a86270276051c702882b1ced013602e8029004e062402686010112073c72b813b1c0e050491d8dee809b017401481cf039a062402a804d010e189c04485ef0bca06940d18097013a18b444788670106395409d8e04813b392c73c8e0f01c200b422080530df9025e966809d012e027c72f8e551cd252ac6f5409f813e03840678853112a4c5c11a409f9c823944727809f1bcd033e2548441028237b204fc6c90efd0276966882f1cbe3954734920d1cb5021e026864900aa01740138e892b06223c43388971cda020e0168f80809b01740138029039e0d742b1818901060f2402686030bde02240e081c31cae04ec70381411bde03cc914815924ba54fc91340838106015402e8029039e021c2fe81a50346398473d8eb12b06223c4338037027637dc9668e10810f020c02a805d004e00a439f8739031202247478e6d109e00b487b888f1b92219c946843b010e3a2a044c73f0e7a0f2ca204083804e00a439f873d03123a2475483cb0c4e022202ac05d004e00a40e781cd0e7e1cf40c486070bde020c02a8e891d520f2c044c5fd0bc5015601481cd039e009c02e86070bde062404180550e7e1cf41a883570c16022404e85fd0bc60f2c16d8e56813b398402c8eb10c62223c43388eb02763a8c04b8e108113009c01481cd0e7e158c2ae85570312390c7288e4d079617f414f40838106015672a8e791cda182c740813b1c0a144402a40838b6600b422083d9105a219c428888f0c62392c07084a880bb009c01481cf039a000439f85630e7a) (ReplayFast.packedGroup 6 0x3c9d843d7801e4b0a1eac00f25690f3600792768797003c2f14023801e008a1a0c37107b10cc62cb940c8657182c42b42d380820f8215fccab174a194c6484285810200f40b140ed81da108c20a8da481db03b46d4425584a620720ecc041251d06c61fb83f0835b002c973410d821a06b47d484411f3d06b62228447230504368de8faf0886463a044c52f17c9021e43b80af291501fe42c8846801f022403f8087001e076408681b082671bcca0e410d870653a41ea40cf8b261d7a007c00f011201fc0d6810c80430e6c010401d8656497a00bc39d050a480a007c01d05260dcc2ea8017001e546415f958d0039033614a951880db4e6c2d140218656432200ec01d0afe0d041ba82550bb61734010800f242a19f423283d702c5007612a8133096604cc00e85db0b9a1a040bd808900fe0cc403683cb002e0f3416980cf0a6e165424e927501990436043810c87930e64a0f42e7852a0cf40f442a186ee4f32146c1530e6a0e645ea425580da0f2c150849707ca005c00e80cd05ce0a3412a42e780da0f2c15383c905423dfc2ed85cd0cf606b61bb80892a4a06b2099c0890265080e104820322890a862ed85cd054219f4044806d07960b9c099c07f010e04ca173c2a726390a8614a825580da1b120d7c35d098d027620484231e49022603681af013901b6044807f02fe022403f857904aa008400b800f085a47d4036853502fa2704040812b13a224ac479807d0226366a036c08900fe15e421691f500da0a841738a0485431dac150442d811201fc2d282548543022403f82550542022403f82550b4a2804044807f0af247d4173c3cb002e003c1e4808100510a862d282e6835f16bc12a408981120a8421681ae87ab0084007801d07a910b61988021001e00740ec83d5870615fca7e94f107a902260bd84910ed2120c04481af0796008400b83cd003a0d04488894b085a03344c2849501621654264448389220a840d783310eda1da424183411222129450b4483890612944e345078afe0dba267d47f292912460d78331054228740448917094a133c35c850707620cc41e58021002e0f24248837502f654644de81290222428c84b90ab08062812283c331143a245c252800f003a07644f5866d12ca02b413d809b1f21133e0d78331099e48fc0ec44cf835e0a840448331143a245c252800f003a0d0453386c705262594056809b1f550c1e1b88306892327ac0bd8950811306bc198808903b21adc91f448391e61db448b4089835e0d04044442d8d4a06ba044c1af06620b4c19e842d035e1aec2ea83cb002e0f2404489110d4a014c0f38985245a09dca8c837312c110b60d786bb06620cf416985d50796005c1e48769011210b448b805303ce262491682772a320dcc4b242a1835e12cc150442d86621734007874103b20cf4a92837306e202240d481e885a728043b48a04854306bc19882a103b2175400b800f079a0f2490386b906ea546412882bfa45a0cf404081e684a30dd4a9241d983b2299c3b789ea83b31db40ec41af835e01fc04382d2835f0b4c0d785af057e16ac12842d385a6176c2e6842d09060f241e685d50796124445d846b0cf60e0c24a859100fe1ad4a9281b0892310b424185db0b9a0f341e48491240e0b9c33d42d389060b4c216c483002e003c040890b13f610b42518a12898f00041164483835e16bc24144a9873a4842014c0292af90b4e1e683c90afa02ac23641af835e0b4a241c13309060b9a0d7c25500fe1d5c3b681af13bd0b4e12a807f019e2814043c08702f60b4a185c141201d0b4e19880870b3e0b9c25440e186e24f4a043c4c70b0e0b4c2cd93ff07420994aa3826f0de6021c1ca80e111da23fc22981110a5249fc8ee853b27a1021e2cd93ff2a8e1bcc90e83a104de099416984c70b0e021c4ba896b23ba14a4089839110ee168c29d927e81c30b4c2c383310e7602c41ca816d23ba21dc07082e70616168c2978a28899304ac51f81131f81131e1988944810f0e84a64921d010d12a652d876f13bd0afe2cd83cb002e0f3400e82be885b0f2c1e4842d2716100c217c4111e4d10b61e583c922ea025c8d043f58b460fce424887c87df14a4159949487db0eb413743318796005c1e6801d0b361a8424e9417243a0332185c56d0ad6285a166c10326610ace3de85a2835b06b4a0282b3003a176c0fd83830e721734010800f0bbe53f40d482af06be0cf41dc83ec856706b41c1833107361ce41739405001e00742ed81fb06be0a8c04485cd03520794185872d0b2a14da140c395056506b61a0923f0afe0e0c39c85db0b9a00842ef867d035a0a040b1821d04520b34a8c82af06be0edc1f6c5d52b110b3691f83830afe058c11483d9076e0b321ecd4d5077d0a061a0923f0bb6173433e81ad117a0e0c0ac8021001e042491c82d7050106b6010800f035a0ee4aa8810886830e0c2bf834102c6008400783d7a9fa0422128c73b2ad90376335923e80ff01fc158825101ba0084007801d0afe0e0c91f94e90cda0f56056836f8212058a18ad1d710390bbe1c0866d0e9d0b6e1c09058854315ec150425184a201fa13ec2ef28de3c82128c0dd04a20a4413e82b1149e0c542e68021001e177c51186f102121b84814427d81ba09f44ec8a4f120a09e44bd82db03010bb6a4a811311850b6ea138a5484a3))) (q (ReplayFast.packedGroup 6 0x1dfa3e7c29f020605f43bfc8e7131a268422bc457131a0a7c4d08367123e164c265898b022220c43bf932f13391dfe48f838b12ce20b413c94ac88af1dac4d2429f853e003400a80810316062445e872503c90a7e91f8383053e15dc006801f0212058c9ad8457144a15dc9ba84650206003400a80810f9e23dc3bf88f48f9f040c3e789f68b4f01f4a944457801a006c85e94e901590a7e14f817d123e20dc4ca81130b16007c00a812b02a615dc39c800d0bc2127c2d389930212131425e85251c1615942158383247e058c32484570126204c4c74837801a007c08485770b1e16c4006801b070648fc0b18465015a42f44ce48358f2e4f5a418c325064e2632417c739070647f2416c91f0162259a405c593265d1ff63b6876b14951fd64d0832913c11f8e14d959c8fa30c8c3fe46478cb21f4491985510ab648541a786468fa30d2c1aa92150aaa191a38bc7170f251d9e351876681bf3afc76380df1d9e036c7b347cdaaee2a123dec7bd1de242240a0900c8f7b1ef476e813b20591ef609b81351e391e3e42e880a8efb04745664731834a3c92357c26d291a173233bc67728c90ece39985710f5d09661d9825919d21cc465d89b30efa305c1c4876d0ede1abc6788cef168618dc2bf8383117a334c0b186d90dd615ac0808cdb0dfa1e54671477d84b233a43988cbb243a1db467843b384b233a43988cbb07661c363b78cee8767096467480930d5e2d0c3988cbb1562161c3b68cf10e1a2ecc90e8c170766520a386c73119760964674876d19e205844d994030c391abe12c8ce90e6232ec4d9876d0ede33c47cd8cee87671cc465d825919d21efc3f0937d0c921dbc91f8cee84c71c24357951a84b30ecc5588731197626cc0be8b430e1a33bc1c1826304b2164c3aa83ab182e09e4058877d0f4247743de477d893e03a403e8cc684c705f45a18731197633c43c7870d19de098c8ea8c6a84c7163c3868cef0e6232ec0be8b4307160ecc558857913660ac41b1832919b616c491f88bd0c921b643e683b5286a09cc5d982630c3a1df439647cd893e207442283e72832334c663878d8ade56a2386c73119761c343c68c6b0e6232ec0be8b4307161f346718cdb0ae2040c37086fc8f9b164c3988cbb0f1a31ac194836702fa2d0c1c583b315621ef413791dd0756206c60b827907691e3666d873119760ecc0be878d06f60d9c5a1838b156215e43b585b119e2127c3de87c323ba1e9c3f8881b0f9a338c09681130a4a1c54379875f0ec60eac60b80b1090a3f0a3e6c38b13661c2c137875f06aa0eac3428c1704f202c412783b501ce07b4190809317661fd48f447bd87165254671870b0fba1d7c60b88190162042c0b3478d8b26163c3e68cf087672ac42bc87311976147c29a8ce319b6331c25e807d02fa16942d78b4302a652542c581130f7e1f0c3e087a70f6a1e0c9c9814b09e60ca4080878d07d231ac677837b0e6615c40b187af012610ac24a80af0766038a398c73102fe33a2398c17b16861ef445e86d90afe1cc4678839919b619142b48c6b02061bf467187e30fa11cc63de923f117a17e439843cd879a1d8a398c3a113661cc23dec17b168633bc0bf8ce9156215b42c3876919e21cec1d0826f19c6044c29487bd23ba21dc2d184a519a615f4218921d0b36159460b876309760e54379927e9053130408f8516801f0064009800e9033164428c851708fe154c2d847f78b0e520a3fac70b293a1e4c72982268fa315fc39c85690a5e135c25d85950aca10c43e88cd28fc70e642c2885523ba05ac0b6876d021602bc3b48cbb19de2ac412687e3182e1df435881b08dfb4dfc37e941e8efb1bcc387877c8fc70e0c2bf89b30c5a18746698bb30e36549460b47d189ba0f4c66347958e161b9c1138792818707c405080c326191e4e2cb875e84c731ac194878d02fa2d0c2c687cd04c6042c3ca879c84c722f4392857f0b1e2ac439086e7247e17e466d83830e72145c28c84c1055e1f440b18109247200f40f1879f0c4e1714131879328551f4655888bd0e4a336c3c68159198e143c3e7c07d0a623b7a3e6cb430f1f338c089878e8f7b520c90e8c168f7315fc91f88bd0c3a3f3a3cec38b0f33230c0b5478da3aa1e34635478f8b1a0e640b587c10f6a1e3c3caccdb0f2714c4663478f8ed61db46778ce923aa31ac194814d0f1b040c66d477f87a614c481c477d8e2a338a3aac5930aee1d8c1e692328e631b9c2f2471582262e52386c76b19e11bf642c87c0844f1ab435383ca8437086c113835e8df3201c48046db8ea215443b191fd0a291b0e20692e5264918761c093c710fe485433083ca879b187490a863d0799132e38684ca8d2318f430f83ca8d1f12f42c184f28d1b0d6c39c835100020b7437846578b0e44a42d14651808e4d6c1f185ff0ea9003e00792268c9b003ca6b464b801e516231dc00f296118de0078fec8c63003c975462f801e1942316c00f1fb5185e00793b28c27003c9ce4609801e4c1a301c00f103117be00794468bcb003ca0045e3801e524a2efc00f2971176e00787148bab003c9d240c1801e03022e6c00f294117160078fca8b67003ca52455d801e4fda28ac00f26911326007943a87b7003c1ed44c7801e474a0e3c00f038d124600794388907003ca284447801e4ea2221c00f275d10b600793a087b3) (q (ReplayFast.packedGroup 6 0x1dbc3b5890112260eee0be889e831b04c448683bb1142063448948a18ed205fc480489f8bc2173c2ee85d7119220ec340941290771a84a75483786ea0632417c3cf0ac904c600d882f077223bc41b890103020eb40984201907608044f3489b833e557a44cc1bb019209aa3c0c76d15f903161bb862c817f031405f80230c621e0244ac28b1117079c01f81e0861b0c34184835e90eb0aa499148738bb219f2155c70705560c62438d2630f9d219e1c1874e90bb002c003812e90af18c49f64617a05e04d478f420384063e422adc32f0c2d02ee2ad80ba8d1b1cf4346468f8a421a3a10dc0010435069620781a4812f105404b48298b3220a2429c3732ab11d9e1d58766801f002c007401d873600722d9c3550b6506be1a881ae90a300046ce483180023872175c38f05d5177e05285de904f0e3ca474823872654821a3c82327dd0d0e1a18346867f0cfc9f841c78746071a30bc3a30c2d180e2ca86028ffb44b4893464b8bde192a3d4c3630f511fd61b6944c8eff0e6c72446cb87221b2a2edc3a70bb516ce1ae85b28ea7165c283c37707420f361e6928288cb07c40f742f384ee20c216bc6f3104d06360c6818f0e760e841af429f87560d7a102c77f13b505de2ee85d70b9e178452b89db0ede1ff4a4b4173871656d4a2e401f86460a6c0b9401b8e72006c1c091fd003e081400d883729e205da102c01b070220b441b882f0742060205dc55f090e144a00dc82f0036007e1dc82388037003400d801f015a057ca74882f01760eac41b8177840a1be205dc8370302003400d801f015a10c4417816102be1ce42ee85d7105a05dc0ba86b50aca02ec2328752803f20dc00f829f05ae54044038383105a081216bc83703020a7e11c83b9105d095614f8940803f007c0c5818907060c3c0f288bd05ae141a102c20513b5007e00f8837031601e40ef88510fea04744ab8997013620bc1c283b913aa060419483a502e20ea47b98f8d1b8a370ca1a89ad12ee0bcc12a47f584e615ac252885701d61e9c410887d106e15fc4178385077206041d283ad10a61fd44f385850b4614bc4e447f5a86a19143fa485390a6254a42bc837013620bc1dc818112a60eb4429c76d12c5214600f85dd0b9e214433e857f0706485c2834851906e282c14a89c3030220bc1d6876d14311c6e2c3871a909f1adc35e826a906f475409448318fee02c43c24813831e06241bc82dc8ffb0cec09442e585ca1c9416e472b8b0e114a33dc27507690256abf833b003e08e404a957f11de1c8409489010302506c098c76d12250256abf833b0252007c11c88ef120222f43b7890c803f55fc11c833b0252060404a895313aa04c400f88bd13c1007e19d898d025227540c0800d003e272408481030a5e1b843b4905113ce1c8ca0d413186761c84392941b13ce04c4100c76913c104c64c6800d003e20bc4e481090752040c297896d04ee409204ad57f04720cec0948181001a006c41881310e42506c10083830afe058c05694e9012a08163b68a5c8403506c3fe4131906255fc11c833b0252060419a8321117a04c441b882d075a057c4278813282e26cc2ee85cf0cf608e43958189070e0a6c1da881b04020812409c76f134108163b7895e8403081440982c11c3638647bd820121ad213e4cb895704f609bc4d68015003e06240978a33022e402482f82c1210520de45e957f067604a441b88bd10771dbc3b68a62906f529c5254831aafe08e419d81290302056c41681590a0e1ff63fe8a510ede298a416c73b075a47f2102c20522a1204e80a8f6d0412409a187c57f061d1cae4ed872b120d1fd6418898b0652269a283c00d003e141a102c2050412081c86d42059f1208147ca479d867a1cba3bfc83714ad1cae13d895c88af492c9ae429f920e02c44be412982fe04a211cc33d2afd04a611c872b053e115c09483ed0f3a28aa094c457047214d42c7872b053e005400f9263145616c43b58a2f09961c2c094883b0ebd115e39589c8847305f414f877f0472239c22b898c84731cac11c89c88fc71bdc3f14239853e05f43bf836b0e661cac3fa8593099608e426585930652204c49a8a3713524cbc088884f12e1204e49883290716507c8ee881b076a09e490e896e84730ca41b5873311f6238447481530716507c089829b0f7e1f048ee8797120e202440d932f05f20ed411c88e48feb05f414f877f0e561e723e7c59128151e763b58a2e8eff007c00a812b031e26843fa89e1128e243451d8363071652548ee881b076a09e44c08a571fd626dc3e886f30dee4fe4531472b8f9e003400f81090b9e178414f86f1002a15e40be877f0f3a278449386e1102620b4808812b0a6a1c4c19a872a905b062c0858113139a0cd49b64813924e005400f81291026269a3cec015003e0ca44168947121a1e7453184cb025226dc0888de1109e48744c0484f84f255223cec3290b1a295c427879d022628ec2c785352815213e29889fc905b1b84416884f0ed62532427c18b2042005400f84cb0252248c808811705ee24d4385905a905b0ca437090330ae2005400f838b0dfa20b441b8a370b26132c29a870b0f2604a42d8883b88fe146241bc76b14b920b63b5882d002a007c2c984cb265e04a46f490111f6e044447480b112d120b600a801f066a04a44dc8813822240423bfc17d053e) (ReplayFast.packedGroup 6 0xf9c43c85a31162286c06e8a5e916b05ec4f448b1894a2452216c5690b060f041e383c3117a48fc46c86d90bf2134c42a886109e6045c2168924902b025452988d91279137604a83c7078a054c477858b0226137445888690f061f1c0b58345102a15a42b789d7149a28341ba94e91153201c481409582fe0252171c92505c6248241ec3252055148e1e383c50e6a1624408409591ea20f404a89cf137e148c0be8929116a22c44f488a913c523d604a817f13951d4e1e383c30ea520f629a883c91e74d849b3830e91c30fe4040483d82fe025441e89e911bf4dac4ee483d812a05fc4df9419138a20f425188f0907b05fc04a88f102fe0254a0c89c50e6a26fc1e383c502fa24a40a9858d11be23dc41e88110ade272a46fc095137e14c44e548cd83ca0ef40f148c3878e0f0c46647a5a4f21362272c431096215d490e883b29ce477c91a920b24a9052645e83832865025604a84e50a3e052429a8a0911de05f4497414982fa139429a84e50a3e052406e88f509ca052428f825f11c223bc3b58a4084bf1a8441d940326d2097a272c17d02920ec44384427a846490c272414991e60254a0c8a10812b1e942138593012a27e446f849f121209940be921d136a250c4bf88fb022201f40588279029203a241fc77b2182548a213c17d084e20fc04a8a26907f15e43d285310f9e27e2213c83f071a1cd404a8a27128616341e0856f078e0f140a9881110aa135441e89f90786230c09a89090946109a04ac7a5012920fe2bc8a5f0f9e1e9628f87a50a6a20fc520817d11de253a47dc3890716246a3a9c753218920fe29a88f3107e147c0be88f5117a062438f869b019d20fe2c9932f0a6a147c132817d107e0e2c47789f312e626ac47e84a311ee02c40889515107920fe2c9932f125a238c48d84a304f20e241b3883f076a0c9c0be8924907f2084420883f11ef0f041e1807d084d23d651e88ef129123ce29a851f147223bc47b48eb8b1a2042468c3e107be001ca25489f94d613523d2c89f11a2227c3b5851f11e61e9447588f511ef05f44a148f5a17a05f448c48f3894620fa3d2c09b04f61e9441fc17d12591e9603e83c1078603ac213883f0f49227e39a858d0ed6227c28f88ef0a6a287a44fc1530a3e0f1c1e2856f1022215429a88ef113e28f2477c58b09ba49f4a4a45e187561782476c6f30f53045c3d448eb82fa2522474c5770b61239e4128789245e0ed2472c2a30fcd23863b5894e91bf164c11a48d182fa238a466c75310c613ca464c3830bc122d62c68399283e149445a48b18b16054c1e383c50a4a0ecc45848c382a60f1c1e2854f0f8e05aa45ac7c10f061372458c86309b922a62c584dd10d21f1c1c185e1070a507a450c3a70bc1227e28f83c1078e215e26988378db222f241acf61102913761e383c3022613ca26cc4d90a76137216cc15905b20422416c291033e07a2413c3cb02f1204e08e8af48f730e3439a81ed06ca20d23cad1211ac91df6143818f0d811d56148819b2a591d4e1e283c70f5d1be625888de8dcb0e8c9a0469197361db45c84203a58e080a326c3670e660e2c193882728c5192e04d81ed04ee53143fa463b87420ddc2bd83cc89cb12c434144e189ca138484346378efa320a318d1ad09de42d212fc5910962097a317d08721261384845462d8c7a489230ec2c10dca0662062c5f90c7e04c2006c00d018902fe00680be879b00341e64507801a141a309c00d0ea5182600688568c0700343484227801a089a2f7c00d0c39179600687b88bc700343ca45e1801a1d522efc00d0c991776006864a8bb7003446845d7801a18ea2eac00d0c6d173e00686308b9b0034317455d801a18b22adc00d0ab5145600686128993003430444c7801a180a248c00d0bdd120e00685e4888f00342f14443801a177a216c00d0bb50f6600685d48183003406043cb801a173212ac00d0ab908e60068514840b00342644201801a131a0e3c00d038d063e0068490831b0034241418b801a111a0c4c00d088505de006842c82e700341ec4131801a0f2a011c00d0045017e02f9336825323640c040958af21f3a00dc139028a41f2006c8b5001a02541bf8239030220b4094801b1202244c3b688ee8253003404a837f116a08e40c0882d031900561b18172801b00341458015026204a441b4015802a04a690e800c802b1be4098889e801b080400a800d02fe1be2006c201001a04c441b4015801a0804102400d9152080445889b3118622a4100800d026217742eb85cf002a17840c7818902ee04a41bc82df102620b436c8101245223244be838f04aa23bc4f08927139202c42b8818b02221bf47dd8fbf139a0bc43858fc884ab17842e785dd0bae23244a082551141230e458820102621be452b876f13b522c6147800c915322a4100800d02620dfc45888370df10816098820491631cec1d391fc9153080409884cb113f05fc10243bb82220c9ca564201852200320c6c2012af50036098818d001a0eec0bf8295100e20de52b876914b90eee41b800d82620a5c44f800d077651aa006c18b001a00540c482011162292a44fc131113e080445a94b6913f0a5c098889f115222d60c5800d002a0624458c129067602040f248a991521dbca0b89269153505c49d489f82ca227c0c048a1864e04447df418d826224340c6829711de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b452943c582a60f1c1e2873511d5114691f8649117a1b641e083c7078a210c42a845109b60fd60498101061d01fe04a8345144205ec40a89d71206266408183f5149a01fc91f88070cda19ac4ac809b141901fe04a834514420f041e383c5117a48fc52386d90c9219ac506833f08a201fc26d43f5812a0d1451082550a4a0fd451a442d8b32062c0bc43f5812a1dac1f68a52868b0954299852f13dd03de05180a7004502b62cd857f0e72175445e923f280617bc37386eb018a178c2b284c50032002c07b80ad061d0b8e1d6844684ab13c41fa876909e20fd412a82e3147a0d1449b85c10c750d1612a82e307ea13c43b6817b139d0b8e27883f5085a0d140bd82e312660ec42c283c1078e15a445e86d909a60f9c43c85a30a46129445a42e38ca2547c0a985850e6a289ca7e82e30206267a328c5c102a6161439a94fd140e264408182e28b83054c2c2873507820f1c1e2856b1022215443b88bd0b461b6425284d311f10d1621684f107ea05ec4a485c1142a243c2ca81530b0a1d5c39a83c7078a296432887bf0f5e15a41a24651859e0934057818713051706278815307ea161439a83c7078a15ac40888770b461294487442d89e20fd421684f107ea1db41fa83c1078e0f142e089c50ad622f491f86d90c92272c269885b1092112425288f08b8303744ee43f589e2170432883f5012a53f44cc8329064a218c4eb4651812a29341fa80950ca205ec49e858d0ea6218e4d788358736200e1ba94fa8ea7054c04a83c7078a114c3df83b31441194604a87528b8302542e089d7100624f42c681530e6a0f041e383c514421dac52688bd148e1b6406e833f1069170604a8803127a28842e0858d02a61cd404a83c110c62934328858d012a21548ee8453135e240c12694ed12f1218e1e383c50ae229ac44f4803812a218c43380951152200c48188af012a0f0491f88bd100e19b4335938112b2283404d8f9e915f0e0c2bf8095078248fc45e88070cda19ac9c085c312b2283404d8f969007025440148a982b2219a44fc3c1078e15c426a4867812a0f04510817b13ae20544cc81030ed629342bf8383061e48fc9ad902b0b8640e2401c76b1499153e246851c89bb15fc26e44f184aa13c42a7880310ce273cab88a3890cf0d2446f4803900628f49b58a5890070254401876f1469200e04a876f0f8f4dac523454f84aa13c45328915012a294c2a7876f13d1153e1ba8803012a294c2b68733078e0f140a985870a9e1f1c3fb845314be261c4dd833327e920de260811f020a4af2401c17b129d13c6278923f1006286c3358a5e900713c42dc863b9472037450445b9917a16e491f44f189e248fc45e8a5f147216e62fc85e289e310ec04a83c1078e0f1491f88bd0312192419f86d90c76134c42d8849089216e451a84f114a518ee50f84f1146116e625085b9280629022dcca0309e31a6c19843c3a806062219fc095067e28842b78a0c867f15a42b58a0685c70f041e383c50ad2227a12ac25505c60cfc31d88031396044c1e18a070ede289c06e8a2c878715ac2c183c1078e0f0c1e285b9094a168c43b887910c2211427884490de61924a0d923f106e22c43b489e8906f1dbc3b68a649007095419f863b012a060231dc1130c750d16516876914610cfe1718255068a0cfc31dc17b12650cfe12a82e3012a06044e5876f0eda0cfc46c8a30867f2964a0b8a6485fb0cfc17e45b98b7223c43b6893311b224522dcc90f0ede23c2291c92f1252547c4a1434587860f1c2c184f310d21f1c0a988ef02d60d14461856b0ada3e3c4e58a31140e28b42cd863a89bb166c28342e384aa02545104255812a137412a82e3127a148c2dc8a4d012a05ec3a9c76b13ad16e61f18095078205ec40a89d7120626641c68329020616e440e83e70ca320dc26c45b9812a50d4a02895887c70e0c2bf8651061e012c9c083e30bf6219a291c09505c6095426f85b90a4615bc2b88a0d149a0254481865581ba201a2e1c7250ea1148e04a83c1078e148c42a84d50b83040c42b45b9812a0f042e043f5812a22a2171c25509be02541e082e30b720fd42e0c5371ce90fd612a82e30b72137426f8095078614dc742851b1b561db43b485c100fa0fd22e0c9bf13f227b4a8f89fe8b7315a42c4873509be170c1e083c70b72170429187531186215426a84d3020604d43b487590dc622bc401865511c602541e1853711ea46ac79b88f78082467247ac51b1ea63d4492180072339146e035944b0a35238e04a83c1078614dc8c891771e5201ac92143f5916a23c2171c56904aa16241e083c505c6238c1fa844891c7129412a84dd116a1db447842e385c6095245ac17b11c50b8e17184a50c921da491f890e916348fc4a4817b13c50b8e2b4858907820f14171809307ea112a171c2e30ad216241e083c70b4621e41f384d502020c3c3b4842d8eda278a171c17b0ad2162426e83c1078e0f0c2d1887710f221841f384f109aa134c37b810102061b64171425589ba025421682551162294c4a7876f116922c64588095127a1dbc4a19571125122c6458876f282e05ec4ee48b1812a505c523486382f6275a42bc999102b025408e890284ab29944a48095149a15a41e083c70786506c37984f110c60f9c26a81010206268c52c8a4504a910b61e083c7102a160c2b4842d10ae) (ReplayFast.packedGroup 6 0x1f4a8946db830e0bfc36d801691871dac6c448b587160e2458e46db82fa0eee1b38b7f18a20e54058876b04f2362426583bb04b108163638649040a1b6a458c4b7118922be03e942091534ce48ce9234884f164400391df084d219e25a88c489b70dcc26d4843a906114c609483b8ae21b847e247f5a67220ec91a47d381361eae0f6827704211e1613b81ed0fe9119637486ef09210c1603e87d2830f005c0bf8186859f0b3c18280e4849f1e1416741878ac6005c68d87ab049e202c68f82ff169e16440c380af059e1efc3e188cb0f4e16440c380af0d4a11945de836d096e33e403e86bf0d8a192413980e31a1e024c2b892350e924674370821518ed093e00b8d1b0f56158c12744e587a21362127cc230af20bfcac28bbd04ee07b42c88b4f18460e5417f80b119f201f42728d1f049a1f0c3d387f101c6093c049868527fa48d49ab883ba3be4672368c4310b221cec7ea883b0aca1b4446a84c48f57346c2b1801710ce0bfc5a78d05096a202c68f86a51a1e33e403e84a307a6227c5de865301361134421884d23ba1eac7c7950f059e03ac0858cb7015e09cc19a94e2913f0a1c362486785fe005c2b18d1b1a0a219c2518cf890cf0bfc5a78d05096a308c058864b177a0dfc5a782ff184602c46828d0f107e33e41e9807d10af3fcc6c68f26900702c407387a10f4647744228fb32905158e0be801790ae360c40182ff002e201c68c876b282e3612232c28708c902461d28f8b10ce173c2b1835d0121215e42b8803002e0baca0b8810837f08541bd82a3065e46e40df800f0bae0f2c2314857802e200c42b8d8690cf173ca4088638872024242bcd1d0eda505c6c54849aa0a093a40ac279071207b4a24943490231dbc68d480382f6005a3d2c29301c11d561cf837129f5005e00b818085d71da43b78d1e802f0bac17f880705d6005cab88d8485d7005c1758755243a36223aac2eb002e2dfc6c48b8504e60a3c17f8c5117d2191e3fb80b1072a07b43e187f125de093a175c3f505d51146088865687eb0e7440142eb802e0fd422882950c8e0bfc3fb82eb0ada0dd4a8c91dd10ee1f0440485872b2653ec19e8ce706aa07bc6b084a50b46147c3d2872d19461bcc36542eb86ea0bac323d57118a90bae17f87f72a3204b405881530e66564c19e8bed19ce0db413b81ed02220bac83e4451aae22e0a1fac0172ae2362a00bc2ff08a2191c6c1880706ea0fd4627829316fa0e6408e8c9d10a60c84a8c8ce1038a543c14d87c110120be40d586a5002d0fd6149811d193a0dac5be83990e6a0dd41268b7d02a65464670812d038a0c9414d82b707e9191e31d82510c8d1d4e126950f1825191e228876917020bfc629824d23ba21dc2c286468d2b0d541a0c19b23f205641a0464786ea0a4c17f94fb06aa07bc6af84a50ad6168c2998d4088a30bfc2288d83100e0dd4a928be706da0bfc08e8c9d16fa0dd462781ed051a0a6c0668ce088a3114431dc7691b0d114614a837508a20c849fa837506420efc1c2876905fe2e045f58c53049a02c438d81ed04ee1f0c6af87f10966084c127445186ea0bfc3b48b8117d65464672812d02221144a928c5288a309dc1fac33d20f9008601092d700390f1e2bf836085ff1a54228875507ea09cc1e38a8f08a21a542658aad0c762af41c38a81052e0d940f687c715de1ccc17f8a9d05360c8c1da881b0c8e203a17fc4510d2a0fd41e3863b052e1f1c5778a8f150207b455e836504e6132c556838706761d4c0968a73064e044432683b5103620143508fd521221bcc12482fe8f8f48fc0c486b90e131c2406743f588a21a541e38a8f07ea2a043aacaed0b8312d42e042b78f7e1f043cb8809056d0f1e22886950b260f1a1fac63b157a114434a84cb155a1d5454e832305360d8c1c38275076a20743f087fb07ea2bbc39982530c8f054c32343f586c622f491f86d90c920b1c1fa937c8eab18ec55e84510d2a132c2c983c7151e2bb43e382751502530c19d94430eaa3f7c06747c788a21a542658aad0c762af40be8a73022204b4193833b20f91e963aa872c8ea7505c34ac45115e21a545778753217a2bb23a9caf10d2a2bbc540863b157a2bb40c48753151e2bb434f84510f4a12d436247a585162bb23a9caed0d2a2bbc06e8ad708a22b8445e86d923aa2a741c683650aee09d43e7851f15960ca408183d30f4a0ed236dd46d0e911a563b58abd0c7705fc22844838b36120a228c45115de18ec57883c315d919de1cf94fa8c772bac3b68abd0c762bac576845115de53f454e876d157a2b842c2852f02064cc45568655852a0722228caeb0ed21dbc578845115790b2e16584528ca3002c26244838ec61c0c241464782fa29ca184c3a9244103e6184807381f201ca31dc17b14e501ce039812e8bc7500c2f745c19faa1a8438194030a47080435f44f183e20a0c33b44db85265462228d57115d90f1e9978aec878b17fc1ef43c18bc63fbc11343458e721914a0a837d0dda154c2a886650cb21b6c11c83530dae1d7c34d8176867f1c3c382813083ef07dc2e742558e26008204ac6950c8d01fe04a834504aa288403f8525146901fe1a28095067e293403f893d1442215c2b8809507820f1c08186e109b621541e287c714a50cfe04a834512060d1404a8655067e0d1404a8a0d00fe24f45108451078a)) (q (ReplayFast.packedGroup 6 0x19365b794f116d917565ab876916a9152e35191ec884f2e341ebc76917150f3657d876915f10d863ab81c929e22b02199c0c1024a062c1eb8862839307243b7878083932b143b48ac281eb172c4394009830e085c1bb9525042e05fc07a8187001215fc98e94fd27d60a540e440f5830e085c004837701ea0e74a7d42258026001c08440f5830e0c3c07a8217001222f42bf8361274e05fc0e4c3772a320cf4a96854a81eb085c14a80098012061c10b817f084e0ddc17f952503922e1440380f5066500260c382170afe4c74004830f044a0bfc1dc842706ee1ce4144821d06be0a641e694fd17d22dfc62881ed1b12327c1b4828c879b085c0c3857f07720f32004c217001254c40c340098202085c0bf8427030e0bfc00483a10736201ca5d94fd16fe327c67182a126610ccea5d8b7f1086477443b8d6f0ad214bc2d142a18a5e35ba004c21702fe061c15080090c9903d62538d3e801315fc1bb873929fa4c7433888bd0cbe0064084800903f60d7c29b86cf0666175200cc01901ea3aca326c2ff042e05fc1508427100e2dfc5f48d5d0e363142150c2170542061a2eac18d0e590a8614782a0879b0ddc2cd83cc884f05ec10bc187084e037410b424f8136040c8eb421785fe061c10b8427217a17548ea857702fa0f0c3268189096a1a7436282731162215c44383830f9e170c45e871f0516163413982ff049e0ca4a1a881b23ba1d4c0b581c122e5093e6468c011902026c05884a3049d22c65ee8ba110922f1a2eac2ff030e085c2138d05217a2ef404d923f0c92062468784b50d3a1b1467c827311c5109e10b8d1b1162061c17f85d51b120e34a02842723aa327c69f88491add22d6081801e9163346c10b818705fe357469f91d5193e22f436c8d6f07a614c40818329113f1364a9985a6910f2cb45b9884916b9215e6518d731a8621261b1832902060ed43dcd49b0b4d158e1b1824d23ba206c19483b4889b004c9cb407380e6099a10bc217089a158a3bec66d05de21fc373877c842f085c68c85630302356c17f811d193a061c46c8d85071a1ee4a938be704f6026c194943510421e9c1828d3c8f73061c46c8d85071a356c17f811d193a313c4248be701360ca414ed435103a1f84ab3937c82ab055414e87b8909353c40c342178ac6085c226c0dd030d085e2b1818705fe15fc91f88bd05b6192436c88490eda215c91f86490afe0b6c10b921d1ac22fb4a5d84a5013635cc6a183f38ad614b41e985a307e6113210bc57f05b60624a01821690af061c46c94fd1ae6328c0c388d91ac20bfc5f6809b04f60ca408191d70f460c146a14849830e15fc16d82ff1a0a2ef4252809b10ae2d3c2c388bd0db248fc324884890af341417f81870afe0b6c5de809b094a22f436c923f0c9223649cf8849a9fa31dc687856b252a040c2d18879108a0f9cab241958ad215ac6a84193814a008a03fc193032a01fa40bc2af27560c3a3b0c57f0bc51b4638184c88ce7040c0a6460987020ea40f886db0e72030c06593ed0c120c34052827107c60c3c28a80490dd619cc302466f8ce61984098456385fe201c2b186519a361db46c44563830223640c3444ba8621a8c1d594610ec21c0c100442797d209ec68d43a78b96434203fc00500fd0bf614895ac842f2e0c62a8d610e362fb20c3c2ff002e061c10b82fd1b0e0e9c629827311610e9e6c384b704e609dc5f5866f0d8d0bf600b8187042e0bf440b8d8682f302bc0bc42fd830e158c5c08c5305fe0bf46c5824d0f861e9c0588217002e3504213807d288a22a217ec563002e085c17e85750da10bf60c38d86842f061c00b82ff042e347417e827304f2361c4338c5285fb061c10b8d1d05fe005c6af856317020e2c17e8c53243a362c6c3858d0b221a9425a8d711a8215bc1e9807d0946227ca108beb015e026c24c830508561e8c422844a85fb061c2b18b8105fe085c68e8d5f002e02c417e8d8b049a1f0c3d388df1a810bf6058838b0ca20e9c67283270222033e17e81670de61f0c8ee80cf0fe2206c34288488ca302c480386f305fa132c67242fd87160c9c08881670f861f048ee87f11012206c17e421782fe005a0c3c187002e085c328921d1186205e14588b08ca3194410b818705fe1dac90e8d6117da09ec329809b05fe35cc4718d428db71cf49304651842e061c00b921d0ed6362414388668c9b0e341c58b82842f061c00b864d042e1b6c328876b04be3152328c65102fa0bfc13c8389096e1644218876b17062fb405881ed084e350c454807d01264fec07186852a8519462ba94170da1085e3269585042d0eee3289254842f085c00b818707760bfa10bc1870c9a005c3b58d89086212c42c885750e76430c1d684cb0aca506c39184830e0619d490584c51efe03f444b82172a5901fe03f8816900701fc443400580fe00123bcc07f0ef1193600b81870db6215c17f817d100630ec5e98b6904f207b43b580b10c9a35842658cce900722d44018b93185e311413d86530136238e25183d325a60c12401c57304f21dac47588e317da2e0c6a186530136128c40148e38996238c7ea48eb84f20d9c19383b5103620748ee87e10f0a504458348e3967e2ebcaa080b10946192a42bc8570ed617046b0485782fa1dac17f84b50b8235cc62a8b831a860f4c058837f107e01f4251885691bf) (q (ReplayFast.packedGroup 6 0xfe445d90f9092e190c28e4051810e0a3c1b9833d077e0d542d08873068201841a4839f293e0e14a9a84b915aa2b242d1887723ba29dc0b5810b0c9e1654028836f0cc2241c7b248e183260564991466180a208c433085e490eb1c3c314422d87fa50f4116407ba63601ea429c2b329fe195a3cdc4bf0f3520f6297865681ab450c7a280d5200120b60ce95368f4b08949b341218326056409088748e9f067c0f1472188c208ba34ac7050d291ad66a587691a991a5638787210d29180639686010e5d1ab63b48d688d2b19bc3a7464daa5e35ea17ec06f00ca079a113c5c71f71018604380610d5a15fc2f788bd0dce241c91f887f280a53f4a78817b06920dcc2d084b905fa1c9442983bf06aa19842bf873910e6089c46a8d8d254a0282113c595270e0fdc263855f23d6089c28e42fd810e0184483920e814b14bc2998d3b0ed234e2030c087014a0a4c03083390d2a1e92030c0a5010e0a4c26d817b06920dcc26f86b527ea0efc1aa83852b0a4194477882d07c20204034822505fa088428f88e1094e193443187530cae04440304753964a1da4591464d894e419415987530ed219345bc8b33168a0f4c081883c905b561483288ef105a0f84110851f11c2129c481865705660444431806197f6303c0308c18920701f483287530ed219345bc8b33168a0f4c1928f188ea7129c5bd8b350ea601845b848e1a0ca168447084a511fa1da43ca48e191c20acc42b48e196ca1da45b142b38b0e0acc3fb422189d20882431cc4b0ed2313242bcc370ed230d2424c57d01563af495b40a5814a1ff604383390d5a1a5407046018c020cfa052c087014a0a3c218859509ee15f41b9833d077e0d541ab88731cc60422327c1590f79029604383732a4a54d42d084b9014a021c356817b06e654644448d8d0c9e1ad43de474ba0923d0c09a90a8814b168425c808706e654940529535010e0d2435683730d6a0efc1aa835700a205840ac9387086e1d2c24b92d5260a0cfc37887288e9714141fc93610f790296043958d0149190e3878642814b54d404383490d5a0dcc35a83bf06aa014405281590e2e45048b490491ffe04dc040806721511c5e29785331a6d01462fe823100a219e42ec84c68d6b0cf404346438c861ad2356c28f010d193e46a91df021117f611885fd045511462b0959906bd0f064708eb6844f4a3c0f34087810e089ca78936b03910de641283b4810f089ca7882272b0a021a162c2c51f89021e04393fe820f31fc3b48c7c810f0f040438227020e0de425284299a161da46864379a0ca0de43b485851a2a342c63e852f0b4621e443d83e70f6a33fc08183d30b4e136419083250db255143944379a0ca137c68b8d0d1a5631fc68080618a5e040c37083d300c213643278859119e3f12030c52f02060f4c03e84d910b6217c42087bb10ae10a40a5860d00c2517c31541a7884a10647934087844e53c4113958507821dbc3b68227034e2e3c0438caf07160de42c38d6d0ad612946bf852f0cae168c085887723ba05b43fb80af18c2218c0f8943f050e556a043c76d07821dbc0d38b8f044e1dbc3b68d6d0ad612940438d7e866714cc32b40878716161c3b7876d066633cc2288c6103e20a1c35283a30a5e09b404385a288a30e2c3b7876d04f21ab2199c38b0a5e11420d3c76f07821db41138717195e041ea4e81070e1e069a083c837020e030419981710ffa218a083d49d06f21664052810702c6154c3a581a707ee14740b7954e8e971a740d3c7fd034d1c5e3b7876d2a4e31841c482791afe1ab64248d4e87834dac113c2270bc62b043b68afb04de0d4c198870b0781178e560876f15f10c262f1876d0ede364a113c309280a168411389110bc5089e18494050eda1dbc6c9853d07da1f741378cef171631741c282790fee089c8ee8cab10360d8cad146098d5a1c5a2f1cd290ed2349a184d3ff0612242498485e30ed216146938d131a1222f491f86d90c9214bc2d18879108a0f9c3c68cfc8bc70fb4694430986121dbc3b6822729fa364a1e0c87f0782178a184d3ff0ede1db41f68cad1afa364c39c857f10fe22f491f93c70cc2240c62f860907524fb428a83090e96047c157490384f20e244248d4c8f27246468047638aa6516a113c595293a1c2c3c987631206089a493c49107ee2472492c6ef0e5d248e14886c68ffb0f7c2ff87fc9243225c117491f84f2312248ec4310966124a48dc7691a2924663b48cfe922f14bc5bb46cd8d9a147248ac897233a08ca14fc73b03e20a7a489c4f70afa02ac218846c92230fb40c043338666111a487c27916412436449832a92171dbc6b44909894a3422483c57f0e1e17ba472c32f11c924162978ae88ceb14bc57346638cea198c098447183e20a0c115446d88da501c238490386a60ceca68442fa716025c217917492030e5ca8648ff818213042468eb691fb129c2528d3286df154c260836e91f70fdc387851891f314cc2978d3a904f0ea441348f5864e0ca463748f18ba6171c37848ef852221ca475c4a722b9238e0f8828310e5237e01e830e87f70fec0e186288143042401180a1061d22c61488887814a0674117487386fe274a0c9c0a103251e062b4878090c752740d381b18e1e1a740d841a78402069c2ee485787a640c2421c5690ad62d9a3c0c56b1ab11d4e5c794f11719) (ReplayFast.packedGroup 6 0x1b64297882291ab0ddc0288677160520b602883970b0a20b40f687170a5e062446a8277049a02c43e187f104964b7c0d58685271d235654d82cd155520b65d68bd1173e1e5629782cc8a67006432a83fb87ae1da429983fb16dd14ce3b483d715ba16142d0824d23ba21dc69887950a66168a04cc39b03da09dc1cb873502a6093405887c301321fc41b4824b192600760d5801c8e2f054c5e88ccd1916543c34a87be87af0f5c1fdc17b00310f5e00c83fb07ae01442c295350e2e48fc45e85a30c921b6443c884507ce20b45bb878d16c120b641682b30f1a2b3a416cae50e362f821ebc0510ed21d5c1e68bf50e3605ec1eb433389420cca1fdc01900a220b491f88bd29fa19940228295067a1dfca4c83fb1fbe0b9a416c0510ed2006441682950efe05ec46a88bf8ed220b42c28757014a168c43b91dd11d61c6c04d8277117d23ae53c950f156523563b48757150e2c3405282b2917f2d8c036c53300da0c1245ac6ed293a505419c81770e1e1ca2416c4a1094a2b4234ac3970e6a399a310c08d23b251ca309c57f0c2516e62978d58898f05ec53d43fb83121c3c17383fb11e510ee58b878d16350de6299852f1859023e31086c480df2c6ca878c10803310ec1bc80190eda1dbc6b4936b1ad900662dc85950032127c45e81890dce1bac38783f70d3a131c2498629011e157c03793350a390e061c086948a8723f496d443b8876150a330c6611059219e14588668d230e4c3484839861249ea3fec0510011115e2ca84568bff17fcadb47e3864655221a3c365068d1abe2949310888708a42214691822e1f8a345c3a90d5d17960c485e487df162c1f745bd8c221a2a2dcc54306f21db42dc8d6a8a87006425284a106f21db43b7854326d64b6a2a1cd4d0b72352a21bc4a515f50de600c8379086b23ac55c437980320cfe25084a5156d0a762b585691aa906ce48d8d1680334ffc00c805107da072414e82e9284a02bc0d9876d0ede1e8c6a78c6117f20ca403e838904f210d4a1a41b380320fb42a6801907da10a40e4829d284a02bc02881b30ed2192c5e241b39a562f0c2c2827711dd021e6858ac317861ff467f4019810e0fb400c876d1886317ca788691152e026c13d923f186e19242a2401987da021c39c85990b420e243b68051067e0ba41d28127284a1c4c00c857f247e22f42a785f90dce06cc248817707ee070443a433f80a20a7455a8a8924822b7c19383650ad60ed44828ae9103a53f445e83e7154a0de436c81030a8506ce26f9385052e12e483f8f13228e16f445f8839036650bc27c913a810f021c613818915161c3c34e83f711aa0a72043c08711b20e0c91f88bd0bf210dc32c88b5074a5094a3986db092205dc19f83f711ab070431448b5917a1b642bf829d154e2ae453e8ac5071e15ac0f687350c8a2aec96c8a991047040c1b49292886f48fc45e85f90afe021c39c85990b420a5c33e84370c7a2f042b295110972476427c914104ee4f123fec27701360c123d1ccaf11ca33ca1bccaa5120a0ca42d18379110515366148769185515162998305062b15ac3d187a7108a21f422785450b450a7618a829d00a24dac41186750b0a1da42a68277183e1ff4614923f184219241f98c1c8a9b014418a829d26d6208c33a876917562ee45e1856b0a99208e18a829d116a23542c287691046026c477856b0b2a062491f869d07ee192447a95110b4523d643c939110f923be04d856b11be1e9c43e85a30a5e345246fc30519fd208e14e8315116a235460f8cb303da4dac2148585031253f4387869d07ee18a49848d0318e606ac297829b064a168c411887691ab4dac6158d0d03da026c46a87a30fc21e1469594fd247e31fc3248369042123569b583051a0122d69b5805117562ee45e2856b0ed22f0c2a6d4fd117a2eec5ce86d908a314bc081832506de169c5db4315853a01449b594f90eda1dbc228831504f609e43484315a9f222d42a6809b29f253f491f88bd11aa313447a86490db23024a1a810306292356a7e923f11ea1924a79454da9f22ed419394fd117a2f945d486d90a9922d65ed8cd706ca0c9c1da881d0ff653f445e8d59192a1b6445a4451a6d635b45fc8cf304f60d9404d8327076a20843d383051a9d0a76028829d105a168448888d51a1215ac228873512022f046138cbb013607b491f88bd0c921bb463d829b06d2569a228c73900a216542d08c2b178a1c6c5ab923f117a0e0c2bf80550dda1b9c2f280c50c8218f47f484510ac923562d0891106110a7602885a1122253e4184876d17ee35ac62f8cf101360c9c14e445182ea1142416cc2704ee2f023fecb910136307a33ad3b7185519869c2827b172d181612e938c803315fc1c1859504ba4bd4060830f1cc610dc00c404583520124022830e84bb00ec46f40a183ba1812030c1e120ba079a028c0512b1a021a028c7fd04ba01840288087078e028414983732a32193ea4f83bf0c861da453c8aa315ce0b34559464394f62ba455282cd15690efe33a876912090976043837300a20a4c1cf93cc8143021cab88051877e021c19e8051051e05ec46a91df2456097417e80a0877f0d24043436f8f661ed41f3887b0a86168a12ec06107990146028808700c250141a483cc80a3168425c808706e60a3ca8c8349067a0efc1aa839f00a220b42ca825d0102)))) (q (q (ReplayFast.packedGroup 6 0x242948375297615ac3b480cd02d221dc2d184a514f22a8c3218ab28fd3040c66e478f8b461e3c348477d86e20332376c6ed282a0cbc33286590d3f06343944673a89e19ca321c6f70595128614581bd03fd0d86615867526bd04cea788133003205ec9cf82eb06c21284a8b8c7e894334ac294856b039212942d1887907ce06cc24ec6e10a010d8600c813302f60bac294939f0ad61da424e8c7d06c212942d1887710f221841f384a1197a1bdc08b91f3036512861bf819b036512761b087690a5215ac25285a310f20f9c0d984bd020613541e98cfe85d70bac68e4133a9e20064a5d856b0b4204cc00b852909420de4695811307321272250c4db094216e6294856b171e33cc57e84c782260e4425286568943136c14985290ad6084c38b84a50b4621dc9158168842714a42b5811307320f2432b87c5093e129446d83fb04260ae20b4d1dd100a0f245a28691166504ce00c94bb0ad616843b480170a5204cc1bc84a1070a0e5461581f1050e1a94562816904d9128608985290ad6127632b836f894a0722099c37f2a4a006426d82930a5252ec2b5836f093e12941fd8a7b022e517436286c70f821a7433487830bba190c19c86e90e5204cc574436f89b614a42d1887710f647743da832d168e1c5c08b922b166a0c949c98b64865b114c871941e82d302bc25281690b450b7633093c480e70eb403990de83ef02340fd901d21bd066e151832d03360b7444e907483e732fc08b8816834332d45dd87110136113c215833503821674455831a817f0cd414581b9112a02fc46381f729c5067608186ae80af08c4117835903e606742e783188033015c00c87dd03421db43b78d6d0afe22f432286d90f02356464a8329020614bc56f85431a660dbc2d341a18032015c2dc87dd1a1210a468688bd29fa1ce41c1877d0e6a4c2468186d90dce31cc5dc852f06d2040c0d08cb307260c94037829b169649bc1d481eb098e0d7a0d0c5b90032168434c818080af006402b84a50b7206843ee83158a662b020d0c5b900ae129425080190a962adc3b6854280af015c00c869f075216842dc805101121ce49f68699023e22f491f83830dd61bb437380550d9e1712044c3ed1071015e00c869f0196152c2dc808911f2015c2ea818880af4fb408586a50d32032c028854b0b320ea42b581c90e36026c14583f32a12192402b81eb062a1a040d085f908a21274215844f108e21343da87e9102e09ec9364817997e345c3398c7e88a31444282872687e70a2c36040898d3e00642dc86a50d3215ac3b685850ed254442d1887910fa1e9c1f98451117a48fca7e81890db2192404443f38d4a01442a581c90e36345467f809b11be0fcc13986490d81114600c869f0ad61db4a7e88bd0db21a64228479599e60c9c130471b8e362f143b78bf88e371db43b48bc28ce70c9433940898ad61fec42280890136113c215859901960fdc24e4089954e2aec0448a9888a301445d58a7d177611445ce41a1906e0cec38d80af079603940d095028e370ea413693a306b23974216471794f61da453c46f583d649ba34fc5a10b72060232acbf70eda2f022eac28b0d3e52122dcc2510031159ea7a81308a8b48c45fb45338eda2bea263c833102d10ee552876915450fee55a876915650f5e585865317150226192808886f317543b6876f171d022614d83690de901be2c3879480db21dc8ee845304b1006600c8349011200640368c430ed216146208c3f06ee22d461c8bff0a5e05ec58c82cd019a303a036c08900da01bc62f856b0b0a3124297805115262e5c25285a3013621e491f88bd29fa21141f386490db2301422781032ac501be00c806d06ee022445a806f189a3024297817b164a161c16680cd183501be03688bd0db248fc324801902f602241eb85850ad60de42d1887710f2477442283e70876543c32a806f0f1a30321ebc4a1094a2a32199cc5f0ed23172036c08900320fec00c83d701120dd454b80511736026c2a1856b0b0e01b460d839106650f5e044801907ae0fee0bd875287af1da404483d718320e4c2b5833382220ccc42b43d7803202241ba8769152a01445cc809b094a1614036c56b2a3209cc0368856811300641a480890ad215ac2b3801907ae0ddc322817b0f02210c6aa82db019a1c5a1ebd0650111031614a951919a9022600c834907ae022456f80190a86356429782b30b710226062801907ae14cc044871b07f50226028843701120acc41140c587ae14cc21b84c70e72014400c857f02f648fc45e94fd293e015436c86e715ca241455285950b46031408188792ad61592299c4c707ae006429988d5094a1c6c13b809b02f648fc324854516c9235600c83d7098e0ddc0bd949f116a241406686428a670ddc0288a89094a02241598677161d131e1eb8019098e150c29985b982f62dc2299cadf0b720aca263c05107ae006426383cd0a660fea416c6531b2514ce38d8bf6898f00641eb8533105a131c46a817b171d235604d827707ae150c00c86530a8a05ec5b244c7898e0062416c051104705ec587453387ae01442a18019072a20d429981110cae14bc574871b011114ce55a871b17690fee0bd8b8c87af00641eb83fb0a6605ec5b645339aaa14bc56d953505650fee1eb83970e6a00641fd88b50a6620b446a81ed02f622f45b38b2b1676) (q (ReplayFast.packedGroup 6 0x640ca88430a52044c1cc927f0dee33343b688352611026604c802b034215fc16d8bdb07061d4436c80191ac2039c0bd86451a1a32546ac83290206140442f88250f1205a400f8c43017e335a073c1a10afe0e0c3a886d9003200ac04c8d6116e2039c68694950c8a1efc64a833f1ab1039e04c802b0032039c6b041a1805602646b6876f1a1a00646b0817b01cf2b7c1ba852916e2044c0738c9501060ce462182b3072a1fdc24f87c10f063564ab0868f0de60fa439486d908ca1bf415386c5092e04040b182932969039e07380cd19ad039e0378d5881330264a7e8099070615fc3a886d90eda00ac00c80e7001205ec6398d03020610d435740e7813215fc1c187510db21db401580c50a52039c41a8c731696340c0cec3990659039e0738b2b16ce2cec2808691101a217a073c11307920e640738c8b03e6319a073c7c110121efc1f385010d223332062c019001102663b4876d005600642148d5f0a5203140bd808306722dbc0738c4115ba044c1cc84db17b2355c04c86f32ac103160bd802b192600646af837516de0f243e088090d220312073c52904260f243b4849f0f8a335446d82b9010f1a1414a86c4805700642b5808707621dbc01580e7033a506c46c86f31b0e1e2c2c1852904b2045c0d085a310ee21848f98d7a834323640d040e78eda0ec42d08651107215fc45e86450db232b46be8103086e1aba015c08707621684015812901cd0a8619483630769039e01580870eda0ec400c819d0afe48fc45e82db0db20624a7e859d042e150c29485830d3a19242b585a310f221f43f0884507ce1e9c1b2836f04f6026c07388f5089e4df4057862708560a84427849886df2ba42808aa486cb2ea42808be4805700aca0b819c85d70c9c0b4419d810e0ec49ff416986ca0e2433d402b810e0ec41b780870eda1dbc00c8d8b02d22e3c2948583076215ac2d18883104a067438d802b18c202fc3ca81c88057021c1d880190eda1dbc6c58169171e067438d83650a5215ac2c185a31106209443e87a710f20f9c3f0887710c20e2413a81ed076a07246bf809b01d6082c09d8a43283a1b24015419d8eda1dbc6c585290ad6160c2d1887b0f6a21e41f383b1033a549c63082eb19e6045c0e48361a726353a175c3890eda1dbc43c83e7033a0dfc4418825076207246bf8279076a0d8c0cd8cae833b0dfc1948327195e33cc0cd8d7e82d30ec42b5836f07dd021e00c808700da05a40ce88d90afe22f432886450db231ec689810305d61aba0cec019010e05a40ce85a1107201b43c58259022e506c37985290b0615ac2f184a50b4621dc43091f31a250bae2528ac082d305ec036c08702d201b426e8b53010e05a403684dd247e22f42fc857f00320bac33e863f0c7a1cec68d85290226166ca63875f0aca0e1437984bb24fd0bae0b4876100db021c0b4806d16a600640ce81130a5215aca648cbb0722195c0d0c4a50bc501b600c806d16fe2e2cacd867f0342566c585865300321684a64812d04b2045c25c90ac80db0064004806d094a532412c859b2a8e1bcc1c8871515c901b600c806d001106862528a76833b204468e406d8a5215ac2c185a3299201b20b4c087033a34a421b801902d2002445e86d907060684a5d856b0b4621dc43c91dd07ce53f4175856b283e0e54a9282a0833b021c00c8169001222f436c81a1297615ac0ce84a514ee1cd40a983c90f7e0f9c57284bd087a1eba0cec8bd0db2084ca7e819c867f0f9c280432d82061bf2175cb350a022dea150cc4d0a0230220cecb31033a2dda109c1130732195a0f9c6f72ac1068629482a082d306842d0883906ea109c00c8169022614a42b58657072a0e64a928c5e834312941e641698c763622043c087282e16840c09571010d04ce08b8113166d04be088832505360912043c56b003204cc0b4817b273e0684a7e871b05d614a40e484a50136168c43b887910c21f84465833b010e07cc695836d0ca61d241b086d927da1a94145800f113204ba0f9c769197a045c37b941d0365021ea7e81c90e3612942b585290b4621e43f080bf010e34ac3c28c2a810f15ac29481c9094a168c43e87a7010d068600c813302d205ec9cf856b0426085c294832d0e7215fc0c4923f117a192419f85a310f61ed40f982170a5215ac2d1887710c206846318c75098f045c37b91f28343085c294856b0f1e0682196c5290ad6041c0e484a50b4621dc43d88050f6a0cb465f8117064a4e4c680432d8ed21a4465e4213803204cc0b4817b273e15ac17480090a52084c39c857f031248fc45e86490db20cfc2d181a110f231d442283e70f1a31c20d0c6d90a5215ac2d18879108a0f9c28081a11575084e00c813302d205ec0048529273e15ac38d810706d20724252809b0b4621e443e87e10f4e02fc0438d2b0ca60d82043c769010e30a20b4c13302d24ffa0e1c1ed24dd05a600c80090a520dd4a5d816929fa020c19c88350386131c2dc832d094a1c5c1fd864302260e443df8ae9119655844fa9248838720d404194fd0ad61da414a8213164622fc586416982d206242e38045117a0cf414a949905ce070c4794169803200241ba94bb02d220d419684a50c9d0cb626385b90a5215ac2d1887710f247743f0833d09520cb432187850ea5131e294856b161e2a242638bb48c8729ec7ec8a9682d3) (ReplayFast.packedGroup 6 0x161c07d83270222476c3cc91dd0202206c27b816917e90f26180837d018209bc198853d19761a141c2872b0f861fc40288ac105ba2f0405892de86fb2d4c3b78b8a84ab15b42b48d7a81f714bc6bd40e78ada15a45bc40958a5a1a6a00bc0fb012a039c6038769002d039e07380fb012a547c60240e7812a0ec407d800f00da2ffa04ac0fb17fa1db43b78c051812301c04a80e681f70b8c00780fb06fa111cab894fd06e203343b48a970ada306c08888630a5e11cc42940fb85c6003c1be844729fa55c463080fb18a60f243e0878329fa0dc412a80cd1831095663084c710c503ee12a8c6107322a542398c4b01f620f212ac10b0222095460c4473894e215a223c37d29fa55c43a9437da9fa0ccc0ce8349074215f4939827f8e76166c21884830aca09fc52242e3801e4ffa15cc67b0a99099619b82952ae903ee2b685691895005e60295711811003e007801704ca301200bc265001e005c04c83010665005e00b959b01f5005e132800f002e309a132d417001e09943aa8c090132547c3b48c0684cb003c00b8bfd1856026418087691851023636a82ae801f0234007801702f6505c63d421ba80a0262105c7132a1507de65687691955072e13b8ba48247547c04c408d801e005c0bd808c820b07844458d7481ff32243b48c86818b2e9c3b48ba8811b31ec63f80c501ba041a007c08d01fe566c00740ff801e023407dc3710b3e0eb439d834904ca072c3b284830d4e07dc52281a3119a48f4a9c803d05c5023600794170b3e0eb439d85a111b20224339808d01f60672046c8d9011a067207dc37b042a10c42be80ab09ee159408282a5098a172c374925508e6086c19d82de811b167c218873b0afa15941bd83ad054a0d7c07d90df011a1d9207dc0fb203a41bc26240c1861215ec322400f82f60264007837d0af653a4322400f8132005c0e48309001e34ac2b685df030e561438d81ed06da0264ac286750a524e7c68b80ff097a119406085a3094e3402060c4b30afa0dec43c820b0fc20f9c32482110126058c90d92b0801f026418487690bbe12cc2ce8187042a345407f868508ca0ae465e83a5065e003c22380c10246490c34145df842a177c18440ff8afa08541bd859d086212cc3019581054a04140b1817502de03fc2b0835f043a1afa301c0c12b01177ea4e8837092b1664301420b90fa210443c87e10afa08542ce843109663dfc9fe83d10126028c10581910bbe031c24a83e92062340234dc4a70b451a4603e84a701d51a2e0158c928c8b1914184467b8eda1dbc630453391b2026227ac0dd01310f963b78c5c86c31db43b78cae85d71dbc6554129820213da00bc129002e0bac3c5853285d70ec43c580e70eda07241808aa4802f04a43b783b10b42005c339876d0f1632b41808098802f039c06e878b05d21db43d18caf01ce1e2c3b685a1002e085429482a3065e12cc8478d4f0a6e020403e84a71e8504a63b7812905d62be4a7e8aa085d70d8407383b10b422a54559832703920fb4a0d80170de614a408b82eb0f62206c0a68169020213dc54342eb90c2507457341298ede0ec42d082eb07ca32ac3b6812919590f96a7e83b10b4233bc62e838704f220e4044941b002e1bcc2c1852909ea12f46bd42eb85d61db41f28361180d0f960738301282e3182175c76d05d61a2c1b0c0dd01cd0bae073830107ca21ec44187b5104a0baca0b85290eda33cc193811706c10bae3b683b1042e1ff41f6871b05d633ca1f2c0e70cf6505c1f244f5864e045c27a8869104a203490043e586021db467983e50ad235fa1f2c5290b060c043b683b10b4635fc25e83e52b0a1c6a1f2c49f022e0c9c0b4881b103e21843da84f3029e0fa406b83e50d0a205233dc3b1042e52742cc8837042a180e25980c10cf64d5c34186670c051a2ea0b8cae8cf715f42cc843101824ff424a83f901ed08ee0a98111056e059c11e823b256519ce3c5883888eb0a6c1c7825308e919c61d384c4899f0e2c26746579e7a3d642018f2e8c9f193c67d463d834e18f2327cd490ed6351a0d3c64f034e0cfa327c413083e108479546439e8a44bc2068f348c7b53dc7a1463b80ea04aa312c13520990ae626388650571187616383d30a62200442584d8846744b411945f5853610f2263c589098d02562bd866b0e9a1b9ca74834b0ce2025411c9569026116e634881170a4a19ca2b5d50f27b6007a2a1c565097e145229dd20525bd113e40d85471e4510f619491f7054101161c1857f253201121eac21d20c105dea6c8ca8809b4c9c02686e702ee196433291d5067a0a54a4c83d50c4a1b142d7920e886f19a4363443589221b12214c69b0e110fbe35086c486df0934895878486cb11dc286423387fa08ca156c2ad0d150cfe8c291bb08363d12196c6b10c4e0a9e240826a853b51540788730842714d43858819281d067607380990056084c669819d053a05ec5b6872b0f821e0c088859b2a8e1bcca0e8d5481cf0264a0b80e727fd0a764858d088527324c3b78c728427532404c41f38bea18720d0c11702262cea0cec019030d06569d5910b0255039eab88099813200ac6b580c5813200ac062876d1a1103160bd80e7013200ac06288bd29fa2db436c8d55053a067464840e780561ab404cc0e70f020262073c09901ce05ec3b6930881cf02642b4853b0056))) (q (ReplayFast.packedGroup 6 0xa2ca6f420d85fa0182028c0510466561404c408f8a420aca039c3230539014611982df00a213d415c405185be08cc02884f50e350146119820d09ea0e24047827705be08cc19482a1103e1ed402881030b4e01ca106c23309ea07b4047827705be08cc04c857d0602161402884b30616192403981030a5e0da404a830710f221ec04987e107ce1ed4958820d0b4e0f4415e84d8861708cc16f8099096616142be808f24e2024c0398307812a4e6c348430184660b7c04c857d03da023c13b8d2b0ada014429781030dc212cc18086491076454c467809310b2139495843018466026421884b3020614bc2be82df011e49c4903809307a2136442d87a70d2201ca16fc23301320ac41ba857d2b0a033416f42f5aa1e04447f242ebaa5a5624478872885bf0b7c80d84b31efe4fac95842df867a0a5417381e11fbe53720e4c583094e149c2d1408f8466026406e8233039205ec1198099086212ccac2857d077e07241ba8717293e0ac416f810102c6029c46b8295067a03340f0808f2b110b7e11981c9266203341fd4239852a1b02119c0ad243a0b7c2d082d105d6022410b941b0de61e2c2f182f5046609e43d4823884670b7c16882f50b420b4416f82eb0112085ca0d86f30f1632ec14d8117064a0e3c1198d1285eb0f9461342eba7fe0b7e0bd959b09ba487416f42e38fee02c41ca853a85bf53241a4800905a2096419e8349025a160c2cd95470de60b2c5c58b0b16421ccc08b83251bfe11d2168d571282e4ffa15bc2790f510abe2598446853b0d8c168428f80de096213fc27f0ed231b43958b3284ff31bc3958b3484df0064955425f853210f2060c0c10131096e00c8c7a84af0bac63d42398e1a32ea119d11f2839081e18c831b069a07042ae41b3966a1da4599411bab1204149a881a9000e48b2083c361020d0056a2e811b02a60d8c00a8323053606ca060c0c118f502562b480948407430411941a3866e068a0d3c51f034d013685e804c83e715c424e41bfa6d6097a0dac37727e903f600b8c02811b03f404641b3871e0ada0d2c5950a9d068e147834082ab09d40aa4035806a07ca0cec2030165063e0c790e1040e3e120c7d105036a452a0b6d113231a3df484c40fb855e171207bcca10a42326a078ce6301ed0296a6d800e810716542a1936e80a306cc3b780fa8033029415880190b4201440418180814b53f41588019014a487418440a586f60ac4a92801880e71e4c3b7876d1a9d01461588019019603c403982b100320dec0df805102f6536c05240fb8eda35fa052c0c121be1d9419d80a502d901ce03980f1a9fa0672039c33b06020ac400c83a90b42014403980fb0dde1ba40c7826d0baa16ca039c37b07520384184873b00e61d94354941b24e60d7c11c82570346528a05ad455053a03c40d280b484af1bbc2648764842b102c8d441bf85460ea41bd81bf0e02156a0b6c3a904ae096c83681e503461322052c1db03be5302039c359054601ca028c3a9106e08541e58463085900862b482b2803b172c2e3871c80330b8c00c8017001e01441838273299253f40ce84df00421df421383cd072a507c0588545014a1f0c0f686f30fe20074125405185c6003c00b80190b4253f40ce805109be12cc19c82950d8a119407dc5370e5d039e07d8cee80a353f4028842709be04b407340fb8ed233c2073d4fd079a02c41ca941f23ba21dc3e087830f861fc43df8113067248ac2a281ed04ee099412580a50eb219340a985830ad21a3c04a90ff05e20bd46c98e0125e502961ca87150c99021e1858ef280a353f40ce857d074249cc26f827e80430a8c19c94d107360dc427b94d3031a0082015c73b0b36126a00cc01929fa061a00cc0e70056005c07d8017001e006421884b32ae201441ca858702a60dc40438339293a0d14057816d0f7e02943998769151207b41b687970afa0a64137869d08ca05cc95f82de84df10c4259859504dd029619c80a5068b52742598595299a1a0c1e48490814b55c4a8f8afd150e527421884b30b2a0e54057816d0f861f143f888db0afa0294342826e814b0ce425992df0eba09cc37986c508ca1ca2043c019096655c4a8f8051072a161ca4180b10f861fc4052856d0ad22f8c0438264814b161ca4187c30fe202c41ca949d068a02941be4345803210c4259859500a20de43b48345179d0de621884b30b2a2f341a2c2650d0a15f4137c91d27f60fdc0b993fc84cb09dc96f40fb869201441ca858701f60f34058854504ee1ad425388ae81f70c0400c40e78056005c00780fb01ce1da41a48051161e29ec13b80190afa2dec29784b308622d94253807d052a45047228f131b1a4e1a073c05100320c041a48a79171e2c342c2827701ce15f410a8b7909662d8c04a84a700fa21f43d380eb01264be207dc01906020d24213406d86e20992015c26f0056003c07d826f06f201b41a2876f1abd0d161a2876d1ac101b60368d0486f30064137c21704de03ec1bc801687935244281892486f3541c1e4876f0eda4dac1bc8d4f1afe15a41be81c8888f05cc35f43c9aa0e161c94b936b03660724a4191dd10ee02543c9437d894e0aca1bccd4f0a5a35fa137c0fb001e541c1378b4f0ede2e02137d50726d60de207dc017001e03ec68d876f29fa361a07dc01901820c0429e826f070a0df41e4876f19de) (q (ReplayFast.packedGroup 6 0x358a18cc00d170d0c5e0068d46862b0034692430d801a2e22185c00d1acd0c260068d90860f003457b4301801a316a179c00d17e50b8e0068d4485bf00346a442bd801a34b215cc00d159908760068c82838f0034618412b801a2f22071c00d057232b40718c6b2a1e1f043da8ca502fe31ec1938111154232149c985311931038e00680e30e26329407cc535066a1cb2071c00d15420ae465683990b1a32942bc8165193e044ca0f87c30f821e9c3c182bd18f61dac6558739070648fc45e85f90dce32642928715097a131c27986f30eb231ac19a82df035a4b340b1809327d603e40958c050cb6220413c80b11fc63ed40a080e282570e8c18b82a90256019c0f240f981f20c3432081c704390b7e1f486f30dce0b7c18d83db0c610b7e00683e90dce0e0c5508ca50af216bc2e18c85063601f41ed8ef7092e0b4603288f2857b00340bf8ca485730034652817f18f60ae41c185e1114230146358aa1019f0c9c088838b04f202c406742b995420034652817f18f6132c6358327022232ac1b3838b0572327c3ee8c0504f202c4a5642b9801a3264652817f18f6132c635832719560d9c1c580950e2a3014159c6f304c50abe80f907902724472155c6692b5d0a4e1d1837f03e21b6c141958f03720cd4ad68514851f352ca9e8cfc850f07c4ad591fa84ff1dec02588a884eb1cf439f813084b7096c131426f8aee17ba131c3ab200d096e368933284af00343b5941715ed09561a588c0846701ac9cb421b891213fa107c00d28ad082e15586f082ef00341074123801a048c3b58176834f18f40d3820b067e105c8c6420b88464de2103c00d1e1907260e481f7801a24e20e5c00d0f5905a69ea81688393003455f8a8304ea2a420d9c00d19f62b3413c8c30825300343274123801a292208ec57f01ef003407b4107850e1a9444c41058506079a07fc5910ac903de16d880681eb003440940c5801a0472060c00d15e5029607a84c481331dac5c6409584f20e24a3f9466811f00344038a9080df00344034051906651f2010c3690fa5006638994e4802f10c4994400f95ca09ec5f0400d801a005c00c826f001d006600c801700a1003e00b800f001a096a00bc01905a2005c0108533001a0b440528017802e003c0068b350eda2c9a010c00d001e0b440104017801e003400b806f0612023ca7e92aa811f003400b806f001e0302037c019002e0146007800d015a095a00bc0170132037400b800f001a008600c8106802f00641e1806f001e003401081870ffa152c19880170d0a01445d3876f173900860378021094a023c007800d0525023e3508fd528061c0c1574021801a03fc010800d011e1dbc345408f80de00843fb91dd10ee003c0069123039231c2010c4df00de003404a844b002e023c3b78c9b01ee0082047c00f001a4a5c0478c74812b003404a801727f21a8c131870302e60fca04ac06f001e003404a82b30a42326c3b78c74812b01bc3fb87c50162054c007800d0a7e15b463e8ba700a20d1c342926b18d901be00c800f001a2a643b783c31545014613b82e2801f0064028809500de031400683772a4a003a062c00d166102560378051001a07dc59887650d66003a037c06f06ee54940068017018a1fdc8ee88770b0e01440068c99012a3212062c00d00a22a82037c051001a07dcacd8051001a07dc07f8051001a07dc062806f0396191a07fd21d002d03160068ba480df00345504051aae2048c00c9571001a026402880a500dd0146ab88051001a02640b28105018a136c3fe827f0a52044c07f87c100fa1ed4094814a820b00340828251002d04160fe957100a209dc0f687f7072a02c417187c30d0a1fc412581ab052a0cf4082823880df00340d94051887600360068051046601bc32a821b0611039e19a8127041501be0288233001a0c2404c857b06d21ce403788bd0db2039c2b481030a5e081c13d8255051a217c28084d7042e12ec2cc849a851b0ca44734207801a014411980e700de34a42c28207012a33f2103c23300a20034184838301ce095445e80990aba34a410385990a5e040c2b486d90af61ce443c83e709ae12ec24d4207801a01441198309013215ec39c86510b7232ec218859d066a0e9438888ab040d095600693fe83870cd434f40e7801a01441198d130eda35f2037c00d00a208cc18a400d80a208cc07381c3013250140bd8b0b01ce070c1198099280a0b7c158804500a201bc0068bb28387039c45e86d906ee014411982b103fa011404c817b2a4a003412a836904b2245c5bb8b8d16420a6c192838f0ad2040c39a81c284ab039c15881fd008a08cc04c800d00a20a3c146400d801a0cf412a428d81ce0ddca92833d247e08cc04c865f057222f42fc80511afa0af4126920505190ae615880e703fa0114119805101ce05ec53b82b900de0264006833d156209561cd87110382081c0f2806711e5039e0288233013205ec213858704aa15143fe84f72ade14a4080933101cd09560288233079a095425386b484ab0144119833d02f6109c1ba952506660e541e682770fee1f0c3f880b103da092c0d581fd0b0e02642be828105e601e4049816303ca4e9c3ce851f04aa0aca146c0b1072e0da413b81ed051a0a6414d825904960e6c0c695a085bf01445f042bd80a2312215ccae500a301441198099053b) (ReplayFast.packedGroup 6 0x51a102c3dd0ec507ae2ee82910e9d04862b68123076903a63b58316818f031c2a683cd062a1cd40748345247e1924335865907ca04842938393018a07ac10281c9019617542f241eb83d607b4a848330840b12ec2b7809b07420da414d95a709460f6a090c54d068a026c25d86ed0d320e8419881c906d207b41ed94cf042103a6336887f05de1b9c24886c0818f15341fd82fb074a239438994250742031c1ed80e92b0a04841bf83e509761b84081853107a6136442f88590f76233c2d3883b0642192402b40e9866a1a64198834503da15340e481270e260f6c03e83cd062a0e5c47283a106d65094057873506361f9c0d5829904961fb43f987e11196094c3c387850a8203a41f2849f04090bee1fd85270c060e84192829b07b60bec1f284bb06d61b84081861c85f70dac25986c70c9212ec2b8810305f5180e062854c8bf3026c32994cf0f0910de21b8434879b505c1e645e3818a0e82270c58f0aee5022227c42f08123d3a217c0c1042a107c2038f38842b108c21082148183190c8978425081e468204ec4e122cd025e060842f012e0272191c50327b10bb676c8edd082a3b8207cc4ff2249038e0d0811116d1026604c8b8a818310bc060841707fe3ce2060cf2b081645e204ac323012a05fc6844095812a0df419191d51ad203040718c3f002a0c8c0be84cb089e2db204ac01501c630fc07c8d5d06460ca41b180952431038e0718d6b01f23574191876b05da35a45b691d506fa0d046aa40e381f2357400a83230e760eac4648d6906ce098c37984cb02fa334c5b683270fde1f44267829906fa09ec8f880e2889f033c66940f981f235a4060832302fa2db400a84cb0fba334c0678c3e81f30c8c6aa91d506fa040c2278bd701f21d846b5444f864647541be8329020605f45b6838b002a50d440f87b50b4e34ba07cc32323aa0df445e86d902fa2db42b580f919a50bb60be832281831dac6b54015802a29dc0be80c0802b0bb406083b315f21ccc22782ff0bc62b043b58afb09962ac43e880150de6098c549444f8182113c0bf8ac08417042c10545e189820422227c3b315f2113c558876b0bc1113e176832907160ecc57c836b0e660a6c3b58afb0fba2a4c11d844e8bc314f457d43b38bc617e417f82ed1582030445e86d915ca040c1d98afb0ad62ac407cc71301f10ece2f180c1070617e417f88bd247e1b9c56082ed099617845588a93089e0ecc9c245f98bc62b04176834115c90ece304866e85db0df417680c107662bec2f7c5350e16177a1d9c5e30bf22b02176c5e302ca498c1bd83b305da2ac21d9c5e30bde2b02176c0c123aa2be457282ff0b16054c2f18ac1292a1efc25e83b308560e2c38a86f30a4a0d9c19386f7099e0bb457d81010b26098c15282dd067647222f7c5ef15f617e6060876b23aa2be22f7c4cb0181178e0bf80c08bbf0cec39644118cae177c2088405232d177e8d9841d22f91716889919104923fd22dfcf531e12092476845b7a25a2482279c0e30b7e2c2a071cbe917c214940718bca868314942db40e382260d042e28bc1292a1f043da84f30206038c54293930bbe0c9c5fb84cb04b1177e1a091d50ed62fd2279c58b022612f42e28bc1292a1f043c184f30f6a1efc1f3834105da052c194840501c613548ea857117e917160bf83408b7f05f41a0421984320d7a2dec08d0ac905ae2c683991fca05aa227c11100e6113c3f145b78652040c1764289aa762f8a047c289052a05fc04745b58b8e4e522d1c5751efd14ee1ca80b10a76519a0a3d4fd066d021e2d18087028e051476a45a39dd6422c0a1900a8b032fdc4168d6a87af0f5c5b645078226045c5a14391864a04441c8829b048a114c3e087b510120be40d58581029e01e428345818b460b2a166c5810599141e2bf806f01ee0a5402281e2848b05ec21385690786091419b84e50a0e0c1c2c685b385960b342d1c6f30b03147c90745078afe141c309858100121494166424582f6109c2b483c309ca0c941b587330536040c37082c70ff2201436586f3018204448ee84531f1e09142c083070ece157217dc32505361b8417d45a1818a0e8494f82070c9222c22cfc5fb0d8d166e24786c48b0f1dac18545858eb218442c286fb0b7e16dc45985bc8b0b184445c886b1146224c2de85b50c550df60718b3102fa0df2006c00d0c6d071600681c4859300341644583801a55322bdc00d2ae515b60069486895b00342564569801a2aba2aec00d1521156e0068b1e8a9f003462c454d801a2afa2a5c00d15b1151600687708a8700343ba453f801a1dca299c00d182914be0068c688a5b00346684529801a3312293c00d197114860068cea8a03003467644f5801a34d2272c00d15c513760068d5289af00345ba44c9801a336225dc00d1a21129e0068c46894b00346bb449d801a35e224dc00d1a7912260068d1888eb00346c14473801a2d7a231c00d16d5112e0068b40888f0034597443b801a2d42213c00d14e90fee0068d2287cb003468343db801a33ea1e6c00d1a410f2e0068ba28793003464743c3801a2a7a1dfc00d192d0e860068c7886fb00346524379801a329a1b8c00d19510d860068a8286b300345d8434d801a2fc21a3c00d16110d160068bbe868300345f7433f801a2f7a19bc00d15e90cce0068c3c866300346124323801a))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c13b815d81360c140064147878e16340a385b3094d051e2c682cb0de6114c3df81530d2a0b3419f40218ad214b4299852f049a1efc3f094f1247e0d643248020826301b42c680c509ca15a422987c10f06131c45a82fe82470cf40da406d86ee54941bb8153052a01b406281312b260b24280830102460dc41c88167053653c42a387bf04a60bca098c16502220714309850080db0c1c0368244824b04942908111066e03141bc83252a1e1f043da858d05961bcc19e872d062e147c9c94125aae20c22091c30701620c0208fc5b9023d00a62a683fb040e00a4244801724c500a606283a10976040c2be83e509be4a7c3248653068a168414889230d8211fc0ae83db0a6e0f84014411f802e1222060c0c1085e08542278f3681c7038c0d08cce81ff15d421880fe81e30ea41bf88e3055a0802074c017042d039e1ba84a88197032c0a181391d75032e7b5813d1d71031e30a93708037006c804813f204502267c98f6d02723dc2014c029206a411420c9042805300a48278401207500a6206802880a705f400b4043a6c24062014c4032071005e0a38017008600a439c83830312037418794f1117a17449d58053011602241af80e70d9d0226021802903121a7438783f702e205d41f840538052010c0c483f70d3a06f443a4029828e02240bd80430052505ca6d812927da0494352952701960ea400b84a1051609b40ff834f06ba03c4074954f02c643049b08053018e09ec0bb40e98252492c415851102c21cb419081d7285614c41df84a501d212ea078c6a5092e4d34967882b02c644b49b081a681d31dac24e811f061500a60a3808902f6010ca0b8029025203a40788123041e0de2091c029028e02240bd8043282e04a407480f101da0ca4091854f094a09e408187b90541048e0148147011205ec0219417025203a407885870052051c044817b0086505c09480e901e20ca408f81218ed6127208fc10307a614c4370889e81e305ec0218291018d03b60768331072e0c52074c2fb01d203b61c68389060103a6074837901fa0efc1e485f9079503a617d81c905420ca440e80ed0fc2040c074402d86fe1dda014c0430b3210c42be84b3005a159401484bf04961afa016c57d0862010c00b85990ac21cf491b80a3014e062c15a84948053010c34e8697096615f421885991cc6159425f81730262081424a4017811201bc016832100520fdc00b83a507520e141ab8147044a04040bd8089031203c410d811f039203b208fc017074a051c01683a900521e7c1fb822526ce0d541a9829103d621cc25f8705021220a439286d681e31664218857d096603c423640ed85f6072c1da881d103e1f843da85a701d3129425384dd0f0a0cfa016c01707520e94014879f0112051c112936703ca0184024806f052206a42e48601002e0ea41d280290f3e02240a3822526ce0794030806f05224e9c2818728805302240a3822526ce005c1d283ad07520d54080817b0b3200a4037817102ea056429c877b043600b4148887304aa17842e6851c805b025c05a806f05f6072402986bb07e2048c391827c8053005c0b88017011201bc0c481750361005e014801702f616640219417025206241fb802d11f61a742af9556808701bc0444029802e0b6c025803d016a022416d803d0096005c01481a709023e2c0ae924a805301f46d68da5083236ca00bc2db0086012c01e817b0112005c2ab82ef00520fdc076882b1f15005e28f82db020205ec0a3859901d250947c5810b0a0a13f40ae815b002e159408f821d07b60694294814d05360e1c3d887b5100a207c17c8073035609cc0d981ff05c5047e28f8049009600f4080808900fa052c3d987b5108a207c08f923f0b8601bc0f48096823f0224a12804b007a051c080817b012e12e423c94170242014c36080c70c9209ec13c81772a4e086408f84a701a25382090c27305220a2c17d81cb02410bee1fd833109760f942fc834481d30574074421b843a0f6c27a81b30a52479c18b83630dc217d2074c21b011203a403741a5843a0ca41ed40e9a82e056c06580af05b60124025803d020205ec04481470b3206942af84fb01d212cc24282fb247e170c0f4c6bd03d10bee094807d0822086418a84bb07ca0f4c3ac8f32843301f424f82190ed60dc424e830b06521b841e9827d0e4a3cc210cc07d0a9e0de4252827906521edc2d340e9809600f424980970d3a0f6c16f818901d106960ad816f028e16642b281a5091611ec38986d30d8a086435f42db828e315c112817b0112166496681090bc210b49f6815902ba056c16d936705f6159491e848d034a122c23d86210e1e1c14291806e85f7000417780ed0a3a1c4c391928103c903b61fb848104ea482c3bd807d01da36ca177c7390e7604a216dc1470bc20424966822502f623ec4148eb711fe1c2c24080810e7209d4905877b034e04a2125c667124e05ca08fc3e504f20cca044c17b0a9a047c19b825702f6047c0444127a9f6081a08fc147078605ec08f93ed09ca040c2a683630afe081c45e80dd05b6062436c854b039223ec15c828d0a3e0f4c42f84d8823f051c1e184e5020605ec2a688d9060e0e3439a836306520e0c39c8127023e15a40b8829b040e22f406e86d90d9e152c15c835f0ade14c437a42118e6a1ccc184414782f603142a6820704ae) (ReplayFast.packedGroup 6 0x22067c01907b601e40be8b4909622adc2be8399019e3074058824d0f861fc407b868504ca2edc05584f704fe4ac207bc17d086212c42c8849927f61fd2067c01900f20a7467e4079819e01e400c8ab701ee307467e8cf50af2049c6809209008a1f3c29a8cff02fa33dc00485731692093438a836f0f7e1bdc5db83e7023e0dfc0f9819b18e1049e00c813081ef01e4067801910ce33f2067c17f00f300641ed8079038e0e7405cc375024d01e600c83db040e0a5415c801907b605ec2398207057a01e409580f700320f6c1b7957105bd01e600c83db02f611cc0068375078e0c5c399836b00bb0ae4058800d072a00641ed9519023e0a6c088832502ce08ec3e0880905f206ac19e820d1fc5006600c80b900ba01e400c80b90af20ec40be815d26d602b43e7821702c2033a03cc019017215e40948c33008a01743e781611869006600c80b91a9a12d400c80b900f2053e2c78535046904a690e801902a6353200cc76b02ea1f0c3f8801902522d8c568814f179a352c1c680b90762062461a80b104ca1d6469c81710e2a085a0c4c01902a6352a0bac01902522d8c6a58ad1017209344338c34829f00643ab83b1029e1dac1479517190d053e1b1814f00320e34094876b16c60ca40ba8c3504f207e20bac01907621d5c147815390ce02e20a7c0190ed62b4200cc019017104a60be80b9876204a40a7811f07620ae4006806f017211cc1f694272836085c0d988ec829f0ae40a7806e825304a402282e2829f14f43c594af093611cc10e834109e900663ab817d008a2d8400c83b281ef011418b40799a860b7c69d81a11a0201e46448341031101e66a18d3b0316353c0d08d0106ce15c496884bd0a4a0b7c2bc837b00f20a8c197817d16ca054c2c594951a9a1efc1f388cb0f5e10ac07b81011fa20b8444b86d90e92134c324843f1a6612dc23540f78a4a0e2c08995610de651b437e40798316353c29282df0312047c193811701ee0d9ca4a84cf0f82477413987b510362b4c0a7817500f20ceca2141a182fe0b7a0c5c2df02fa47545b28c89068205fc680418982fa2d920bad4350ed62f3a0a3c5530ab101461768051206e108c81d4051883a105c825404d81963dba022c04d0e8201140c5404d82ea1afc3a08045003e1b14145804d028e062432c8741008a007c85e91d50e720e0c45e87c70dce0ebc0d0830f18ae07ec02841a1a7560f520c4c741008a05f400f414782ea19ac35f4045a47e19b40ba86650cb20634376804503120cd40e081470c5105d60ba88bc831712d400f41758dce1bac24841718a6a21c200cd1d507160ec46a6837d117a1b6437586e71a6e0d0408182170ad6047c00c93f30ac630ca00cc38b0a2a0e8c3898363066a1b9400c827304bd05862d781610852164c99785350012132c0be86330a3e0d9c08f83270af205c4267827307dd05ce7df9087211a12b4844417186ce047c193838716b229bc5ad8b1704f20ed440e881f0fc20f9c3da878503e605345808b290202248c16a955d06760a44ac4405d80ba14d4004817d02e202b4067417186ce017429a800902e206fc5b0405d80ba05820b8c4cb023e0c9c1d884cf02e206fc9f9417184e6202c12d91e5015607c41bf85fc819f132c08f838715a22d8c69c80cf0e2a0acc61a416182c24874619416182fa0576265811f16c2033c00a4131a3de52ca08fc11f196205fc294411f823e332466384330262505c59c41318a5210cc40591e726d63f5466186f30e2a330208fc15d015a332c098811e82bb05f429441318a5212d4663411f8a5204c463291d5023d04c659c85290ed633242708cc10682330a08fc76b19910476266803481ef0e1c1c68cca81c30074393408f870a0e1c1c7854d011e038207ac76b066d03c6259843480db03142a68257030100861a382770ab5007e010806d01e2007c21388d9060e15a4a7e8017078613942dc821681171624045401f81e201b4010811d0afe03dc00f85e30876236406ec3150a4e047c25d401f840e04c40c0820711b2160c150881d0652037491f88bd0c921b6400f83590a5a093c264401f917a1b6406e8583054220843d3881d0ff6031400f810102060c3c26e8093060a03d2098c0c5079614bc193826110421e9c06e815d07910476078806d0042081c08e81f7026209ec1a384a1031104c6062843b0262058407488d9062a16e425d4161874209ec1e541478c0a079207ac4f507b60034294858303960a6c07a41318a4e09ec1ac40f5820610f2078c06d004214841fd8319066e03d41bc8131040e03c4184941b284e1bcc15b854e81e30a6c19382070dee4b143d4868504e609e413d854f069a0ea41f9942903e203c2036c02100da05ec18c4131802e11d2036c02100da03140bd84268117005c17f406d840e0f1c010808b00da05ec225408b82f60d1a036c021024a081c036951f0246022a092c17b088d048e04d817b08c5022e010817b06d20c94103806d2a3e0ddc39c923f117a192432c812327561b3ca98855b011607b413b87ab06be1f7c1db83b91c7638f47824123917a1b6491f864906d20c9414d8377061e040416387ff0fca1eaca92855a80db0ddc33b84268043081c188812500da1634a8f8153024604c401084530f7e0f1c0a383610aba1a541e14147878e163422987c30f4e547c0a383c901fa)) (q (ReplayFast.packedGroup 6 0xbb60fc8094850301f414042e3a4964d1a134c34f069609a4242818c85c30d2c7e942df835a4a3a16dd36726c2548a125c6190495018e03193ce853b189414e42d7969e044465b42d58342472a166cee1036a3b6a164c2cd059207dc0f58f20859b455c78e81ff22d50b2678c81a122b50b1685581f721350af60f581ff1e950ae68e081f71ead0ade0f581ff1e8d0ad615a82b7038e12bc7a842b79e76068c8d542b59eae472c0e491b085670ab47a88f2d03f63d5a156c2ad231e068c8ca42ad83fe00348e542ab8462465214ed1bd234620ac856428fa2d6455c0d59160846307ec0d491b0840b0814100c201035607ec89e41f58412054a0c6c34b26c5015e11881f5066a063402b41e184f20782146c31504f60bca145c07d04c304c4130427d9eba07ec799426180da3ca206dc26101b609f2130c1c70352098213ecf2503f63ce206dc0db001a09b60e48f9c836306c47d242619e56036c7d0425f9d863b140d48ec884af095c7fa8ffb0356400a12bc2571fe207ec7fe42578352071c7fb425384a23eb47d381a91f4109461288f9f03563e92128c1c703f63e72127c91f1a2508fe03b808e818f1e44063421f843e071c0d4919a843f473c0d5919283c31dac18041d98396085a012d0d503b23bec01281a321a5076601290d303b2433c0e390d483b301ac01290d321aa07ec9c190cc81df051c10f40c780ee0c6a012d0d51062009477d84af03fe068486790cd0166031c82f90c7105611fc1e785c708fa12049df83de818f009486a8efb034202cc0ff90cd095e433c41880c708aa117427f8dd0818f43540128efb03fe43343bd823e804b0784865802503ae42fa012c02509be435430781e121961c8c39290dd21b61b2412890d50a0a433c0d581d92199009686a8025219e06ac8668041049e435401290cf0356433498190db0c1e078486580ef20ce1f6443592fd018d03be0f090cb05ee031e39190dc804b0614129847f21b212047e6824900b6031c129806b26c23dec2408fcd010a1f543eb92ed017a05949c69367004a06b480a877901de417a129c1e12196435405981eb036a4334867930303ae1e4486d90bf21ba1b2428d90d50c1e137c2828251a0be092e02f82f725150916435890c83c343540f090cd0356092c86741e183b2417c190824500d20782127d28f20bd092e190806b048a417c415862703c1091609b9367202908fe09a901484773d6c8e281c12369087610e823b048608f483d423b9f7608fc7e34235997604445a9421da0e242041248fbc813b18bc04e916309de45ba04ec4e3013902d605a8d1a84373b0c3bd8eb8837f007c3c2835882d305a45a6817f09ad05a65bb804516f208745bb84d702d206fc5b3416996ee01145bc8a7109ae086c582809b0ed6194c5bd880b09962c6c59e832702d1086e5bb84d7043617045bd421b84362dda10ec76b16f5086e022876b16f1086630f9346842b42cc84c81ff1de5084e0da81ab2311083688190f5035243ba102d137227e06a48a44201a26a071c898400d883600320ffc41d001907ee20c800c83f3128c00641f7882e00320f5c415001907a6210800c839714ac00641c9881e00320e3c40d00190706205800c836b102400641b3880e00320d8c405001906ae201800c8353100400641a787fe00320d2c3eb0019068e212800c8343108c006419b883e00320c5c3630519032615180c88313183c99040b98c3602e2093d0c10b6d03c60788126818f016c063418385220aaa0bac38f0475015e1d2805682c30d8c21e407f830601fa0aec36b058902ee13a85da8173018c9da81b6816b230c6c340ad815a003405c85970a6a15e42d883ed281e132c0ae870b042602ec0b0847f25d217fc94780b482e3104c0064161817214d4385872682bb4dac2f7820682a7409c02c914b221a453489c86191f0504c6298800c8253085c98e818680fb01f40064087825203c4043412b8b36023a094c087024f185c09c813d1dad03de3a580f70272050c778411f9ea63b9409c8ef681ef4124806813d1db903d60d3800c81e304dc09f813b1dbd033e8f0805e80a3014400640c9865e532a060c0c10019025e2cf9254811f025c006408b816a003203cc0c500b901b61e9800c80bb01740368079295e081a03cc0790a9a0c1c103804501e901e602e806d0efa081a036c07900da1bcca0d818100f20b5c036c0790ad2017404780b905fe01b40bd84270e2a1392036c05d01160cdc036820681730d24488407981160cdc2b4805d06f60c1c1c980790ed61534103833902f6109ca8787bf0f821f1442283e711961e0c46d94fb052a0d4c1aa81a309ca0d842b884c706da0024a4e80b90eba1a142ca82390d8a092c324849f001a152c3a4853107a61b6422482e10a92484a05cc30700ba022c19b876b0a9a05ec2138569040e543c3e0878306720deca7d84e5098e0024a4e835503460d843df829511961bcc39494910db24924078854a80f3163403c408ba9fa017602e818100ba1534041833704ae081a041c045040d01e6045842680bb09141cd80b880330324041400d80f200640bd80cf001a0dd407b94e9062e0dac3998473052a094402e81c681ef0b8c067c17f0033006455b83db00f215f4258817d169250640678d01243a049c8f7802b1226307433094c7200e2edc34284fb0a76) (q (ReplayFast.packedGroup 6 0x238c1418867249a0204135801300d61ac437c828706fe110c274809c8033238c947806f11c60f042f084f707c2005c1bf857909ee548c03784df03e20a4c141809911c60174010817d03fa08dc2af8561011a130447083d900d6041c00c801b033e095c05082af041a02e49f191a9208a04e485340b9a076426c09c918c8143028405c81c7206a04e484a40b9a2ee426488980b9005102860fd81ab214a00a4088825880df238c9c6806e813b226c2b3406f802e0a4c0f882830132238c02e837f00de077443384712abe02ac04e846923a2038204ed24d04d502661d594ee80df238c01082930506493400b821702fa04b404e85910af2487c13586f9003a1aac35886a5003602ec23c850702e5017602e8605002e13c413783e300ba01bc2bc837f0b860412041c5af002d01be07a82830659017627883e300ba022c00b82d104de028400b86b104dd017600b826f22121c7c3588628805302645a94025a46a005a010c17f002d007e24884652b3d005e02e801f018a01bc00b829500421dfc19e86c50d8e1a9434e811a8043005c0bd801700de00942598463067a00a400f83470ca615cc091836d018a111c399849f052a0dd43bf80e729f6112c2ad8021070a0a6c80940298052020c00b401f803e01bc26d8016803f01bc00f8741002e0dcc062829529f60cf4a928355073e01f443980bf1112562c17e80cd038a034c21b80250896049492683251dd5034e0378017067a0a542e9922d00c103362ca85cd00c21ca43cf86cd0e3102fe0378017052a0dcca7d835503de0e7c1ab9525067a564c00f8741018a02fc012844b024a0c34231855b064a0a6c2b980cd0b2a0bac0c8819f01a608e412a84790f361242069c6490b9a51b40ae40cd80de005c14a8009038a04b49628fbf048641f205fc01700de0a541b994fb06aa21cca92833d086e1b1c2e995890452037c040806f002e0a54363833d06e6549421b85d32b1208a406f94fb06aa0314009806b11760b640b140b9822202e2053c1a3227d005e00b806e805300a418c408382fe020a051c0d3114d0286141948481230bb400a40898166066c0b890ee80f304d47bb402581120a543bf84b5003e0224048805d00f201f4012849f0146029c04980a0814f02c439982cf01ca0dc428087a106d604ba050c4b500ba0094259807d00f2024404480a301620dd400f80a1052a127c0538371079214bc2c6824d0c960444a7d82e7067a0a043e083cb07fa079c3da82550f3e1adc04580db029604040b185530aa2553c29b888925021472053c4b500ba0094259807d00f2024404480a306ea007c39980a1052a0daca7d82e7067a0ff40f3879f05e609dc05383590a02095412686490f7e232c05f40a1896a017401284b300fa01e4048808902ca028c05880a106ea363414a849f29f654641aa801f019a0f24297864b02220f2c12a887304561adc94781d10439033625a808900ba0a540b283752a32007c012804504220cf403e80790122028c0588d8d06d603342808325014e3f8a066c4b50112017414a83752a32007c1b594fb004a011410884b300fa01e404880a30142127c2c6824d05021efc3f088cb014e14b40df82550c9202fe41d84c8814f0a6c192817481470a5418080fd0b1a1dfc2998111064a0b2c19e93ad02d5028604484b506ea017414a809100f201f4012809326c2013c033806b01420c0407e858d2a320cf42998111064a0b2c0b590870d864232050c089096a017403e802502ca127c2bd80b101ca0b3c3d091dd02ce0444066850081230fd4044c4b5062101fe16980a0804b12d4ab88310803715e403f813103960024169820500d618149b3808126c200b401f9523004a0d4404884b5249611dc33f801b011214340eb81f50512054a048c09102e207ec8a14091a266066c89b407f8af216442d8809100d601fc1bf82da81230b4c102407f896a05fc36f86051f2619fc8a587cd0af205f43e7807d1e2a452404a807f01362f043b58bf502921814100407f812a026c03f921d17ed01fe5858d8d1fce02c45cb4057a6c20a12014c20702f6005e03c8017005201141bc402980f2005c1d082fb041d005e0c080e9002e03740c0804507f602fc17d80ed09761b842b8802902064dfc94f88550c921fac02b83e50ca60d1414888872b16024202bc0bf0662011401483a500ba56141a2859d09664ff435f80a701461a142e7817904c9005e0b08103065204841b1818101ba0e9403c805d05f6011405f83350316084418480ed04f20ed440f87b5002e05dc1bf8291204605640c180570442197428f81c30416053200bc05d04f20ca41b183b5103e1ed440e87fb10361fac08183a502aa07b400b82170a4a053408581151f1602bc40a83430d121a1c16382c3101e1b740ab807e8317011405f854e82c3048402284a48243058417d812082c30bec0c081030dc2037402e80bf066a03b40f0830503160a6442f87e703e6085a06ec2fb003e037417782fb0302007c06e83070b06048414d805d0dc21dac08181612a4e0a32183c2ef0b06017414d830583c21dac24e86e10206058206ec18101ba0beeab8946a85f30a6c0b042f39e1e3c440d58f1685df1dac28042ab85560bbc8d881a723810bbe0f581ab23450aae8ca917b036a461a118c2ef04620aac0e3917a85df463c8e581ab2355) (ReplayFast.packedGroup 6 0x23dc8cd81a70106064a044d1b70112471c0d3919b00824c0c92690050176077c39440bba38e453c36380d9002902260218083239d010e28f81cb0086022409491b70366087c05d91c68253147c0e381fb033646048d380bb80824ee404080670a32061c06e8128811302247a081c71eb902260e481a3236d010e0e5804300fa068c0a1800d027a0bfc85d90572336439c228404383e2010c05d81ee808707c4098806b25e24d840409367007e07cc0fa814503c2077c09c804300b20094100808902ae08243638288840311fc3608015012a026c5f0413983e2147c978806b26ce07d409c82030a16042c100873901ba159423b80e6840742ec0fd90a08403147c978806b26ce4d8404080df005a0094097867e83c307840fd917083eb415c0fd903e83e73ec40fd8fa283e3147c0e5920f042d07be13e8dbb03e20f7c3bd85c71dce04e40f78ef883e307c48e381a31e9907c60cd81e91eb902ee07483f9017507be07282e283db039492541e1a2be04fc0a290a1255240fa0e8c4af036a3b720c5c0db2181029e053818a839f1ce42b240a7839e072405341cf9e22071c78b41c5866a21720e1c10501cd06fe08384f2833f067c0df81eb034e46d20dfd17f036a46620ded133226e06d489841818302412a0ddc1b5213506e67788eed03d63bd20d7cf5b057a3cc20d4d13b035644ca0cfd1c5042646920c9d1a7238e06ac8c54191a22e06ac888418ba2923c54257913c83133d548e784af235d05d616e8297040905ce0ba81728187030c89b9149001a3c5a0c1d0a5213206ac8594181a08206ac81b416ba3fe1a0431f90e482c305ac0b0417fa49a05220bcc179209d05d60ba916d0352456a0bac3e9035605d20b9c17322c905f688e91cd0492400a0b9d15503f6458a0b8c5f1031105ae0b8819b02d505c60b981b302e245e20b9c173230905ee82190390356413a0bcc179035207ec8224179a076071c81a417781b6042c0734175a2b2071c8aa4173835246820b5c161038e07ec8ba41678be606220b2cd1300da02520b0c161230645dc0da918c82c305848cf81ab237505860d381eb2351005e2d180168037006c00b40ef81de005a0a3c147002d0576957801681ff03fc00b415789c2005a0aac8e9002d054e1378016829f09fc00b414d907e005a0a5d0c3002d052637c8016825f1f3c00b41258b52005a091d523002d0486a1180168237506400b4115a672005a085c58f002d041e29a8016820b164400b40fd82fa005a076c4b5002d03a6258801681cf16c400b40e58b5a005a070c5ab002d037e2bc801681bb15dc00b40db8aea005a061c0c3226a07fc78a40c3834607ec78740bf8b4a005a04ec017013a4bc437c409d802e12c404e8071015602ee05d80b9817202fc7a681eb1eb902fe0ff81f7238d02ee00b8431096215d405d80bf01b6471c75781e90186473a06dc017086212c42ba81a3034246fc74f80c389fe52a205fc017017612c47a68f5d03363d5429a94a88177005c21884b10aea002c05d8f4d1eba36ec0cd80ff01f23d5205dc017086212c42ba80bb238e3abc07f81e901f2473a05dc017086212c42ba81a3034246fc74f80f901fd02e68cd8f330342462a055c017249a00ec9789234813b02748db91a703d606848c092651e81027604e81b500ba06ac9268041231502768e381c1034e3d74932919a80bb06d42578f4c803b00744338016803b005c02e81bd037215e405f809d015602e438e801d0bb2164405d40b9802e0dfc2bc873b0b2616f414f40ab802e05f402e81b9013a04b405f81bd04de06ec1bf80b90156064c061889b04b6056426140cd82b2021a061c63f243a007433c40b9802e01740de826f05060dfc0f891fb0bfa18fc05c8678813b005c05f805d037a09bc0dd828311c60dfc0f885350e0a030c06e80db013a47ec2fe866326f5027600b805d017e14d40de80c301ba1c141bf80cd013a005c29a80c526b6022a06ec1bd03760a0c1bf800104ea11c40d785fb06b62384288808a81b7005c2c7837f0af2159473185e10326548a061c1bb11c6020205fc017017e14d42c7805d03760a0c47181f10af2033406180230982145c289924b06ae488a066c14f002d02fe00b826300ba06f413781bb0372238c010817d042e04b406680810172020c05f40b9817213da066c017019a098c02e81bd037243f2066c05d06fe07c40eb81cf08e2557c05580cd26b601dc04540cd802e080c2d7823e818b005c2bc836480df044c0998b450ed62d1a02ec0c500de017427b80cd05060dfc0f8822d0116034e23f82a6819b090400b405d85060314037837f03e201740ac85fd21f603d202ec01700420a0c062806f00ba0dfc0f8817d02b208ac8fd93890116034c25880cc81a721c400b40cd850e0a9a062c0170b5e031406680b9802e07c405c80ab2469033600b81f1018a02e41128535050601bc02e837f011e4e5c462822702b247ea062c01702fa0a4c29a812d0042085c141806f00ba13dc082872304c6231405fc0150052024403e81131de102e61bf8203009602ac48a406f802e0a0c471801900ba00841bf81f102fa4934040928f04d6099c03583ab00de13dc11685af0a6a085c35280988143426c8cd84ef22f1026600a802905da044c046d097214606ac855406f8026238c0844019802e01741bf80190642)))) (q (q (ReplayFast.packedGroup 6 0xb842414047804601bc08a8023020e020c000808f00de061c00a807d01c202fc44b872301121c9422d815902be0274048837d0206011c6bd4091820e0a94172404780b2023c8358743008e071c79f406f8106023c3bd809d0122020c000808f112e02cc392801500fa3d2c160833b06f9008e0418001020e008c0ef806b004e4d840ee822f037e02440ce4023820e00043928723004602ac468806f0302031c8358138818f361c4688077018e044c08b8b8b19de0e9418f835b0271031e4688d9b027102ae08e80908047016404180010e4a008c08e806f035e3c9c3a1809500da35ea051c135209607fc81b4023820e020c011806f80fa0052011c8d11b5204e200fc00106761e92000c083003e050c0838023011e0b2403b800102ae04dc09d81d102b20092000d0c7079e079400080fe804f01ac92180ab0241008e00f802300d601940a44023a6c2050c00f80db2561007e07080830046031c00f81430042041c01380a30e3e0c74164813b01fa22f410b8113012205a40378f268147009c00f8023020e01dc06380fd063601462838ce302222dfa013c0fd008a009c01180c7020e007c03b81430042014438f831d0c4604141649397027604dc0098071035e2aa410b81130aca121c0e8815901463c9c78381671e89028e01180c7026e04ec083801f00ee050c01080b51e5e086c76680a31e0502d60b48045020e01be03680e31695014603b831b1faa085c08b806f042d01260f480b4804f008c0638107003e050c0418027248601ac02440278106007c011810700ee009c06381430e520124a3d8071272e171c346803d24990126164819b027636a2011c01f020e020c10c80e100460d5ca3d816f0311008e00f8105218e0f3c2468565087205fc00f80831056171c0838219265601d403b8143059202e40f381e5004601440a080490122011435f829102d501267838f4503463d22011c0f30092008a063c1430252020c00f810700d6490c063879102b601dc0ae908903d642320aed47702ba07ac83c90bb21720bc43ac8cdf00da335a0aed0ab20ee42bc0d190b082b7041c00f807702864214839909b02521e4403590a124860bc42c2909e8253020c0ab401f810606b40a1808f0252023409b80bb007a49340ae8497087206ec3d294fd0042041c07e815b0bae085c034813329920a8c18d81e90e0e007a0ddc143010606ec0d6808d011e04a409b80bb007a49340ae842b0f4a53f401081070a3e085c08980fd02d212f4071806d0ade39c4737917509aa13ac53540e381c62dbca64876b16e106ee0d68143010602340478129026e02ec01e924d092e1e94a7e8021020e06ec10b8091022603f435081c903f22dc43b58b6e839329e43b58a7a8377020c0a181ad011a00840838217022603f45a581f914d9023604681c9037642520f0c0fd025906b60a18083011e05fe08380fd05bd050e0f0808302fe0b4c3bd814301fa06b20dcc1b91ddd05160a290a70342428a0bfc1e103da01040bf41ed83da0784041814302b2053a0f6c1e1035a05bc0a441e9822600a20f0c1e103d2078408388d101b64e5c92185d30b8e04841dd90fb091a1a3439441e984461ca20f0c10711a201dc9958323000e467409c802786b60d5c01341d18f7a3b640f58ee0839307ac0d390a6835b041c0d641bb837602320e0cef31dda07ec77a40c3852e0b740614143828602720d6c89703ca06b4096831326021ca20a1c1430f7a04d40a081c1210d071e27781b99dea06d47784143813a050c3de81371dea06d4777418b9e7218ac44787cb250e4f0c0a187251e7d027604e81b9208a07048254047a182062c082804708b649542e5882e8193225c9a1837b019106e604e81d10342410202ec05d238e3d740e091b6836711648964181a68e086446885c702424954005932c817702ec0c041a385e216120cdc19b1b6607ac6d2419b834207dc73c41898c7604b4154931882af06e416281ff0342425a0a2c1c1095e42aa0a1cf1d1e3606d4790412982520a3a09ec4ef1e6904a609481a703d64592094d15b036a4552092d2430d890166092805902523cec7a381b51ead04a609481a1038246c2094d1c1095e468a092c05901060ad202cc05907a20acc0418059056e0ae208ec0db01d23dfa02cc0591d52047408d801781d2005c21880db09fe04e208ec0591d5204a423b811d078a234409280c50e4d0476094811d00fa020c8c7813d039642740f682fe825304a402c91948253047402c812911a247040f482d501c213fa094c8d10aaa047402c83f7038620ac3bd9053026a42da08ecf5700b304a479681431ea2066c7a380591ebe03a41e2405982863d440cd8f471b6a047402c80e9018a234208ec1431ea2066c7a386c901d20ff478081431ea21dec08e8ee28287041c6da813911a104a60d08129028a055c0a188d082af06840d183e909f2055c0418e9b01fd055e3bd83df0b8e020c14e414580fa06840d191bd01da00520a1c0831d3604e608a80ff008e49542e585c7089a1312094c1a1055a020c8c340bb817606d40f59034817741140d3903a813b0b3476e40898112027405d819303d606d48c040bb80860274041821f235d027605d809d05a502ee04480430312020c02ec05d1e8206848d340898086473c8db80891eba070404191c6811302248db8043239e) (q (ReplayFast.packedGroup 6 0x13602580830409012e0008160809304cc16b4047804201160228001008e085c08580df01cd011e00084df008e03d446880c0808f00041698161063a08cc2ef88f10e4d011607680948087178475b4013a85a004c554403f81be48da01ac1cb009e019c84c90a513e242ca017c0df1042207c3d387b501d60544049809b02023de457f402d80863d52015c1050ac9009e00080df025d008e065804d00f23b2200bc55501cd001e00081548007046c000c08300021c9439181070046009c0158077005a02e40018047000e00bc0ab8017034207fc01f9110802f06bc00b82f7008a00d47a4404583d63cbc01ac7590d92182c12286fa800f00043928083004e041c011802b005a000c0238723017201dc10c8157008a009c0008083020e008c015802d0432055c0019243000e004c0d08034808f17ac2f481af03424622022c017007f182c31592a700bd005e78381eb1e05000e01380010e46020c0838023005600b405c80770e4a000c7959185222a466430c86c9002e123c10c8ff702ae035c01f91372202044c125403f820e00ac03b8001004e000c88a87230106008c01680b9002e08640ab82f71e5646142478ff701ae1c948cc80450d72011c02c401780021c9401380032332041c0418023005600b4795872301723f5402291970eb201f457e8ae906761b845524003804e00043918083020e008c015802d017201dc02287250642000c1398187002e490c9cb86070092055c0258e951d2e446c8e2803f2385012e0fb81af1e1636c46d78f59007f17cc01f4049820e00ac9cb85c70046020c92186bf008a01fc0b782912b0205aa01fc759030a1b2427684e705ee1bec45b88b91006228c46e86390b7614fc2a282470e8e1d1499d83b4802f008c02281070006061c0138001010600ac016807502ae00fc0fb81130e4602e403b8f0b05ee01c4769800700260a5405f8fd5002e1ae40908f59016a1d6412488d3104e306a00bc001020e020c011802b005a1c9401381f7035e066c0ab804500b2005c3a18441016a234c66a403f804e00040418107004600ac016807502ae001c0098f45006b020c00080a306760422001c02700021c8c0418107004600ac01680b900ee1c94362812b2486086402781570006450c88d91c52002035417b823d0d92092c08984aa800707dc0d78f0b1e2e3b4c364861905ee08f406c81b70fae1f64976886b0006044c37f402d83be01ac092402b804e007e0418001011e007c05d802b0e4a067c391802d0092069c26891b70d9200d401f40498002009c041808f02fe00ac01180450e46041c0508186807f00ac04180270002023c01180450e46041c0c3817f014207740d390f4805b00040138083011e007c05d802b0e4a067c391918503261b24268803503ba02ca015c0830002009c04781df005606d40d481ab0c1a1c940cf85e90c562234442802d03ae0642016c00101061c8c0c9810700be1cdc046802d1fe500ae0008725004e020c0cf85e9011e077c3918107005607ac0c9913b0c1618ac446888503ae445c02f8737011a3fe4016c16f24cd00ae0479181037a182c2f4862b111e22343e588850056075c926910f0e6e3fc2015c03b007e3e7480b90e8804f020c0008723004600ac044805d004e225c39283210a3e00b402481b50c163cfc77e86c90bd20cac0c5888f112202740a888ad11ba012c3da8097233a207c13980590e861b8c2a285430eb60a82024c023004e02240418001005a00ac79c808300021c8c015805d008a041c0c3802f038d00b6041800100561c940d0823b010600040158045020e01f4048809d009601248ce806f00b2061c3a18117005902460418135005e01ba044c0270002020c011802b0e4a1c8c08388d1030202244688099034202fc04880b71c1d026603b8099020a024446840999b72366c6cf8d9910a236ec06793c28123036c09c8467233a06cc005800701f1009e0008083004600ac013877b0113012c06d919d02b24ff2024c0c903c1011e3a1802d866a2aca015c1df11ee1b1a013c083020e00ac04e8df101c2234401381388057008c022808300021c8c083802d030e00ac017c0fd00fd00ae023802b002e2342016c083233a00bc01680479b5204d4704402f8002041c0e2402da33a001c005912d1c3e06cc04180010e46041c07e802100fe02fc10b846701f200ae044806f026a04f2011c0010e4a22f40114027a33a001c00585fb253606cc04e80bf01f2119a011c0fd004600bc016919d0002020c03f8107004e055c39180bf01c2011c048802b109216d2015d3971092004c1d384c500560122048c2271dd24e5c00984c500921cec9aa9476804f08cc013822680ff00040839266808f0cf4000402d820e020c00393970b8e17442da82270152036c958814f005900be011802f0106023c8ce804b1c3e06cc9ad8107017e011a037c1450371011e005802d0ce248da017c0230106000408388f7030e05fc19a808d01fa141a011c023008e01bc00081df01061c94083818702fe007c19d833503ba08bc0178041033e0aac04680bb08de1d0c15f81170fd100be00081df03ba08bc19d801f01061c94083924d005e045416982ab00fe0afa037c047004601ba03fc19f058202ea037c03b0002077c0418725020e061c0bf8081249a0cf40ee814905a6442c03f80fd0132) (ReplayFast.packedGroup 6 0x5e7bb8ebb001a3dd2008c0010236008400b80150032007c995804b015a532400880491de5007e000811b004a006600b837f01be0084000805700d60194034800909be02b44838029008e00dc098806d22ee3fd4889804f003d004e000811b01be0dfc001803d002e004c02b806b00ce00240568907003200e4193817280270004045803d01be00040e1847700961cec009802a80970004010862302a6046c013403d8006002a01cc03d0ed6012a00dc0510035009e0138038806f009c01b4029804e00a200ac07d0029003e013800e80ab009c2c04053820a18b2028c27b0029013e0588014809b026c00a404b804e33c2022c0eb00290106013867c807f009c33f403d804e33ba01dc0271a2500d60138be08063009c1be402f804e2f02016c02717e9008e0138296803b009c04a4015804e0052008c0210021004e28480128037009c279401980024d92005c0010e59001e0828006800b000c00083c50e5d000e000800b000603040b08005066a010400082d324aa4c0406d85cb0b8e1c9c0a5871c800b002c000800301820584020808100ce03ba001c00b000203b4001800503be0cf419d81d70262007410280190035007600280e905a500660768001040a04c46898019001d006e1278014802302b40ec400581d20004005808b07c6008407680030396085c0568131006d000e005800300220cec07e800b0002000c04593e7000a4874190801d066a000407682b5003648fc1eb401b856a03b491f80150b02096403e82f4800700140ef833d03ae03f4001924d007a00ec1348f8680070004005800503be0cec0eb81dd031a000c9dc955f0036063c00d80410102019c076800101be058c02184f28037118436f4003800a075c0ef818d0002002c19d80090036020403382251d6e154c00c816300061b7a00dc03d0076048a002c00b0002006c0118d8d249a014c02080048047002c00d80fd0002022c8ef80e907c1006e074801b0016008c1de80ed052e0004012c0170115008e19e80ed0002002c00d80a70046022a00dc01b01da002c00081df067a075c07482d3002a081412b8279047a0594889401b867a03b4000801b03ba077c01693b905a61184012818f172d00b619d800b00020024102825702ea02b400a80d104a64d840ac806702f614641c0803702060df2012c45f0e41006e000800b01da022c00d80e903a6029c011c12705b9006e0058001011603b407483fd03c60a5c00bc37f0299002e1908001002e01dc00d849f01da120419e833b066a085c012802301d211fc0e5800b005a000407e8217039604b40178113042900be58c8a69162a2c4c588807d121e00bc039402d82fa17140ff85be8017005c00d8477020a0cec000938d04660c7400585d30b8e1c9c07286f1098a073a011c01b01d2008a012c0170036009407488d0804b006c00b8077067a034c0ef80e9243a03b4000802501ba00e2012c0010036005c03b833501a6077c141847f08ee03a4082848101da00949f683a9265609c41818726804b00040968025247e00c402a844c804b061c28381cb0429006e082801b01b60004073401b8002006c07a8023802e234200dc01700024bc4035823326c2490c19e81df020a00943628217000e089c0e5810d0129005e000810b0036005c011806b028e4d8401a40238002006c07a810b000e0cf401683c521821dec8968059007e11440118044807f000422880f6805b000400d8176802f042c00d8001002d006e074802d003603141a8814c805b006c28480e908ee0fe4076833d015a042c000802d0a1e00d69b3803e805b00e439c80dd0a19006e074847f090211dc1fb80ed066a0cec19e80ad0216000439386d90036037c07e9289078a00e439c81530dd617941c184571cc6030c31a80fb046e0e14016810102b20054076833506760cf4000807d038200d41be825905f208d201acf69026200d2016c00101da0f1401c8741002a000403e802d023e1d643088693114a21b42a24039802a011414580368037000439380e901da0cec19e81df03ba143c0eb80d300361814765401b845e0b7400d4023888a008a01bc0371af900d60078d12806708cc00440318cfe1ce40528564803f01ec0314011800203a406040098096020c002c0090396012c04580fd05be060c008817b000a09cc076805101160cd40b9872d026e060c01a831300c10046002804b01da022c9b3806504ae056412980d100290016025804d003e022c010821700b6076c0e5808b26ce01a495481df02e600e400880051efa05b40d59118802342940d59098800b2214446808b03be05cc954803926ce004401e80ed000a094404f82310bce00c4306862a8063022c9b3806922ee05c488c40058fb6022c9b3806504ae01a40278085006245dc88c8033030a043c0024031810a1f5c97687d50f9606ac88990ed030a17b40188779032e04640fe80bd046e05d201cc08b26ce01a410691a9231a42cc88e85f7007221bc3ea87cb03320ac4112405b8042085c00f808b009a072c0ef81db03aa05cc02f805d05be4a3c0b7885d04ae0ba402d90390356410a02dc06f22ee43cc88c82bb0c1e016ca34406f835618340d290ed2226073497d405f811646a4881918d02f2447415d81370f9242cc442928f20ce0ba442e405d80ba06ac82181372149017684c81372071))) (q (ReplayFast.packedGroup 3 0x1341c1830f044a015c13080348017002c00480010236008401f8047006e0014013806d02621b7c8c78f9f00aa01343b5802c8017002401080ad243a006c0118021015a085ca018001023600140e5801500663c52004c0010236004c002801f000600cc00486230015004e000811b00420064009801f004a011c026802e804b0004a7e825d0c0a0c3c9478042803f008401d8015000a0004130801c803303f4010803b0002046c098801526ee001400186df019a037c6d6924b0115004e010803b0002046c0988015000a3e7c764806d008e1814129401181fa004c00180110015003612f8019001a06c200cc26d1f3d) (q (ReplayFast.packedGroup 2 0x22f491f8261010e03c40b486eb0082003c0ca924b0716011402987a1015e5452006c0010012002ca7e811b000a004c001800d1f320ca4018400d8016037439c80070042000408d800529fa004c00681cb004a085a006c01500060084000800d1d923b0423b81cb027e00ac10b850b002d004e00a80dd0126) (ReplayFast.packedGroup 1 0x22000408d801d0012002c06e80150002046c0028003000e127ca7e87390026003436f815901fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37674 : (runProg 6 (evenMask 217) (s37674,get4 s37674 0) p37674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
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
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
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
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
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
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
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
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [12] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 51] [12] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h56 h64 h72 h76 h78 h80 h84 h100 h103 h106 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s37674 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3569,(R Z7146 u116 116),(R u1 Z3 1)⟩,⟨Z1105,(R Z4584 u100 100),Z1105,Z1105⟩,⟨Z1820,Z5515,Z1820,Z1820⟩,⟨(R u113 Z2557 113),Z6251,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3763,Z7339,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z4807 u72 72),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u103 Z2010 103),(R Z5611 u100 100),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2785,Z6564,Z2785,Z2785⟩⟩,⟨⟨Z459,(R Z4030 u72 72),Z7544,Z459⟩,⟨Z1385,(R Z5212 u100 100),Z1385,Z1385⟩,⟨Z2222,(R Z5716 u100 100),Z2222,Z2222⟩,⟨(R Z3024 u60 60),Z6801,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4414,Z7739,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1535 93),Z5301,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2382,(R Z5853 u56 56),Z2382,Z2382⟩,⟨Z3327,Z6950,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,Z7224,(R u65 Z32 65)⟩,⟨Z1134,(R Z4655 u106 106),Z1134,Z1134⟩,⟨Z1836,(R Z5535 u106 106),Z1836,Z1836⟩,⟨(R u113 Z2614 113),(R Z6377 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3818,Z7360,(R u78 Z281 78)⟩,⟨(R u29 Z1267 29),(R (R Z4834 u56 56) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2041,Z5641,Z2041,Z2041⟩,⟨(R u103 Z2821 103),(R Z6632 u116 116),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z554,Z4203,Z7633,Z554⟩,⟨Z1413,(R Z5231 u56 56),Z1413,Z1413⟩,⟨Z2243,(R Z5743 u56 56),Z2243,Z2243⟩,⟨(R u124 Z3082 124),(R Z6833 u116 116),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u84 Z923 84),Z4462,(R Z7770 u116 116),(R u84 Z923 84)⟩,⟨(R u93 Z1583 93),Z5437,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2435,Z5984,Z2435,Z2435⟩,⟨Z3392,(R Z6995 u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3656,Z7257,(R u65 Z65 65)⟩,⟨Z1156,Z4691,Z1156,Z1156⟩,⟨Z1936,Z5557,Z1936,Z1936⟩,⟨(R u113 Z2714 113),Z6456,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3857,Z7490,(R u103 Z341 103)⟩,⟨Z1327,(R (R Z4855 u56 56) u72 72),Z1327,Z1327⟩,⟨(R u109 Z2122 109),(R (R Z5665 u100 100) u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2888 u116 116) u128 128),Z6720,(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4238 u56 56),Z7660,(R u12 Z579 12)⟩,⟨(R u29 Z1470 29),Z5253,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2301 45),(R Z5777 u100 100),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3158,Z6854,Z3158,Z3158⟩⟩,⟨⟨(R u84 Z971 84),(R Z4516 u100 100),(R Z7803 u116 116),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5460 u56 56),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2500 49),Z6056,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3463,Z7060,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,Z7309,(R u1 Z103 1)⟩,⟨Z1190,(R Z4720 u56 56),Z1190,Z1190⟩,⟨Z1963,Z5586,Z1963,Z1963⟩,⟨Z2769,Z6516,Z2769,Z2769⟩⟩,⟨⟨Z372,(R Z3982 u72 72),Z7513,Z372⟩,⟨Z1356,(R (R Z4883 u72 72) u106 106),Z1356,Z1356⟩,⟨Z2197,Z5693,Z2197,Z2197⟩,⟨Z2965,(R Z6758 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4364,Z7697,(R u80 (R u78 Z712 78) 80)⟩,⟨Z1500,(R (R Z5273 u56 56) u100 100),Z1500,Z1500⟩,⟨(R u109 Z2323 109),Z5806,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3259 u128 128),Z6876,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R u84 Z1037 84) u116 116),Z4546,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5490 u56 56) u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2519 113),Z6171,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3528,Z7093,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,Z7176,(R u65 Z20 65)⟩,⟨Z1114,Z4599,Z1114,Z1114⟩,⟨Z1824,Z5520,Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z6264,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,Z7345,(R u65 Z221 65)⟩,⟨(R u84 Z1232 84),(R Z4812 u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2016 103),(R Z5616 u100 100),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2805,(R Z6580 u116 116),Z2805,Z2805⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4035 u56 56) u72 72),Z7559,(R (R Z509 u76 76) u106 106)⟩,⟨Z1400,Z5217,Z1400,Z1400⟩,⟨Z2229,(R Z5721 u56 56),Z2229,Z2229⟩,⟨(R u124 Z3030 124),Z6811,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4420,Z7745,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),Z5306,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2394 45),(R Z5859 u56 56),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3339,Z6956,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,Z7235,(R u1 Z37 1)⟩,⟨Z1140,(R (R Z4660 u56 56) u106 106),Z1140,Z1140⟩,⟨Z1844,Z5540,Z1844,Z1844⟩,⟨(R Z2626 u116 116),Z6412,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z292,Z3825,Z7370,Z292⟩,⟨(R u93 Z1292 93),(R (R Z4839 u72 72) u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5646,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2828,(R Z6656 u116 116),Z2828,Z2828⟩⟩,⟨⟨(R Z559 u76 76),Z4211,(R Z7637 u116 116),(R Z559 u76 76)⟩,⟨(R u12 Z1425 12),(R Z5237 u100 100),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u12 Z2249 12),(R Z5749 u56 56),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),Z6841,(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨Z934,Z4490,(R Z7776 u116 116),Z934⟩,⟨(R u93 Z1593 93),Z5442,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2472,Z6000,Z2472,Z2472⟩,⟨Z3397,Z7009,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,Z7265,(R u65 Z69 65)⟩,⟨Z1167,(R Z4696 u56 56),Z1167,Z1167⟩,⟨Z1945,(R (R Z5568 u56 56) u106 106),Z1945,Z1945⟩,⟨Z2734,(R Z6469 u116 116),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z345 103),Z3873,(R Z7495 u116 116),(R u103 Z345 103)⟩,⟨Z1331,(R (R (R Z4861 u72 72) u100 100) u106 106),Z1331,Z1331⟩,⟨Z2150,(R Z5670 u100 100),Z2150,Z2150⟩,⟨(R u49 Z2895 49),Z6724,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4247,(R Z7667 u116 116),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1483 29),(R Z5258 u100 100),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2306 45),(R Z5782 u100 100),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3183,Z6859,Z3183,Z3183⟩⟩,⟨⟨Z981,(R Z4526 u106 106),Z7810,Z981⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5468 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),Z6068,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3488,Z7066,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3724,(R Z7314 u116 116),(R u65 Z117 65)⟩,⟨Z1196,(R Z4770 u72 72),Z1196,Z1196⟩,⟨Z1969,Z5593,Z1969,Z1969⟩,⟨Z2773,Z6524,Z2773,Z2773⟩⟩,⟨⟨(R Z378 u16 16),(R Z4002 u72 72),Z7522,(R Z378 u16 16)⟩,⟨Z1360,(R (R Z4888 u72 72) u106 106),Z1360,Z1360⟩,⟨Z2206,(R Z5698 u56 56),Z2206,Z2206⟩,⟨(R u124 Z2976 124),Z6766,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4374,Z7705,(R Z746 u16 16)⟩,⟨(R u29 Z1505 29),Z5279,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),(R Z5812 u56 56),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3267 64),Z6894,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R (R u84 Z1041 84) u116 116),Z4551,(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z1765,(R Z5495 u56 56),Z1765,Z1765⟩,⟨(R u49 Z2524 49),Z6189,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3534,(R Z7122 u116 116),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,Z7185,(R u65 Z24 65)⟩,⟨Z1119,(R Z4607 u56 56),Z1119,Z1119⟩,⟨Z1828,(R Z5525 u106 106),Z1828,Z1828⟩,⟨(R u49 Z2586 49),Z6276,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3795,Z7349,(R Z244 u77 77)⟩,⟨(R u84 Z1240 84),(R Z4821 u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u103 Z2023 103),(R Z5621 u56 56),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R Z2812 u39 39) u56 56),Z6596,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4044 u72 72),Z7589,(R u12 Z518 12)⟩,⟨Z1405,Z5222,Z1405,Z1405⟩,⟨Z2235,(R Z5733 u106 106),Z2235,Z2235⟩,⟨(R u124 Z3034 124),Z6820,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z883,Z4435,Z7750,Z883⟩,⟨(R u29 Z1565 29),Z5420,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5868,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3357,Z6974,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,Z7243,(R u1 Z41 1)⟩,⟨Z1145,(R Z4671 u106 106),Z1145,Z1145⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5546 u100 100),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6428 u116 116),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z308,Z3847,Z7375,Z308⟩,⟨Z1307,(R (R Z4845 u56 56) u72 72),Z1307,Z1307⟩,⟨(R u103 Z2058 103),(R Z5653 u100 100),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2832 103),Z6680,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4226 u106 106),Z7643,(R Z563 u76 76)⟩,⟨(R u84 Z1444 84),(R Z5243 u56 56),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u12 Z2257 12),(R Z5759 u100 100),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3105,Z6845,Z3105,Z3105⟩⟩,⟨⟨(R Z958 u20 20),Z4496,(R Z7782 u116 116),(R Z958 u20 20)⟩,⟨Z1606,Z5449,Z1606,Z1606⟩,⟨(R Z2482 u128 128),(R Z6007 u116 116),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3432,(R Z7025 u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,Z7275,(R u1 Z89 1)⟩,⟨Z1173,Z4706,Z1173,Z1173⟩,⟨Z1949,(R Z5573 u56 56),Z1949,Z1949⟩,⟨Z2752,Z6488,Z2752,Z2752⟩⟩,⟨⟨Z356,Z3877,Z7504,Z356⟩,⟨Z1343,(R (R Z4866 u72 72) u100 100),Z1343,Z1343⟩,⟨Z2156,Z5675,Z2156,Z2156⟩,⟨(R u113 Z2933 113),Z6741,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4252,Z7679,(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1488 93),Z5263,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),(R Z5796 u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3207 u128 128),Z6864,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u84 Z1018 84),Z4532,Z7825,(R u84 Z1018 84)⟩,⟨Z1712,(R Z5474 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z6124,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3495,Z7085,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3738,Z7320,(R u65 Z127 65)⟩,⟨Z1200,(R (R Z4777 u72 72) u106 106),Z1200,Z1200⟩,⟨Z1974,(R Z5598 u100 100),Z1974,Z1974⟩,⟨Z2777,Z6539,Z2777,Z2777⟩⟩,⟨⟨Z429,(R Z4007 u72 72),Z7531,Z429⟩,⟨Z1369,(R Z4893 u72 72),Z1369,Z1369⟩,⟨Z2210,(R Z5704 u56 56),Z2210,Z2210⟩,⟨(R Z2997 u106 106),Z6771,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u80 Z756 80),Z4398,(R Z7721 u116 116),(R u80 Z756 80)⟩,⟨(R u93 Z1527 93),Z5284,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2335 45),(R Z5841 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),Z6920,(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4565 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1788 u39 39),Z5501,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2528 49),Z6204,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3540,Z7128,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,Z7206,(R u65 Z28 65)⟩,⟨Z1125,Z4618,Z1125,Z1125⟩,⟨Z1832,Z5530,Z1832,Z1832⟩,⟨(R u49 Z2590 49),Z6353,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z259,Z3808,Z7355,Z259⟩,⟨Z1254,(R Z4827 u72 72),Z1254,Z1254⟩,⟨(R u103 Z2027 103),(R (R Z5634 u56 56) u106 106),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2817,(R Z6608 u116 116),Z2817,Z2817⟩⟩,⟨⟨Z525,Z4195,Z7598,Z525⟩,⟨Z1409,Z5226,Z1409,Z1409⟩,⟨Z2239,Z5738,Z2239,Z2239⟩,⟨Z3043,Z6829,Z3043,Z3043⟩⟩,⟨⟨(R Z907 u20 20),Z4451,(R Z7756 u116 116),(R Z907 u20 20)⟩,⟨(R u29 Z1569 29),Z5429,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2421 109),Z5964,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3373,Z6985,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,Z7250,(R u1 Z45 1)⟩,⟨Z1149,(R Z4679 u56 56),Z1149,Z1149⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5552 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2693 49),Z6444,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z324 u39 39),Z3853,(R Z7384 u116 116),(R Z324 u39 39)⟩,⟨Z1316,(R Z4850 u72 72),Z1316,Z1316⟩,⟨(R (R Z2082 u72 72) u100 100),Z5658,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2870,Z6714,Z2870,Z2870⟩⟩,⟨⟨(R u12 Z569 12),Z4233,Z7647,(R u12 Z569 12)⟩,⟨(R u124 Z1452 124),(R Z5248 u100 100),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2297 45),(R (R Z5772 u100 100) u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6850 u116 116),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z967 84),Z4510,Z7789,(R u84 Z967 84)⟩,⟨(R u80 Z1640 80),Z5455,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2493 49),Z6020,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3437,Z7054,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3710,Z7285,(R u1 Z99 1)⟩,⟨Z1180,(R Z4715 u56 56),Z1180,Z1180⟩,⟨Z1956,Z5579,Z1956,Z1956⟩,⟨Z2762,Z6504,Z2762,Z2762⟩⟩,⟨⟨Z363,Z3884,Z7508,Z363⟩,⟨Z1352,(R Z4871 u72 72),Z1352,Z1352⟩,⟨Z2160,(R Z5688 u106 106),Z2160,Z2160⟩,⟨Z2946,Z6754,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4351,Z7690,(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1493 93),(R Z5268 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),(R Z5801 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3216 64),(R Z6870 u116 116),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u84 Z1026 84),Z4536,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1735,Z5479,Z1735,Z1735⟩,⟨(R u113 Z2515 113),Z6140,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3503,(R Z7089 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z141,Z3759,(R Z7326 u116 116),Z141⟩,⟨Z1209,(R Z4782 u72 72),Z1209,Z1209⟩,⟨(R u103 Z2006 103),Z5603,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2781,(R Z6548 u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4023 u72 72) u106 106),(R Z7540 u116 116),(R u65 Z446 65)⟩,⟨Z1381,(R (R Z4899 u56 56) u72 72),Z1381,Z1381⟩,⟨Z2217,(R Z5711 u100 100),Z2217,Z2217⟩,⟨(R Z3020 u60 60),Z6777,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z776 u77 77),Z4403,(R Z7735 u116 116),(R Z776 u77 77)⟩,⟨(R u93 Z1531 93),(R Z5296 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5846 u106 106),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3319,Z6946,Z3319,Z3319⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4575 u56 56) u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1809 103),Z5508,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2553 113),Z6228,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3563,Z7137,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3570,(R Z7152 u116 116),(R u1 Z8 1)⟩,⟨Z1107,(R Z4587 u100 100),Z1107,Z1107⟩,⟨Z1821,Z5516,Z1821,Z1821⟩,⟨(R u113 Z2558 113),Z6252,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z194,Z3764,Z7340,Z194⟩,⟨(R u84 Z1228 84),(R Z4808 u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2011 103),(R Z5612 u100 100),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2786,Z6572,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z475 12),(R Z4031 u72 72),(R Z7546 u116 116),(R u12 Z475 12)⟩,⟨Z1386,Z5213,Z1386,Z1386⟩,⟨Z2223,(R Z5718 u106 106),Z2223,Z2223⟩,⟨(R u124 Z3026 124),Z6808,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4415,Z7741,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5302,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2383 45),Z5855,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3333,Z6951,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,Z7227,(R u65 Z34 65)⟩,⟨Z1135,(R Z4656 u106 106),Z1135,Z1135⟩,⟨Z1837,Z5536,Z1837,Z1837⟩,⟨(R u113 Z2615 113),(R Z6379 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3821,Z7362,(R u78 Z282 78)⟩,⟨(R u93 Z1281 93),(R Z4836 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2043,Z5642,Z2043,Z2043⟩,⟨Z2822,Z6636,Z2822,Z2822⟩⟩,⟨⟨Z555,Z4206,Z7634,Z555⟩,⟨Z1414,Z5233,Z1414,Z1414⟩,⟨Z2244,Z5745,Z2244,Z2244⟩,⟨(R u124 Z3088 124),Z6835,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u84 Z924 84),Z4463,Z7771,(R u84 Z924 84)⟩,⟨(R u93 Z1590 93),Z5438,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2457 u16 16),Z5988,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3393,Z6999,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3671,Z7258,(R u65 Z66 65)⟩,⟨Z1158,(R Z4693 u56 56),Z1158,Z1158⟩,⟨Z1937,Z5558,Z1937,Z1937⟩,⟨(R u113 Z2719 113),Z6460,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3861,Z7491,(R u103 Z342 103)⟩,⟨Z1328,(R Z4857 u72 72),Z1328,Z1328⟩,⟨(R u109 Z2128 109),(R Z5666 u100 100),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2889 u116 116),Z6721,(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4239 u56 56),(R Z7661 u116 116),(R u12 Z580 12)⟩,⟨(R u29 Z1473 29),(R Z5254 u56 56),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2302 45),(R Z5778 u100 100),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3169 64),Z6856,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u84 Z972 84),Z4518,(R Z7804 u116 116),(R u84 Z972 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5462,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2502 49),Z6057,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3464,Z7061,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,Z7310,(R u1 Z104 1)⟩,⟨Z1191,Z4730,Z1191,Z1191⟩,⟨Z1964,Z5587,Z1964,Z1964⟩,⟨Z2770,Z6517,Z2770,Z2770⟩⟩,⟨⟨(R Z374 u16 16),(R Z3983 u72 72),Z7514,(R Z374 u16 16)⟩,⟨Z1357,(R (R Z4884 u72 72) u106 106),Z1357,Z1357⟩,⟨Z2198,(R Z5694 u56 56),Z2198,Z2198⟩,⟨(R Z2968 u60 60),Z6759,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4366,Z7698,(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1501 29),(R Z5275 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),(R Z5807 u56 56),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3260 u128 128),Z6887,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R u84 Z1038 84) u116 116),Z4547,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R Z1761 u100 100),(R Z5492 u106 106),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2521 113),Z6172,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3530,Z7107,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,Z7177,(R u65 Z21 65)⟩,⟨Z1116,Z4602,Z1116,Z1116⟩,⟨Z1825,Z5521,Z1825,Z1825⟩,⟨(R u49 Z2577 49),Z6267,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,Z7346,(R u65 Z226 65)⟩,⟨(R u84 Z1234 84),(R Z4815 u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 Z2019 103),(R Z5618 u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2808 u39 39) u56 56),Z6584,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z512,(R (R Z4036 u56 56) u72 72),Z7567,Z512⟩,⟨Z1401,(R Z5218 u56 56),Z1401,Z1401⟩,⟨Z2230,Z5723,Z2230,Z2230⟩,⟨(R u124 Z3031 124),(R Z6812 u116 116),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4422,Z7746,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5308 u56 56),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2395 45),Z5862,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3341,Z6957,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,Z7238,(R u1 Z38 1)⟩,⟨Z1142,(R Z4666 u106 106),Z1142,Z1142⟩,⟨Z1871,Z5541,Z1871,Z1871⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6416,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u78 Z293 78),Z3830,(R Z7371 u116 116),(R u78 Z293 78)⟩,⟨(R u93 Z1293 93),(R Z4840 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2054 u39 39) u56 56),(R Z5648 u56 56),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u103 Z2829 103),(R Z6660 u116 116),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z560 u76 76),Z4212,Z7638,(R Z560 u76 76)⟩,⟨Z1440,Z5238,Z1440,Z1440⟩,⟨(R u12 Z2251 12),Z5752,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u124 (R Z3102 u116 116) 124),(R Z6842 u116 116),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨Z936,Z4491,Z7777,Z936⟩,⟨(R u93 Z1594 93),Z5443,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2474 80),Z6001,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3399,Z7011,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,(R Z7266 u116 116),(R u65 Z70 65)⟩,⟨Z1169,Z4702,Z1169,Z1169⟩,⟨Z1946,(R Z5570 u106 106),Z1946,Z1946⟩,⟨Z2742,(R Z6472 u116 116),Z2742,Z2742⟩⟩,⟨⟨(R u103 Z346 103),Z3874,Z7501,(R u103 Z346 103)⟩,⟨Z1332,(R (R Z4862 u72 72) u100 100),Z1332,Z1332⟩,⟨Z2151,(R Z5671 u100 100),Z2151,Z2151⟩,⟨(R u113 Z2921 113),Z6736,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4248,Z7668,(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1484 93),Z5259,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2308 45),(R (R Z5784 u56 56) u100 100),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3202,Z6860,Z3202,Z3202⟩⟩,⟨⟨Z988,(R Z4527 u106 106),(R Z7818 u116 116),Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5469 u56 56) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6080 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,Z7082,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,Z7316,(R u65 Z118 65)⟩,⟨Z1197,(R Z4772 u72 72),Z1197,Z1197⟩,⟨Z1971,(R Z5594 u56 56),Z1971,Z1971⟩,⟨Z2774,Z6528,Z2774,Z2774⟩⟩,⟨⟨(R Z379 u16 16),(R Z4003 u72 72),Z7523,(R Z379 u16 16)⟩,⟨Z1362,(R Z4889 u72 72),Z1362,Z1362⟩,⟨Z2207,Z5700,Z2207,Z2207⟩,⟨(R u124 Z2983 124),Z6768,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4376,(R Z7706 u116 116),(R Z747 u16 16)⟩,⟨(R u29 Z1507 29),Z5280,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),(R Z5813 u56 56),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3268 64),Z6901,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z1042,Z4552,Z1042,Z1042⟩,⟨Z1774,Z5497,Z1774,Z1774⟩,⟨(R u49 Z2525 49),Z6192,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3536,Z7123,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,Z7202,(R u65 Z25 65)⟩,⟨Z1120,(R Z4608 u56 56),Z1120,Z1120⟩,⟨Z1829,Z5526,Z1829,Z1829⟩,⟨(R u49 Z2587 49),Z6280,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,Z3797,Z7351,Z247⟩,⟨Z1242,(R (R Z4822 u56 56) u72 72),Z1242,Z1242⟩,⟨(R u103 Z2024 103),Z5623,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2813 u39 39),Z6604,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4046 u72 72),Z7590,(R u12 Z519 12)⟩,⟨Z1406,Z5223,Z1406,Z1406⟩,⟨Z2236,(R (R Z5734 u56 56) u106 106),Z2236,Z2236⟩,⟨(R u124 Z3035 124),Z6821,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z900,(R Z4442 u106 106),Z7752,Z900⟩,⟨(R u29 Z1566 29),Z5425,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2411 109),(R Z5871 u56 56),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3359,Z6975,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z7245,(R u1 Z42 1)⟩,⟨Z1146,Z4674,Z1146,Z1146⟩,⟨(R u109 Z1905 109),(R (R Z5547 u56 56) u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6432,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z321,Z3848,(R Z7377 u116 116),Z321⟩,⟨Z1309,(R Z4847 u72 72),Z1309,Z1309⟩,⟨(R u103 Z2059 103),Z5654,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2833 103),Z6684,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z564,(R Z4227 u106 106),Z7644,Z564⟩,⟨(R u124 Z1446 124),Z5245,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u12 Z2260 12),(R Z5760 u100 100),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6846,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z959 u20 20),(R Z4498 u56 56),(R Z7783 u116 116),(R Z959 u20 20)⟩,⟨(R u64 Z1624 64),(R Z5450 u56 56),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2490 49),(R Z6008 u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3433,Z7029,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3694,(R Z7278 u116 116),(R u1 Z90 1)⟩,⟨Z1174,Z4707,Z1174,Z1174⟩,⟨Z1950,Z5575,Z1950,Z1950⟩,⟨Z2754,Z6493,Z2754,Z2754⟩⟩,⟨⟨Z357,Z3881,Z7505,Z357⟩,⟨Z1347,(R (R Z4867 u72 72) u100 100),Z1347,Z1347⟩,⟨Z2157,(R Z5676 u56 56),Z2157,Z2157⟩,⟨(R u113 Z2934 113),(R Z6742 u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4326,Z7680,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),(R Z5264 u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),(R Z5797 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3208 u128 128),Z6865,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u84 Z1020 84),Z4533,(R Z7835 u116 116),(R u84 Z1020 84)⟩,⟨Z1723,Z5475,Z1723,Z1723⟩,⟨(R u113 Z2512 113),Z6128,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,Z7086,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,Z7322,(R u65 Z128 65)⟩,⟨Z1201,(R Z4778 u72 72),Z1201,Z1201⟩,⟨Z1975,Z5599,Z1975,Z1975⟩,⟨Z2778,Z6540,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z434 65),(R Z4008 u72 72),Z7532,(R u65 Z434 65)⟩,⟨Z1374,(R (R Z4894 u56 56) u72 72),Z1374,Z1374⟩,⟨Z2211,Z5707,Z2211,Z2211⟩,⟨Z2999,Z6772,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z757 80),Z4399,Z7725,(R u80 Z757 80)⟩,⟨(R u93 Z1528 93),(R Z5292 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2337 45),(R Z5842 u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R (R Z3289 u56 56) u60 60) 64),Z6921,(R u64 (R (R Z3289 u56 56) u60 60) 64),(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4567 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1789,Z5502,Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z6208,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3542,Z7129,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,Z7207,(R u65 Z29 65)⟩,⟨Z1128,Z4619,Z1128,Z1128⟩,⟨Z1833,Z5531,Z1833,Z1833⟩,⟨(R u49 Z2591 49),Z6355,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z263,Z3811,(R Z7356 u116 116),Z263⟩,⟨(R u29 Z1255 29),(R Z4829 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2028 103),(R Z5636 u106 106),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2818,Z6612,Z2818,Z2818⟩⟩,⟨⟨Z531,Z4199,(R Z7606 u116 116),Z531⟩,⟨Z1410,(R Z5228 u106 106),Z1410,Z1410⟩,⟨Z2240,(R Z5739 u56 56),Z2240,Z2240⟩,⟨Z3044,Z6830,Z3044,Z3044⟩⟩,⟨⟨(R u84 Z920 84),Z4452,(R Z7757 u116 116),(R u84 Z920 84)⟩,⟨(R u93 Z1580 93),Z5430,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5968,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3375,Z6987,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R Z7251 u116 116),(R u65 Z62 65)⟩,⟨Z1151,Z4686,Z1151,Z1151⟩,⟨Z1924,Z5553,Z1924,Z1924⟩,⟨Z2705,Z6449,Z2705,Z2705⟩⟩,⟨⟨(R Z325 u39 39),Z3854,(R Z7386 u116 116),(R Z325 u39 39)⟩,⟨Z1321,(R (R Z4852 u72 72) u106 106),Z1321,Z1321⟩,⟨Z2083,(R Z5659 u56 56),Z2083,Z2083⟩,⟨Z2876,Z6715,Z2876,Z2876⟩⟩,⟨⟨(R u12 Z573 12),Z4234,Z7652,(R u12 Z573 12)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5249,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2298 45),(R (R Z5773 u100 100) u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6851,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z968 84),Z4511,(R Z7797 u116 116),(R u84 Z968 84)⟩,⟨(R u80 Z1646 80),(R Z5457 u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2495 49),Z6024,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3439,Z7055,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3712,Z7290,(R u1 Z100 1)⟩,⟨Z1181,(R Z4716 u56 56),Z1181,Z1181⟩,⟨Z1957,Z5580,Z1957,Z1957⟩,⟨Z2763,Z6508,Z2763,Z2763⟩⟩,⟨⟨Z365,Z3885,Z7509,Z365⟩,⟨Z1353,(R (R Z4872 u56 56) u72 72),Z1353,Z1353⟩,⟨Z2161,(R (R Z5689 u56 56) u106 106),Z2161,Z2161⟩,⟨Z2952,Z6755,Z2952,Z2952⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4352,(R Z7691 u116 116),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 Z1495 93),(R (R Z5270 u100 100) u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),Z5802,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3218 64),(R Z6871 u116 116),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4538 u56 56),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1736,Z5480,Z1736,Z1736⟩,⟨(R u113 Z2516 113),(R Z6148 u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3505,Z7090,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3760,Z7328,(R u12 Z146 12)⟩,⟨Z1215,(R Z4783 u72 72),Z1215,Z1215⟩,⟨(R u103 Z2007 103),(R Z5604 u56 56),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2782,Z6552,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z447 65),(R Z4026 u72 72),Z7541,(R u65 Z447 65)⟩,⟨Z1382,(R (R Z4900 u56 56) u72 72),Z1382,Z1382⟩,⟨Z2218,(R Z5712 u100 100),Z2218,Z2218⟩,⟨(R Z3021 u60 60),Z6794,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4404,Z7736,(R u80 (R u78 Z806 78) 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5297 u106 106),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2363 109),(R (R Z5848 u56 56) u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3320,Z6947,Z3320,Z3320⟩⟩,⟨⟨Z1091,(R (R Z4576 u56 56) u100 100),Z1091,Z1091⟩,⟨Z1811,Z5509,Z1811,Z1811⟩,⟨(R u113 Z2554 113),Z6244,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3564,Z7138,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R Z7161 u116 116),(R u1 Z18 1)⟩,⟨Z1108,(R Z4588 u100 100),Z1108,Z1108⟩,⟨Z1822,(R Z5517 u56 56),Z1822,Z1822⟩,⟨(R Z2574 u116 116),Z6256,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u1 Z195 1),Z3765,Z7343,(R u1 Z195 1)⟩,⟨Z1229,(R (R Z4809 u56 56) u72 72),Z1229,Z1229⟩,⟨(R u103 Z2013 103),(R (R Z5613 u56 56) u100 100),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2787,Z6573,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z491 78),(R Z4032 u72 72),Z7547,(R u78 Z491 78)⟩,⟨Z1394,(R Z5215 u106 106),Z1394,Z1394⟩,⟨Z2224,Z5719,Z2224,Z2224⟩,⟨(R u124 Z3028 124),Z6809,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4416,(R Z7742 u116 116),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,(R Z5303 u56 56),Z1553,Z1553⟩,⟨(R u45 Z2385 45),Z5856,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3335,Z6952,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z7231,Z35⟩,⟨Z1137,(R (R Z4658 u56 56) u106 106),Z1137,Z1137⟩,⟨Z1838,Z5537,Z1838,Z1838⟩,⟨(R u113 Z2616 113),Z6404,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3822,Z7363,(R u78 Z290 78)⟩,⟨(R u93 Z1286 93),(R Z4837 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2045,(R Z5643 u56 56),Z2045,Z2045⟩,⟨(R u103 Z2823 103),Z6640,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z556,Z4207,Z7635,Z556⟩,⟨(R u12 Z1416 12),Z5234,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u12 Z2246 12),Z5746,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u124 Z3094 124),Z6839,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u84 Z925 84),Z4466,Z7773,(R u84 Z925 84)⟩,⟨(R u93 Z1591 93),(R Z5439 u56 56),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2468 80),Z5992,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3394,Z7002,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R Z7259 u116 116),(R u65 Z67 65)⟩,⟨Z1160,(R Z4694 u56 56),Z1160,Z1160⟩,⟨Z1940,(R Z5566 u106 106),Z1940,Z1940⟩,⟨(R u113 Z2720 113),Z6464,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z343,Z3866,Z7492,Z343⟩,⟨Z1329,(R Z4858 u72 72),Z1329,Z1329⟩,⟨(R Z2133 u106 106),(R Z5667 u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2891 u116 116) u128 128),Z6722,(R (R Z2891 u116 116) u128 128),(R (R Z2891 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4240 u56 56),Z7662,(R u12 Z581 12)⟩,⟨(R u29 Z1476 29),Z5256,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2303 45),(R (R Z5779 u56 56) u100 100),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3170 64),(R Z6857 u116 116),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z979,Z4519,(R Z7805 u116 116),Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5463,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),Z6059,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,(R Z7062 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,Z7311,(R u65 Z115 65)⟩,⟨Z1193,Z4731,Z1193,Z1193⟩,⟨Z1966,(R Z5588 u100 100),Z1966,Z1966⟩,⟨Z2771,Z6520,Z2771,Z2771⟩⟩,⟨⟨(R Z375 u16 16),(R Z3994 u72 72),(R Z7516 u116 116),(R Z375 u16 16)⟩,⟨Z1358,(R (R (R Z4885 u56 56) u72 72) u106 106),Z1358,Z1358⟩,⟨Z2199,Z5696,Z2199,Z2199⟩,⟨(R Z2970 u60 60),Z6760,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z724,Z4368,(R Z7699 u116 116),Z724⟩,⟨(R u29 Z1502 29),(R Z5276 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5809,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3261 u128 128),Z6889,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R u84 Z1039 84) u116 116),Z4548,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5493 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2522,Z6184,Z2522,Z2522⟩,⟨Z3531,Z7110,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,Z7180,(R u65 Z22 65)⟩,⟨Z1117,Z4603,Z1117,Z1117⟩,⟨Z1826,(R Z5522 u100 100),Z1826,Z1826⟩,⟨(R u49 Z2578 49),Z6268,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3793,(R Z7347 u116 116),(R u65 Z232 65)⟩,⟨Z1236,(R (R Z4816 u72 72) u100 100),Z1236,Z1236⟩,⟨(R u103 Z2021 103),Z5619,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6588,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u12 Z515 12),(R Z4042 u72 72),Z7573,(R u12 Z515 12)⟩,⟨Z1403,Z5220,Z1403,Z1403⟩,⟨Z2232,Z5724,Z2232,Z2232⟩,⟨(R u124 Z3032 124),Z6818,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4426,(R Z7748 u116 116),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1557 29),(R Z5309 u56 56),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2398 45),(R Z5864 u56 56),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3351,Z6960,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,Z7240,(R u1 Z39 1)⟩,⟨Z1143,(R Z4667 u106 106),Z1143,Z1143⟩,⟨(R u45 Z1879 45),(R (R Z5544 u100 100) u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6420,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z296 u72 72),Z3843,Z7372,(R Z296 u72 72)⟩,⟨(R u93 Z1299 93),(R Z4843 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z5649 u56 56),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u103 Z2830 103),(R Z6664 u116 116),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4215 u100 100),Z7639,(R Z561 u76 76)⟩,⟨(R u84 Z1441 84),Z5241,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2253,(R Z5756 u100 100),Z2253,Z2253⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),Z6843,(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨Z953,Z4494,Z7778,Z953⟩,⟨(R u93 Z1595 93),Z5445,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u80 Z2476 80),Z6004,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3401,(R Z7016 u116 116),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3679,Z7267,(R u65 Z71 65)⟩,⟨Z1170,Z4703,Z1170,Z1170⟩,⟨Z1947,(R Z5571 u106 106),Z1947,Z1947⟩,⟨Z2743,Z6476,Z2743,Z2743⟩⟩,⟨⟨(R Z347 u72 72),Z3875,Z7502,(R Z347 u72 72)⟩,⟨Z1337,(R (R Z4863 u72 72) u100 100),Z1337,Z1337⟩,⟨Z2152,(R Z5673 u106 106),Z2152,Z2152⟩,⟨(R u113 Z2927 113),Z6738,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4250,(R Z7673 u116 116),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1485 93),(R Z5261 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2310 45),(R (R Z5785 u56 56) u100 100),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3205 u128 128),Z6861,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u84 Z1016 84),Z4530,(R Z7819 u116 116),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5471 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),Z6108,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3491,Z7083,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,Z7317,(R u65 Z125 65)⟩,⟨Z1198,(R Z4773 u72 72),Z1198,Z1198⟩,⟨Z1972,Z5596,Z1972,Z1972⟩,⟨Z2775,Z6536,Z2775,Z2775⟩⟩,⟨⟨Z406,(R Z4004 u72 72),Z7524,Z406⟩,⟨Z1363,(R (R Z4890 u56 56) u72 72),Z1363,Z1363⟩,⟨Z2208,Z5701,Z2208,Z2208⟩,⟨(R u124 Z2985 124),Z6769,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4378,(R Z7712 u116 116),(R Z748 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5281 u56 56),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2332 45),Z5816,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3274 64),Z6905,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4555 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1786 u39 39),Z5498,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2526 49),Z6196,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3538,Z7125,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,Z7203,(R u65 Z26 65)⟩,⟨Z1121,Z4615,Z1121,Z1121⟩,⟨Z1830,Z5527,Z1830,Z1830⟩,⟨(R u49 Z2588 49),Z6284,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z250,Z3799,Z7353,Z250⟩,⟨(R u84 Z1245 84),(R Z4824 u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u103 Z2025 103),Z5624,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2815,(R Z6605 u116 116),Z2815,Z2815⟩⟩,⟨⟨(R u12 Z521 12),(R Z4047 u72 72),(R Z7591 u116 116),(R u12 Z521 12)⟩,⟨Z1407,Z5224,Z1407,Z1407⟩,⟨Z2237,(R Z5736 u106 106),Z2237,Z2237⟩,⟨Z3038,Z6822,Z3038,Z3038⟩⟩,⟨⟨Z901,Z4446,(R Z7754 u116 116),Z901⟩,⟨(R u29 Z1567 29),Z5426,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5902,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3361,Z6979,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,Z7248,(R u1 Z43 1)⟩,⟨Z1147,Z4675,Z1147,Z1147⟩,⟨(R u109 Z1906 109),(R Z5549 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2681,Z6436,Z2681,Z2681⟩⟩,⟨⟨(R Z322 u39 39),Z3850,Z7379,(R Z322 u39 39)⟩,⟨Z1311,(R Z4848 u72 72),Z1311,Z1311⟩,⟨(R u103 Z2064 103),(R Z5656 u106 106),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2835,Z6692,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z567 12),Z4230,Z7645,(R u12 Z567 12)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5246,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u124 Z2274 124),(R (R Z5769 u100 100) u106 106),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6848,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4499 u56 56),(R Z7784 u116 116),(R Z960 u20 20)⟩,⟨(R Z1627 u16 16),Z5453,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2491 49),Z6012,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3434,Z7041,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,(R Z7280 u116 116),(R u1 Z91 1)⟩,⟨Z1177,Z4708,Z1177,Z1177⟩,⟨Z1951,Z5576,Z1951,Z1951⟩,⟨(R Z2755 u56 56),Z6496,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z359,Z3882,(R Z7506 u116 116),Z359⟩,⟨Z1348,(R (R Z4869 u72 72) u106 106),Z1348,Z1348⟩,⟨Z2158,Z5678,Z2158,Z2158⟩,⟨(R u113 Z2939 113),Z6748,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4336,Z7688,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1490 93),Z5266,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),(R (R Z5798 u56 56) u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3209,Z6867,Z3209,Z3209⟩⟩,⟨⟨(R u84 Z1021 84),Z4534,Z7844,(R u84 Z1021 84)⟩,⟨Z1729,Z5476,Z1729,Z1729⟩,⟨(R u113 Z2513 113),Z6132,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3500,Z7087,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,Z7323,(R u65 Z129 65)⟩,⟨Z1203,(R Z4779 u72 72),Z1203,Z1203⟩,⟨Z1976,(R Z5601 u106 106),Z1976,Z1976⟩,⟨Z2779,Z6541,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4010 u72 72) u100 100),(R Z7533 u116 116),(R u65 Z440 65)⟩,⟨Z1375,(R Z4896 u72 72),Z1375,Z1375⟩,⟨Z2212,(R Z5708 u100 100),Z2212,Z2212⟩,⟨Z3016,(R Z6773 u116 116),Z3016,Z3016⟩⟩,⟨⟨(R u80 Z758 80),Z4400,Z7733,(R u80 Z758 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5293 u106 106),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2357 109),(R (R Z5843 u56 56) u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 (R (R Z3290 u56 56) u60 60) 64),Z6922,(R u64 (R (R Z3290 u56 56) u60 60) 64),(R u64 (R (R Z3290 u56 56) u60 60) 64)⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4568 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1791 u39 39),(R Z5504 u56 56),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2531 49),(R Z6212 u116 116),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3545,Z7130,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3615,(R Z7209 u116 116),(R u65 Z30 65)⟩,⟨Z1131,Z4620,Z1131,Z1131⟩,⟨Z1834,(R Z5532 u100 100),Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z6356,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3813,Z7357,(R Z268 u14 14)⟩,⟨(R u29 Z1260 29),(R Z4832 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2029 103),Z5638,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2819 103),Z6616,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z550,Z4200,(R Z7612 u116 116),Z550⟩,⟨Z1411,Z5229,Z1411,Z1411⟩,⟨Z2241,Z5741,Z2241,Z2241⟩,⟨Z3051,Z6831,Z3051,Z3051⟩⟩,⟨⟨(R u84 Z921 84),(R Z4454 u56 56),Z7761,(R u84 Z921 84)⟩,⟨(R u93 Z1581 93),Z5432,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5976,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3382,Z6992,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3652,Z7254,(R u65 Z63 65)⟩,⟨Z1154,Z4687,Z1154,Z1154⟩,⟨Z1925,Z5554,Z1925,Z1925⟩,⟨(R u113 Z2708 113),Z6451,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3855,Z7390,(R Z326 u39 39)⟩,⟨Z1322,(R Z4853 u72 72),Z1322,Z1322⟩,⟨(R u45 Z2084 45),Z5661,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2882,Z6718,Z2882,Z2882⟩⟩,⟨⟨(R u12 Z574 12),Z4235,Z7653,(R u12 Z574 12)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z5251 u106 106),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2299 45),(R Z5774 u100 100),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6852,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z969 84),Z4512,Z7798,(R u84 Z969 84)⟩,⟨(R u80 Z1649 80),Z5458,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2496 49),Z6040,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3460,Z7056,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3713,Z7307,(R u1 Z101 1)⟩,⟨Z1184,(R Z4718 u56 56),Z1184,Z1184⟩,⟨Z1961,(R Z5582 u56 56),Z1961,Z1961⟩,⟨Z2764,(R Z6509 u116 116),Z2764,Z2764⟩⟩,⟨⟨Z366,Z3889,Z7510,Z366⟩,⟨Z1354,(R Z4874 u72 72),Z1354,Z1354⟩,⟨Z2162,(R Z5691 u106 106),Z2162,Z2162⟩,⟨Z2956,Z6756,Z2956,Z2956⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4354 u56 56),Z7693,(R u80 (R u78 Z710 78) 80)⟩,⟨(R u93 Z1497 93),(R Z5271 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),(R Z5803 u56 56),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,(R Z6872 u116 116),Z3237,Z3237⟩⟩,⟨⟨(R u84 Z1029 84),(R Z4539 u56 56),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1757,(R Z5488 u106 106),Z1757,Z1757⟩,⟨(R u113 Z2517 113),Z6156,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3506,Z7091,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3761,Z7332,(R u12 Z159 12)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z4802 u72 72),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u103 Z2008 103),Z5606,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2783,Z6556,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z452 65),(R Z4027 u72 72),Z7542,(R u65 Z452 65)⟩,⟨Z1383,(R Z4903 u72 72),Z1383,Z1383⟩,⟨Z2219,(R (R Z5713 u56 56) u100 100),Z2219,Z2219⟩,⟨(R Z3022 u60 60),Z6797,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4406 u56 56),Z7737,(R u80 (R u78 Z807 78) 80)⟩,⟨(R u93 Z1533 93),Z5298,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z5849 u56 56) u106 106),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3325,Z6948,Z3325,Z3325⟩⟩,⟨⟨Z1095,(R Z4582 u100 100),Z1095,Z1095⟩,⟨(R Z1815 u100 100),Z5510,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2555 113),Z6248,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3566,(R Z7139 u116 116),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3574,Z7165,(R u65 Z19 65)⟩,⟨Z1111,(R Z4595 u106 106),Z1111,Z1111⟩,⟨Z1823,Z5519,Z1823,Z1823⟩,⟨Z2575,Z6260,Z2575,Z2575⟩⟩,⟨⟨Z218,Z3767,Z7344,Z218⟩,⟨Z1231,(R Z4811 u72 72),Z1231,Z1231⟩,⟨(R u103 Z2015 103),(R Z5615 u100 100),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2802,Z6576,Z2802,Z2802⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4034 u56 56) u72 72),(R Z7555 u116 116),(R u78 Z502 78)⟩,⟨Z1396,Z5216,Z1396,Z1396⟩,⟨Z2225,Z5720,Z2225,Z2225⟩,⟨(R u124 Z3029 124),Z6810,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4419,Z7743,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1554 29),Z5305,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2386 45),(R Z5858 u56 56),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3337,(R Z6953 u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,Z7233,(R u1 Z36 1)⟩,⟨Z1139,(R (R Z4659 u56 56) u106 106),Z1139,Z1139⟩,⟨Z1840,(R Z5538 u56 56),Z1840,Z1840⟩,⟨(R u113 Z2617 113),Z6408,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3823,(R Z7364 u116 116),(R u78 Z291 78)⟩,⟨(R u93 Z1287 93),(R Z4838 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2048,Z5645,Z2048,Z2048⟩,⟨(R u103 Z2827 103),Z6648,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z557,Z4210,Z7636,Z557⟩,⟨(R u12 Z1419 12),Z5236,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2247,(R Z5748 u56 56),Z2247,Z2247⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),Z6840,(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨Z927,Z4470,Z7774,Z927⟩,⟨(R u93 Z1592 93),Z5441,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2470 80),Z5996,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3395,(R Z7003 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3674,Z7262,(R u65 Z68 65)⟩,⟨Z1166,(R Z4695 u56 56),Z1166,Z1166⟩,⟨Z1943,(R Z5567 u106 106),Z1943,Z1943⟩,⟨Z2731,Z6468,Z2731,Z2731⟩⟩,⟨⟨(R u103 Z344 103),Z3868,Z7493,(R u103 Z344 103)⟩,⟨Z1330,(R (R Z4859 u72 72) u100 100),Z1330,Z1330⟩,⟨Z2144,(R (R Z5668 u56 56) u100 100),Z2144,Z2144⟩,⟨(R (R Z2892 u116 116) u128 128),Z6723,(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z585 12),Z4246,Z7665,(R u12 Z585 12)⟩,⟨(R u29 Z1477 29),Z5257,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2304 45),(R Z5781 u100 100),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3171 64),Z6858,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z980,Z4520,(R Z7806 u116 116),Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5467 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z6060,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,Z7064,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,Z7312,(R u65 Z116 65)⟩,⟨Z1195,Z4732,Z1195,Z1195⟩,⟨Z1967,Z5589,Z1967,Z1967⟩,⟨Z2772,Z6521,Z2772,Z2772⟩⟩,⟨⟨(R Z377 u16 16),(R Z3998 u72 72),Z7520,(R Z377 u16 16)⟩,⟨Z1359,(R (R Z4887 u72 72) u106 106),Z1359,Z1359⟩,⟨Z2205,Z5697,Z2205,Z2205⟩,⟨(R u124 Z2973 124),Z6762,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4370,Z7703,(R Z745 u16 16)⟩,⟨(R u29 Z1504 29),(R Z5278 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,Z5810,Z2329,Z2329⟩,⟨Z3263,Z6893,Z3263,Z3263⟩⟩,⟨⟨(R (R u84 Z1040 84) u116 116),Z4550,(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R Z1763 u106 106),Z5494,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2523 49),Z6188,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3533,Z7111,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,Z7181,(R u65 Z23 65)⟩,⟨Z1118,Z4604,Z1118,Z1118⟩,⟨Z1827,Z5523,Z1827,Z1827⟩,⟨(R u49 Z2579 49),(R Z6272 u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3794,Z7348,(R u65 Z233 65)⟩,⟨(R u84 Z1238 84),(R Z4820 u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2022 103),Z5620,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2811 u39 39) u56 56),Z6592,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4043 u72 72),Z7588,(R u12 Z516 12)⟩,⟨Z1404,Z5221,Z1404,Z1404⟩,⟨Z2233,(R Z5732 u106 106),Z2233,Z2233⟩,⟨(R u124 Z3033 124),Z6819,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4434,Z7749,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),Z5312,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),(R Z5865 u56 56),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3352,Z6971,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,Z7241,(R u1 Z40 1)⟩,⟨Z1144,(R Z4670 u106 106),Z1144,Z1144⟩,⟨(R u45 Z1880 45),(R Z5545 u100 100),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6424,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z300,Z3845,Z7373,Z300⟩,⟨Z1304,(R Z4844 u72 72),Z1304,Z1304⟩,⟨(R Z2056 u56 56),Z5652,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2831,(R Z6668 u116 116),Z2831,Z2831⟩⟩,⟨⟨(R Z562 u76 76),Z4219,Z7641,(R Z562 u76 76)⟩,⟨(R u124 Z1443 124),Z5242,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u12 Z2255 12),(R (R Z5757 u56 56) u100 100),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),Z6844,(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨(R Z957 u20 20),Z4495,Z7780,(R Z957 u20 20)⟩,⟨Z1604,Z5448,Z1604,Z1604⟩,⟨(R u80 Z2479 80),(R Z6005 u116 116),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3403,Z7017,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z88,Z3689,(R Z7272 u116 116),Z88⟩,⟨Z1172,Z4704,Z1172,Z1172⟩,⟨Z1948,Z5572,Z1948,Z1948⟩,⟨Z2751,Z6484,Z2751,Z2751⟩⟩,⟨⟨Z354,Z3876,Z7503,Z354⟩,⟨Z1342,(R (R (R Z4864 u56 56) u72 72) u100 100),Z1342,Z1342⟩,⟨Z2153,Z5674,Z2153,Z2153⟩,⟨(R u113 Z2928 113),Z6740,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4251,(R Z7676 u116 116),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1486 93),Z5262,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2312 45),(R Z5788 u100 100),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3206 u128 128),(R Z6863 u116 116),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u84 Z1017 84),Z4531,(R Z7821 u116 116),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5472 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),Z6120,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3493,Z7084,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,Z7318,(R u65 Z126 65)⟩,⟨Z1199,(R (R Z4774 u72 72) u100 100),Z1199,Z1199⟩,⟨Z1973,Z5597,Z1973,Z1973⟩,⟨Z2776,Z6537,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z408 1),(R Z4006 u72 72),(R Z7525 u116 116),(R u1 Z408 1)⟩,⟨Z1368,(R Z4892 u72 72),Z1368,Z1368⟩,⟨Z2209,(R Z5703 u56 56),Z2209,Z2209⟩,⟨(R u124 Z2987 124),Z6770,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4394 u106 106),Z7716,(R u80 Z755 80)⟩,⟨(R Z1526 u14 14),Z5283,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u45 Z2334 45),(R (R Z5839 u56 56) u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3280 64),Z6910,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4563 u100 100) u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1787 u39 39),(R Z5499 u56 56),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2527 49),Z6200,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3539,Z7126,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3602,Z7205,(R u65 Z27 65)⟩,⟨Z1124,Z4616,Z1124,Z1124⟩,⟨Z1831,(R Z5528 u56 56),Z1831,Z1831⟩,⟨(R u49 Z2589 49),Z6288,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z251,Z3800,Z7354,Z251⟩,⟨(R Z1251 u72 72),(R Z4825 u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 Z2026 103),(R Z5633 u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2816 103),(R Z6607 u116 116),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4048 u72 72),Z7597,(R u12 Z522 12)⟩,⟨Z1408,(R Z5225 u100 100),Z1408,Z1408⟩,⟨Z2238,(R Z5737 u106 106),Z2238,Z2238⟩,⟨Z3042,(R Z6823 u116 116),Z3042,Z3042⟩⟩,⟨⟨(R Z906 u20 20),Z4450,(R Z7755 u116 116),(R Z906 u20 20)⟩,⟨(R u29 Z1568 29),(R Z5427 u56 56),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2420 109),Z5960,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3368,Z6982,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,Z7249,(R u1 Z44 1)⟩,⟨Z1148,(R Z4678 u56 56),Z1148,Z1148⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5550 u100 100),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2682 49),Z6440,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3852,(R Z7383 u116 116),(R Z323 u39 39)⟩,⟨Z1315,(R (R Z4849 u72 72) u100 100),Z1315,Z1315⟩,⟨Z2070,Z5657,Z2070,Z2070⟩,⟨Z2869,Z6713,Z2869,Z2869⟩⟩,⟨⟨(R u12 Z568 12),Z4231,(R Z7646 u116 116),(R u12 Z568 12)⟩,⟨(R u84 Z1450 84),Z5247,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z5770 u56 56) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6849,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z962,Z4506,(R Z7785 u116 116),Z962⟩,⟨(R u80 Z1638 80),(R Z5454 u100 100),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2492 49),Z6016,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3436,Z7050,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,(R Z7281 u116 116),(R u1 Z92 1)⟩,⟨Z1178,(R Z4714 u56 56),Z1178,Z1178⟩,⟨Z1953,(R Z5577 u56 56),Z1953,Z1953⟩,⟨(R Z2757 u56 56),Z6500,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z360,Z3883,Z7507,Z360⟩,⟨Z1349,(R Z4870 u72 72),Z1349,Z1349⟩,⟨Z2159,Z5679,Z2159,Z2159⟩,⟨Z2942,Z6753,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4350,Z7689,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1492 93),Z5267,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),(R Z5800 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,(R Z6869 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u84 Z1023 84),Z4535,Z7846,(R u84 Z1023 84)⟩,⟨Z1733,(R Z5477 u56 56),Z1733,Z1733⟩,⟨(R u113 Z2514 113),Z6136,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3501,Z7088,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,Z7324,(R u65 Z130 65)⟩,⟨Z1204,(R (R Z4780 u56 56) u72 72),Z1204,Z1204⟩,⟨(R u103 Z2004 103),Z5602,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2780,Z6544,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z441 65),(R Z4014 u72 72),Z7539,(R u65 Z441 65)⟩,⟨Z1380,(R Z4897 u72 72),Z1380,Z1380⟩,⟨Z2214,(R (R Z5710 u100 100) u106 106),Z2214,Z2214⟩,⟨Z3018,Z6775,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z760 80),Z4402,Z7734,(R u80 Z760 80)⟩,⟨(R u93 Z1530 93),(R (R Z5294 u56 56) u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),(R Z5845 u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3318,Z6925,Z3318,Z3318⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4574 u56 56) u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1808 103),(R Z5505 u56 56),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2532 49),Z6216,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3547,(R Z7131 u116 116),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,(R Z7221 u116 116),(R u65 Z31 65)⟩,⟨Z1133,(R Z4651 u106 106),Z1133,Z1133⟩,⟨Z1835,Z5533,Z1835,Z1835⟩,⟨(R u113 Z2613 113),Z6372,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3816,Z7358,(R Z269 u14 14)⟩,⟨(R u29 Z1261 29),(R Z4833 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2030,(R Z5639 u56 56),Z2030,Z2030⟩,⟨Z2820,Z6624,Z2820,Z2820⟩⟩,⟨⟨Z551,Z4202,Z7625,Z551⟩,⟨Z1412,Z5230,Z1412,Z1412⟩,⟨Z2242,Z5742,Z2242,Z2242⟩,⟨(R u124 Z3081 124),Z6832,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u84 Z922 84),(R Z4455 u56 56),Z7769,(R u84 Z922 84)⟩,⟨(R u93 Z1582 93),Z5434,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2424 109),Z5980,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3385,Z6994,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3654,Z7255,(R u65 Z64 65)⟩,⟨Z1155,Z4688,Z1155,Z1155⟩,⟨Z1930,(R Z5555 u56 56),Z1930,Z1930⟩,⟨(R u113 Z2713 113),Z6452,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z340,Z3856,Z7489,Z340⟩,⟨Z1323,(R Z4854 u72 72),Z1323,Z1323⟩,⟨(R u109 Z2121 109),Z5662,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2887 u116 116) u128 128),Z6719,(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z575 12),Z4236,(R Z7654 u116 116),(R u12 Z575 12)⟩,⟨(R u29 Z1469 29),Z5252,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2300 45),(R (R Z5775 u56 56) u100 100),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6853,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z970 84),(R Z4515 u100 100),Z7801,(R u84 Z970 84)⟩,⟨(R Z1654 u128 128),Z5459,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2499 49),Z6052,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3462,Z7057,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3715,Z7308,(R u1 Z102 1)⟩,⟨Z1186,(R Z4719 u56 56),Z1186,Z1186⟩,⟨Z1962,(R Z5583 u56 56),Z1962,Z1962⟩,⟨Z2768,(R Z6512 u116 116),Z2768,Z2768⟩⟩,⟨⟨Z369,Z3890,Z7512,Z369⟩,⟨Z1355,(R Z4875 u72 72),Z1355,Z1355⟩,⟨Z2189,(R Z5692 u106 106),Z2189,Z2189⟩,⟨Z2963,Z6757,Z2963,Z2963⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4362,Z7695,(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5272 u100 100),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2322 109),Z5805,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3258 u128 128),Z6875,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u84 Z1032 84),(R Z4540 u56 56),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5489 u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2518 113),Z6160,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3527,Z7092,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3762,Z7335,(R Z164 u20 20)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z4806 u72 72) u106 106),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u103 Z2009 103),Z5607,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2784,Z6560,Z2784,Z2784⟩⟩,⟨⟨(R Z455 u77 77),(R Z4028 u72 72),Z7543,(R Z455 u77 77)⟩,⟨Z1384,Z5208,Z1384,Z1384⟩,⟨Z2220,(R Z5715 u100 100),Z2220,Z2220⟩,⟨(R Z3023 u60 60),Z6798,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4407 u56 56),Z7738,(R u80 (R u78 Z819 78) 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5299 u56 56),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5852 u106 106),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3326,Z6949,Z3326,Z3326⟩⟩,⟨⟨Z1102,(R Z4583 u100 100),Z1102,Z1102⟩,⟨Z1819,Z5512,Z1819,Z1819⟩,⟨(R u113 Z2556 113),Z6249,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3568,Z7145,Z3568,Z3568⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37674 ok37674)
