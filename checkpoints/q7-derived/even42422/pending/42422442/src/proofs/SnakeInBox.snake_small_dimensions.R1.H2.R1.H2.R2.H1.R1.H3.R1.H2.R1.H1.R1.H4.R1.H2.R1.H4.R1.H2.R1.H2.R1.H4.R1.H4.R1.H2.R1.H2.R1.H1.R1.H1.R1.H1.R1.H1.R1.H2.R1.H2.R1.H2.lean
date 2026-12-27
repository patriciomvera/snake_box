import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s36809 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 8781623065464292442182) (lf 57349)) (node (lf 253979) (lf 109962706092076) (lf 253979) (lf 253979)) (node (lf 1581121) (lf 1130511268676403222) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 118756651761676) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205143287027277830) (lf 3219847) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1417261) (lf 8855446056262632734764) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 972868789379727398) (lf 15638143177) (lf 15638143177)) (node (lf 132507192058031) (lf 9932505108) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 711647915559436422) (lf 7822230214356251344912) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64325255864357) (lf 131956428636256) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 1130537660177088582) (lf 65426915254295) (lf 65426915254295)) (node (lf 1112522164304265398) (lf 108862791794726) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 30238650343447) (lf 131951865233436) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719541) (lf 1130534357749841932) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 107761266884616) (lf 2056415) (lf 2056415)) (node (lf 3326231) (lf 8707755005684329529380) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 9445804950002544263272) (lf 4630585349)) (node (lf 990895282651873428) (lf 123157382692916) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 6778691653) (lf 16845684774) (lf 6778691653) (lf 6778691653)) (node (lf 16577781927) (lf 972854491231944716) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 5829855753602429288464) (lf 2885804043) (lf 2885804043)) (node (lf 1062952877763674252) (lf 8855401021365870575662) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16175079625) (lf 108862053597232) (lf 16175079625) (lf 16175079625)) (node (lf 70926084186161) (lf 882786895388868628) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 9731940489) (lf 6420169582758764707864) (lf 9731940489) (lf 9731940489)) (node (lf 134702859460773) (lf 747682759421771784) (lf 134702859460773) (lf 134702859460773)) (node (lf 118211661586583) (lf 1130537662458789992) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056865) (lf 17180917808) (lf 1056865) (lf 1056865))) (node (node (lf 100615985504407) (lf 8855301932278463594524) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548459) (lf 828747553117241358) (lf 1548459) (lf 1548459)) (node (lf 193522637217880) (lf 1044909887320358920) (lf 193522637217880) (lf 193522637217880)) (node (lf 3227941) (lf 1044942872669356080) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13221798021) (lf 13221798021)) (node (lf 1315106069726666756) (lf 117661166649416) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 117661167575174) (lf 16846274670) (lf 117661167575174) (lf 117661167575174)) (node (lf 131957033566408) (lf 91268994875406) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 86321394720907) (lf 8855139796094808195088) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 7822284278442500816950) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 1130512370469748792) (lf 14430134419) (lf 14430134419)) (node (lf 7852679251) (lf 129752439291926) (lf 7852679251) (lf 7852679251))) (node (node (lf 29139004465171) (lf 6641611576436974796824) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638307581975) (lf 1130534357481406472) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106505241) (lf 1153059509825962102) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 140750642741316) (lf 3187075) (lf 3187075))) (node (node (lf 7896026205551422750854) (lf 1294366) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575917) (lf 10403086356) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 8707754990291166740488) (lf 1892581) (lf 1892581)) (node (lf 3178801) (lf 1071984262045827120) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 13355786375) (lf 13355786375)) (node (lf 100617059360903) (lf 95669054717996) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490512069) (lf 972867689868099620) (lf 13490512069) (lf 13490512069)) (node (lf 132507057873069) (lf 972855590743572494) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3154255887) (lf 117657408552976) (lf 3154255887) (lf 3154255887)) (node (lf 11216124826914795126800) (lf 8855401031261475225664) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510599237781) (lf 1071964473856475204) (lf 121510599237781) (lf 121510599237781)) (node (lf 134706416484532) (lf 8560262110191096102934) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 99516071190661) (lf 123155503644696) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802505322647) (lf 1130494775330652172) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622493337) (lf 81372987424776) (lf 123709622493337) (lf 123709622493337)) (node (lf 3227913) (lf 135255500439656) (lf 3227913) (lf 3227913))) (node (node (lf 119307280507029) (lf 7379517371482252951582) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362592311) (lf 1044920335634071572) (lf 4362592311) (lf 4362592311)) (node (lf 7852564517) (lf 7305550241306580729868) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 7969885260326791331908) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1161938600137375748) (lf 3457357) (lf 8781695123058330501190) (lf 1161938600137375748)) (node (lf 1302683) (lf 100067235512366) (lf 1302683) (lf 1302683)) (node (lf 11806492703664705601592) (lf 1044920335768289302) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449927719) (lf 135249326424076) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370119) (lf 3441021) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055082509) (lf 7896017207143898185774) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262138234951729288) (lf 1130533259983028262) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131957436268718) (lf 118757188632596) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 783713206178758790) (lf 8855256889685120040976) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 698134917183275016) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 1044953871208480856) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 134151559610406) (lf 2056427) (lf 2056427))) (node (node (lf 47830836371475) (lf 7895981168451274506268) (lf 47830836371475) (lf 47830836371475)) (node (lf 864792845495992472) (lf 1130538755796418572) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728667) (lf 129751499767816) (lf 1728667) (lf 1728667)) (node (lf 3391773) (lf 972868784883105830) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3178841) (lf 2483200005) (lf 2483200005)) (node (lf 1288046537603203086) (lf 109963377180726) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 125908377182341) (lf 16845832248) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282160193960349040712) (lf 7969876222341210996748) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624254603) (lf 6715299469142098378768) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349415) (lf 131953073193006) (lf 26941189349415) (lf 26941189349415)) (node (lf 16107962568) (lf 127553751547952) (lf 16107962568) (lf 16107962568)) (node (lf 132507192107241) (lf 7305739396888977145876) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570207763) (lf 85772107743256) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759972) (lf 137997836484616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 1130534364192292972) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8657838145) (lf 127555697705016) (lf 8657838145) (lf 8657838145))) (node (node (lf 118209782161559) (lf 8265105201110486532124) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564843) (lf 1130512367651176462) (lf 1564843) (lf 1564843)) (node (lf 193522637217880) (lf 1107960283043069960) (lf 193522637217880) (lf 193522637217880)) (node (lf 3162407) (lf 1107993268392067120) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543577607) (lf 3490145) (lf 1543577607) (lf 1543577607)) (node (lf 125905692565637) (lf 131955623329876) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 16510050422) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 108861181181966) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743109) (lf 6641539514444890226704) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959233624260750) (lf 7896107283534492270646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158341) (lf 1071957876786708536) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 7305649325995941199894) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 95667712540696) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 1130538755527983112) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287234073) (lf 630578717843881992) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293443) (lf 134153707094086) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346069) (lf 7895981169550786134046) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094074909) (lf 747682760227078164) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 8707836055084459556872) (lf 1990887) (lf 1990887)) (node (lf 3195187) (lf 1153051255569743920) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (node (lf 126456052433063) (lf 98967589650476) (lf 126456052433063) (lf 126456052433063)) (node (lf 14564270279) (lf 1130533259848810532) (lf 14564270279) (lf 14564270279)) (node (lf 1080994218402152620) (lf 7969876223440722624526) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 25840603750407) (lf 7084324422609508073488) (lf 25840603750407) (lf 25840603750407)) (node (lf 3691405331) (lf 131954281152576) (lf 3691405331) (lf 3691405331)) (node (lf 134705007206597) (lf 1107993270875504708) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 11006246948) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 6420178592157042720796) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 882790748511567884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905638552) (lf 8559955857719852957704) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3457291) (lf 135255903092846) (lf 3457291) (lf 3457291))) (node (node (lf 101715094446217) (lf 8855301933377975222302) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228309039) (lf 1130534358286712852) (lf 4228309039) (lf 4228309039)) (node (lf 15638241477) (lf 9002650696090946486284) (lf 15638241477) (lf 15638241477)) (node (lf 3522881) (lf 9445624786226239815748) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 8781713137456840015942) (lf 1138823)) (node (lf 10478020865789331144716) (lf 123156980039726) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115624304824) (lf 1130534358420930582) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040927463) (lf 7969732107153134878732) (lf 16040927463) (lf 16040927463))) (node (node (lf 684626317392527492) (lf 3359103) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90673421238059478307651620) (lf 100067235512366) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 22281027652) (lf 1130537658029604902) (lf 22281027652) (lf 22281027652)) (node (lf 62129856946281) (lf 135249863294996) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 26939175854089) (lf 105562780467216) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322573477) (lf 698139315229851656) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415315) (lf 1130534362850115672) (lf 135804250415315) (lf 135804250415315)) (node (lf 208914994790460) (lf 13153894448) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 84023517546408279848181778) (lf 6715398554930970476572) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 105565532897432) (lf 1130485979371716622) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101305045) (lf 140746616209416) (lf 15101305045) (lf 15101305045)) (node (lf 3359007) (lf 8781541983078813581350) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3342681) (lf 10000343173) (lf 10000343173)) (node (lf 105014031999119) (lf 1490998) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026937276696404100) (lf 16845946950) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1621357445551800392) (lf 8707754992490189996044) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1155085) (lf 5829873768000938803216) (lf 1155085) (lf 1155085)) (node (lf 25841409253391) (lf 8855301945472603127860) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 138004682096688) (lf 1728595) (lf 1728595)) (node (lf 17248952559) (lf 9445705824631253565460) (lf 17248952559) (lf 17248952559))) (node (node (lf 12013707411) (lf 105563317338136) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 1130511267736879112) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 1130537662861443182) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926084087873) (lf 140749837434936) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 100615985488007) (lf 131951865233436) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466523) (lf 1130531059349127182) (lf 1466523) (lf 1466523)) (node (lf 15101305049) (lf 7969876220142187741192) (lf 15101305049) (lf 15101305049)) (node (lf 3309863) (lf 1062958370958917680) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3195235) (lf 2617368583) (lf 2617368583)) (node (lf 125355869642884) (lf 1835104) (lf 125355869642884) (lf 125355869642884)) (node (lf 57730333745223) (lf 747687708499165220) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 130851414065166) (lf 1941613) (lf 1941613))) (node (node (lf 702640716170477700) (lf 86871082516496) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622097) (lf 123157516910646) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327403610133) (lf 1153059505665212472) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 972859988790083606) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190675) (lf 100065759117336) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015777091735) (lf 1130484879725854732) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691792317210304249880) (lf 8559919828922833928200) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3416479) (lf 129756868477016) (lf 3416479) (lf 3416479))) (node (node (lf 31337759285257) (lf 7084333437505344225310) (lf 31337759285257) (lf 31337759285257)) (node (lf 499741) (lf 828747553519894548) (lf 499741) (lf 499741)) (node (lf 7315726437) (lf 8781695088973470040072) (lf 7315726437) (lf 7315726437)) (node (lf 3178809) (lf 8560181064089500958776) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1122313) (lf 3277173) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 7822284272944942678060) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 1153059504323035172) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 8560262105793049591822) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365067) (lf 94567664025616) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308936883) (lf 117661166649416) (lf 16308936883) (lf 16308936883)) (node (lf 8117540287063797563540) (lf 972886381565771846) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986798647) (lf 127554355527716) (lf 7986798647) (lf 7986798647))) (node (node (lf 7822122132367603810436) (lf 94568469331996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515577) (lf 972862741059141644) (lf 1515577) (lf 1515577)) (node (lf 23220338714) (lf 6124994647185017716744) (lf 23220338714) (lf 23220338714)) (node (lf 3244303) (lf 140753998184566) (lf 3244303) (lf 3244303))) (node (node (lf 828746454143238280) (lf 116558836432926) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516143) (lf 16845553686) (lf 516143) (lf 516143)) (node (lf 15906676901) (lf 82472767504396) (lf 15906676901) (lf 15906676901)) (node (lf 3260741) (lf 8707908145663846449220) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1089541) (lf 3293523) (lf 9076843038133824847960) (lf 1089541)) (node (lf 103914386137229) (lf 105565196386356) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441922744) (lf 1153059503383511062) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577847527) (lf 7969741114352389636108) (lf 16577847527) (lf 16577847527))) (node (node (lf 900803498022609030) (lf 3473791) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130303739076749) (lf 105564793733166) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449665551) (lf 101165472088112) (lf 7449665551) (lf 7449665551)) (node (lf 62129856913457) (lf 7969732111551181389844) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1225005488064806920) (lf 123154966773776) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 101716973625493) (lf 10402988040) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 1153059507812696152) (lf 135804250415303) (lf 135804250415303)) (node (lf 210015311740990) (lf 15838576688) (lf 210015311740990) (lf 210015311740990))) (node (node (lf 87421443301523) (lf 8264961085922410414108) (lf 87421443301523) (lf 87421443301523)) (node (lf 516123) (lf 747682759824424974) (lf 516123) (lf 516123)) (node (lf 15101321431) (lf 828737101985349640) (lf 15101321431) (lf 15101321431)) (node (lf 3490079) (lf 972878680487821360) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3473755) (lf 11074117765) (lf 11074117765)) (node (lf 999903581552459918) (lf 123158187999296) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12027736550504451858438) (lf 16846225512) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 131957033582820) (lf 8707836057283482812428) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 3020038157) (lf 6641530507245635469328) (lf 3020038157) (lf 3020038157)) (node (lf 91277957943850287122169870) (lf 8855401024664405458996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430150867) (lf 140754333728816) (lf 14430150867) (lf 14430150867)) (node (lf 17248952553) (lf 107762206408726) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161436819) (lf 6420241640352802766872) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508519) (lf 1130522262853320712) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106603593) (lf 1153059509289091182) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248813248) (lf 129755526299716) (lf 17248813248) (lf 17248813248))) (node (node (lf 7895918115861830975622) (lf 100066161770526) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056347) (lf 1107970730014720014) (lf 2056347) (lf 2056347)) (node (lf 1153045214564942040) (lf 9076680864566774104072) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457325) (lf 1062968266563715120) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 4765048839) (lf 4765048839)) (node (lf 1324087980348203014) (lf 7084333445201925619756) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 48933166948361) (lf 1130504672546062372) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584194605) (lf 7969741115451901263886) (lf 7584194605) (lf 7584194605))) (node (node (lf 774704907479523460) (lf 100065222246416) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 62126769446957) (lf 8265096213702441074752) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530437) (lf 1130522266879852612) (lf 119311307530437) (lf 119311307530437)) (node (lf 134706483601589) (lf 9076626829067826954262) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136283283) (lf 105563317338136) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669463) (lf 16845471756) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509769) (lf 7305550239107557474312) (lf 123709622509769) (lf 123709622509769)) (node (lf 3547567) (lf 140751984918616) (lf 3547567) (lf 3547567))) (node (node (lf 10330573028832560988180) (lf 95668115193886) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12685058221) (lf 891797948303196180) (lf 12685058221) (lf 12685058221)) (node (lf 7852630117) (lf 9003074032256896827400) (lf 7852630117) (lf 7852630117)) (node (lf 3391803) (lf 9445705844422462865464) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15772000427) (lf 8855337969871575646252) (lf 15772000427) (lf 15772000427)) (node (lf 13490495625) (lf 882796796832153638) (lf 13490495625) (lf 13490495625)) (node (lf 909419) (lf 82473304375316) (lf 909419) (lf 909419))) (node (node (lf 96217938927759) (lf 7822203192758487072784) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 123159530176596) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 1130533262130511942) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805189939383) (lf 140748495257636) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7822230220957885309060) (lf 109961632350236) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953542169) (lf 1062926485121359884) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056413) (lf 7969669054559328321544) (lf 2056413) (lf 2056413)) (node (lf 3522835) (lf 7305739405685070168100) (lf 3522835) (lf 3522835))) (node (node (lf 972878684850667656) (lf 95669054717996) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575583) (lf 85222217875478) (lf 12953575583) (lf 12953575583)) (node (lf 9003074085041038983332) (lf 9395634188) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211591) (lf 9003074065242245660740) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3408201) (lf 9002983994349209714758) (lf 155653)) (node (lf 221203) (lf 131952938975276) (lf 221203) (lf 221203)) (node (lf 70922862534705) (lf 891797948437413910) (lf 70922862534705) (lf 70922862534705)) (node (lf 7047274535) (lf 127552744914956) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205143287027277828) (lf 3375485) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 26941055131685) (lf 123156845821996) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564270217) (lf 1130522264866586662) (lf 14564270217) (lf 14564270217)) (node (lf 131957436268774) (lf 101165002326036) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 783705509597364358) (lf 98965710602256) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64325255864341) (lf 137998641618964) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003847) (lf 1107994370387132486) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805122822326) (lf 118758396592166) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 47830836387863) (lf 1277980) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107974297) (lf 1098963530625744908) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826971) (lf 108860778528776) (lf 1826971) (lf 1826971)) (node (lf 3375385) (lf 9002902910864219226148) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 9445804952201567518828) (lf 1409392645)) (node (lf 990895282651873420) (lf 131953475846196) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5704818693) (lf 1269808) (lf 5704818693) (lf 5704818693)) (node (lf 15503777959) (lf 1044912086343614476) (lf 15503777959) (lf 15503777959))) (node (node (lf 9813857012692421804043) (lf 83572547584016) (lf 9813857012692421804043) (lf 9813857012692421804043)) (node (lf 8707709974640019669132) (lf 117659421818926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101141137) (lf 138001997414448) (lf 15101141137) (lf 15101141137)) (node (lf 70926084153393) (lf 972858889278455828) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 79724123619464) (lf 7895909108658213191704) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702859460757) (lf 1130494775062216712) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116164759) (lf 1108013062084804712) (lf 135804116164759) (lf 135804116164759)) (node (lf 1056833) (lf 107764488110136) (lf 1056833) (lf 1056833))) (node (node (lf 118208171548823) (lf 105563585773596) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548443) (lf 882790748645785614) (lf 1548443) (lf 1548443)) (node (lf 23623114840) (lf 1062924286098276360) (lf 23623114840) (lf 23623114840)) (node (lf 3260709) (lf 1062957271447273520) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1315106070263537668) (lf 131954818023496) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 126457260597382) (lf 16375832692) (lf 126457260597382) (lf 126457260597382)) (node (lf 7449976939) (lf 9529851918) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743115) (lf 85771570872336) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071952929991475342) (lf 7896071254737473241142) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1089988771796639890) (lf 1130522266074546232) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7986896979) (lf 134150485868566) (lf 7986896979) (lf 7986896979))) (node (node (lf 29139004497941) (lf 6715398552731947221016) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633159703) (lf 1098963530357309448) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332425) (lf 5239505895649074839560) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 118760544075846) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 6641602572536254922782) (lf 1253401) (lf 1253401)) (node (lf 4362575901) (lf 16845537300) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 9076689871766028861448) (lf 1925349) (lf 1925349)) (node (lf 3211569) (lf 1108013059601662000) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 127005875364007) (lf 7822230229749414133804) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502125765) (lf 1130522264732368932) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057823917) (lf 1044913185855242254) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 25840603750411) (lf 1179664) (lf 25840603750411) (lf 25840603750411)) (node (lf 11216124835161333661712) (lf 117660629778496) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 134704738771141) (lf 1130534361507938372) (lf 134704738771141) (lf 134704738771141)) (node (lf 1103514964915290292) (lf 9445705825730765193238) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108257235077) (lf 131951596797976) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968320663) (lf 85221546786828) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622395033) (lf 666607514862911496) (lf 123709622395033) (lf 123709622395033)) (node (lf 3260681) (lf 140753058660456) (lf 3260681) (lf 3260681))) (node (node (lf 101715094462601) (lf 8855256897381701435422) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592303) (lf 1130531059751780372) (lf 4362592303) (lf 4362592303)) (node (lf 6778560549) (lf 7969633027961332547596) (lf 6778560549) (lf 6778560549)) (node (lf 3375425) (lf 8560181070686570725444) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 9003056051943247773766) (lf 1106053)) (node (lf 1269907) (lf 105564793733166) (lf 1269907) (lf 1269907)) (node (lf 11806492703664705601584) (lf 1130531059885998102) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7986798663) (lf 140746884644876) (lf 7986798663) (lf 7986798663))) (node (node (lf 84122371432581) (lf 3473789) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416805) (lf 98967723868206) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772246155) (lf 1071947981182058534) (lf 15772246155) (lf 15772246155)) (node (lf 131957436235950) (lf 127553281785876) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1187857) (lf 100065222246416) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 1130480481410842632) (lf 101716973740197) (lf 101716973740197)) (node (lf 12617969311018801217558) (lf 1130531064315183192) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 8658002029) (lf 135251071254566) (lf 8658002029) (lf 8658002029))) (node (node (lf 47832446984211) (lf 8855211860285916020764) (lf 47832446984211) (lf 47832446984211)) (node (lf 105565532897460) (lf 1153059502712422412) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056395) (lf 130851011411976) (lf 2056395) (lf 2056395)) (node (lf 3473693) (lf 1153012772662280230) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3211609) (lf 4630683653) (lf 4630683653)) (node (lf 1288063580369010710) (lf 117659958689846) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 125358554284229) (lf 13154607172) (lf 125358554284229) (lf 125358554284229)) (node (lf 1621357445551800420) (lf 8560172032700990390284) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11476787339) (lf 7084234350616960499728) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 8264961099116549947444) (lf 26941189316623) (lf 26941189316623)) (node (lf 15034024080) (lf 138004279394352) (lf 15034024080) (lf 15034024080)) (node (lf 141303419363565) (lf 7969822183543728963604) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5570224147) (lf 86871619387416) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424759956) (lf 828747552714588168) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 1130537662727225452) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8657969249) (lf 129754720993336) (lf 8657969249) (lf 8657969249))) (node (node (lf 100615985488019) (lf 8855401011470265925660) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564827) (lf 972862741193359374) (lf 1564827) (lf 1564827)) (node (lf 15101321433) (lf 7969822176946659196936) (lf 15101321433) (lf 15101321433)) (node (lf 3211559) (lf 1153029265336860720) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 125906229436549) (lf 1736788) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 16846340214) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943819) (lf 118756785979406) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293082253) (lf 6715326490739862650896) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416622125) (lf 109963377180726) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135158293) (lf 1130534360702631992) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 7305658333195195957270) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980732527781374738436) (lf 98966247473176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107957911) (lf 1153059502443986952) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691792317210438565912) (lf 7231754255613330292744) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3318163) (lf 135253218738246) (lf 3318163) (lf 3318163))) (node (node (lf 31337759301641) (lf 8855211861385427648542) (lf 31337759301641) (lf 31337759301641)) (node (lf 499765) (lf 1130494775867523092) (lf 499765) (lf 499765)) (node (lf 1990891) (lf 9076770936559321677832) (lf 1990891) (lf 1990891)) (node (lf 3326259) (lf 1153052355081388080) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (node (lf 126455515504774) (lf 7084369473998944649260) (lf 126455515504774) (lf 126455515504774)) (node (lf 15638012103) (lf 1071946881670430756) (lf 15638012103) (lf 15638012103)) (node (lf 131957302050988) (lf 8560172033800502018062) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 2080497671) (lf 7379472327789397770256) (lf 2080497671) (lf 2080497671)) (node (lf 11289920813158069854226) (lf 8855392028460266979400) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 121510330671253) (lf 1130538759554515012) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986896983) (lf 101166076067876) (lf 7986896983) (lf 7986896983))) (node (node (lf 117110136348821) (lf 7084261378811794538524) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 1130511268005314572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 977398781112287384) (lf 8707529810309797806088) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3195149) (lf 140753461313646) (lf 3195149) (lf 3195149))) (node (node (lf 119307280490633) (lf 105563719991326) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309023) (lf 1130537656821645332) (lf 4228309023) (lf 4228309023)) (node (lf 15638241445) (lf 9445372553860781031436) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 8560262135479863541828) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 9445804931310846591046) (lf 1204359)) (node (lf 1279038238836817932) (lf 131953073193006) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1153027620231151800) (lf 1098963531296833558) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 8707601870102859120652) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90673421238059478307651596) (lf 7379562416274619760686) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 22280699916) (lf 1107976778201088038) (lf 22280699916) (lf 22280699916)) (node (lf 70926084202605) (lf 140747421515796) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 26939175837705) (lf 109960827043856) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322573461) (lf 1130484879457419272) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748119) (lf 1098997066737025112) (lf 119311441748119) (lf 119311441748119)) (node (lf 8658018415) (lf 13288128560) (lf 8658018415) (lf 8658018415))) (node (node (lf 84023517546404981246148614) (lf 95667980976156) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105565532881048) (lf 10403037198) (lf 105565532881048) (lf 105565532881048)) (node (lf 15101304989) (lf 8707601867903835865096) (lf 15101304989) (lf 15101304989)) (node (lf 3408159) (lf 8781623047872106397734) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (node (lf 855771350710796430) (lf 109964048269376) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125358554259588) (lf 14496784472) (lf 125358554259588) (lf 125358554259588)) (node (lf 1621357445551784008) (lf 9002902897670079692812) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 1946263563) (lf 85771570872336) (lf 1946263563) (lf 1946263563)) (node (lf 34637770711055) (lf 105565196386356) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839167571) (lf 138005084799024) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347177) (lf 90170020102166) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161191059) (lf 109961363914776) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 891797947497889800) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1108016360619688046) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419248833) (lf 108864805060676) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 118208171532423) (lf 94568603549726) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056371) (lf 1130533258372415502) (lf 2056371) (lf 2056371)) (node (lf 141302345474265) (lf 8560172030501967134728) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326247) (lf 1071965570347876400) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764852231) (lf 3309923) (lf 4764852231) (lf 4764852231)) (node (lf 125356406513796) (lf 1966192) (lf 125356406513796) (lf 125356406513796)) (node (lf 48933166964745) (lf 1130494776941264932) (lf 48933166964745) (lf 48933166964745)) (node (lf 893035) (lf 134149948997646) (lf 893035) (lf 893035))) (node (node (lf 774698310208405636) (lf 94567664025616) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62126769446959) (lf 131953610063926) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327135043605) (lf 891820488761327684) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679253) (lf 1107967979624464406) (lf 7852679253) (lf 7852679253))) (node (node (lf 117108257235091) (lf 7822284261949826400280) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505339063) (lf 698140415009931276) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509781) (lf 78074452492296) (lf 123709622509781) (lf 123709622509781)) (node (lf 3449251) (lf 130856380121176) (lf 3449251) (lf 3449251))) (node (node (lf 48929945329673) (lf 7379481342685233922078) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559221) (lf 1130504671472320532) (lf 12953559221) (lf 12953559221)) (node (lf 7852597349) (lf 9003056017858387312648) (lf 7852597349) (lf 7852597349)) (node (lf 3211577) (lf 9076689898154307928120) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13745036271623) (lf 3309941) (lf 13745036271623) (lf 13745036271623)) (node (lf 3154485291) (lf 7896071249239915102252) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 91269867372582) (lf 128106595147913) (lf 128106595147913)) (node (lf 925807) (lf 8781623034677966864398) (lf 925807) (lf 925807))) (node (node (lf 96216999387275) (lf 6715398548333900709904) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282388627) (lf 123158724870216) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 1130522267014070342) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986667575) (lf 129753378816036) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230220957885309074) (lf 95667980976156) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953558581) (lf 1130522263121756172) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 675614714117668872) (lf 1827037) (lf 1827037)) (node (lf 3375377) (lf 7305658340891777351716) (lf 3375377) (lf 3375377))) (node (node (lf 972861642219094152) (lf 117658348077086) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516127) (lf 738675561106538518) (lf 516127) (lf 516127)) (node (lf 16443547845) (lf 7231799293808627335180) (lf 16443547845) (lf 16443547845)) (node (lf 3293509) (lf 8781695121958818873412) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 872488965) (lf 3342675) (lf 9076897081329353392216) (lf 872488965)) (node (lf 121506572181645) (lf 109963242962996) (lf 121506572181645) (lf 121506572181645)) (node (lf 140750441906360) (lf 11007123492) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040911047) (lf 8707610877302113878028) (lf 16040911047) (lf 16040911047))) (node (node (lf 900803498022609028) (lf 3506559) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 846771849111306380) (lf 109962840309806) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 22415261766) (lf 138001057775664) (lf 22415261766) (lf 22415261766)) (node (lf 70926084202545) (lf 8560027921910960783380) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 79724190736521) (lf 131951059927056) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025317) (lf 16845438984) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 1130533264412213352) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014640652350) (lf 15972810800) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 100615582834835) (lf 100066027552796) (lf 100615582834835) (lf 100615582834835)) (node (lf 11584834534455200006170) (lf 1130494775464869902) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101321375) (lf 882780298319101960) (lf 15101321375) (lf 15101321375)) (node (lf 3522847) (lf 1107986671322202160) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 13221601413) (lf 13221601413)) (node (lf 8191210140077751713934) (lf 131954281152576) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 118210990497927) (lf 15838961772) (lf 118210990497927) (lf 118210990497927)) (node (lf 1080992019110461640) (lf 9002983962463372509196) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3020005381) (lf 6715317483540607893520) (lf 3020005381) (lf 3020005381)) (node (lf 96218744414351) (lf 123157382692916) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309199059) (lf 882806692436803640) (lf 16309199059) (lf 16309199059)) (node (lf 1153054011731837160) (lf 108861718052886) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7748434236364146507923) (lf 7895981166252251250712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 1130531058946473992) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106603545) (lf 1108019656671526939) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303352131776) (lf 130855037943876) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 7896026205551489900690) (lf 105563719991326) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9224227824150015983770) (lf 1130538755930636302) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 9445615746041636225032) (lf 843877) (lf 843877)) (node (lf 3506477) (lf 1071975465952673840) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9597689991) (lf 3228009) (lf 9597689991) (lf 9597689991)) (node (lf 1324114368627269638) (lf 7895990184446622285868) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 57729259970569) (lf 882795697320525860) (lf 57729259970569) (lf 57729259970569)) (node (lf 893029) (lf 9445480641351349747726) (lf 893029) (lf 893029))) (node (node (lf 1171471) (lf 105562780467216) (lf 1171471) (lf 1171471)) (node (lf 62125695672337) (lf 8855392024062220468288) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307530389) (lf 1044942876092203076) (lf 119311307530389) (lf 119311307530389)) (node (lf 134705544077493) (lf 9445561710542689075222) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 86321931657349) (lf 109961363914776) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968418983) (lf 738675560435449868) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622509721) (lf 7969633025762309292040) (lf 123709622509721) (lf 123709622509721)) (node (lf 3383707) (lf 129757942218856) (lf 3383707) (lf 3383707))) (node (node (lf 10330573028832560988168) (lf 7084360459103108497438) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12685058205) (lf 1130512368053829652) (lf 12685058205) (lf 12685058205)) (node (lf 7315693637) (lf 78074720927756) (lf 7315693637) (lf 7315693637)) (node (lf 3473723) (lf 9445795916415010439224) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79791760533807327459983364) (lf 3277175) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745452171) (lf 109962706092076) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906181) (lf 1130511269750145062) (lf 128107668906181) (lf 128107668906181)) (node (lf 909415) (lf 675621311187435540) (lf 909415) (lf 909415))) (node (node (lf 96217938911371) (lf 8855220860888101011472) (lf 96217938911371) (lf 96217938911371)) (node (lf 29140480991253) (lf 131955623329876) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 1071965573368102982) (lf 1761367) (lf 1761367)) (node (lf 135805928259798) (lf 11140464678) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1237015) (lf 116558702215196) (lf 1237015) (lf 1237015)) (node (lf 11511056563710617616408) (lf 1062934733606715404) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1810587) (lf 9445408580458776805384) (lf 1810587) (lf 1810587)) (node (lf 3195157) (lf 7305793448880598712356) (lf 3195157) (lf 3195157))) (node (node (lf 972878684850651272) (lf 98967589650476) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819292335) (lf 137998776008726) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 101164465455116) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 9445804930211334963268) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90119) (lf 3375437) (lf 9076770970644182138950) (lf 90119)) (node (lf 221195) (lf 1409068) (lf 221195) (lf 221195)) (node (lf 11806208975238779568176) (lf 1130512368188047382) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986864231) (lf 129751768203276) (lf 7986864231) (lf 7986864231))) (node (node (lf 84122371432583) (lf 3391869) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926672416811) (lf 131952938975276) (lf 59926672416811) (lf 59926672416811)) (node (lf 15638012041) (lf 1044926383417786406) (lf 15638012041) (lf 15638012041)) (node (lf 1080995317913796782) (lf 107762072190996) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 783713206245908618) (lf 7084369458605781860368) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 33538661720085) (lf 138003205521435) (lf 33538661720085) (lf 33538661720085)) (node (lf 47834326425623) (lf 1130538759688732742) (lf 47834326425623) (lf 47834326425623)) (node (lf 1112522164304265398) (lf 129753513033766) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47832447000599) (lf 7084324429206577840156) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288719513) (lf 1130537656284774412) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728715) (lf 118756383326216) (lf 1728715) (lf 1728715)) (node (lf 3424537) (lf 8707836070477622345764) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 9445840982098098176110) (lf 2483134469)) (node (lf 8117414155484147122316) (lf 1474612) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940565910847266820) (lf 2056240) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 9076870068535266164902) (lf 7231952416195958210572) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 6346364587667236257808) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763625100) (lf 8855446057362144362542) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16174882961) (lf 118757658394672) (lf 16174882961) (lf 16174882961)) (node (lf 13577380161132323242088) (lf 1062930883168043028) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1204243) (lf 8264843990133075312664) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 74770012135432) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 1130538761970434152) (lf 135804653068487) (lf 135804653068487)) (node (lf 8657969249) (lf 108863999754296) (lf 8657969249) (lf 8657969249))) (node (node (lf 100615582834823) (lf 109961632350236) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056381) (lf 1130511268139532302) (lf 2056381) (lf 2056381)) (node (lf 193522637217880) (lf 1071931485487235080) (lf 193522637217880) (lf 193522637217880)) (node (lf 3309861) (lf 1071964470836232240) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 1638472) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575462789254) (lf 16846323828) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040960235) (lf 101164599672846) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049483) (lf 86871082516496) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 8855301946572114755638) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 1130531062167699512) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 135249997512726) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190542357) (lf 7822203197156533583896) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 1130537656016338952) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287332377) (lf 5460866824533992112136) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 127556637229126) (lf 3219847) (lf 3219847))) (node (node (lf 13745439023113) (lf 6715389548831227346974) (lf 13745439023113) (lf 13745439023113)) (node (lf 532541) (lf 738675560972320788) (lf 532541) (lf 532541)) (node (lf 1990885) (lf 9445624753240890982408) (lf 1990885) (lf 1990885)) (node (lf 3244337) (lf 1153049056546455600) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208351879) (lf 3375473) (lf 11208351879) (lf 11208351879)) (node (lf 127005338427527) (lf 7896017206044386557996) (lf 127005338427527) (lf 127005338427527)) (node (lf 128106595147973) (lf 1044925283906158628) (lf 128106595147973) (lf 128106595147973)) (node (lf 131957302051044) (lf 1152999578522746894) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 2080497675) (lf 6420241635954756255760) (lf 2080497675) (lf 2080497675)) (node (lf 1466419) (lf 8855446067257749012544) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 1098986071620747332) (lf 119311307415701) (lf 119311307415701)) (node (lf 1103514964915290292) (lf 9076843001849941131286) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136316053) (lf 86871887822876) (lf 117110136316053) (lf 117110136316053)) (node (lf 7010591510958326464662) (lf 828747552983023628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008925627905638600) (lf 6789068426640514777096) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3293449) (lf 135255768875116) (lf 3293449) (lf 3293449))) (node (node (lf 119307280507017) (lf 100066161770526) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362592287) (lf 1130533258775068692) (lf 4362592287) (lf 4362592287)) (node (lf 15906709733) (lf 8559928838321111941132) (lf 15906709733) (lf 15906709733)) (node (lf 3408193) (lf 8707755023276515573828) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3539277) (lf 9076843028238220197958) (lf 1138821)) (node (lf 1269899) (lf 109962840309806) (lf 1269899) (lf 1269899)) (node (lf 141300197744825) (lf 1130533258909286422) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986798631) (lf 6125057699778824273932) (lf 7986798631) (lf 7986798631))) (node (node (lf 110511187370117) (lf 3506557) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416781) (lf 7896026214343152943150) (lf 59926672416781) (lf 59926672416781)) (node (lf 15705137290) (lf 1130534359494672422) (lf 15705137290) (lf 15705137290)) (node (lf 131407344877742) (lf 129752305074196) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9346855575561) (lf 7822284257551779889168) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740181) (lf 698136016694919176) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104419557713788950) (lf 1130533263338471512) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 208915800162364) (lf 140748629475366) (lf 208915800162364) (lf 208915800162364))) (node (node (lf 47832447049751) (lf 94568469331996) (lf 47832447049751) (lf 47832447049751)) (node (lf 864792845495992472) (lf 698139315632504846) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1663131) (lf 134149546344456) (lf 1663131) (lf 1663131)) (node (lf 3490077) (lf 7969885243834116915238) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 4630814725) (lf 4630814725)) (node (lf 1288063580369010702) (lf 123157516910646) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 116561655931012) (lf 16845930564) (lf 116561655931012) (lf 116561655931012)) (node (lf 13282160193960349040712) (lf 8707745985290935238668) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624270987) (lf 7822104113566684741648) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060967) (lf 100067638165556) (lf 61026184060967) (lf 61026184060967)) (node (lf 16107765904) (lf 138004547862576) (lf 16107765904) (lf 16107765904)) (node (lf 16175194349) (lf 8560117993903508357140) (lf 16175194349) (lf 16175194349))) (node (node (lf 82814444134824463330082835) (lf 95667712540696) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002839869819446395028) (lf 1130504670667014152) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 1153059509154873452) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8657969217) (lf 130854232637496) (lf 8657969217) (lf 8657969217))) (node (node (lf 118208171532435) (lf 117658213859356) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056383) (lf 1130522263255973902) (lf 2056383) (lf 2056383)) (node (lf 141302345490649) (lf 9445561702846107680776) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227943) (lf 972886377069330480) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 4764803079) (lf 4764803079)) (node (lf 98967590576260) (lf 123159664394326) (lf 98967590576260) (lf 98967590576260)) (node (lf 57729259987013) (lf 17181139072) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772246187) (lf 127552879132686) (lf 15772246187) (lf 15772246187))) (node (node (lf 95118293049477) (lf 7084261372214724771856) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941189365777) (lf 116560447045686) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327403610181) (lf 1130537659237564472) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 828744798566744086) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840614172431630340) (lf 7084369463003828371480) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669491) (lf 698136016963354636) (lf 135802102669491) (lf 135802102669491)) (node (lf 12691760790363645214744) (lf 7305541231908302716936) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3326211) (lf 140750776959046) (lf 3326211) (lf 3326211))) (node (node (lf 48929945346057) (lf 94568603549726) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094009373) (lf 85222083657748) (lf 4094009373) (lf 4094009373)) (node (lf 133056612319460) (lf 9445705818034183798792) (lf 133056612319460) (lf 133056612319460)) (node (lf 3424565) (lf 9445615772429915291704) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3178869) (lf 13356032135) (lf 13356032135)) (node (lf 126456052375686) (lf 7896026213243641315372) (lf 126456052375686) (lf 126456052375686)) (node (lf 13490512009) (lf 1098968479434702884) (lf 13490512009) (lf 13490512009)) (node (lf 130307833233580) (lf 7969885230639977381902) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3154370575) (lf 7822194185559232315408) (lf 3154370575) (lf 3154370575)) (node (lf 12282405043) (lf 116561655005256) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 1153029267149291588) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986896951) (lf 107763145932836) (lf 7986896951) (lf 7986896951))) (node (node (lf 117110136283269) (lf 7895918118056491204636) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 891797947766325260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627905540248) (lf 9445399573259522048008) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3244301) (lf 135256305746036) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007061) (lf 7896107270340352737310) (lf 119309428007061) (lf 119309428007061)) (node (lf 516151) (lf 1153059503249293332) (lf 516151) (lf 516151)) (node (lf 16443613413) (lf 81373255860236) (lf 16443613413) (lf 16443613413)) (node (lf 3178821) (lf 8707836088069808390212) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204363) (lf 3539279) (lf 9076897071433748742214) (lf 1204363)) (node (lf 1279055281468424212) (lf 1425454) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1153027620231151800) (lf 1130537656955863062) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257863) (lf 7231871351402665394188) (lf 15638257863) (lf 15638257863))) (node (node (lf 900799099506311300) (lf 3408255) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 7896071250339426730030) (lf 95119232770189) (lf 95119232770189)) (node (lf 22281027596) (lf 1130538757541249062) (lf 22281027596) (lf 22281027596)) (node (lf 62129856946225) (lf 738671705970737172) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1224988445433233416) (lf 116557896908816) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 103916265447589) (lf 698140414741495816) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881991) (lf 1130537661385048152) (lf 122610110881991) (lf 122610110881991)) (node (lf 210015311806574) (lf 14496235568) (lf 210015311806574) (lf 210015311806574))) (node (node (lf 84023517546408279848181766) (lf 98966515908636) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 516157) (lf 16845488142) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 747672308155727880) (lf 14832803997) (lf 14832803997)) (node (lf 3440927) (lf 9445804913718660546598) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (node (lf 999886538786652302) (lf 116561118134336) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630279) (lf 16846094424) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 9445624755439914237964) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 24740957921293) (lf 6346382602065745772560) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049777679) (lf 109963242962996) (lf 61026049777679) (lf 61026049777679)) (node (lf 5704933395) (lf 135250333057072) (lf 5704933395) (lf 5704933395)) (node (lf 16175177961) (lf 10066722838) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013723795) (lf 123155503644696) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 1130512367248523272) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 1130538762373087342) (lf 1777753) (lf 1777753)) (node (lf 17248944352) (lf 118760409858116) (lf 17248944352) (lf 17248944352))) (node (node (lf 118209782210711) (lf 95668115193886) (lf 118209782210711) (lf 118209782210711)) (node (lf 1400987) (lf 1071941932995690510) (lf 1400987) (lf 1400987)) (node (lf 17248821469) (lf 8707745983091911983112) (lf 17248821469) (lf 17248821469)) (node (lf 3375405) (lf 1153030364848504880) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617434119) (lf 3342691) (lf 2617434119) (lf 2617434119)) (node (lf 1026919682631049348) (lf 6641611587432091074604) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259986953) (lf 90170355744804) (lf 57729259986953) (lf 57729259986953)) (node (lf 925805) (lf 135249460641806) (lf 925805) (lf 925805))) (node (node (lf 774704907479523466) (lf 95667175669776) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 62125695688721) (lf 109964048269376) (lf 62125695688721) (lf 62125695688721)) (node (lf 12544308436063486623812) (lf 1130512371275055172) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852433461) (lf 7305739397988488773654) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516339626131) (lf 7896071238244798824472) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107859607) (lf 1130485979237498892) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441764553) (lf 639585917098639368) (lf 119311441764553) (lf 119311441764553)) (node (lf 3482023) (lf 134154915053656) (lf 3482023) (lf 3482023))) (node (node (lf 48932092846101) (lf 7822203200455068467230) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953559213) (lf 882790749048438804) (lf 12953559213) (lf 12953559213)) (node (lf 7047258181) (lf 9076842994153359736840) (lf 7047258181) (lf 7047258181)) (node (lf 3277113) (lf 9445624779629170049080) (lf 3277113) (lf 3277113)))) (node (node (node (lf 40133315338247) (lf 3162487) (lf 40133315338247) (lf 40133315338247)) (node (lf 11745468587) (lf 8855301941074556616748) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 137999849750566) (lf 14564270277) (lf 14564270277)) (node (lf 7584210991) (lf 9445804900524521013262) (lf 7584210991) (lf 7584210991))) (node (node (lf 87420906365063) (lf 7084333429808762830864) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308953267) (lf 131954818023496) (lf 16308953267) (lf 16308953267)) (node (lf 9002984002601856041108) (lf 1044943975603830854) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13798700558169410289718) (lf 134151425392676) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7822230218758660702340) (lf 100066027552796) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772813337) (lf 1044920335097200652) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810643) (lf 6789077433839769534472) (lf 1810643) (lf 1810643)) (node (lf 3408145) (lf 891802890870849572) (lf 3408145) (lf 3408145))) (node (node (lf 972878684850667668) (lf 123155906297886) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575607) (lf 747682760361295894) (lf 12953575607) (lf 12953575607)) (node (lf 16443547813) (lf 90169349013516) (lf 16443547813) (lf 16443547813)) (node (lf 3342661) (lf 9445777908613570691140) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1409359877) (lf 3375445) (lf 8781713156148537688168) (lf 1409359877)) (node (lf 846763051944411276) (lf 116560312827956) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 16845668388) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 882782497342357516) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 1062952877763674276) (lf 7896161322331974303790) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 22414934030) (lf 107762541953072) (lf 22414934030) (lf 22414934030)) (node (lf 70926084186217) (lf 7305658332095684329492) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731956877) (lf 85772107743256) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025301) (lf 738675560167014408) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415255) (lf 1071984265065775208) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105473) (lf 16375513136) (lf 2105473) (lf 2105473))) (node (node (lf 118207768879251) (lf 7822284264148849655836) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564861) (lf 85221681004558) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 891787497708060680) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 891820483057057840) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 1572928) (lf 1351717) (lf 1351717)) (node (lf 127008023044231) (lf 16846258284) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108541542600) (lf 9445705820233207054348) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3020136461) (lf 7379400270195359711248) (lf 3020136461) (lf 3020136461)) (node (lf 131403384938639) (lf 131953475846196) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 1130511270958104632) (lf 14295916691) (lf 14295916691)) (node (lf 1990771) (lf 118757322850326) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 8855211858086892765208) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 1130533257969762312) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348809) (lf 1130538762775740532) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303352131776) (lf 134153572876356) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 7896026202252887867526) (lf 109961766567966) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548349) (lf 1153059502846640142) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 7969885227341442498568) (lf 942183) (lf 942183)) (node (lf 3457327) (lf 1153040260453302320) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134560903) (lf 3260777) (lf 10134560903) (lf 10134560903)) (node (lf 1324114369164140550) (lf 8264925065921484406828) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 57730333745161) (lf 891802896575283236) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693613) (lf 882783596853985294) (lf 7315693613) (lf 7315693613))) (node (node (lf 25840603766799) (lf 109960827043856) (lf 25840603766799) (lf 25840603766799)) (node (lf 62126769446929) (lf 116561118134336) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704470319301) (lf 1130531062973005892) (lf 134704470319301) (lf 134704470319301)) (node (lf 134706416615636) (lf 7969885235038023893014) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 99516339658901) (lf 116558433779736) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968418967) (lf 1130493675819008012) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441666201) (lf 8559928836122088685576) (lf 119311441666201) (lf 119311441666201)) (node (lf 3178761) (lf 130857453863016) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 98966650126366) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684992669) (lf 972862741596012564) (lf 12684992669) (lf 12684992669)) (node (lf 7315693605) (lf 639588116121894924) (lf 7315693605) (lf 7315693605)) (node (lf 3506491) (lf 9076897063737167347768) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205138888510980100) (lf 3449251) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15772016811) (lf 116559775957036) (lf 15772016811) (lf 15772016811)) (node (lf 119310502109321) (lf 891803996086911014) (lf 119310502109321) (lf 119310502109321)) (node (lf 909359) (lf 6789077440436839301140) (lf 909359) (lf 909359))) (node (node (lf 96217938911367) (lf 95667175669776) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987412501) (lf 123159664394326) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254343) (lf 1130534361642156102) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805928259766) (lf 101166210285606) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 17044108140563) (lf 117658213859356) (lf 17044108140563) (lf 17044108140563)) (node (lf 1405154423445291032) (lf 1130533258238197772) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1827027) (lf 9127198728) (lf 1827027) (lf 1827027)) (node (lf 3277077) (lf 7969885242734605287460) (lf 3277077) (lf 3277077))) (node (node (lf 1269787) (lf 100067101294636) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 1130504671606538262) (lf 12819292319) (lf 12819292319)) (node (lf 7449944167) (lf 107761535320076) (lf 7449944167) (lf 7449944167)) (node (lf 3260743) (lf 8560262136579375169606) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155655) (lf 3391821) (lf 8707908146763358076998) (lf 155655)) (node (lf 1286299) (lf 98967723868206) (lf 1286299) (lf 1286299)) (node (lf 96718788228421268288241712) (lf 1130522263792844822) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449927751) (lf 134149814779916) (lf 7449927751) (lf 7449927751))) (node (node (lf 110510650499207) (lf 3416479) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538393350181) (lf 6715425586424339398702) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107668906121) (lf 1130531060959739942) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080995317913796782) (lf 108861583835156) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 783713206245908614) (lf 7822239221555506102288) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 64324987297813) (lf 138005084799003) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003799) (lf 1153059506604736582) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056435) (lf 130853024677926) (lf 2056435) (lf 2056435))) (node (node (lf 30238650327059) (lf 7379472334386467536924) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288703129) (lf 1107970729880502284) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056403) (lf 127552476479496) (lf 2056403) (lf 2056403)) (node (lf 3375389) (lf 882796790993518630) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 4630618117) (lf 4630618117)) (node (lf 1302559) (lf 105565330604086) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 12349300792) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 7305793435686459179020) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 6641512492847125954576) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 123156980039726) (lf 1433647) (lf 1433647)) (node (lf 16175079569) (lf 138003205521456) (lf 16175079569) (lf 16175079569)) (node (lf 13577380161132323242032) (lf 7231952420594004721684) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1543675923) (lf 8855139800492854706200) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 85221278351368) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 1153059508886437992) (lf 135804116066455) (lf 135804116066455)) (node (lf 8657969217) (lf 118759604551736) (lf 8657969217) (lf 8657969217))) (node (node (lf 118207768879239) (lf 116558702215196) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564851) (lf 891797947900542990) (lf 1564851) (lf 1564851)) (node (lf 23623368801) (lf 1098953083654111240) (lf 23623368801) (lf 23623368801)) (node (lf 3326245) (lf 1098986069003108400) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 3473761) (lf 1006706695) (lf 1006706695)) (node (lf 125906229502117) (lf 123159530176596) (lf 125906229502117) (lf 125906229502117)) (node (lf 126458200121478) (lf 16509747227) (lf 126458200121478) (lf 126458200121478)) (node (lf 15906726091) (lf 107761669537806) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321394720901) (lf 6346391609265000529936) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664227982) (lf 105565330604086) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972369477) (lf 1130533261190987832) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662547) (lf 140747555733526) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801155093) (lf 8855220865286147522584) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 1107970729612066824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972287513) (lf 76974940848136) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260675) (lf 129755660517446) (lf 3260675) (lf 3260675))) (node (node (lf 31337759301653) (lf 7084324430306089467934) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074925) (lf 1130493676355878932) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 8560262102494514708488) (lf 1925351) (lf 1925351)) (node (lf 3309873) (lf 1071986461069115440) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13355835527) (lf 3408241) (lf 13355835527) (lf 13355835527)) (node (lf 100067236438150) (lf 8855247897879028072492) (lf 100067236438150) (lf 100067236438150)) (node (lf 110514274869385) (lf 1062939682415673380) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080994218402152620) (lf 7305793436785970806798) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3154239499) (lf 6715389541134645952528) (lf 3154239499) (lf 3154239499)) (node (lf 3691421747) (lf 123158187999296) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771093) (lf 1130537660042870852) (lf 134704738771093) (lf 134704738771093)) (node (lf 134705476960436) (lf 9076897045045469675542) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 99516339626117) (lf 6346391615862070296604) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 1130504670935449612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8265118743802991411352) (lf 7969660047360073564168) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3326217) (lf 140753327095916) (lf 3326217) (lf 3326217))) (node (node (lf 119309428007063) (lf 7896071241543333707806) (lf 119309428007063) (lf 119309428007063)) (node (lf 532543) (lf 1071941933398343700) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 8707502790911056789516) (lf 16443580645) (lf 16443580645)) (node (lf 3506497) (lf 9002902928456405270596) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 9445777909713082318918) (lf 1204357)) (node (lf 1286173) (lf 116559910174766) (lf 1286173) (lf 1286173)) (node (lf 141300197728441) (lf 1071941933532561430) (lf 141300197728441) (lf 141300197728441)) (node (lf 6912794663) (lf 7305649320498383061004) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187435657) (lf 3539325) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403915789) (lf 8264961095818015064110) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315431437) (lf 1098969578946330662) (lf 7315431437) (lf 7315431437)) (node (lf 1974385) (lf 134150351650836) (lf 1974385) (lf 1974385))) (node (node (lf 26939175854093) (lf 8855301925681393827856) (lf 26939175854093) (lf 26939175854093)) (node (lf 99517816152213) (lf 1130481580922486792) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 1071975468972752984) (lf 119311441748167) (lf 119311441748167)) (node (lf 208915800096828) (lf 12348489776) (lf 208915800096828) (lf 208915800096828))) (node (node (lf 84023517438318590189256710) (lf 6641611578635998052380) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717040857240) (lf 698140415144149006) (lf 101717040857240) (lf 101717040857240)) (node (lf 9224371956932425629850) (lf 135249057988616) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522845) (lf 8560181054193896308774) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3293529) (lf 9463472261) (lf 9463472261)) (node (lf 10551816850382935736334) (lf 131953610063926) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 125357748953220) (lf 13288824902) (lf 125357748953220) (lf 125357748953220)) (node (lf 1621353597059760200) (lf 7969885229540465754124) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7453250302387237781643) (lf 83572547584016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060943) (lf 7896071253637961613364) (lf 61026184060943) (lf 61026184060943)) (node (lf 16107962512) (lf 130852286480432) (lf 16107962512) (lf 16107962512)) (node (lf 16175194345) (lf 9445561709443177447444) (lf 16175194345) (lf 16175194345))) (node (node (lf 10134659219) (lf 98966247473176) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 882790748243132424) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 1099009161364930670) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8657838145) (lf 135252279214136) (lf 8657838145) (lf 8657838145))) (node (node (lf 118209782145171) (lf 123155772080156) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466539) (lf 1044920335231418382) (lf 1466539) (lf 1466539)) (node (lf 17248821471) (lf 7305793433487435923464) (lf 17248821471) (lf 17248821471)) (node (lf 3260711) (lf 1044943972181000240) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1543626759) (lf 3162467) (lf 1543626759) (lf 1543626759)) (node (lf 125356406571173) (lf 1753174) (lf 125356406571173) (lf 125356406571173)) (node (lf 40136939708425) (lf 17181925504) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 129751902421006) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6346382602072256233604) (lf 7822131135164449013776) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62125695688749) (lf 117659958689846) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972254741) (lf 1130538758749208632) (lf 48933972254741) (lf 48933972254741)) (node (lf 16309182643) (lf 882787994900496406) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321931657363) (lf 8264961083723387158552) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015777091751) (lf 698139315498287116) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691792317210438467608) (lf 7969624018563054534664) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3350935) (lf 127557845188696) (lf 3350935) (lf 3350935))) (node (node (lf 48932092846103) (lf 6715398556030482104350) (lf 48932092846103) (lf 48932092846103)) (node (lf 499757) (lf 137998641790996) (lf 499757) (lf 499757)) (node (lf 1876069) (lf 8707908112678497615880) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 7969885253729721565240) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 3195253) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981531652230) (lf 100067101294636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107668906183) (lf 1130537657895387172) (lf 128107668906183) (lf 128107668906183)) (node (lf 131957302001836) (lf 8560181040999756775438) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 81604190059559036492267526) (lf 8855211853688846254096) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 8855401035659521736776) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 1153059506470518852) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986798679) (lf 118758262374436) (lf 7986798679) (lf 7986798679))) (node (node (lf 6641530511650192507012) (lf 86871887822876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653868811560468630) (lf 1130512367516958732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627771322520) (lf 82472499068936) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3162383) (lf 140753863966836) (lf 3162383) (lf 3162383))) (node (node (lf 119309428007049) (lf 109961766567966) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228243487) (lf 10403102742) (lf 4228243487) (lf 4228243487)) (node (lf 15906676933) (lf 666609713886167052) (lf 15906676933) (lf 15906676933)) (node (lf 3195205) (lf 9445705851019532632132) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 80273610948740) (lf 3162451) (lf 8707908156658962727000) (lf 80273610948740)) (node (lf 1279055281468424204) (lf 100067638165556) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 140750441922748) (lf 1130538756467507222) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257831) (lf 7305658327697637818380) (lf 15638257831) (lf 15638257831))) (node (node (lf 900803497552822404) (lf 3441023) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915460010125) (lf 8855301942174068244526) (lf 103915460010125) (lf 103915460010125)) (node (lf 182526178525196) (lf 1153059504457252902) (lf 182526178525196) (lf 182526178525196)) (node (lf 70926084202601) (lf 7231862348601457147924) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1225005488064806924) (lf 117657408552976) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 103916265447573) (lf 1130485978969063432) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881943) (lf 1130538760896692312) (lf 122610110881943) (lf 122610110881943)) (node (lf 210015311806526) (lf 15570108464) (lf 210015311806526) (lf 210015311806526))) (node (node (lf 84023517546408279781031942) (lf 7896026204447548293148) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 516139) (lf 738675560569667598) (lf 516139) (lf 516139)) (node (lf 123160135106716) (lf 7305658325498614562824) (lf 123160135106716) (lf 123160135106716)) (node (lf 3473695) (lf 9076897053841562697766) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 10000375941) (lf 10000375941)) (node (lf 999903581552459926) (lf 117660629778496) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5839069255) (lf 15570526312) (lf 5839069255) (lf 5839069255)) (node (lf 1080992019110461640) (lf 8560262104693537964044) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1946296333) (lf 6420169578360718196752) (lf 1946296333) (lf 1946296333)) (node (lf 91276186993368266130636814) (lf 116560312827956) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12470512451469814947858) (lf 138005219033136) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 17248952557) (lf 101165136543766) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161207443) (lf 1245208) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 972862740790706184) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 1153052356893474926) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248944320) (lf 127556503011396) (lf 17248944320) (lf 17248944320))) (node (node (lf 6715326495144419672198) (lf 98966650126366) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056363) (lf 1130534357884059662) (lf 2056363) (lf 2056363)) (node (lf 17248821465) (lf 8781532959386884407304) (lf 17248821465) (lf 17248821465)) (node (lf 3391789) (lf 1044953867785797680) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764917767) (lf 3178857) (lf 4764917767) (lf 4764917767)) (node (lf 1368103) (lf 6715398563727063498796) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 828752501791981604) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584194605) (lf 140747018862606) (lf 7584194605) (lf 7584194605))) (node (node (lf 774704907278172292) (lf 98965710602256) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416605713) (lf 7896161332227578953792) (lf 35737416605713) (lf 35737416605713)) (node (lf 12544308436063486623764) (lf 972885282054144068) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13724904574675183108148) (lf 7969822184643240591382) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108525670547) (lf 8265006119719660945432) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669479) (lf 10403020812) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441764505) (lf 7231763262812585050120) (lf 119311441764505) (lf 119311441764505)) (node (lf 3514795) (lf 135254426697816) (lf 3514795) (lf 3514795))) (node (node (lf 48932092846089) (lf 8855220868584682405918) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953559197) (lf 1130511268542185492) (lf 12953559197) (lf 12953559197)) (node (lf 7047258149) (lf 9445777875628221857800) (lf 7047258149) (lf 7047258149)) (node (lf 3359035) (lf 9076770962947600744504) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852274697) (lf 3211639) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611234443) (lf 105564659515436) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 1130504672680280102) (lf 15638012101) (lf 15638012101)) (node (lf 7584210991) (lf 9076897040647423164430) (lf 7584210991) (lf 7584210991))) (node (node (lf 96216999387271) (lf 7379481334988652527632) (lf 96216999387271) (lf 96216999387271)) (node (lf 1089971177462849682) (lf 117661971955796) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9003002017000365523092) (lf 1130531063107223622) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805995245751) (lf 135250937036836) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7822230220957683957892) (lf 105563585773596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953558553) (lf 1130531059214909452) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810635) (lf 7305586267904576503816) (lf 1810635) (lf 1810635)) (node (lf 3457297) (lf 972867685371478052) (lf 3457297) (lf 3457297))) (node (node (lf 7969822186296669536392) (lf 131951999451166) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575599) (lf 1130494776001740822) (lf 12953575599) (lf 12953575599)) (node (lf 15369543845) (lf 91268860657676) (lf 15369543845) (lf 15369543845)) (node (lf 3162439) (lf 8781713136357328388164) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 2483101701) (lf 3424597) (lf 9445795942803289505896) (lf 2483101701)) (node (lf 990878240020267148) (lf 117659824472116) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5704851525) (lf 11141341222) (lf 5704851525) (lf 5704851525)) (node (lf 16577781959) (lf 891789696731316236) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739467) (lf 5756068777307456864272) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 116559910174766) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 22415261710) (lf 138001863180336) (lf 22415261710) (lf 22415261710)) (node (lf 62129722695729) (lf 828743699055116308) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9731956873) (lf 6346382606463792283672) (lf 9731956873) (lf 9731956873)) (node (lf 103915996881045) (lf 1130493675550572552) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164807) (lf 1130534363923857512) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056881) (lf 16509747248) (lf 1056881) (lf 1056881))) (node (node (lf 87421443301511) (lf 7896071240443822080028) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548467) (lf 137998239137806) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 972852292208689160) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 972885277557686320) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 1315106070263595045) (lf 116561655005256) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 126458200129735) (lf 15973179502) (lf 126458200129735) (lf 126458200129735)) (node (lf 131957033582792) (lf 81373390077966) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 80999653353768227677749252) (lf 7822122127965194256400) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 855780147877691534) (lf 7379562420672666271798) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309215443) (lf 891813891691561016) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 127553416003606) (lf 7986913395) (lf 7986913395))) (node (node (lf 15944596496403) (lf 94568200896536) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424633258007) (lf 1071941932593037320) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348761) (lf 1153059509691744372) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 135253084520516) (lf 3162371) (lf 3162371))) (node (node (lf 7896026205551489900678) (lf 131951999451166) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575925) (lf 698140415546802196) (lf 4362575925) (lf 4362575925)) (node (lf 1594336947366314084) (lf 8560181037701221892104) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3506479) (lf 1062977062656868400) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 11208302727) (lf 11208302727)) (node (lf 10847144912193109417990) (lf 8855220876281263800364) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12101532535098123534404) (lf 1130512369127571492) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 892973) (lf 891790796242944014) (lf 892973) (lf 892973))) (node (node (lf 2080514063) (lf 116557896908816) (lf 2080514063) (lf 2080514063)) (node (lf 11216124835161333678124) (lf 8265105220901695832128) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 117112149942421) (lf 1130533261996294212) (lf 117112149942421) (lf 117112149942421)) (node (lf 134706416615604) (lf 8560181045397803286550) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 117108525703317) (lf 117657945423896) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802505322663) (lf 747682759690207244) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622493385) (lf 5534689829625983565832) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211529) (lf 134155988795496) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462613) (lf 7084369466302363254814) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564735) (lf 1130522263658627092) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 7231763265011608305676) (lf 7852564549) (lf 7852564549)) (node (lf 3522875) (lf 9445831945212029468728) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205143286557491204) (lf 3187075) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1053937981860438154) (lf 117659287601196) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128106595131529) (lf 1130512369261789222) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507192090799) (lf 7969669061156398088212) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6420178585566483398790) (lf 7084360451406527102992) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638464533) (lf 131955757547606) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 1098987171132375110) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805928128694) (lf 107763280150566) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 17044108140551) (lf 123155772080156) (lf 17044108140551) (lf 17044108140551)) (node (lf 1405158271937314840) (lf 1071941932861472780) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1827019) (lf 101164197019656) (lf 1827019) (lf 1827019)) (node (lf 3162391) (lf 8560181053094384680996) (lf 3162391) (lf 3162391))) (node (node (lf 237595) (lf 105564659515436) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 882790749182656534) (lf 12819226783) (lf 12819226783)) (node (lf 7986815079) (lf 108861046964236) (lf 7986815079) (lf 7986815079)) (node (lf 3293511) (lf 8707836089169320017990) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p36809 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29406751898d8a1b7a8c3c6c50be61b7a11cc3a3073a166c11c434d86a60d341dd518587fa0ffc137518387f60d92829c12f03710ae682982b8a3031f84430517f804a0a3c120517d825e05d28bdc6450cd945e605280d28e0704bc05280168dff1bfc2e48702a2e7055c8b951778c4209ba4a3c67d128d45d61fb90c28fbf22741cd87eb0fbd0d1e1a388970f9f21f43e751738b2a40aa8b8c6fd0df60d8c295516f86b214aa111c207044545b605280d0a2d7083410380d0a2d31fe4437c88110dd459e0528100a2cb09dc00b5163867209728b0c3f70821457e02c8438a2bb1e8c438c86310e1456e17683baa2b30e8c1da829aa2af18742e6515584ba454e345875ca2a304dc28984c2a29f18748a6c05f04d5452e03e879f8f3e4526440875e8f8b21e43e251478c5a451612d91438d16215a3e0c87f0f81450603e913f8fee21fc3ae513d80260054080513b84ea0afa89ccccd05fe2faa40fc87d103d11f623e803508611b2e2e687070d96163a89bc47b0c6d221630886388ea322143a888430b4944d63ce913390fe1fda898c339145144be02e8092a25b184431b46c78e0e1b1c2c7512b85fe175c0148242a253175422b862e8fa30df43d4887f0fa10366097817081ab035400680d8a0bf0ff482f4ae595ca1692893c20107d60604115512584020fbc076822ca21b0f8c8865123879e197c3875121878a447e2d38ae58816219e424884b0fcd08de10482368837195443342158e461c7c572417983fe1694268821482e705cc0078178883300cc2fa831b04a5026e20d839d0831026604d800b0131447601f842c8e8b0054009859d02011d0e00487450e85446e325848ca23302a406950bf80d642fa88bc5a7222b1c64873d03f10811e1643e8784a17f149c85f50e58bd210aa870c5eb0c7543061aa826c925b1a642fe863080eb013408980751e251e9e2eb8240820f19f449640758226012475a80750226042c0258047008a390c77d8f1b057a42e43118107036a111a03ac11300e601d4025804d008a3bec31190f321ea111c2218f171e2a13ec23085fd1e221e9c87390e11dd213142668e811e3a04bc01e832502ea43940d490c0a2271374274858ea1cf0004873511185ea0eea887c615088944361e2840aa21743dc3e9502da05a02e44c65109825e06f23eac8630fa94396311811300e601d402380451c860af48798443088e3c6c78b846909f63c5424790e10f4e3c647408ee90be2439426284cd1e3a0c9437351078082005a882c4c50a99440e2f7842aa203119487850a384ea0a6a439c0070002428a3bdc8810ef51d2e3a58872a1ff2edc5da858ea1fb43dc42c50fb8bee010421750f9907e1fca870c4cf000e000487050a3829a428c2a650f791021e7a87ac51b08d21102879c46b21e3185422150ef8a3611a422250ed82620eea875c03d064a05d2874c5190e011e9e2fe85d5000218bc05c886104821d3e3a787a6815f083405750e5800217542fe90e4a1cf1754872c62f21c7427c21250e18a9a20ac44080b70ef6052a86fc85d105b218c41650dd815a040286dc61b2193188c16047598f36169c3ac884c8f2343243c850d98ce20b1286bc49d21ab1d543cb50559082169a409d0551025434e3228682a1a3188c22150cf8c4209b2866c12f036d40c62c99030a1970f7411050c991262102863c16902ae005a862c15302c6005a861c2750589430678990b91df508862ca8220a17f187c22350bda15a169a85dc623088d42e6311826ea16f0f5c20b476d90f21db2855c2072155203e449880e8efb218c3be50b58d8a1b72851d0a30ef542ce44087eea163188c13648239126208a857c78910851d563aa88128f6f221c3db50ada092210a413c84b104d1d4e3a98824a1570f5c11150a98fe620fc3d250a787aa4202852c54d0fde428e440882aa143068c0fc509f8fde220442c509d84120834080486590ca1a9a3e6c7cd10fa222284dcf5b21331a547ae509784ea0b0284ac6130c6d424e2f386df0b9218da320c5c10df918fe31f85c10c8142462e485cb0d05423e2e085c30d051d5e3ab888ca11b02c432890809123186437e48659122224c43248698eaa21a2837c3cd20dd422e81f8882a11319cc38a508787aa1042842c3872075420e1b783af0591420613a82a0a0ff07cc18681f8a0fb016c04a800d020141ee0318100a0f3419c20450778fca1e264438788a0eb0f6414d507389661432838c13d0da213ca837c6570e1d41b6176906b84ea0f641dd506983fe0852833d0490fc941961ed815d2055418e111821f07b605d2830c16503f5417e10481a1046d41762f38636a0b717cc21850598f3a1a2e43f87a88d131a242e3868aa0af037c8214105820a0044083484f913a101c3f4c7590fd11d063a0884f0b7d414e8298718a0ab21ac44c505391321ef643587bca0a32b2c1b98ab4a09f04bc00b504d841208e2825c4b909e5219e353870f10ce41264438884a08f1f8c822c8930f21410e100867307e61c64116904191361e664258798a07f224c448503d81620a823adc8910eb6220c387503b87a6104281cc275206f0f6414e50358b7e215c43f884ea067224444987e2a0630f7411147578eae1e32817c789110e1dd2816c0bd016e23c2110c20702be0882815c207044140a60ff83c30429409e10083e50455) (ReplayFast.packedGroup 6 0x1112890c62122e11eb602887aca0c7012c8d2489388aa46d2443c72f22412206103906290ff180c938487b8ba248ea435c6032289218e301925290ab180c93648538096488a425c3cf232521262289242907f011c926483d8096489a41dc04b23ad20e602c91fc906f016490a48358bd244da116c2010459085e0ff8216842307fc108421383fe084a117c201045d08ae100822a8453080411447eb88ae4a12096c7eb02591e6e3f5879a8f1f1fac3c747db90961f6a405c84b10911f86425880a8e8f1f843a3474d8fc21d323b3c7e10ecd1f2641f87c88e9320fc3a4482f907e20ba3ffc83f0ffd028e43580a2901321ac404477790d61dda3ecc8870fb11da64438768900f221c40347dd91261f72419c86310f50bae44082ea8ed722043b547cb90fe1f2a39fc87f0e7d16fe42a85be9037214c2df4571907a15c240cc8370ae1205e41c85708fbb20cc2b847db907615c23ecc8350ae112de40d84b68f97205c25b47c9903212da1cdc7dd07351de63ed839a8ed31f641cd42eb8f920baa3a3c7cb05d504b63bc812c81471da405140098e8e002239fc73f00111d263a480088e9b1d34004520f840e483a94ec61b087d46860f791a0a3bb01648ee51f788a647da8bfc5dd22fd4a6e1fb9086a1eb01ac87a50ef80d643ba870c61721c140c610390308277082c09d421d840e087210fc207043d089610382248c9f1c243274235841208d211dc209047508ce1048232a5330f4438650cf80d2433a918c61f2461476e03491daa17301b485c5297875e0ea41b35295897214a2949c199002d4a463478682a51f03c400b526f88ae49ba152c60324d6097214fc29f07420a92946c46708854a2e3488628a4c3115c93052898c3e110a943c74310b14a160159260a5070184940c61b088549fe2f79206a0db0fec836478d8f1a0e6c42587dca4fb0be40ba527b80be47c23d9c7e10f6549e62ba85288ff715d43fd527786920eea93ac2d11291451649682ad228949ce30c86faa4e30ab434c9146a4df00ac894909f24c120962b888250a1949b6041926ba28618ba934c00d0205433e1b190cea4cf17548c847818f02064a932c3570c4209a28cdc61f2335498e17c814ca4c317548dd50bb80da42ea8c7c1330b1d13ae275918ea4bf174c317525d8c06482292dc10d00f945de034836322ed49662f690b4a4af00740e9807ea4ab13fc21c52538d4618c2928c357216121f62b88825904a21f441b524f86aa42c2926c60323ad492e054858ea493019c22352478baa17f434c862ca48b044c03e52438ba646428f9c6c50be647ca8f8c62123e14906323858ea47f191433251818ece4604316523da3021d9a91dc69f0c5948e68a4807ea46f049c0e48192a43b07a490e5235a2a601e28fdc52523f548ce3d985bf0fc221528d5c06b2355136e26d858ea46301ac2938444a45f1854916c061088548ae2a1895ca453181432186f50fe621da913c1d10606488a912c5df09a61b5a911c3390fa2020a3b7c87f0edd48863d482e0a43f07ac90ec031012d47662f484e523b11f5e44987d70735486e09381c9099e00ac0a6521983a613442a652178d8a1bea90ac33723b9484e0f5803101251fde3fb887f10521532908c61508e6110a27cc1dd012d13d627a857509f11fee2b985288f031e043f088308ee31dc43fd520f8b2a087a906c3af057d1f062e6827d0cfe0b123d4c7c10f5147d630b847f23e9482e3f6877f90fe1dfa904c33704b9481e01d842e861b0c5c18683baa40b0c740b95203814a042c081520189f61bfa8d5c61508de46aa1a5c34b077547fe1538102a3fb0d0c8db91dd239b47343ff51fb8a3e163a3f7c8810fde46fa8fcc1a903f147de02691d290a30d6c1af83ba8fe7220442885be8e971d2c3f9487590fe21d28fac5e90c7947ce276831d0dc5458e00a80d6810718348b140818102000404151f186ae09b28f7c021084944260ef9108a3db1aa43088686a3d71aa486951c1a38219928f4c7890f25479e13e83baa29345243f751e5843205da8f1c021237d4786306834304b9477e2f386e2a3b300fc8ec51dd8c1e09728edc6172181476623d8430a2ab072c19b91550101475e155825aa3ab00dc06c51d38c1613f421c51d190be18ba430c8610f65473e85987f8a39b20fc3d851c78ffe471c31451cb8ba218ba8e4c5cb0d19145e28b85130b1d471e41f885ea38b44cc42b51c3855a096a8e0c5cb0db946fe2ef84cd084914c6339891a8a5f14bc2be8530a1a301b486851bd897214b28ddc4cf084911f62f984e308f946e60248193000601fa8d1c343234521863f088610c5546de3058509087146d68c8804d2367217c8d8c07f0ecb20fc3b251af83ca0db602e809686d70dac1d3836ca35b00bc08d917890f3179c31e47ad8556096c07787ad0ee321e43b851ab8a3611128d4c00f001606da8d3c00b0371469612d915300fd468e301805504b9468624380988663019c221432d86620e7c19650b180da42c28cfc1a30b3a14b28cec15f0b2a13ca8cdc519087d466623b85e90c6d06fe0df8e8303a63c9a0dfc1d103ae3a220ddc1bf002606ea8cbc03904991b9e1f28ae48dc304bc0b7466f8dce1714370466b8cde170c3355195890616e28c9c0b92246197c149888b0f7321ac3dc51918c0218ba8c7c4df0b1d46363228684a317)) (q (ReplayFast.packedGroup 6 0x1f7e37982e70fbd4f7e1ff93dea8030fcc38b93ffa08208b240ac61f087d1e6e076867d093e204440a87550fb21e6c44c822f0a0e1c6a9fec67d0e314fee3798afea7f3050c83447cd8cca171c31b43098f9a0c229fbc7191026127a9fac32f27e70ebc14e53f187520a729f7c16b20554fb633e8aa8a7d7197c54253e98fc2226a3efc7df0e354f9e1fb8416a7cb0fdc16253e38b264ad29f0c6f30e2d4f5e2cc93d684230f1c05e814904214f7e07c91b4a7bb15849edc5910b714f6624a93d3a7a608429ebc5530b714f5607c82c4a7a720243c553d18066025a413c82711354f3e30f922ca79b1f8444653cb891a163a9e4c65f224602f49e3c88b101212529e2c0cb04454f0e14d82790cc94f0627984ef277f00fc92953bd8bda1b7c2e58664a0770fd41c0903aa77700f412653b982f61ba41b453b78b2642aa9dac00b04d54ece2c98222a27f01ac2204ecb87ea0e1420a4d97817203741668117845a045c6bbc7770f2d35c67658d7700b2015c6b84d779d96365c02a8d769d970124025804d1d95443e02584530c1e01fc89f84388ef3178c99644738bd60d060198250867b11cc8874287a6960c048854283808e044403c418b83a24ca43cf808081471d7c3ae90f70d1644cc12091dd08720a1c1418341067a062c3bc80a30e85413e031904ea763183c12d53afa65a044c8a553ad82620bda8b8c06522e14eae27390eaa753007c089914b27054e9e8b882bd036a04229d2c1d700eb01fc03a8080a747019c94053a18c2217ac9cfc6af0c7548e601081d7247246fa8a4c01d24ae452493049ed89a627b29cec49f102f1d5440b539b8bee11d490344e180ca13829ccc6030c5d4e5e30191288f6b00dc921817685670f5c20842b18bae007c30180470ebe1d7487b868b0f4e090c41f928504ba0b9c1e382b105661f5c3da8292a72b007422c91baa72700e4128536f8bee4dba9c8c6af23314e3e2f0830700f21e7c1215355807a4d5293ec5e324f94e362ce904ca7171b2417b51e5806e47929c4c26b20da09b2860c06921814e1e01e85f5064a094a9c2c03b08594e0e2eb932ca70317dc0208432a6ff0fd4842530b8eca4c2a9bec60108aa007c9bdc5d726d94de6010807ea6ef1a3c31853758bae17f434c930f26594dce2fe862ea4b7006c023925aa6e304bc18c817488c7146c2319136a6df0104218536da30201f228ac5150a1e163a3bec77d048547463b291d0a6d71d9442f892ca6d3075c040536788c2481a9b2c5d526b94d8e272911ca6c3178c120828122f14d7e2f48477240d416e01f905aa6bb1094259935b892a4d664048816a6af178499653398bd24ce28e1c60923854d562f593538632094a9a8c06d22014d3e304883aa6970c049a5534d80d643c299fc615267d4d1e304801b021a4d1a9a5c5e104854d261768368a217442c1be477d8efa0532854c4cf21514d1e15a934580fa454c12d53438bd618f29a0c4810c7d4cfe235833088df1854237863ca67b185c31e533b80d24c0a99cc465085d4cde311826aa66b017c04b5333823e4cc69348092a25f0794897532f80b6046c05291fea65b00941448240a6570cdc518532980560bfc121520980aa4822993c51b25554c962fa8252a61b00b4226930d04854bc69788858a6470bb41fd8368a64313bc98fc5730a594c762e08442a6371704128531987b2420298bc19d02754c561558a0ca62701740f18096a623475c8a19128a61f43dc42c862ca61b43dc42c9190a51b188c946530b90be18c2984c02d0bc646ec17f93078fea1d3c121437f8faa0dfa982c033053d42a62f1824121521092981c6170bd64c06136826b04a641b412852ff8bee094a97ec3a905414bee01a847901294be62fb8250a59f175496752f7a4aa13fc3fb52f580ba078c04852f380660932978d0f70485484603092108efb1df43d14a2b86e20dac19b8a2aa5df0a048d6527d805a109412184c524f94bb6025925695931a2c8ff91dd002a2b228ffc60f00b21a2c8ff825aa5d7245c48c8537122945c615e861d04dd138615e917089b7138426d525580ae4952974c6bf237e1bd441987f0a5cf0e14208427f8c9209fa972c3f508254b8e28192e18b4a1f6442152df85da0c9a96ec62104d54b6e29f8916a5b309f42e652d78276005a96ac5010de94afe89992bea5a713b421952d18b8e199213fc0a704fd4b3e3f592cda13e18a2965c3f9082d4b262628568a58f423c44252c58c2247aa961c3a10445497602a925ca583164427852bf90ae49c295ec5d50c5d4aee42b919095930ccc0de415982b204ea4f6c5df084927864f089ed03022b224f0c185030627824dec185087124ce4998a41030626f2004c7d500114ae6301860f1efd4ade309863ca56b0f5c81552b381520342958c2ef0275473e179813a8c67473c21c46318c6616ec31852af8b3608d2956c8570c51416e276905aa5570184220510f80c2443a954c035254f17a421752a598ba317c2c7508387f6420a951c7490f614a8684f9270a53f02a488d50e3a4e2175401590e2a49b014492652858c06096a938c5d50c5947368e691dca4db174c31952538bde10ba921c0c1002d48ee847912ca44f424493952238e66026a90ac895209241ba8fec3fd236b166c82651a586661c128c9c593043d45c630e826aa28b1df400451378c46) (q (ReplayFast.packedGroup 6 0x113c87b8cdb22fe01046324be1809a1a7c2e884550c024db23b6c04d02260a3400c809f2302123c66d8041007e31945f0917f0f3a1e843d2873f0eda1d9405f813f00f1460634f85d108aa18048c0925a84df0064a648113051a33d434f94cd0ebe1eac3e182e1054e529c01f8bd9296a2e9c926828318fa07140e8861d04de300ca67c355197d53362c6820b0b0615ec2c4820d21ee45fc9529107294d532610682090c36110c2248461299a533c08482bd091e5322a68c69f186d532666d94c918f1533e2478ba2a99b123c66d869f26174c2c92d54c98096180ca5954c58f4a1d9403a54a7891e334a9c8c6112721529632a8a0298cf0a343e383a3076a0a8432a86af1405298e1068209057a042241ac4d3060e298a3e3c3b50756319c16282a72956083410487c7294e006441a8695294a2c2401a803316d22dec5ad85db05c20904a61d0f70f85529634a828d05c21f0c87b848f22fe5294020803516395296597803318b520d65bf8b3f006a533a3e3c3b50756319c16082c5054e52ac00c87c716f6530c2ee82410f421f14a5282e10d1e1a7c34a8d1d16fe185c99f8cfb009a4ebc229844f1a1e20d467054a5876a0eaca5282c48f8f0ed41d58c6705820b14a5583a30542083410487c7294f042c08047c7807a08341059107054e006410494c929a21a54a5394c5051a0b843e38765091e01e45ea81c3038a07445ff8cbb29970d548d454c596d2113ca6254a78d2a0834105910700fa1d7c3b090b30f8a0b841468b69169e176c9ca89ed16e22e0ca538b750c2e120443c54c9841a082c88394c9299602043af876121661f14a6694d196fe533e2478ce0a99b01240268695299a0b841468b69169e2db42ed93950c4643bc5b854cb80920134106820b220e08240e194cd037206dca65835517b2074465f54cb8092533492794cb0a3607440eb8bdca99b2d4c2478bfea9972d942478cbaa993013422494c9298b1124a628b6ca993123c66994c58c460cc2a61c0190b1a160c2bd858916f62d6c63581130d2a530c17087c70eca123c62d803f178a531c03a807908920134a6254c7841608240e181d1038a315c5f994a386aa06da633d4a318ce306aa62c3312549530e2fd86230c2e3174632804d0ba211549b654c1a47a01f2633cc67294630fc5bd869522fe1e843e294a9041a08240848b9298cf528c61f8b7b18cd52fe02591c298cf0e8c1da82a1041a082463389f8a9530abc08782e0a94730fc106820b220e52ac01e803300320e8c1da82a10d2a52fc5b48b09169e176ca548b5f04d617ec30b94a316e952fe247828d0d2a2cbc08994bd18f209ac311861719a6336c22a8a011406129446954bd855a27e2a5dc51906d152a61068209055a1824025825b0f561ec48598765272a2dc40848b4d09320a0c5b681c521ea2d4a633c2af02122d325bdcc6729522dea633c289051a319aa5cd4b9055e0aac64554b98b1a160c2bd8589173252de15690fea96b08341048108a96708341048109213a0a9c0859344a9630f9420454afa61e1e9aa56d0f710b218aaa55c20b041a005aa54c28b16b5529e106820b0bfa528c00b54a582164272a51c20d0416441c5b48019006600f45848b4f08b6438c31684d310be2e0c3b285f529420744a4f8b64a943083410480810506042c0808b4c8fef13f43fb91d2a93f0c6c127549d817a085aa4dc543122552662f785ed09dd525e384864b0b1d52562ca80ad014a163c1d28222a92706b40d98016a92307fc3ec548f84f60b1215cc27301c20ae2a46c3fd0b3a06d411b548b87fa068411954898b3a068c11a54878b3a068c11b42b9859a0fc433e82b8a90b0ff40d88232a8ef51dca41d0af0b495206a3b947fa15e169aa3ec5850afe14b2a3dc22d28f31e442d2546d8aae51b2a3bc3cd016a085aa3ac647091951169e38710858f0fcca2242c3858e0ea4161547382be483aa29c3db28a551c63a89122a8df12cc3ee546d82be13c2a35c1a703f1219616c865910c951a62538736a8cf164c832546590121e5aa31c3f7058151860a7945f898204eaa2ec3d725cd516e38f945587e65152a23c3f30de6511aa2cc387082922260328266903f207c444545787e61c62a2ac75b2845514e0ae821ca82304f4a08545187ee4212108c3cd04221b543c7888f0e21513e130838ea89b0d5403490cca8971b349d6544987a64f9aa23c18d0e365116820822ea1b3036c86c53d78b224f5a388c65f0e21510e36a830890cb1c9c1f3867310c9207e40f84d6a88309848c146618cc619842e6543f87ce1c5aa1ec5ed0cc94b9e1fa92e6a8770f2c36a870c904f209c286441b8cea106aa1cc3dd019608740a7815b010a4594a0f5431819250c2a1bc3f3284550d630b8636a86719d438c54318186005aa17c2ed065550b62f784308fb71f6c4465067a0ce1c3aa15c593206240ac01b80c5029e005a184c3cb06121c32a14c5f3085d509e2c9902aa8430f74a105425897a04ea410c78f1041508e3398718a843164c9e2541f81960874150829b02b65062a0ec0ed045d506e14d94198be2094aa0bc3d10ca21c3aa0ac3d527cd504e25c852aa8231b44195540f81960872a06c4a714a5502e2cc855b0b7150260328016868b19d443242a985520d12a03c31d0cdd501603590cc90cb219438c50d5a1aa127aa01c59b20bd) (ReplayFast.packedGroup 6 0x2c5634c85fd0bae52b49c14b0d8dc21124611820b041a441c5a18b09167e2cbc34c85fd089a115c5998b37191e2c34106820b002e00f4588809f220e2cbc01385d521ea2c540278127250e18aa5a1c20d0416441c2248c2304de117422d845519ae33846698699191e2d0c35b8ced23361c4c6744c8f876a0eac1068209021243241984b4399c20ed41d582c517460abc50946e19846082c10686e116324dac8838d330036044c6478d2f1686013403e876510be533aa71d24709322e8aa67cc3f248e30aa697cc8f16321b8461983b50756083410484691a5e110c31182c10212048aa51c04700922eac8778b8e9687044c00d820d0416441c1048cfb19a6491c2ea885910be42cc3b2842500ea01f426281c3009601245a18c7d18062f640db81d1299d513630d8682a74b335c41a8cd2991f09bc322936b0be2323c3324d33841a082c8838c2304de19445b88b69004234cc5bf883529464e945b68601009a45045e44d33984609bc34c94a31a654e960108835294651345b6536b98462c64370826f0ca20ed41d1829b26d61a649d28b7116b62dfc00f883516da180402694a300fa1d748998bc9289a53865b494dd8bde45eaa26c04d03fa01f43af90b326c94e96611936b0d322c6437093a5289a01349d48c1aa74b308c9d28835187d4dae6478c2316321b849b5801b02265374a2694e1274b4e9463054e188d2290aa6ec601009a42fc03e8c610eca217c31692710b9e174c62d8c6d298311d4271842aa6d7308c5b88b5b0bae007c9b592052947042c84e8c92a6d7308c41a8b7f1a5e17f4085862d247a4daaa50d4db17fd51362c685830af6162495293a926ea012c0238cfb18fa13845d353a799a642fc62d53a5a7524dd402580471a1e32045318baaa6d7528403e81c300924df2699cd33041608342f89107002e2da400c803d169e4daca5087c703864df6a6d8b52a6d71d7c3b290b310be27b4923927117062dfc2ff86030c8a2e1c5af86c522ad34ce105820d16da4814300804d220e2da401094c124e1323e58c8c23191e34cc0898b569a6709bc356868f184616342c1857b0b1234cc902936b254a4dd467d536b80361a3c02690bf00fa4dac635520596b62db485fc04d26f934ce13786ad1846082c10691071a662da45bf8b6d0042491c02694c09a67083410591070d1e42fc6708cfb0c0234ca85fc20d0416441c34785fd185634ce00d927110be1d9403e804d185d323e3708c3304de1ab46118469191d34be84e846918462374649c11102262d32647c209076a0eac10684430c460b040848c57a9722832595c05910fd1b86611820b041a2cac3708b09165e441c58e938326ea43dc59f8859041a082c8838b1d0bae464462b8b328dc31b846154c138c36434a370cc2304de0ed410583a3040e0834883829b18262d6c2eb801f191e216442f90f70eca090ca5082f9038607340e98b53169e00fc3704c8f841a082c8838b5b0bae24b48c88b7f16da315e2309280982717bc62b8c8f1825315e089820d0416441c2f78c570eca217c496917b18d5315e00d820b041201d403e81c303ae07340258c5717e6528c6284c8f8bae4e0c87e94d69827006c9c193a926ea1e9487b804d00961d9442c86310d1e19a4609864519f52cae6118b2b04dd309e613861d0c32324a613cd330c42322a609cc270c36187c6994bc9809a10e2595cb2b0ebe1d94859885f0c6234bc8944b2b965600849d285d5179242cc42c8631248e44a4a6b91910d1e17ec3018c13184e2db467d8d0318fa496c1ab9171174d309e29a85830b1208342238c27192614b46998b87274e496c5dc4c27a17e434c5bf94dd181d304e8698cc8979300842ea87eb084a46fc2628c27289a044c03a807d0386304c0258207191e48145e44c13982651361038b4f17060c740b981c303be01fc0248b529827081c104811300ea01f40e181cd009a5384a268173063a304aa70cbd9249e2efa5a1c20b040e00f40b84b2ba74a2c245958b430bfe180c5a391f116412d0e01385d50416081c317926f10b22c4485990f7084a46fc3bc84c516862c7418e803d02ed4e962ea820b040e4e94317926f10b2217c85990f70eca53845848b11004e1de421291bf163a13145a1803d064a05da9d2c5fb0bfa538c3af8859274a18c4948c6452521538e105820d216643dc3f58d2f0c62217c3b294e116122c443bc8b1d007a005aa70c02103ae01d4a5053a5967e2dfc01093a49a5f17fc2fe85fb0baa1a3c69790d3167d34be01091e3084a1314a7090d31a5d53862f69259247e34caa6fc64522ad53760e68074a9b7082c104851b037153662ea85d7193a010462a54d78bfe18baa6ac2450535534e2f794cd88ea10baa64c1d700fd531635a9340a967179435a84810c6d529e19c8a16a67b17a423d933ca6db1a443155181a98a45fa137cc2304de30ea41ac46925011f1e02481c500f109be1d183b5054252ac3e3826f163220d401a848f1855319e617844d186d20d600c8b09006a00cc0188b6916f62d6c5a78c6716ea20d430884850d5e417241acb4f16b62da41d1857b076216245c1832f09ee20d2633c5db0d3e1e9c3d290f721f221649308b7109064a045b6844d0c0218b23b6c4490c6109be5ab87c7295600640898c6704de01343b68be1175e52d415382bd190a183c12d94b30f56)))) (q (q (ReplayFast.packedGroup 6 0x32a46328b75175e30249d78289013e1d0c2dd89b3031210e239fc6e104de0114676807d0eba1dbc89991590c0210e46848b9716b62fcc04f80ef03121cfa684c6e104de011403e875d2266180421c876f0ebe34245ce8b6317f2027c3a1818901dd34262eb8601187607f49d4950729c1315e67a8ca118ae1e9c62e4b15a2b209bc005933719b633d45b6845b19a6537458a4a07a2b22ccc137800b187608249a39525140e336c62b8ba7228227e266dc45508a6113c68494d319b5281e3708b33268e16342c180710af616245039205228a4a92902c6e104de0114676807d0ebe43dca9292050cee0b3c3d38d1ca40b456413780450dc2082490293a9051245045d75145a28a2e5aa92cca1173a12646575347a2b230ec664c6450d5a1a1c2e0917a966709bc03693470756019c1da82bf008a002c61d95192a3a2ccc6428c5118e62d7c6648c78aa3b11849294b3384de01145998caf1a3a31ac5bf8ce11993116c9d44b3399da456413780450dc254943d8876500fa547415a89f92a4e2ccc22d8cc8aa4f32a422d8c9caa4b18248e1825b2a470ad45ce5521990a322c9238c78aa3f118487d551d975e116c5d1551ba4b62d5a9a3d51d19522d8c1378067173a01b463980452a3e4d1ca8d8caeaa3f112422d90fb1939547613783ab00ce0ed403682bf0dc201c4a8d94b9140d1cae39590bd0e1d546e1d5826f00ce0ed403682bf18765466322861b0d5a1a1aa8bc61d1639544622490faa20b00e4a8847fd8bde318422e858d0416160c2bd8589041a00fca7b8017254a01a43008bf3039a13fc92a87fd105a441421952258d2e2bea3a5c74b244954560d481f4aa27077404855118be20a64128550f823609baa86d16b04dd542e005802f04dd542630c8686a55311fc9545503854e540aa83c04d004201f43af875d216644cc9ae8bc8aa0b074c449477d8bc20c1c3be55038d16096aa80c2ab03960cdc141915304b153fe2f994c0a9fb00ec8b554fb876a0e8c103820d01a2035401c829ca9f304840178094a9ef082c106806d002d452e2f1802d22960902a7ac20701a911be2f5846ea9e70c6427941878ede1a2c12c80ef030e1cfaa78c5630ab610faa77c00b021153b65bd828f18a953ae2e8862ca99f33ec6078c8b18ce343aa5ac3d10e1d4d3e8238408a66f32a422a8ca099af116c22e8cd6a50f01b499b52618fca1012902d20516e948d69c19221a9860b828a2c49918d5450607689b2a25b0ab491091c2a21f0d9419b8a08829b45140a64c67839a13fc88746e184de308c5ab810f02262e4c02d8b1884df09bc370910718cd33c68a0912d089a115c678514199a6336c2288cd6a25b450467a51078bde00d423c842e98cf0e8c1da86e1295600cc14d8031003244b48838c23246a2d5c6158bc105124e0c3d087a50f8a43e49308c33090628046339281191e30fc5c98699295148d60198c1aa3db319c615514188963422896cc37220f1b8413786b521c3121431f50c9a706175c9874cc996ea0a246324b3396662da2649c5e50c79315e2c685830af616245b6828925492f7662882ab172d2f4632291ec968f31449268c64967f22cc05e88d2966f0ed41d594b496670a2462d4b2f860227ea354c5e50d5244b2590cc6b19924d545f34b1197ba075c5e84b09835207da54ec07d22a6470a507c04b246a470a503c12311a91b863708c371612308c13783b50746179435a91410536281c31c8b3f041a082c88383b50756185c30a861329562c84160803d055a4d045888b4716662cbc2c1857b0b122cdc29484f1099e13f454e4a0787460ed48a0829b04de1ad45848c2307564a1c16294cf140e12048708c56940f308c9438c93076a2c241d582c5041a082c1d191410536441c9be826f0d6a16342c1857b0b12281c2fd86170c2a52e4a7490c9142619cc87f4a07a99e308c9438c93076a2c241d582c5041a082c1d191410536441c9be826f0d6a1794103857b0b12539413594b9002e091401e84f129d2012c4b98a0700fa283c3ae81490d162f9c9a78b8ca9d3322c63e94e789322e62a72c46b0c75533e13786b5089218faa5ac2c129694df600d802116d14a1e13786b50bca2c2410683b5075608240848d330581243e615844f185d23a6943936b11d20b3c487536b85960b4c477528791ca23ec16c88f4a28309bc869c6b50bca19a42e38638a193011c41d87b10eca43cc697807c9a67185c31c4d2f9a5e114c2278cd69a5f334c22c8cf099db007c00d8b5a96131b845848c3699d301348a091f6968713ec5e44b1d8d5a434a584d2c504dd1b8613783b504160e8c10686e116122c34883829b29b92c362249281161a117422d845527492c36599844d165d2c263708449184609bc1da83a3161a0a6c584845d08b6115458e8b7116b62da45b6801f0bde4efc2158c8f169e138c6498b4d1706011c9c781c3038a4df258ecb15187e323c34c8ce9163a31845a18baa99d31a6462d8b4317452c7634c8c8f07460ec42f794d3007e10ac271832f163a2f145c68b4385124e0ca6194a8963b0ed41d58c8f058a081c58e8289172e0abc05e8972963b1a64089801b163a1dac87b9383172e027c02382af017e29540a08742963b044c00d875f0f861f1ca5482e1171e118ca5c4b158b1a160c2bd8589254a2c5467d4b09961a308c5848b3f163a) (ReplayFast.packedGroup 6 0x175c67085fd0c5a216442f90f70eca44ac04087c71976070ca658bfe8cef051c12144eda20a316a0c5c083187619dc41c818b0032008400f801d166630ec103820d153a035c14c8c5b178a17bc21994d309da31843fe8c6d168e450c424418b840e08340c5883f0216034241fc18b162a013403e875f21ee42cc61d86450162081c10680d705020a643d3883f18b61ab42f78664962b30ec103820d22d6047406b8ba705020a640238c5d00fa1e7c3d3418b987619140c58039006e002c14080c9162a43dc3d38c1a962b2c5410582090ebe1fe403e807f0222070c6178601087213ec84e81b9171a07145c74b15841a0824026804b008e31f45d382bd01fd062e01c8037007602c4103820901aa042c58a875f00fa0204026804b0092070c6698bd918ba31f460185d50316532c65f4b15987643dc58a8bd5274e316c34785d7048619a418385ed19c92c5687b90b31876175421284c5107e2f6462e89ed048633fc17c81470bda020437186690eca1b14347885f1a0617fc938483f83fa0134300807d169a1d7241ccc3b040e0834650804d0c0220fc41c807d0ebe1d9487b885f162a035ca6c862d0d1e19aa58acc3b05020a643d38c549073081c1068838907f0134103820d021620fc00c80d0907f042c103820d01a2042c58a4677810619dc085883f194201348b58019162b180405881fd040e00ec01c8c9d18aa035414087a70f3a1e9489990f9162920fe085858d0b0615ec2c48111107e2d3c87f916b16a7002c84e4b4f8c02081c34c8b4f22d6035400c803b00720a0462d85d7295d2d3e300804d016207f4010924710b2215c8598b4da2662c569b28438907f081c67d916b29fa035400c803919a60a0462e924721fa1e9a33bc0830416081c1048677107e2d3458a8cfb0bfa1a645a792470baa216442f90b30eca109403e8081098a011402481c3180606dc1aa8cbf03a247545ec4b4f9876082c1068cd30076005c599804526f52c5661d8207041a0134300807d0ebe1d743b290b321ee44cc42f8439169e2d4c58a87a716b70a0406b4b53816207f401d936519c12d3e61d86990932491c85f8a9d007600e49d34a9d840e083454e811d01a12d3661d820b041a006400f8b1516661264a048a9c9667163410385830af61624106876125492c56103820d0ec231aa54ec207041a1d845cb483f8cee020c41f95249073006441c483f80ca1cfe08e909c8cef020c1da83ab058219dc6508caf09321cfc5ce4839803e31543b0c29901ad1cfe104811d020919de33b8083187e012c103820d0d32470c89687b105021d9403e801901ad19de0418c3b040e08346398c7d19161a6485f8c51053200e406b4083987609bc370800b008a2ccc041806500c61d8441c883f0cee31cc5af8c7d17ea006c300807d0eba1d94899885f24aa5484a698c808cef09bc04180650ec230ec5998839107e018c02286e10c0619dc9be801b003a2d8c5b68b530e7e2dfc5a78b2b22aa174c5b291f3170519de301826f00c6011400586e1187601f43ae87650d16217c9428a9d055a32845fc8c670cee3294a69927119392a7613780450c061b8403e875d2266018c06d81fd19f6303c5a68438907f09bc02286e119522dd46428d1d00362a7241cc26f001620e23b0cb3304de002c61d876110732c5466d883f19e91d86041876118761914137806300ca2ccc02286e110722d6c5b68c7d1806006c03e875d0d164a148d182a72a12340a5adc6e104de0114599808300ca018c61d86450ec220e45ab80db003601f43ae913317de180421c867103fa2d36282939c907333d45ba8c851812006c307883900fa348c3ae95032a111d863568c3a8e7f2dd45a98b5f170e115441c408396661cfc0418cf5174e32845b68c3b107e496c3ae868b249a31f4a8b8b6d174e33ec3b0883f8892116c87d8cd28ec31a64985408398762ccc137804500161b843b084550c02020c034883f003601f43ae87652266217c5ad8b9d171e49545d58b4d176a534ca714b4d80d22e3c3388b4c96b709bc0348c3b09322d34a8b8c0e969b18040228257187646dc92a8c2724ce2d3458e8d0e969b095c613800b1876534c58e8ce0907f180422a8c3b03fa2d345a9951b0ebe1d748599133087249545b894d326fa4d945b440838c0211541378045001630ec1da83ab057e020c9be801b16c62d345af883f09321ec45bf87ff0c8a1ab4a6984392a122dc427e8b8681070eac1da82bf00e209bc037860108aa01143708c3b0b1a160c2bd8589041201f43ae87650d1644cc42f843909f62d6c5ce8b992386477487f83330c8a06ec0418bb926ee5422041c07d0eba1a2c67480831756079c5d04b5b88aa180413780450dc201f43ae9133087213ec34583ab076a0afc038806f1876082424c8b5b195e31cc32291dd0d5a0ccca8481bb196a33a40418ca503ce32625adcc3b249a53a435686888ec309bc022800b0dc230ec6548b75175e006c66d807d0eba1a2c3b08c0900d23214503c60f10751d8661d8ca9175e2dd413784991a3a1b8439f8b3300e205ec037861d0ec20a9c3b7c6ad23191d8661d800b19b6126468e861d008a17c43b0828104a11d8661d801b00fa1d843e2929105c11cfe599826f008a1b8461d83b5075608248ac8ced162a01f43af875d21ee44cc62b8a07054e0afc16280690e7e)) (q (ReplayFast.packedGroup 6 0x6841fe8364969f0b0416280a52811101605b821687370f841658273080a0e6c19a82b684ab00e414c8254969b17b4a6f4b478042175444986010baa4644010885910ae42cc89984250a762f2259bd0d704512cce31184470b3a2c868c28236963b007c2eb8892962b00dc10c916323c92c46098938a961b012c9424a638baa4b348f14a0f88da53e2499d0b321ee49f2487c03f25a523862e8928a914f11fc917483f805a178c212483b80ba04bc0ee81bc9073060c0c289e48ffb28541688a3c8ec3082c10681fc8d6717b48e046a98b6e1cd233bcb57021a2e4a276c5ef298109a637587f2810f0cdc152408381062c64134808700b6543a043cc3b09da021c41c8061220e30ac619844b185d021e134950b09da021c359826e810f0ed42c183ab0b120824030808700be017404282bf0a56283449986a884d3542ca8682692a1613b42c1858900c2017c044805b00ba14ac33b83ab076a0afc10488d51146231447081830d531d845fc426989da1ff413786e104d2018461d86a911b91d865fa82ab171d1aa68838cf084d31ff41378c3b0d521d8403082688ec309bc02d83ab00be0ed415f94b90ec11ff6a85916a8cd3178c01687fc89db19a427680611073542ca55476383022fba276c0831632542c3b184ed18760ed41d591070d6609bc02f805b057e20ec41c8c229077016c5c9483980be47b498a8c1e8ffb27b418393068ec7120c33444ed810613b42438b188ec31b8446a44ed89da18fa359c12122d519a60418b188b7700b42f1824084d33284657805b04d113b635a8c3a84d312645ce4083987613b413485bb010619a44874677a2d61b822ddc269089230ec041837b8c2a324a134cc3b0106179435a82690c2a5392134cc2f010609a461d84ed003e0084103820d0cd24df43b08c5a84d3013427680831876081c106826906f619a48b5811d01ae042c1408299228a452c5d1849919c10dee04192c5187509a661d8083258a19dc02686e100fa1d8c3ea875d0d161d7c1378c2309da30ec04185e50b1a0ed42c183ab0af6162441c82c50ffa185c034883b0b76181c5bf90ff181e4ebc04f91450e86094c093826905f22c8419981cb06f6100c31c86b31a6d20ee026807d0eba44cc21c883b181e13fc2408d0e907712645c7848109fe2eaa41cc04d0dc201f43ae91330d1609bc0328063107210e441d91c317ea120427f8c80907709bc0328063086a1204a6748398c0e183c64546779876020c354804d0dc201f43ae868b1846179435a8677286a1ff621a94e929724ec233bc04d0dc201f43ae868b04de019461f91c3183d19a623b925289db308c0058083076a0eac27686170cd219dc162826a8e7f0ac40e891b10f4919de005873f04dd19a604184ed0c2e47ac61d44ed8cd213b461d8083258a002c63e8c8b166e539a334c4ed001609bc01d80831876095c02586691a5e4b1459b94b90cee1d7434591c304b6183c67d4677801609bc01b801900fa01fc0888b1103a62eaa334cc3b0106002c13785e50d6a1204a5985c70cd2032435a84ac89db020c00590f28563178c99441938326229c0a288b8832705240a3889e831718542f286b529c9020e0388c3b076a081c1d580830316112493f9527186e115422d8cd719a60ac40058019006e00e45868bd518b6338464782c50bae2e8c0238111055e25cc2768079141e1d7c3ae8c7921ee1dfc31191372172090c87784fb066605040c98bfe89db070c0e294a0856330ec103820d29ee45ac06b8c79023a0a0414c86031746316c41d801f20b21e9a0fec039002d062e61b80831876062c0fe8021003e20e427641fd8316020c61d867703fa0ac458a81fd187610d4a7b8a63007600dc01c8ba3193a2f5462d804702224e9403e81d30ebe4e3c87b8b3319c90ac6041818b0cee07f415894f7007600dc01c8c9d19c21a643fe810b022242745d142b18106062c33b81fd187620e463c873f009632745d18111056201f241cc5ef26cd0ac664e94b9107d07f661d80b103fa081c106800b008a01b403380d722d60a64085951d18b601f463c82b1174519de0c5808318760ed410383ab041a107433b88390016011403382bf2a3245ac06b810b05020a6403e914b18aa2f7441f48398cee062c0418c3b10722c561da83ab2a321cfc15f48398cee175420e818b01060ed41d582c1107231cc657804b295600dc5e69149194a11a46479523141920e639f94b91072011c41f8a9d822201f241fc75d0eca1a2c42f92852a4120e65cc883f009621fa33bc18b010601b4a7b80371072042c61181110cee42745c64677962a042ca7b80390c4601b42ea8111107e2a742fe869910b2217c87190f70eca133c33b807f213a528a58ad4f7007200dc0368a631622042c103883501aa0a0458a8047022245246524b15972e42a45d54b11979a04445c648398106062ca7b8039006e188c2ea8c3b10722c445e69247163a2f9a588c18b29ee020c01c806d16221d7c85990f713da1fac58a8c3b106a31846898b338f4e17b4140917a962b01b41da83ab0e7e0b149434b11a9ee00dc01c85d51072188c036807d0102011c0e994a314c62a7641f9247184520fe2c685830af6162439f90fe9073002c104885910be42cc87b8765084a01f40408049038619dc5df94cb29b62c4233bc677298d1ff61048c5b17aa) (q (ReplayFast.packedGroup 6 0x4c9601c9324aac311b4295555f807a0362aaec039006e0c9aaadc5171e292b4656886f315f95486a9087e2aab30f9ca11429187820a42a08d5512822034a149c3c10525555e0058170aaab0cac01e8328aaa70b14160806522cd5546008800b01a5553e1f9822a97470fcc5d1554d87e608b2aa5c3ff082d54e6a9c8033064d340e0ae939328a525866818960aa931e4caa3d049224555161e99160aa8717ac2f3832caa8311cc196553f8ce2036c16146678bda199aa9ec06905854b4e9698718aa770f6c378816b27254ffe1f993feaa730c9ca938250aa6f1bcc38d51e78e12479aa9ac5c70ccd0cfe81f833f0ce2515a19fc3eb0402411481f822d067e036c3eb8271058906c60d881ab002d54cea978069057d0cfe1f68bb5067e08aa178c70705e154c601b8039065954be16282bf0c3a09b2a96c00b020554ae260858eaa530f0420547958f2a1e140ec5393aa4e4e4c193528b87e6411481f928aaa4f0c9c2fa832aaa4b1ba42994ce985da33a2a91c03102e1548681f8bb4aa3b095c1b3551b87ce1c8c205550f80c606daa86c59d036a08eaa85c61f0df954261fc9084a93b52741b452dda9c24b741b455078b0e15e42785077a0ee10221a2c2d507e20d129e2d4a3005e4f12a81c3c3028a41a2a80c05b00be0afaa7ec1a5288153de219938100760a6a9c7c3d9048a4e3aa15c3d9048a50aaa75c59d036608eaa74c0b70425539e2bf80c5015d53961e88404a9c71cd404d529187e64a44a2b53a787e64e9a93ec3d124f953861768364a04b19f481254dd8d6e0a7aa6dc23700c64132a6cc3d902ce033410e54cf8122528c018821ca993220ca63d03f187d530607094b98cfa4fda77dcefb1c860ad478d54b38d623102a51c02f0121528602e81b6a93f00bc049549d8c42019413553b187de1c7c9d85495801a03faa36c3f3187e063494854399ea23d4c3488f4ea86b0c3c1dd4ee39fb23b8c0e58dcca86701740de542b805e0a6a9d3c275057e425c06d8671274e08b2a08c00f0379502613182c0a7f3017c96e53ef858a0afc30e93e180be09b29e6ce211b3e043473053c5802203429dcc4490c5d4ec633a90d7274f4104a2b53a589a21c3265dc66319754e7604c8d7ca71f033414d50738a7641ca681caf30a8e2be2378c5951a051bb637686f1255b1d04956538b87c20ddc204515da2ba1b5a9bec7391e414dee1e2870ca6d71ce462753658e7a3cc29a3c16506594cde1c19514a65347a4202531587861012988c5750a554c3601d84f0a617016c03181f2a5f3079c11b52eda08a0f9469152d399e22272952d0d10a5d4a4e0d3843b0a5d4a46820822aa5172ed49dc822aa50b1e2416b87e50815496e1f3925aa1b3515c86c822ca4fb41243c48c370e1e02c43289318a4cf1c2413c83baa4b7220c4478ba319e148be0cf9292a40b016c04a51f383f607d48f8c05d012947b62ab84b9233947ae10582ef20d5461607e9184a3af448c9e68cfaa3ab09148b64d97a09a02946cb45978b2e163a8e0c6dd065546ee0aa8167002d46de1968bf509e933ee32f8cfaa3630f641d7830f0535461607d8016a303054400b474b8e9627b28b5c3290656458e01e8250a2b30bbc00b5137858244dc162515584f60b228a5d02b221a088a8a4d2d9077545161f28b8381be2e0a8a0c06523e144de032826ca21b00dc06950ff844640ac01b917890970b5c42542f185e20eea86bc0dd045908be0c6822e8e0317142e0870099af335c19750a9877609e42e64d0987b2342283cc247053d365e11b904d00c6040a69bc015037934be02f82669a47037c1164d13848a0a7a687cc4d20d9342614e830b86160eea681c16b044933fe168910c977f16545df4cfb817212523f0c65f0fc133d61f0907899e31fa42044ced87ca08b2425c3c52246212c44783970fd2102a674c3fd0775339613c864e98130f6c6044ce1831a08aa66dc6550e1d335e1d782a28fc302e414947bb8fc21eea669c15d07b6089265fc3db205532ee1ec824704ea0a7233fc67f0d02173265ac3ef1b2d32be5cb9438994300a49c74c998c064c425f3c72517cd2d1e2268b4694c711745314c8b80965402642c60329d53206103949498fb012ca644c79804a4602639c5e3261931b6025915498d717cc2154c6787e250ca599c06d166523862fe88e098cb0b449b54c61897251b23e3c01d0f8d31761e493f880eb006c03a4c5b88ba4bb262bc02b2375315602891d6825b080c0964c51879a527261fc3ed27c130de1e88216941f01845074c2f80b24ec2613c06b29b5307e2fa949e983711648f149ed805627b2388c3cf0e21303e1ee93c4981316549f74c038bd6094a231c06b08c52ffe02b91b697f30fe48da4b1187ae088212ac5f104a90c4e1898b10921f17cc4874bf580824be25f9c06d226d2f561f99045207e2f525f3d43717bb439c2d34bd987f2521a5eacbb504561ba40bd852c979b166c2b085b8978b43ec93f829a977f40ac11180a5218d2ee60b48224976b0fcc38b4baf87a21e24824906928224a625d5c145174f0f448344ba3a08a40fc115833b0e2d2e8630f851f08892e7639485a497330f74a154b978196514a5c7c181204d2e365b98b710b1d2e1e1d4839d05392e0e1168d7702312dfe1ed8220829b027c011814c96db060c1154b658b4a2d7e873871696af) (ReplayFast.packedGroup 6 0x8aa5b6cc5d23d22db2ac9c2e72b2559861ea92e6acbf0f1416c865720ce54a2b2ec615087d207ea1d86d5103d593e1e49068a83f0fc45b253fdac9e116c22a8f9ca6c31adc3544c8fa746323a117c3eb045d48ae1f893fc979b16445e651158bce34ca3dfc3b5010619441d182a081470164051439b8f7e0e6a564c063159141de0169360830f013c0c347df87da1f7a3cdc3f30f353eee1ee941e945705ec515497d878641da48ec91d0a7e25f27c4d1150b4939ce49f853f14fd39862a4922a9cb33e2472c8e73055a39827c4cf931f763e22b2dc01502e159661e68216acaf004400580d6acab0f0c1f39077a0ee085a98bc151262d57de06e95f6aca71e2461b80b107b20a841d78baea07b2ebc61b83af2079033e008800b019d1e463c885a6ac97188c2e656259086169aae7d5cf2c4a354c0898ddaa79b4f346add64b1ab6044c6f15651a19e14a2b27cfa1089e3eba66bccd7085958f67f58db12c7a371ab26cda11b3611346ce44458b821112b25c10f0222353ab24c5850aee13ca5afcb5f0b4d591e00a800f01a547561ec829d23aa0a82b22c3e7222d54c6a98916cac8702ac1dd5641875e0bb489b46f187b61bc29f9c0d1048a4fccaae49c7938e244a0acc4bd02b133a61048ce8ac7f46ec815563b853a00e40684febac763fac2278ffcac7b11346de563b88aa116c7f04f999f3226eaa8dc3c52a353e667cc88c48cdb17c4336531789824c5ab1cd0fb085644742f9832ca2d745ac2e486dcac6f179c2f58328ac6b58bc21644318bd210c256bc6f315c52556823952892a725544a9853f15ad25562a2853712a9335e0208cd6ac6727c429b89f2ac630ce4518562f87b6059c01d821ca2b30f6c8ac91bb065558b61e294b0a2ef45dc294562b816e259a4e3c549115d0bbe4e38c5112d505661778158ac0b17c41a0531785de4c5aa3cd479045157b618c960495e357b429f854915e14b6e96d88aea1530f64854562994ee31444d15181806e46029fac3d927e9589e0189181012d5896088810f1a8d588ea7d826eac430184b0fc03301291e463c8822aac3b51e4115431580664812185c3150615586e0f9831903f1586649b85491489335e1ec803b007e335aaf3d5e712be14dc4ae5617875e0e8419755f3abe62b8ab0ac4452c271724261560f85de583ab08c5450a922bb2b07c151027558369c0832eac17068c2ae852aac1317ac95b560780c60194a704f9985ae26ca74fce9f1f31581687d831b09e93c1e15782ab1e0d580e40585a6a937526c48a55f58b3e4baa7ccca0b2bea27fa7c9c2af05563e4a74fce9f1f313eee15a8fbaac0317242e086dcabff23144dac9bb05a226d27bbce21051e3ddaafec3e50b4e1e4411655fb814a00bc06955f992b2151456e55f787de51eaafac2cd11b557ce29b8adcabe30f94a3d55ef86ee2362af6c95f0a7a256a751cd991b3e074475155eb86561b148e0d52723813b467688d9f038a3a8aaf3c53f0a8a2bda7ccd5e711a93a7e16b82d113f136667cc8d9903a63a7aaf4c53f15c534de0088d36a88b197c1e79444abcf0b2c46955e58b2a303aaf1c013001605daaf0c2a1007a5062ad4c3d10f12412461b870f016256a23cac1830f2a2db2aefcc672bbb422c66d55db87760d2415f55d982be0892aebcb0d22a6316aaeac5f50dbd31862ca8c608e7f008439f55d380fe1e7c12055d18b2a088aa4ac05b292a024a07fc0ff2a1d5716066815b04390d761ae95c4ab9f37e46be810d1c8554b6006952cab9b00340058100ab97094c00985c505ed5726ab29432ab8f00cc04840ff802a004c07f5141a28214baae2c1352b871b3417b479781c21e5a133c2671a5e01a40f8484f909e30faae0c385013556fe0c68346ab7b069c02d81f8977316541ee80cd177154de1f69536a1af0fc486b557b87f655ea775cdfb232e3baa7c5c2b51f1556ee1e2870eab73367c6d084511b395476aa8949ea427130409d83b30b1d1b2e30f86ca8f7b120c90947978cfa127a172c00d002a05d215bc7930f2e1da43de82e52a3a0adaadbd08f247d56d61eb92ca9503195432f8a80a6534ca469155b38d2e3c5aad8c29b0c8a56be2f88664ab5b3c6478d86911e2d56ae00a8013020556a6328829e8d931b2436f556f87a255baad3c03702dd569636784c105ed568e1fd9096a5a70f9c96955a188da024aacfc89d0e31567600a800f01a1436600a80d08613411481f90d8832b1b540a3830883231cd4a0a4007832a001c0c8559b828e3a4aaccc3cb19b51d5eaba8757287522761e8889cab2f0de483b8c5c913b225444e8cf1aaee33c2552c67d0ce62a92acac02f01a10d1632a8344ab2706141a3559187f2563e1ea8416ab1b0e84aa9558b81aa37e2ac4c6c50df9561e30a85ccaa1b0ff4a8652a380b24a8c617557787a255daac2c4bd09760bdaa4ec03723150d1e1f686f3068e30fa5abd48b034252745ab558384c20afaac0c275210255fe14e8039180555f60198252aaf7411481f928b075e4362abcc5eb053d55de3c4904920d20c0c94c55758792052483455738292510a1f0c3e1081142361e887892092423286cc3f321b155c6018816eaadf53943ab8cda99c30fac670556d8b821b7a846cc37211a1c3aab5c3ed284555a68b6829aa5ff010497f556787ee104aab2c00f00260242ab1c2a1053a))))) (q (q (q (ReplayFast.packedGroup 6 0x1462b48c8590c61542e383950aad1f11344f645198c3e146437d568d8baa116c8f7568580820edc1d29684ad171c1cb4552018eba44cc900915ead170c6caea51ffa26617dc5db8b8127364d9c08e80a51a2233f48ff925500c63042901c69f19091c0e643804b1956347c8e187b10eca49145bb80390ffe18242fb939b26ce342c67b849924aa2ec4605920300c6006c00e8b770e062f8ab44c709076e0eb430d93a3057e1a32b43c69522595a169cd94d30541480e643804b19560edc1d682c11a3e470c24c87b117621d94031924500fa480c5bb55878e0e1bec37e84fb06664732828d05115a947368e6915e840b1c2438395868407080c1028748acc7075c61a561f83ae07445ef48938ba2224aa26c6030096215c42f868b22661d948ee8439030a305a271c4e30db94de60258854a1d31c24a264c1788b64de2382c04b0e121c1c70985cd0b9e17d4874961f182e1c1428c9662982f021c60b56638e0e16042c386fd0a59587e87487071816349466e8d2103961c14010807f0a321d7ca74cd0b2166306a874c70721d2349466e870508b2146468550e98e0e117422d8ceb21d23362a61c45508b633529b6c5d126d94f4e6858455167138f61a185091c794d76677844f16954cc65a48d05089e33aa993c3a5261f0eb42088736a57b4af459c8cf3089e336295ed2bd1662114c66a52bd8896116459a4c9980a2326295cc52b0dfd49b666184511981416629692aa9c7b0ab45464e3b8d2e32e271ac51b227d38b67168c309c6738cc226845119b138ce679845719a938b62288c349c4b30c4224844d21f630b270dd1071a553866660805918ed11c623893269c2f07748be4e158b821bea709c7090e0e17dc2e64df78e121c1c6fb85cd0bf6186c95e892d19c53836694924719bd37de2f885f51bee180c6448c910d3e49b26fbc87b24be34aa6f9d10719f137a68838d0c96f31a2c9268c8d093231fa5bacc21184a49345ca49878baa174c67348118c1e315482c85ba901b1abc40684a716e9203640684a701aa20446a348dd80b2451a408c4a701aa1ab4250868f250620444c3805b25f623745bc8e311c3638b42ea8de896f3174406a88dd16f237fc6f4c05b0c0218b442b91ff001a48125bcc0d51bed237602d92fb11ba2de470b844d1c292de65bc8dff0c06174422688611bd137ae14582409bd3180c02d8c2f054e040c0068093225e07bc6f992091c492de65bc844d08a238a25bcce2708ae38ba5b4c5912cc52376718844d08a238b446e8e38930f20442509283094e03546fc86af0d5a1ac4347898716d237a401a842f16f2173c7188e1b0c02379a5bcd2831bd243ec2e88b791c1a4ae46f34de99bfe11346fe4b798ba24a0c1458b791c2e180c6f34b798c0211342288dfd16f238646f3c86124992de601a85ab225e08d447880df13992da66f08de71bd611342288ddf1bc653fc3858de8930f129c06a84a10d1e2da42eb8b790c0628043168de710b20a2c87b898696f3175c70d8e1705161804987898696d312843478b691c36379c7098a0121f617547164b698d1e17445b48e171bc228060288a0096d3376c2e8868f00a637dc500c2ab228d20462509283094e03546fc86ad0d621a3c40891711c6628046fa860101aa175c316885910ae217485990f7226620b44c3828b16f2379c029843916d200b49ae4b6980be167c5b48e2d1c7200d42168093098a070c2a84987930e08fc12085bb079200a49e98492940345c47188e0f05162802719ce3b08a2115c71a8e311c4e00d421785f30e1638ca71dcdff089a2da471c8e3d1c5200d421785f30e1638ea708c28b1c2145c602f961e85c70a2c17185ba96d32da401a8dfc85c7530c1714b6980be024c2b0842d1bf9237601a80930ac210b2408c05f22e20af408294032661203625380d51bf253a425380d50d5e1ab425086710d1e20340268b692d0a180446e81111c0a37dc2e88c85228e215c16691331022457ab42c4a70d5e2dd606a8e0296d31154701480d894e035435784a1101a37fc30d9281087e0044005859922362da45bb8b7516e238dc22c96851c552dc62d8851496d3116c22e8b710b62154c2168b6b16d214525b8c5991c522dcc5b89685885a10bc27588bd8be6412a406c4a701aa1284b4288eb117a197c24a880d0f1e3142b42c1111bfe4e8c6ed54e9894e035425090d11bfe129c06a8df90942129c35780d51c065a1408884e11bb520464c3849f03fe20443c488070fb253a424984b321c55a1622a88dcad071ca4a1f472b8caa1caab40c5d5089a4642b3fc3d704394eb618793ac8e970c0c3a551478c06451ab3ec675222d59ee1f2911eacf30f3c32b872aacef037cafe41798fca1f9c3c49049101605e494c56758b360fe411b55d387260da2992c0210bb61092933c28b2ba546ce18d9324a0d7008430091b324e13ac61ec906b24ce1a1a27cc05d006213e2292c525102916f62de86d68fa31f448ee4d6d9d6237340ea8d6c9d63075c0e88eb08f53016415691c30f520b7ab39c3330d164772b38c05b0125491600d9244acdf007c03e566d809601f28afc60f22bd59ae6cd844b1b3959a62d390e71769599e1eb95d0accb1664a0955578026555ab31c4ef0afa16e2a4cc5930449412e2c88553209542b62d090ad25314906a4c86650e1249028f4cba723d2) (ReplayFast.packedGroup 6 0x17324e7c48303d6025a31ac63508fa17c44e78af50d221a4c5774af588fa346c34b86a91a59273e23e86350bea17c42e7860b04ce0e942bc89cf1a36337c695862910b2215c85991332d1e2ffc24c8be5181a2ecc01e81e1025e018c00b80a516fa009c21284c5044603624e7c64308fa18d42fa85cf0c16099c4e786a915ea15543898afb1a4e34fc36992ac939f17d42e7863508fa099c4e78b898e262bbe3548d26939f190c305862910ae44cc3a086bf0dd62bbc5e48483168918d6305847d04ce342c66c85d526ba17c42fa8d0d1a2a1a4432186bf255911f65d884810bd610d438487070b020eb42bc83b30b0e11f43748529141213bc31a8cd91a2a273c5ef9355149e1bcc2e68a310c2e0d9a4e7c4d3149518d623e8581086a2ec424085870dd214a427e8a4e88fb2ec4240847d0bd6099c5049331004218d44e78cb71eca345c69e91050d6a306c5c48d330fea044c64a87672cd9273e3848707139d4cc621a87070b02161c67586132242561c63d46358bd61c2438389cf0ca22ec424085870af217ac50484ef08fa32dc68b8d3d099a4d7430886350d2a4cc29aec7090e0e173231ac63514912826383938714114cc61338ce31a2234a469a80210bb647dc3fc90b3237e315c95ecd31270e2fa28f1cbe5270e34aa712cceb1eca123c5c44bbb99de34648f18d3e9763099c522447d8bd638f423e85eb090a11cc5db8af7062a5a8257bc3b7074a2ec223ec5eb086a16042bc8587166211f45dd8b450c7e18e4240861309de2ce42948b49099a13f457b4bbb8bd61c1c9c393411413541c36e447d8bd61c2438386af0d722d0423e8b49139f184c2e6447d8e262d2a133c4491412099c23e85eb21f64af495b933117762edc4e7935d1c4a1c4c5a04e3d8e121ad43324e2584ce112487d8bbb08fa282495e89cf26ba17ac5db92b72662113c3898ce29777099c22490fb141211f42f592bd256e4cc45db89cf19fa1c4c68349cf8b6e273a5dbc611273d273e35c873488fb11f461c47d1a9862cd42268b3088fb28247124267941211241db83a50066099c23e8c03049a4bfc12985f1139e33dc71987d101322ec609082a08fa3017c02e8c0518fe016c5d48581075a0ecc04281ef0fa233024e7c47d25fe00cc601826700b6017402f84492d4e048404c8c2d075a0edc15f844d089632ac5d88c871a160aac0f7910e88fb282422483b7074a11f404c81211862273c2268c2d17ea441c1504b9fad0a2fd24e7ca0904ce016c02f805d08fa112404c812118620edc1d289cf181611cc15091071802112ca628c06939f308461883ad076e0afc38487070b020ecc2c389cf17622e7c2f585cd0c2618441b78533177638f45db49cf98621c243838c390bd61734308962688fb0eb4133805b0b02017411d805f14121c241db87070766021423e8ba918fe3014a798cf70bd6173415f8ca30c260aac1b78d05068623cc06f89cea9e7099c02e8a09180a017c63f805b175202142c083ad07661f4466081ef29e51f4611d8371066e0d9446c80df137111f613381c305f2017402f952708a21134b5583712d5a1f441d283b3180e11f460056ad874a0ecc6418c7b08fb07ac23e47d1866e1f42b55c3a5076653cc0f781eb197a11f623e832aa9e7282422485790b0e38cc936936f083253caa93c26700b6549c61c86112d432e54b13c4991881443e6058c87075a0ecc8878cc4aa4f0eb41db826700b6017c15f80850e121c1c2e685eb048e32ac8428e9e84cf11240198095076e162c1338f93a9f25aaa133c0330892025c0e1809514121c241db858b0e0e0e942c083ad0af20ecc2c38017024a5a84a7c811f2d4e0be4b13813b03c6066ca9c95272a5e0a842e68267220e38ccb568cf31a16329c5c68cd9175a320c3088f93004e027c95156adad5a31fc5b78ba919aa2f6c02884cf02995ab62258b6b174a31ec64f8bd70046027c15592a2ad4f0edc1d2824d04a617c415056a1a35e487c09d4a0994125444616485383a6214a41ac06d106948ce90382a094131c241db858b0e0e0ee42c083ad0af20eccb5085d508b65a9cb2586cb0b9a17ec30d8a09008a01ac0338061087a2c5c1b782c9161e2c8c5a48b4106860ad4546825f0cf21bac9194a09ad42116cb53964b0892115cb568b230e0e1c242e6861b0b0215e42c583b90d962d2459c83ad076643d458b836f06862d0459183b7075a0b045048b28ad5b1c1c38485cd0c36592c1db858b0766161c019962104a20a04b5491af243e04ec00b94312d57047c05756a98216344408f8bad194e320c34c805122595a9eb50845708b611242dfc5f50be217042ea8331263a0114035806d00c22c5c5918b39167a2d1458786032d122d0432182b50b7e14645a445bf8d7e0d0c2df96a58f66097ab51c3b70b160e945078097015e0a8400b931704995a86b4e8c38ad3f0be404b81c3076e162c1d98587023e04845d88b77015e014400b9627024a04ec5f1814d235e133c685569d8bd60812504c2ad141152ee85894bb17e548f602481cb182d2fee64d8bfb0092072c318923d182d1fbe65990ef0c62329c3f78858ad371c2434786910d0632c2b25c7090e0e592ab4cc6530fe55a5e1d283ad0b6e104439c56958e12472c318868f2d2a24b43328d28ad2b1c243328cacad271c1c31086faa6e300f49b845198e0e)) (q (ReplayFast.packedGroup 6 0x11f413380570d0a173c643825f0c662f8a12fc25f19b9173e2e78c210d0b1c1c312c62106ae1bf22e7d68b130e1a3c13385cf0d6218943428b2b2b0e338c2e0968f0c6a2fa2342c267193e5a3c5e786338c6a1704ac346258c024b322e7d68b04ce1c1c2e7862522be13ec37d86ff0c320ccc4314625930e18048e34057883211f413387090e0e1aa42e786250c021b9437d86fd09f61474199835700ae016446e915f0d0a200415396a480af31ec5e58bf713da015c31946e584ce11f420c86a90b9e15e42c3968b09ee189431086190dca31ec5e58c97191a134c91246e58c321064b45826708fa1aa42e78625130e180446e83330dfe13ec8af87f90ffe42cc42f86e491bb1064b4586a910c747744c3860104ce1eac34590b310ae1b96372862910c61a5c658462599ba2f8c12fc9ed0fda1a2c89986250bf6188430c8c871a3e01648af84fb04be1bfa312c7070df61bf427d835722be321a2e7c47d04ce18d418c81ed2776173c2e085f1071e0d641ab88550c4a561c643485589062bdc04c46258c021c1c37d84fb086a35c421c87ff10be18a4ac38c890d3a325a20cc1d908fa10d413387070b02161c6858cd91a2e1804b458d15083218945ef86350b821bec8b786fc8c4b10d438385870b024484641805913da1fb4345913322be13ec91386ff1a22097e199867d04bd1066b458d1519b2342c13384190c4a21545ef486fa242320a42ac2670af2161c9c3831909de34543c1ca3f0daa286a312c68f0baa31d220cc68f19b2342c2ea82670af2161c2528489083213bc68a862518ea2f7a312c033063207a4134d56502e9076623e84350c4a1a3c1348bb103b2342c46e848883b32ec413486250d1e182c23e82672d16120c43781d916762d142ea862910b2215c85991332d1e2ffc5898b170c6a07b49b884c5183107663128269176221bc250860b08fa099c0ec863503da173c3c18d3910b2215c859913323de2ffc262937117e11e0e31a85cf03da1ba421a82670b02161c3c1853318162ffc3fc90b3259247ba3c1d68b1a4218d42e0831903da430442a8c870fda59cc1c741d98c4a09a45d8886f2d161284305847d04ce15e42c384f703b234845f189ed0fda44cc5ff8bc9181613ec0f3856883b30134b4583710c16099c2ea8d3910b2215c42f90b322661d945ff8bc90a06305c583968f16061f743c181d8960f2c1c3ee88410b462942437c4832d161284347860b08fa099c66e8b31130e18a442b913317fe2f2460084fb03ce4b24133968b08fa33744c3860b0d1e18a442b913317fe30040f3848316622f2427d868b10b221bc67386bf094215e42c386d705f2385c27b85689c2f079c31a85c121820e3c63d833323b934e634782670c5131d696689ec9833175413385c10be243045f68b451a5632448f7909f19092fb62ea86bf0c522164859968d2d322cf2587c70b1a4d21562ef826713da47bc5f184c526e109a6312868f0c1611f421a826704d22c3c6858cc30baa21543148c8310b2215c859913317fe301c0348a4504ce129424495c703ba2f7c4f68bbd9a2a28262fa8a089767123c5bb4a33880628ca587cb0f172311f461c4b0f84d218942ea868f0c16099c938885910ae44cc5ff8b0f17fa2ecc5968bc90dd62fb466886b70d62331c66586430fe52c3e133860b0d1e49c442b913317fe175442a885f0eca2c3c3898c4f0c161a3c133927110be1d9442b913317fe175442a8b0f18321adc2db8bbd172130665d98bf09723099c93888590baa1c1c1d283b3167a123c5c88b0b168a00e42fa938704a62c4c8e084c521c52ef6305868f24e2215c8998859216601348358bc92d1a070c27d92c8961f2fb4a5982671a72306464b8bb309c232e45a58bbd161e008454e4bed84ce0e941d6871d17da1c8c20a8a3297db1c741d283ad09422eb6391841310f509a63128267074a0eb465e826919de104c64f84031466128443dc721147109a623e8cdd19b2189430582670d6e1ac466f8c9f19c61744321887b10b2215c8998bff18022ecc598826917912e4632186bf0fe5189631286a918692e261b3913090ab016442a48dd806633642ea860b04ce15e42c3841909de3454314885910ae42cc899968f17fe2f7c60383191c2d189623e88dd0c4a32ac23e8aef1a361a84529462591ba18943848bed1a22338c5c495af1a512e262ea860b04ce1a74314885910ae44cc5ff8c1117662e245a04b0f809a015c0298bad161e2ecc5c84bed8c16099c38486890d060a9c30e8bed10ae4ab463d85d50c521a8c63a52ad84ce218c71d9190a35f047c18a4e3b8baa327a5f6c68b185e31d43518a52976700cc24191ae9713182c5e486eb2d312376312847d04ce1c246938d3919de17545778d2d19721a7c3448683054e187446e8c9695df1c24ad7462595de189452986991c751b9669f8cef2d1e2fb231ac03d26a5189657786e90ce211f421a86350c4a170430582670b02161c3548cd90a5217543728b891a1a1a44314885910ae42cc8998bff180e01a41aa910917be27b4b458d1497131c2433246e58c6a170438486650d522bbc66c85d50c16099c686864311c2215c3728d1515eb1afc3a046e58d52343424c8bad19b218d42e08707074a15e41d993872a0e1b942478b732726029408e902b27e52bbe23e8b891a1518d638487070c6a) (q (ReplayFast.packedGroup 6 0x1b492783570886111c234852c800302fc2fe80050d2217443288267091e03641238b0b23662d1496685fd04ce27b4589863505be13348df8bed00022d2443f925116450b7e59c84690b7d091e133848f0bfa1a44328924710b242cc99284c5048e46cc622826714c627b45e1826706321e0c2348c34848f099c1db83a50542307c5c289ed16a20c649dd40d9800a099c24780bf248e215c42f868b0eca091c06c8b0b16ce48f45aa82df054e0ab49438b6085bf01ac01085fd000a19441338b0d16c2188c858964b219e43d422383330bea38945b984fb25d22e12123c2670c4e491c42d87c510b242cc05f85fd000a1a4433883b7075a15e42c3932521c6091c589938705be19b423484ee85bf194451f8a490cbe1aec25082df08021ce206cc267248e216485980bf076e0eb406c866d08d22ce43f584cd16264e1c5a24247854e0ab49438b2281b3099c0028691248e216c3e280210ce202fc42f876501b2091c08886270ca200641db83ad0dca18cc3b592870c4642c40369553291a111a3b5c671076e0eb416093ec8eab592c5e546338ce21aec38e86328dcb0edc1d6866d8ce219f486882c1141918ce250849d0eaa211c2d38a50848f197c33e82e081b30edc1d6810b023a59b403e82c5008e4a1c5cd40bf803230c2002c019048e335467c910516de18cc67b8ca3017e33f434c8005166a581414085f10066094c13383a5075a491c42d87c529522ea4577805b023e1adc18a80911a0e1284a2c8740800b44145b7863319ee328c1338113000a491c67e80bf8d5a2bba002c5d5220a2dbc013826710b2217c859876b0eca0364212807500fa0a0426281c3000a012405f8c05041e0514aaf8bda8c6717c471e424784ce1c24383969d048e337468d91050be22ddcb2585cd1956009c64385fb0c36347c156862f167600cc030846d2c425a7c129462f8226012c9a242478e121c1c2bc8587048e186c2e686830be217d43588cdf1a5634b420c846909423434277847d899a1c845234419a1a25a22124d1bf213e44a2123c419048e092406c8cac8493092406c8d288493099c2fe8699248e216442f90b30eca03641248021004e2cf45078b7c849303642ea8267084a0924128824d0b8217d469589ed237e2f94686831908d243bc66385bf247a3032124c267074a15e4019803d0072092459e8be5044a2df42348075028a25e220cc267076e0eb466f8ce3193e17c4b258c7b05820ab44358a0d009611b4598424784ce091c20c8e0d0be2592c6fb44198baa099c9b98cb0848f1c242c583b90b0215e41238cb1195a17c43658cb715de1adc3898cb8848f215c34588592166099c384858b077216042bc82471a5244142f88b812c961b2c0138c8d1a6a468c60890f51a221fac8df92bc848f216485982670bfa1a641238a4308d211b457782499a1a2cf43f58a6323c5091e34c85fd10b242cc2ea82670e120edc2c5870707720e942c085790492187c36586610bea091c1508d2b141e2cf453191ef1a1a1314234878284931a6442d87c510ae1a2c1408249083232547b282ad0d6e0b7c3918d4084930edc38383a50b020eb42c392870c4642c4036964b0cc20924868844705422d3c23481af0a5910661db83a5075a0b0420c86b70542322450782ad161a2cf220cc26708321c4c64b4419855a2c34506871308da2d2a06cc7090cd9006600c853514122e4430080190a6a11f421a82670e0e15e42c384ef130e1b94673862f10ae217434591330faa4954600863309a22f5c06c848916621e0c8fb8bc905f20c6467584fb0a7632f420c837d0b824692319cce70a6a161c2bc84ef04ce0e941d98a3f091200cc06c8bd710aa18cc65e4855876e0eb410192f5023e2dd2372cb9100322d1c29a85870af213bc30082670dca13342678b4517d603648948c1510ae44cc92a46e5803214d42c3857909de292a319c32b06062872152c1d509fa21cc3fb40d980ba00cc1d2857903ba571c06c81210445080e02f92f506aa047c0ecd52f1a5d015e0e792f68033099c0ec805700322e441018cd91986345c58285d30c0210d438385810b0e497c42c885710be42cc34591330eca5a3c3198bdf167221bc02c925d054a457c6038403866613ec41d42039722006402b81d904ce100c24186e510aa080c4128cd08407174c300925f10b2215c42f90b3226620941018cee90ab2d2c412c7210e3e29442508a528e831c8c43d4203809a1d94319802104051b9602b9696882b216442b885f216644cc3b2863288072e4400c81d904ce100c2db8af30e3a174c30085a11082210c81f90490e2e1c541ca83990e1e190c47088570fba1b043a0440380ae0e941d6841504ce2b543918c4e80332e4402b83a5075a00642ea85d11c76336465e8cdf26c2104c677825f880628f200cc25f10b2215c8598bbd00323112319c60123de48f45e484b3104900660ec85f50032106467545cf809a00740e8807e88331a2c38487070b9a188430c8c7b19c619f46174019a70e17d413387070dba1314212968d003200ac013825116262d442419105024212ac2b0885484bf1804133862e80af076423e826708325a2c02b8d211a7a18044c386851922097c42b95870c5a18643478d310d521a5c69f425f8d0a324402c86010e0e44cc21c84fb0df618646988b2b1965015e0ec8c4b0832) (ReplayFast.packedGroup 6 0xecc8e085fb05f22944390833b16262cf45a581d523961ce442e840106fd0a96000826708f22912092c0010bee2fd41db83a5024a11e48839232824b0064083800125fe036418d938705f2384c2fb82670e12162c1dc85810af20a94092969d2c961b2c5f18b3b190e214c692412599ee11dc09242a580024e0400c810700024bfc06c93871c260be413384c5176211dc5f18b3b054a349430c86210e050066083800125fe036418d93871c26099c5e98447165a00640e98cc52d3a184c30b8477024a333c70c936f098a1fda223c10700024bfc06c831b1c2617ec5fa804104ce11e48838af70132588404a936f0386330402e84c525ee2ff200cc00125fe036418d8267003233042308a44803303649c3800125fe0c6c5e98b2d020e074c133804d0032333c3fb8445898a4e0200cc0d9270e000497f831b17a6041c709826700310b7e083800125fe036418d9387048e384c133938121f611e423b846109422bbc16f8bd3198e33145968cc1003a1744a8242df898a167c17c82df06762c4c59a8b3d03aa0a942a88b49105e186442f88e116810ceeb0f9061126d0b7e5f18b3b19ee075400e804d0fee154469288310c421d9c63e8c868033188463b801918b5041e08380d9270e091c5ef800125fe0c6c66190fb08f211dc23084a105bd041e06c800125fe4e1c1238bdf0636330c87d810708f211dc23084a505bf2ce46858cf315de587c00e88931a19041e06c9387048e2f7c00092ff0636330c13390fb08f211dc2308b391a1633ccb0f801d009a01fc3b2885f26ee12ba06cc001048e03642fb86350af2161c279938081b300049c082470002384c97f82f904ce13145d8847908ee11840838b2d198a330c6668cc10ba6013406c8ccf0c3218846658c7710d6326a083c0011c260b7c3108619176211dc23c8267020e1c0c59d410780022ec423c8e1305be188430c846125fe0e941d9832b02ca17ec2fb826706765a5442b868b020e31fc67e94bf1945041e1db83ad058230940008e130bf6099c42b804d10be1d94345824716f2041c646924523fd041e8e18c8303ae041a19dcb3516522d04591805910d50b7e0008bb108c211e497f83a507660cac0b282470b02161c2948937149e598c5a48b3909fa2cd2123cb9f0001065e27d810b1591036635f91d322d21b5a05fc59f0e6900663ae96732401001603191668003006400286510002036405f8cf719ba2cec5078bb2817f17acb4e8b35090a11cc5db8af7017e33f206cc001000a006413387090e0e036466a8cf70bb617ac0cb93552d162f6c68089ed0fda17342fd86110c2633f4682864315e9065e00c83ad076633040cb86130c2e341463f83672c61065e2f5935c824b33041d683b30c26185c6828b8918fd0366b4e8001048e3374010800504ce0edc1d6848f16ee00e406c82df250e188c858806d2c960b145a784470666110c2fa811d22ce049427d81af08d234841138c0b1a1601240cb920b18350b7e6628cab1a3e0edc1d68c8705821824156910f20c643d40eb8d0a81b30004b4e8cab048e347c66e8267076e0eb4b4580d91a42321c160804b055a470c50687ab08d253a2123c0012d3a001438487070c36173434185f50d622c3c6904001800a00641338709074a0eb42e88001048e335467190e90676186c34786b1166210643468cef09420a9c3a082df0826036463d42478002091c222447d80ba544a222c01918621c24383833b1682186c2e684190d0617d425086b1169611a45a285790b0e13bc23e8b38867711b49418c40848f000431380050032099c038824719fa0cec222968b1a0216fc28c86a90e16341a2dfcd010af2161c679848909de133457585198e161ac46834445803233f4038862704ce0e941d68cc1088a122452186b11946104c5198d06888b330467e83a5075a11143588ca30826097c683444584ce290c35488251a0d0cee00280190d3e328a123c001000a174413382472d160cec69884450d3e32c2222c5d1088a3234301804b190a298c42b8d110d16146412e8d350ca61bb2222d0b106660d5c69a85ff0d7e18a453188571a2221d423486f509f62fca19dc7090c361a3434182a70d1e03641338c2105bf012c8a34247800200142e8824708d21064234862704ce0eb41d98ccb05be43bca5d836518223234514833b0e090b7e311861f191a4de469a42478002001413387090e0e0b7c2fd86030bfe17342fa84450d3e16fc859863110be1d941238cc31906345c91e90cf180d16fe1339690888b0084b4d87ef17f50b7e002826705be42cc42c91ca85bf00142e882670e121c1c1d283ad088a1a7c316885f0eca091c688861b0b9a1a0c20c85f50d6212845d68bba848f099c0108c1b0fd6091c63e82df1889111638487071962329c30d8c1b0b9a17d465940018002309216fc5f5270e1d52123ccbd198633343f5938717a502fe019867104ce0edc2c083ad22e2481404a8c7f17520b2402e82b511ee08ec06f89d28003001432880bf000200cc030846d2c42047c57b96a3088a0942000c0bf0bfa001434886710ba2099c1db83ad00022cc4316885710ba217c345877f105a1d941238c7b250e188c858806d2c9603641998443088e17d465e846909f6339c66c921903ae2f5c03a91b9007a2dac600812f169d091e1568b0c81b316042c386232162)))) (q (q (ReplayFast.packedGroup 6 0x2d6460e8b9519723032342c061266517fe34c869f1a2234a422b910719c5138e2718c4b189e138c5228c2503b21f442ff84510d0a113464d870716de1bf437f85c10f5214749e98e330c865aa402e81e3006a024a3d4c3b7075a0b042c08587046e14ac35485b70d1e1adc39c8401179607bc6208c210f522d740909207292a12645d24b6f989e138c5228c2503b21f442ff84510d0a0e9471686a90b6e1a3c35b873908024b9c5b78bcb96462d0463487a896df313c35b809902422d7450246858e0e16042c386b10d52345c448916f24e517fe38385810b0e34142ff86b1112249cc354916e8bff2dbc63f83b7075a31ea271cc4f184a29143e881d9076e0eb42ff84e30d0a2dbc5e586b118f70b04a5e8cfc97972dbc3548e33220e2a1434f8cf896df000462f828b19f21adc33546858dd2309462785810b0e11445b786430d5216dc0f786848c870004631828b0c852dbe6278a050fa30e945aa8cb30d6e1aa471946858d6e15b45ae853300ba31da321cde91c65138e00083a50766314c63f8451089a320c63d85b703de15bc659910709c61394644832f19222f2c145830714d107666128c9b189e07643428b1a8bff2cd42ff8001163e175c3e8845116721aa427186b10d6e2d145a0864316791a166278c2521a2326c0ec868500022dbc3e8845d08aa33cc62f8d050d52138c2eb85ff0d621adc6808cfd19f2190e35f936d0c8640d25b7cc4f0d0a2dbc27d8c4b1862332c28485b717e2079c2b64b6f989e1a145b78ccb800230746258c31186a175c8fb91c529ad2dbe00086a9183a312c618868f0bfe0dfc8e28bc884070a2c50241d98d0a111c10181d9013207bc6258c35178630b42ff926e83b30ecc223858716de04ec02f94f904061a1438483b70b1616041d6811f1f26005c04581d919964a1c8a78533198a38cc2db856c99970b1413186b10d05076602f83b7075a07625b7c05f076e0eb41aa81e32626532c6978b6f0131080e223805f076e162c1d683b30b0e00d497d82031f264b5a271c7070be6138a663d5470fc933166588c4118724dd45ac4cb98b1616042bc8587055652da65bc60106fd31a60008b1f05162cf25aec001196e2d746344cb785160a245be4cb380020edc1d2829b24fe2d52658c001183932b634f85db005a0a2ca574b5d851a2d7264dcc95189d325e33e86731541325635c863e990f17ccb254c778242527a606c10f181931d6018805d03ba024a62dc3c328fe085a611c4b90aa613ba60fccff208e435a60cc2dd223d30561fd827505da41b48f5820d0f7e557400b96072b0530461d783a1064d303614492349817031c9214c059d6e35fc0e28e82980324dc526ca2506f228f24abc5450a7629324a9c95312ad2b7e2f894de8ec31d841374ad9801e469a4abcad915be14ec4ab4bffa45641048924bfd87064c8a5fdc5091e850bae17587d697ef0ff40d0838326912fb607c948a90cf2e7443385f497d703e41ff90c297d30efc5f449bda08a40fc81389bd2d052fa61bc840897cb19f47c44be387fe4f525ebc59d0e0917d61e185f49763036c5d84bcf8ce6127a5ddc72517752ef65b083ba97770fc4b3e4bb79cca3e2c7e54bb387ee425a5d8cf071df52eb6065829a8eab06043aa4ba9894a15ba5cfc7352b692e6e184905497230fc4a604b8b8ea21c3a5aac3b716a92e2624c8e54970b0e149114b81875a105a40fc4b3028e207a43ec87d20e52de61c2929a96ef1ca4b224a6387a6298a5bac3d527e2563a5b3cdbb16ce3712382c0f90e091d6e3ad945696e70e841aa82be96df03e4a974b6b86e24d225b3c44d1bad2d8604194d118452d56000829c96a30e848b04b4b872a336a59dd47f18a12c3e1e6828d042d2c1e00083b7074a0a72582c1d11cfd2c0e1e1967a95ef0f14b3d4af5886e126a579c72f26f52bbe43384088b47168c8578c5c9043000498044d7aaea208426b4aeb820e3a22531c38125c928761e98a1c948f113c6c34a43870e026a51fc59d2c1528ce04781fa943b0bb41c0832a94130f149c549d385da0e041fa8364937b05ec374852e930f3d647a084cf1d2525e687385a091c341b41c945838b0616e233bd09d0cee2c6246ec5990a51224e16e9144910b049475e487b8b3214aa43ac3f9271921ce7d88f75051e387a437c3f7227521ae2cd88638b2616e242ec5dd1bd5215614585ba90a70af408148478ae640aa412c2891c711fde7cf844f1f591fbe7f5845308ba11647f14791889611446d9478388ae36fa3b5cf351e86113c6c2475587d61e42382c3ff20991c0e35b829c8ddb037caa646e587fe08da365c3d30cdb0bb41c08bae8c670f44395462987a6105a2fac3e70811105622d85d5082916fe2ee92668aa317fc22b92ce869f0d3c93b45198c8a192416244e98b8254d2223c05f243901e6086807888271a2c89989bd04b90dfe2eb862c86771abc442431b87ae4f9a16fc59b0b710a9678a8d850222392a133d3fd2c99091e2f69188824b049475d85011e95049627f84fd1d89041e0838e85099a3a3a083c4d1099e3cf206cc4f1285213ca00cc5ed085613a426e86b7248216bc254400180322ec415282df00024bfc06c831b074a0eb48828aef0d6e104c2528741169632e45c5811311c50066152812500320b7c083800125fe036418d9387048e384c1338707074a) (q (ReplayFast.packedGroup 6 0x3024b1a430b80020c2a690c4bd09e12bbe57785a496bb2d74420476b8ed639d41558f94975b0f745d64d1faa9a0abca2b4c218d321a446104d1185ce56fa5d8cbb11a21345e02a91c31ed2468c7ae4d158d463d72688ce411ca20ab47214d0587ce3412685c3c908093416394911e9a03130c9e54cff89b2454267ec6ad058533e620487e3207e50fa66ac72d2cbd160e2bd8582829312cc0a44ccd999a3814665cccb19aa37d20cac2e7032933deaa6953f28ad33ce2cc852c99d7580c3f34ce78a8a1692671ce951bde0a3c75247b98cfa03b4a23476b8ce22edc15782ad1cb513d623c848309e9101e07c82be872f222c44787b90fd20a4c1cb840683b307643b5434782f60d1a66ec20126b533663b4926099ab0a2c6fc4cd185fe44ac0ea910a999f073c6c24ccd99963bcc1448f1899970a3c1468ee895bf0fec13a82c5040e0f741dd82f305ea2b7c662c0c5019a005a477c65f0caa23ba661c0830ca253b2660c2c529be0afa65ec7911b5d32e68c282c4994700041db8b5505361aac5a74b4d85da3054383800116aa2d341944c9b8022002c068422ba69e08aa648c2ed288131be008800b18dd32361ff91b49913060c29f961c990f0ffc07c8232990704bc8154c7f87fe2e9263dc0931afd31be2cd922f01ea08d2634c5e72169318e3ac86ec8f3708043cd4c4187ae164c9d98c412055317e82694db177d316600a801322b1314e29f85a4988359d459c8bf898430f14833840a816b0f0c05a92852cb1307e39087518ea250ea60ec72917d1135e39484d695bf09d456f4c0784ea430c56fc2bf21022b7c14d4bdf8e46307a5edc2d72a352f4e822902697970f9c1df87232b2d2e962cd91b5209e08da5c6c78920922e9c838870c96bb411489244d787ce2d920a4c14909ad2d263918a3a96830234044801690a701944294b39814a00dc8274b3788b24da259ad04d16630e741114b2d87263c3a54ec04715392c8e0338440963f49348a9828280f3011c00d8078962f0fcc38f9422829b2e9c0a68c368a1712cc2854b1381be2cda533c599252928a608e91789437191c50bc0a909192836301804b0bae007c506825d142e01fc1ba92f12731285e2eb91d0941b180c2eb926a93f7110c2e3848c926743cc00593388f53047c90245bd8ba616f492f4643807a4c0a0ecc1d91b06112c6c041d988b2114c7994019989e0764b4b8018883300d42164303910640fc915401980322912101c12f03ba00c449940198032080c5068c4f03b2080c00c83030da200042e9841918c62d24868862719e618049e98de90c8643dc42c862b0d3e329a321ccf30c4e4f4c0008c63047e190c653441986061b4400083b3074a0ca42e9845d08a2434462f8b41166a441c67c841919fa17f49b6885921ee08fc1458ca28833000462f86b1194632cc145869f14cd0c0e1818cc324da333422b964b0be632f2181c7a9060627ec22884570832285c50d8a292c9637cc7194a298be617b466f4a1b9c36339a20cc45708a2286cb258a290be610646984a298832338a50dc7090e0e38cc6808cfd0be6455a50bc9fb08a200042fe90d11c66340462f905b17b64db487e912a93f71ea41818d1513f628368688e3293f7000463185d70e121c1c2f9905b22ae17345ef8de91a2217ec895869129591ea622e845508b634546798c8719b10c0e59c8b4508a2115c59a8c871661006610181d9189e00041db83b9074a0ecc1818a45141a285c3d48a1b163e2ce45a28457166217cc82d8019240e0c9c5898b3d16160a8c4fd4a1b80020edc2c583b9074a16042bc83b30b0e117422d8c631a2a33642f9905b0032481c1938bdf1a1a0a8c5c689fb85fe0a3c4fd4a17998611745964a0d9646117464147a980020ecc1d286d106520eb45068b1f16720c0422887a9166a48c41b28b17066e285a506c00107660e94368832908ba11546318cf3003e2d249a58a0d0f3a48c4345925d180d27f68458bb486cf00dc83b4303974a080c0ec8c4f00020e941d683b3060627f427c83271c5a30746108c29178648c417f8367294e312a4fec3ad07660d9400083b7074a38b45f88c25184230a450786b7066e0a6c5ae89fc86070eb40ec83b3060613e41b28a2917e2308419b8c288607076400083a507660c9c50d8b6f06050f861b983e0978f16042c3950b25712e960ec9327189d2dbe38385790b0e1b7c33785f309e12d065a4845116812d2666183011a292d066808301198128361d983ad06ce330c64194a71a2d1f4632f865514cd1ea65a48b2d075a0ecc5918367294d1aa635c8736860700043548c5918de0c0c5e346a9a2720c041838bd28d0b017c90f44e38c2e4f820ecc1d90407326c61c41d9989e30940ec84e304061a1435886a908321c24341861919951a161db83ad058228343e8867d1919080e34286a90d621adc00083b7074a0a741d682c10f52314c1018c888f531ea43e8c2ad18811ea600083b7074a0a744fc8c1d051630f2342c45d186917fe025966e89c7138c6278c9b184a076420c868500c217fc3d481e318ee33123d4c001184230746208bf10bae015443f4685876e0eb41608001074a2c8c5a08699055a284c35b829d18d227e22ffcc4f0832076461285810b0e4f3c2ff868503c607bc82c45ff8d1e1aa42ff4685876e0eb420c82c10d0a018463b80011842) (ReplayFast.packedGroup 6 0x100c232c4611e95100e58f8f0b02222f8424c8f652a2e3da212ece910806395478f825d1e9611944538d8f003a04449a88f0b00a23bdc020910126de01ac2628ec5038a049c3e3875f0ef6498c601425d9e3e3a449af84771c1211c478592a921f6363c77b933d04ba3d5a238c47700a2104e87d8ef68807100c77b847721f5100e74881871e163c7c9af933f08ee38247a5933d1eae09746c780350f51097608981d3009a114c6508c7904b73db47b282578d6a445211ec4e11ed1062e093877c830f014478f40a3806a2cc202cc28b1ec901460518d8f00b23d2c0288f3f114e3d8430185d718e23da434c81871bce39520c3c0a31b1e01647a580511e7e00d423383310b8210ba028c0a31b1e014472a811f00a2395401680a31b1e01647a5933f18e23d847b481870f4e1e7487b868b10b2345c9238ec508ae11c47ab418785020a24afd8e0880a301647a580a31b1e01840c38e09005e0144085846d012901460518d8f030e382402882ab01b6107402c8f4b00c2095c2368c7118ee04847b482c3238623dc3d590f70b760a0406a841f11f23184955418780a2028c6c780591e961de43ce868b238631c47b440a380b23d2c00f80a31e7e096c7b08615047a11647ab90ef267e3b1472a818b0222061c704423d84b63d840518f3f0bc6007c02580591e9634ac704818b0479096e0518f3f0bc6012c02c8f4b0c06116c656825b10fe3d9415395191ed1028e02580591e96028c7b0860304ba470c9268f691caa11849d1425d803e1eac34590f7169a4e0c42e84491c1249fc7b2423da67e39520c5c2ab00b23d2c11e885d1eca096c0c58f6084b7012c301845b161a1a2c5a6418b80b2062c7a5423d8556012c6248c4b0f3a1e9434587652386493412d8a9d1ed23d842fd844908b23d5c357929f087e2dc42544187805a0aac3bc809f030e1e72051c0591e964cfc72a846b114e4d7cae78e0902460a2405193911ed1028e028912d0d1e12b202cc059014608f412e8d8f089e114c79f8f5726be3824144811327223da48e196870f563d9487b84ed26ae3db212ec23d0892028c307805904ba3cfc016844b1eae100c8d08f2f08261eac87b885d0b764d2c7b282811eda1ad4274905c8827096c62a9209054e3954762805b24d244ba12ed2a9014508f6051860f00b208f42098d8f0806121412e8f3f220e4d7c7b2829f1c12332c8bf88eb0f3a1a2c8e1825b1ed20b543578a7884bb028c2098d8f090a100c21a850504ba3cbc0f180988827028c3078059003e104c7048d2b022618bc2ee8a39054e3d945e88f688827007c051935f1e7e178c209879d10ba09047b2828121a5104e30780590d16470c12d8f69054e1abc34440a380b23d842eb88110826363c69580a288273d842eb88111656183c6238413270643243ce87a50d3e1a2c89990f91eca49348af91071e7e20fc24f84b3102d20467b0860f089211542268d8f1e7e100c2098035012a4e0c02d879d1caa1a2c62a44139ec23824051844908aa11342288d8f1e7e3d5c201802f012a326caa893850b2a0f74272902a814738242eb860f00b2311c4088d8f003e2d343458a07161a3954153811d014a040c0318ec50826028c03f4b4d803e175c3ae879d10ae01f412082db0c5920462eb92bb0d164cbc9268e548807183c090811f1c123954144802518aa20443d58f3f21ee4aa43d38f6084bb097474882b126121e743d28f57226643e48af883f09f613140f2856a84bb183c02c82030f561fe412e840322bd14167a5850523423d5c29781251481141676285e3188e3cbc41b83370f56473487b850510aa4cb49ad4b3180c2119c04a4a398bfe454ca5f4a378c025a0493788571d2244cc23e92551d8928860e981cd1d222ce47624a1f8016110250cc3850dfd25fe11a82330ae62cc2498c459247124be007800b037924760199334852f1ac439d400987f609d415f82611bea2b7c8618b4d180e19c414b87bf07760f5400493df2a1a1d04a45891d143224c461b892e923b25dc4bf83e7123a3e2250cca371432288450f83e70a7e3e2251bcbcb18ba28e451b90af18a530de1f3959e80130fec13a82bf04c2301c6fa82970f7e0eec1ea8a3d13820fec13a82bf04c237d456f89830e460fec13a82bf21860984603867107ca0ccc94894572516226c44e87870fc61e6461b8ba70bea553404f81270046071c1be804f00110a5e1fd8275057e09846038df52862082c1dd83d5052e37de3918a3c852f0fec13a82bf04c237d456f898304ea0fec8618671057e09846fa80b1180e50c410583bb07aa0a5c61b95a90f0e22546fb4df987ca2fa26fbc3fb2af61c5438c86e907ce0da40d589ba9beb0fec13a82bf21861c1c3848b0722ae198c8474c0787f60e7c17982f52862301a5a6c3d9169937ce1e18ae49bdf3aac0e28daa810f01540434deb972e3eea285c5370a15190e00086428f23114c3c849cf8062273a6f4c04b248935c61ba95929a8317f49b64d3f80024cea661c0012605319e3928c6698b302c4661447d806211f2533c55314cd308e0078c588d0b16446114487890e1a1269ec7272ab134e60ef9370991f019c6474c7188da4a0a3f3c00118e10e6e3f3839a9a6b0fecaed4d319a6e5042515c2571455335e8818cd69a5f0f6cb1f4d2d874e59023f0c3cf0fc134ae01293ae9a4b))) (q (ReplayFast.packedGroup 6 0x1214223402580363cfc8ed8ec5004a1fc43fa882d0e9e01249a091151eae3db422c81cd099a1532024c01b1e7e1ad478f88551ec900968ed8ec50092006c79f85e3005a185c02b80251eca1ae478f8f710e163db443c8449090211ac25091ef0b7e3d5c2978956804b006c79f93410049015e00d8f3f0d6a5314012d1151eae306c7b6401d80ae3954012801d1b1e141430b8c931eca3c7c00d8f3f089e008454e875f21ee215424c8ef727423da202bc025003a363c30b801b1e7e312403284e10c863c7c7b48ef7267e324c7a58f65089e01343038855226a10e2012c02508d63d2a012c01d1b1e0134224801b1e7e3124012806509c2190c78f8f691dee181c2f184391a561fe470490f7023a0d9a012ce55003a363c2248f2f09023d5c0eb804d00363cfc0108c471e3e044459b89310ebe3db485990f7270e3bdc2df883f0ef2131c9ad401d803a121427c401d890a121c7ab801b1e7e141421a844b0a5e290200dc01b1b1e00947b0801d23ea3c2a00ecf1f00ae00740128f6123b23d5c00d8d8f08fe13e4092852f1d8a014477b935514563cba012c01b1b1e11e401240578036363c4538467004a3d8200dc01d00363d8401f85e908ee10ba00dc01d004a112402b8f0b00b23d2c300890f1eda11d47ab801b1dee2c7442481d7039a215c7978ec5226601a41aa8b432211015e02b876510be0094224801d121e3db42e9939880af061c01284491e3e37a4704801d00ae0c6412a8f650ba200942248f1f0d3e280472a8b391d8a480c42b91330c064e042728f5724aa119202bcf1f00ae3824012844900b23d2c02693a900363bda02bc0250892007403a805900ad01d67978f0b141a3bdc9c391051eda3d942e9869f010e28047628b391ca9015e7a58f2f00ea3da401284e11caa044414c84751ead006e78f80591e9601343008025089200742fb86351e5e015c704801b022608f403e40579e9618040128449055e3b1411f8f57088a015a157c01d1672395408882991eae13949c042999e9618040128449003a075c040823d8eca243c42f925f1ed901d630080250892007411f8f5703ae24b442b885f22661d9492a849900ea3b1411e8e54847f11d4012423d9672382202cc461004b007401f905b1eda174c11e8299004a363c87d8ef7003e4d2c87b885900b250b47b28d411ed208fc8c88f4b00da4a0211fc45d08aa3d5c41a8f4a80b343ec77b823d003a416c7b680251b1e007c9a590f710b21e8c4388301098a13942de845d1ead009614c801d007e017c0128ef70bee4dbc1298165012d00961578f57053208f400e905b1eda174c1bf801d20b63db4180934b047e0094704927f00b23c7a1bfd0f710b2212428242afa6c6007214ccf0b003a0a64272936f030f061c77b42999e16007411e803f1eae291422e84511b1e3d2c030910718e23d947b48d410d22215c42d868b0f8a497476281dd012631dc08f8e091e3e395414694a8847b00747978299047a3bda14ccf2f0532363c0c38f0b148a11542824299803a111c12ec1871e1508f62fb8634803b007478f4231a1a23c2a020c1030462590a00ec01d08f20dfc209401d86fe3bdc1578e5504ba3a446c7801d047a01047a595111e16363c7b084030532186c7b440419b1e09747b08455047a3c2c0258e91003a0dfc77b846300823d9434f8c8509da2f82020ce91003a010412e8f6129a654147ab446384ba3d841578e5506fe3bdc748801d047a3c2c14c8f690bee17447b286ad247d0a66301804b00820ab443f862f0ba238247b28299145108f612e8f611d2200741bf8ef7047a3d942e8869f08c63da42fe84711e9611545f0804d0c5a13b6089885f1c121d949cd92571ead11c61578e550c46100a231c2af09c23952201c461066108f61578e55047a09747b0837f1dee1a64201876510be1db487d440386fe3bdc0208e912a3e43eca698f4b08923d5c026925686ff0abc72a825d1ec23a44014840306fe3d94231885921ee4e0c3d38e09050200ec51444639b1e01447858f6108e23d2c22a804d08c64ea434c8e091ed2029408e885288e301447858f610c4611c42768623057a1dba1bfcd8f00a23c2c7b080290d3e217487b885908c63d2c311847106fe17f411e447188920cc2231c455196d100e0288f0b1ec2100c87b8859220e3d9434f846308e23d2a231c0652519100e9c187a725de3822157c2af080611e46c74403855e11242018ef704ba3d84748802902222a74231875f0eca3d9487b885f0bde1e9c140917b09db3da42fe869906fd0abe2018ef700a23c2c12e8f611d2200a41578f650d3e217487b885904ba3d8428284718bae1804315446384ba3d842018ef71d2200a442e87a50eca1a7c0288f0b153a1f1c85f845d1d8a3d2c2318f56855f100c77b80511e1609747b08e91005211c41578f690c3a0a9c2f793b5085d11c62388d8f008e04442dd8f6524fe382460693a909da1a6422a800b1ed24a047a545bb8d3e2174145922088e30144785803509da38242388505a1a23d2a276cc0d0d3e494c7b244718c02175c93f8f650d3e52b442e44039d2217dc2018023003a38246c78479240d100e2018d8f08f243ea201c5f7008209747b08e910222100c0e881c51e5e3b142388f0b249a1ec43b2966d089210ba238c355249e01a41368f4b0c3a12647b44403a1f6) (q (ReplayFast.packedGroup 6 0x3cfc010845b1b1e11347a580491dee3c7c019804b18e2018422b8f570892014428d8ec51a2e3c2c311917106624f84943809717fa00249794051803a3d8400d8f3f0042116c6c7844d1e961124955404980963cbc010844900363cfc00e8f61089a3d2c02384571eae116c6c7804903ca07ac7628e9122561e74345920904610126010844900363cfc00e8f61089a3d2c22d8d8f00c231dc7048f1f003a3d8400d8f3f0042116c6c7844d1e9631c47b484490baa1a64024404b803a3d8400d8f3f0042116c6c7844d1e9631c47b4806108ae3d5c22485d503de31dc78f8e090d324f4477b8049a65a014414487a11e161f1431194a906623952010cf1f00963c2c0248d8f00363cfc010805710be1d9454e8e5500ca216487b8c49189601d424788551c123bdc052811d22ce00e408183ff230a45b406982bb07ba0eec09a813100f7211c11b407580963c2c0248d8f00363cfc010805710be1d9454e8e5500ca00747b0885921665a3442b9133148a17546238f6500ea12943568f690bfa01ec7a584691eae306c62b8f6d1d2217b403e81131c12459c59c8b3280eb3d940258f0b0092363c00d8f3f0042015c42f8765153a3954032801d1ec22164859968d10ae44cc52285d5188e01d47b485fd00f63d2c2348f571836315c7b68e910bda01f40858113095e38240529167006e31fc081407d80ae2164859801b1e7e00747b085d518ae3a440248d8f0042217c3b28a9d1caa43dc0408b3714423cbc70486350ef23bda03dc021009a2f2403e84b302264d6a03ac61d057a463202bc04b1e1600747b0801b1e7e491c7b4861d00ea3d94322807b0d1e015c15e868680af00747b080571eae291403d84691e9618043518f710b6e1a3c03a801b1e7e01246c78021188e395454e875f0eba42cc899968d179212cc257935b0162048a03dc01d0c623d8203ac0571eae00747b0801b1e7e29142ea869f0c5a18042348f4a80af00747b0801b1e7e491c7b480571eca1a7c3184057803a006c0248a450a6a12243568c128097006c79f801d1ec217549cc80491b1e006c79f801d1ec2291402b8f4b08d23d5c025885710be1a2c3b2924d182e37a472a8a211c11015e0248d8f009600747b0860300363cfc0108a45188e10d45a3848900ae215c42f944d082a1a2c89987651d8a3cbc9268bc900fa079c0cb8e5480af00747b086030092006c79f8a45086a122493892031eca1a8c9b08f708093291400e8f6100ae180402440579e3e291400d8f3f003a3d8402b80750d1e1a6434f8f691eca19142418f57049250f47b6407580ae006c79f801d1ec21754316801b1e7e00747b085d510b242cc21284c510ae44cc522848308da3d5c7a5824918ae49547b68e911d8a0774101812f21d63bda02bca45003a3d8400d8f3f004e3824241846d02423d5c51b8f4a809311b47a54047803a3d843018230804b0bcca2f401d803a3c2c0c380470c223da40128d8f24223d2c01984850f522e22023c0251b1e12149a14025803a3c2c00d8f3f004a113c22c8f4b1eae3c7c028846f1ded009600e8f0b004a011c77b85eb1e3e52fc19d8f68804b007478581870f621d943d590b3003a3c2c0128f2f00363cfc9aa8e9113da3db48d98e091bd23c7a012c01d1e16012c00d8f3f0042311c0238ef7009200943d587b121661d943ff8c7d00fe3d5c0e181d103963a44762812f23564eac7a58f6d22be177c8f784c910f9012600d8f3f00420074785844f08b23d2c7ab91ab267e01247624025803a3c2c025801b1e7e008401287ed0fea44cc3b38c7d00fe01f47ab81c30396042c02b8ec523563d2c8af84fb159100960128f4b00ea3b1403590f280eb00947a5801d1e16006c79f8021267e012678f8c8b1ca900960238ef7003a3c2c025801b1e7e00846248c4b106e30bc8ee8ec5054e0ccc02488010ece31f4012807f00fa3d5c74881c3021600f409793ab1eda177c8f784c502ea0c3c18f804100af39540888f1e8083018c02080fe8093007478591dd066a30bc1538837008e3bdc8af80491eca2f447b494bf1e3d0126025801b1e7e008462393250966012440c875f0ea631f428640499d8a006c79f8c470966108440c87530a1a315c7488049007a1d0c04e80e7209e3952024c4b5025a15c2023c01d04b9009622785ce803b3c7c02b8ef7008e01240128d8f00363cfc00e8e910056044472a933f1e96113c02685bf0cd2096a02bc047004a363c6248f1f022604447048e55007201946614047809200946c7801b1e7e0074748802b1e3e01d472a80470fea1d9c14140479e3e00946c7804700ae3d92023c0251b1e01d472a804700920074748861700363cfc62485db272a3d5c24088791eda27b4650848f089e3bdc7048f4b007201b46614075809200946c7801b1e7e0074748802b1892019499f8f4b089e013403d875f216627b47b682571eca16fc2478ef71c1200e46614049804a363c00e8e9103a2071479791db1d8900960128e0900363cfc30b84851926123c7b2402580be1214a7c401d803a185c00d8f3f189200946c7802100ea1124240846b1eae3d2c092804d23b601a4797864303ae3bdc498807f1eda1d7c2f390f7009218e203ac0251b1e006c79f801d09f62fcc7a58059889e2912012c01d09f6121c242833d1eae13e4092401d803a4d5477b80251b1e) (ReplayFast.packedGroup 6 0x2a625a3d165015d2cce0628b3296873f6476d81cd1b590cf619e8b66966f2f74b414b33819a524a598c577015d2cae86893a3212d2c7e299852b0a6a1ba426b4b1d802a13049e546c78b9612343634b0d818a22aa1f0c3bf07c122ae0d388aa96073314112437598c60dd2564c3dd0aea13040c5902b019a05d24aec0612b41176681f8bb515e656ecb1686bf0bb22e8c9144375938225741ba8645a91a16741ee82070972165460491731772191462f8c812056065c82783ad00ce163c2998a9d891a172c2e386fc86eb2a74a46895d06ea2b24a6c8af716060f141f3911f0b4e0b4442687e914122a42581c3c507ce49d488f4ac9a91a0e342cf87391e62252c1bb8aac86eb2a74a46895d0b3e0be41c682f90e7219bc7988f6f06f20dd254ec59f153a2b245814a9d8b3a0f745dc864518be2bdc54e4b0392ba2c0a54ec3df01b62a72581d5f90b3e13ec39c8f590ade112423484750902120c7a68f411ec6364430092bf17912bf61d494db22c92bde2ce83ff209a08dc0d6918495931a3c2574ab98aba4a4a4aec95d13812a76a5c8a9892bb167c39c948707be24b4a44807b034616741ee822112ba18b4832815d28a615d40628687002e14d4033952516c925764ae866f1ede1b5412a8a8a92bb095454f42bd86e61b5415e490593e21b544ee48ffa876240a455c19d002d0c0e181943a87d3157400b8b4128d50dd636a895c832b22ac0ca80db11ea523448283e915390656a4689050b3a413411a8645075224341ba949329b2065447f4375818a02bc2bb818a832b0dd40ca46459772191254ed4b911e92a26033801694f31d6486b4a5b869e21f433f82c09483004c005817484d300c41344a39abce2bf251bccc3058528aeaf387a092fb0ddc4be483f80d220fa510d2270581287e84882f6943b04147294a0d91d612ba503d5770be90c3e18794e480f70ffc13a83dd125a01ec2fb9185245e539c826407b8332053c03d4a018792085a4f6cc9b22cd26ae9de956292ff422c58b4957a4562a8a4aac39d1b2d24c62b184ac925b0f74ae2490f8e6a42da47bc721068923ae13a86b10d6e44dc14e85c104a5229e3a4881a911b1e2481e47ed82b60334b3f440b88161fb43f1487f86ee4b4a43ec707222113b62c984ec90f31c8c4254871a456296a1a5c3f707aa09d41a5929a90c3195424a485da05e045242dc6550e3e12544028809207e222c5a5942290af55346bb811490ab4e1488e919290a716dc79a47bb87b61eea38ac3c51a09182e33d87150c16126a423c27507ba0ffc1048cbb05e24e3c33f82c5197203f407d884723d508fe16b823e908f15e4697483fa3d641b40de430f8f12210c187483787ae16548b98bb92056065c8c2944f10dd20d61ea881da11a589240cc3cb0e55205e55c8c5d135520462ca818a8fff316c581810f2bf91fe613a8b9a8feb579c2b48f148fe34f2453f47eda08a1bb23f0d08d10851f1e81d8a88856f0fcc10090d701ba09cca0086e9056d1f161768b568f77164c9d9902b006e096e1fe825b014a46d23d8c66103f91e9e89280ed0cfa43523d0c5691eb11e7633e8b768efb19cc5bb4779a17a448a3b7c3e505962554892476d8cfe554a3afc27507f641b49d382f1160e098c330475d8f0e220c58794b48e9f1ccc18d468b8702551211dc59d292608ea343c0a503e64c2c01780168cd3057498b94531816069c04281f28c8b167425c8595040e08d48268b3529260eb4925463987ba503a318c6d1143918be234856e8c5b13040d68155256118ae0cd81a5181518464bf860781ea4a3a2fbc3ff230a08ca2edc5eb07fa1654119904d035615fc60582af0bb517ae07a94848bb7431c90745d18e521022023c599008d173e2808bb48b7f00642c745bd887e11042e0800b085d16ee21786848ae301ac221454da23a4e14a4c450d8e462fa2282c52b09f3187c19844ed87ba40c4062902b019a31fa272c42d0856002c98e44e18b861232243c333090d135637f800889a3003421744c9943e10b220dc2d3078a1cb420d44c78ce64b4a25ac59307ba40c459c902a890f1bfc379800888ff207426a44718e66563a237c55f0b7111ae33993f688cf4d64249446581be1c7c821446387864ca2223c3371f19111632a94b4882b1674a09441381c2037c4eb437f857e3a7a1b3c3e704e60f0466c41fd84ea0e7c179829d03fa420219ec33d1fea113c807433d88b611547f4433ba08a40fc68f43358b4e42bc685430f8e42169a183d43b111a202c673430187ba032c84042bd878a33d49bd42bb85760dd41bb8ab28577252c1b98958855f302c96180ae8533053c605428395761b5457c425d806e43640b8425b8b36095e0d88236810300b4040425587e219f488b424997561514a41423f8782341211ec2cd04e633ec3dd87e08463140427e8ed4840709ec0574197802e05bc0ba80c52ba1062e1ee8222830f0b9ca21412d81f20b0a07fced51db213f476b40e78e3e2d22043c307010d027635f92d4810f45741214081907e178c983407d80aa478203ac573046d015e0e481d31ae5014626880290315012e35c8bcc80931cbc57b40478972154c2964021839e072c6c2401da162594200dc01704f6459498d826a801300747b0801b1e7e008422d8d8f089a3d2c6388f690892011c2ea8f1f0d32218400e8f610036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95450a4c7787f22f64a46838f082119062e2864098db285453c89c098bf45cc6624c5b8df20daa62bc4bf0df9315625c8c4b1892024a625c035006213c2624c05d00c2504a623c2a10be2199261bd0d1279e0daa012c1af004930be7298f1d0222363258fd0a7163e0a7211dc015001e56ac11d4c1faafe0a825d5c3bb1756570c2964c17ab2201025e8cd6d1b5a2f447ec4c13a69a14a2606c1cb1ac1301e13a83d52836429a0dfc1bf1ac235fc0ea8d8498073a8c6cc81d703aa358a5f9c5c125a12bae2c48baa89a72bac7aa84d31e692f8610590ec97bb4f0c14f4bd59936527a5e8c1d31d5d287e1fb83d522ea21bc50f9091211e479c8ab4a1f87ee09d4a9791750026287a2f8c2a10be20a6a5e4c01907752eae2c395a5077528fe00b8cc5015d010602087258b3e1d0210bc7290e4a2ba2020c2171222085c020830f134527465d58f62903b2d742d3455581be03844e84217947e010410b83d90aaa20744614a3784ea0f6498c829d23aa1aec64d8245146d2cce30995888c1f183c4684b038f4e23f251fc55507ce169c420903f0bfe1c624d2c42b0be6335a454c4b90a5201ac8de455597a20104b3b896f0082169c4219049042e0f6410485430aaa09d41ff8cbb05e219fc16291d50c8b1944add4555808209544c945438b3e12ba18cc9a50a86269a10bc2171222085c18c8b330aaa2c0c1df88a917aa169c421884d0f121fa481483e1027a242c32288d12a2a0dc4a5848a997aa2c0c59984b9042e0c642d388411086213440787890fd231741f08bc91152036c51f843509392f5610b804111852cce02082171606230c3ab89149607240c10bcbd5160601045ee83c90b4e210c3c48b33042d2f760208b0313452f565598b0380822c0c5e8967712dd2c0e5818bd18b4e210c3c4931496070c645e885550972167c39c8b03233e1ba459b4bd197a201042d38843209250ec4d34bd180822652454d48d11512f26a86890a977f09544ec4bab889a3d325b3d36f053d14160d1859d0a0a467a599c0b713452c7e01c916c960752341c687171e612bde01a9252959343142794a4795922bdc2268a4695ef3d1422d8d8295933ccc79b84551b01271e105952a920300d401f81f2915b0e3438b93648327064c45f88ad028624024dec3dd002e33140ad822491ff0a8414f803d22c923d603190cc919b0f7481548c98c962286056848c8e2f1c5c15dc2bb158d20061688a9e8ff70b741688aa88e2f0aec4a8837915591b6655986d515b9189617b85c904d9183e5ff88fc8bff19f447e4195919e50ec4644041832a18945dc804106eb17fc63040418c4a06540208375138e183ca868c090b4a21343f48645922223444578df91205183e4e3860e8c4b0654020837509f6526c31294890b4a2104421884d20921fa4468903f28ae17644884625a936167c39c8716832b01041ee81950b2a2ee42aa864518c2057c8f685f3044a03144558625230e1b24949945f198918965dc83dd0b2a057c11280c5115647b42aa931710021b645a0843b252601bc31281f68c8b06542aa8bb90b2a0dd41ee8645181245cc81581970876244446888af12060f945f489bd0fc51916322819586ea065485e8810832b0dd40208195291223442ae87fb087620042ba857317aa41523fdc04106ea0654a44855d11421ba494987fb10012286b3488d090030f740ae9317160510562ba931e832b2004a8681950b4a2344420903f0b3e1ce47ac841508d23d3424c945690030654307c5a5109a1fa448888af1412242a020c3dd0c1e08842cf873906ea01044004811920650ec48a48018cde3dbc3b3c9150daa240a020c60f0082019c98b8cc528a5183e020806707ba2efc1ba81950b3e1ce430787178ade3d62307c375032a167c39c860f1eb11a1e0ca88cc8c1f11a402045ffa85247b220ac5a510824114aa688d08083010418cc59f0955010606d83dd00820c6420a85ff18c216540af8bb923da08948c380c5115614ba2ffc3750c1e167451f905f034617fc49684bf098214bc06286fd16821d12307c8d128021ba4297817b045224543c9904911fd17fe51f857503151056020859f0e720dd41ee860f102210540318bbe882b036c29784150dd2459c7ac8ec700b636440e6940111410c6602084490b3e1ce41ba84fb0e2e031406683190bfe4c5c45586868e8b17043098433091117fe604859f0e720dd42ff4717a8a61bc4307c59f0e7217fe7ac819596ce2452020c0db0b3e1ce41ba85350aaa157402080cd0bfe06542d28841208a553430787171142233cacd88c88e2f14d42ce87170a6613048c2891107ce2f9447e47178a6a1ba426b89108c1f03340ba8ac90e8a2c7c488419581b614d41ba80410bfe033406284490b3e1ce41ee84fb063240ac0ca85750ae654922ffc37502f62ccc38b419591ea2bdc0ca4319967246ec7a68ec700b601946c88f0d0c1e457c63688011e621d9c18c85ff1df101062aa80410a6a0dd4466c903183e2452020c3dd043a0dd42ae853501b6062c2ba857300820654374853302f61c5ea3c88d0832b1694420871707e6135c4664041831615cc2ba859f26d605540b3837507ba081ca469185032a2c7c8d8804097130bb41b748f589ae507c47a4b678a8a22ba5abc3e718392d3660192ff09111c5e81f871696970004a1a4b498cfa) (ReplayFast.packedGroup 6 0x4ac25b827103920bf24ebc3d507ee169c13a884110864234184896e8f7f09d485187bf0be2000452d4969891212a24a3c7352b21042652088e504ee042409184a5243925160bd91e891cb0f5c0658bad2bc259fa43ac38f0135151605c80b7131901063908040825324fc2a28a7c808304a40ca804110ea475c53048758ef22392319d12314c1183e3c494e51319152605c962a855b23c49e488c280830ab4020887501b61cb2156c129177e29e4307412980820ab42a4894502520f5c4ec859f0e6a4b2a156c549128a04a41568041025215242cf87350d1256447908f6b0cd63d9c34a8aa8855b275c319896882531524020859f02522e7c4a2854912b504a650489450a9201044bc8a3f10ea036c4a383f90b3a08dc29a85450b3e1cd434481291e423dac25c82ad178a3c3251fc9f70c6625ba504c9450a9252344ad49458a92089c4a24549894a15224edc66320f11f5e89189cc8a931d1c12a85488e8f25e450a45a996ba16a217ec5a910861e2442083d1174e42b43eb81270d7e0bf43a3498f98120e3a2a4c5491291256e5dd89f6928b169c4209045207e25143398bbb28ae27624a3d055101e2f3c4a3849e928b27dc8928aa8825304a454f4943ac2239844ad49418e3e577a49cd165147d1896005862492431ca459b48a78416484a396c3f12971108639684208a872964085854290db0f7462f431f863e2d2a433c5370b49121e27d8486903f14ec40f481b8e52219a10ac21704291f2e0ca8a4e8daf12148d746a782162bf233dd29b04ea0fdc3df83d518fd19e61d68ca287370f041cd439787820e5a115c3e5045505e61e881788cef2c1c684465d87fe32e2302c721171517461ec8c148aa3042c33b42e38d3e0b8a211c3c515dd01063928040857b1814403820101ca19e43ec86c30dea0af443b84910cba1fca020c0411429108632a95ba80831e7402042bd884610844534279804a302a0dac27704f2123209fd12314d50106020813f0b4d06b64b58c5d13b504fe4209045224a27aa094cbbb15f50106392855100821e7409485a7109a1fa41e287791412295c1f38b37183a17441fe81b50dd22dac52a41298ef224e2020c55102520104af2862d291a0f9c0d6813f19d62fa45048a86827f25144a082bd128504a627d879d0252169c42687e9027e206c1e283e7166e30742e883fd036a1ba45b5898e827f169c42190490f12210427d81ff2052540c62e813f2b764dec3ee865b0d821f2c43686d6825324840ff8b77166e169c33c867b1082210c3ee878920921b0c81495bb26f604a432d84cb0d4d22361ec888c94bf2824569481b941226423e4c3e3059654a2353c7c91035154654c859f0e8209520d9c6590d4d06b62ce94b901b6413411a839d035a06cc6058551043a524c01881228c5b16743168a5f018e030430394930469297e2ce862d14be1844a4986070aa125e64bc922a94bf0f6c0b3821c8d4f0b3c3534a5994be2a5c16d8a5894bf0b541668a748e0702e453b4683817229622a8d04d07522cc459a454385ba319416b8a5e86b7044c6bf423b9d023c4478b85511e290656020823b032a505217ac27505e90656020823b0e0651445ec80bf0e3a0fdc13a854307aa1ec434183850352517443e8c5b0cc22c1c58f829d077621bcaea835b25fe065425c8557264106560ca85a68d07010405f823b0f621c0c5ec945107ee09d41ea8683227a573465183bb05ee094e2e285c904ea094c89b4683808208ec05f87030f6251441fb827507aa45d434086ab0d0631dc853470380821c7411d85430b3e1ec43818c17291a1a2c1fb95cd11a24e9c1309167180d305e649929a8e07010405f823b0f620fdc13a83d5182e5514185870298ef0a7401c95cb2a5d22ee84688ba982f0104645823a8f63020c3d887be832b210442183092092065211dc23b0a86335a11dcc170a861c743078c7704760102446d049111908ee1fc823b0b3a08241ea887529b610446cb952d22ca31fa66ccc8511a131de63b871d0a86183a63bc04107aa31da66bc7210c1d332e0198031182250aa642c0ed11f92236a0b888c978b42e48bb4bb7a1f62f1414e45438082150ca0a8c848ed71dac5db4c858e4201042a183d5082e0fe46428f211ed6041472b810f0222382c6c88a0f196f12647a645498a922a6a62bcc570a5d32b607080df13b132868b2829a8bdb17b41974c858082150c338958f07be1c8488b4619912218648e44a0d9b3a043470f476d9cc636840868e2285eb098417a87610775150e2a18a0d00822de43b64a0d8082150c57e876d28a22f641fb827507aa167c50695cd227a301caa98c8505ee1714848825384a61aac14e4a0d87aa514413a83f72a5e002c506476d8082150c1fb82750b3e2bf43b6929b291a40ec05f8c932b9a301c3589552992745d4437834919092b7e437826115bd316e1318c5a8edb01042a18afd07ee09d41ea859f2536324c39a8c8b06160bc465d876d2145324e2a1804104ea21d405f8c8b108e1adc8ea4c8b871e4a6a312c00f0c492c7e13a83d5163d321634186810e691a0e1fb827507aa479c1dd86830d562c1a57ec0830dc21ec632894fa85eb0bd413187b08a8701041ea85430d6e2c1c64281052b5654b4104859d07f231dc57e8d090821321638e804110ea31b263fc30b053531f62f2957898f3)) (q (ReplayFast.packedGroup 6 0x4242ed853f118e1684420880f207e27dc365d089284619cc1cc8633a5c6126a2edc02515fe2f9c4f9433f846a20ec09142fd95ae2b1a0d5c3fd209a08cc2b981aa85df167c4bc872d12a6036c2ed424981f254cc64341ad987e48ac4c841ab8bd6176c0d58c0b1102048c018821e821306b4012859f02120924af485a51082210c81f904905de03e45718c3f0c621ce409f8f590bb615a2177c025035a042412482ef15c509261fb90b7049203e43828c870ae64ad4855812f181601a43df42498ff20cfc2d3884320921fe417e41098b3e00940d681092bd21ce47ac856918120922318d5e50e721e82177c8c713d504260d6802502120bbc318853f0b4a210c8248841207e0bbc91586328c63169c4208843207e4124891887085df0fe415995b50196303caf2967f0ae608dc69c94dc8213167c177853f02120cfe29f85a51086412446387d6821357940848569037620e475e42ef85de169c421904905fb448c53f42ef8b3e579451c87f50b4a2104551833b13e50426065967f2bca0fd481d8109056506b63188025035a268c17e82ef11ca14fca38898c85fb0bf44d6853f118e16944b3954710850bf61fb827505fa231c4b742fd973625b20d6c631004a06b417e95e90b4a210c3c48c5d01f20ffc104962904ea430c5598cbb07b20bc433f42fd835a18c41778025067e314c24388430f12314417e8a6e867f00943f842ef990e1c142c080f907fe082443790c3069601a4340826c835b18c4012833f2bd21694421878915c6231c0d682ee867f247462988430f123144420903f118e30fc49389c50d960cfa493c3d52119247601288350fe123963bc8988918f0fcc64448b1a07e48ac54c475d987e2792318c0250c621d72456d22b15191d762d38841207e255c61f922b15210bf63f88c5310861e2417e86cb2c5118c60128631132626b4392c3f10a7e2f92318c5a70e4a210c1ca83f10f1241248348a9918ba4a6409e863115151c962d3911710861e2462e8b49207619f454546f18cfa2762376c7e30eba54a2360c6732521009639080248c1f1de449f459d847e2812012c025055b0654138c7791409084e30782ac80832324109848c804b00942ce8705008106462cf8190804b0094138892a8c8b4f8409142718e4209c22ecc93d18a2249a24ac0b109290c0649f8c51125109c6138802509f60fcc2d38841109a1fa44219049222e17644ac4271808200943bc8271127d0096390802484f3197c4e540258b4e09e44219049004a06543eb42bd87f6456a13cc841208a1bb401288e2825322c405e88c6804b009409487248257099416140258b4e09e44219049004a04ac02083010fad09e6094802513d5084e13e82c082b303cc07b8016804b169c0ac80250426210c8248841208a449c2108ad2842704a40128841208a449c5634025825604a42d3859f00820094420417f80020bd20acc041025204ac10985a704f20f9427d884110862134822903f0fd2449c813954d28ae33dc5da8be902f605fc0be86710c8a2ab40ac8acd057a29ba0acc6f102b2302c13283911a5a54ea322c84320920c0632283008c5f0fec10383dd04ea032c180887d0be2330213cc59f004a4152112d12314d1084e09581290425009681f8bb50dd2515c33890452a9e05ecaa680db19ee0fec13c957b04c20c24a478393074246ec0128c0b044a15d42b984150c5e14ca13cc3fb0b2a411481f830919ee0e8413d8261218e09e411242138b3e1ce42cf8249181257e45d48f58835b1e244b5927d035904ae094812b042e04a410988ad0d82263a456c213131e01041fd82130252167c095873d0b4e092417688410cd63d9c4568371251522b642687e9115a197cb168984915b21343f4884320921e241e88c512962111453a4213825204ac02088e51382167c39e88ad07b2169c1c88f31108240fc82282752a9a084caa78cf701b602c40e7829b02463d64241891c91cb0104094859f26d604ac39e8c4d11c904ae2cf81290e8204aa4c7d47f139a31444b7412b938204ac094898e84272104421904517461e24aa781c70426266a4c7c0410b3e1ce479885a71082411481f954f19ee073c0e381cb1eb23a4c6c8805f139d04ae095812907211b062d388410d8241144d18b8f133504ae0208129131e28244eb859f14124dac1fd84fb0e723134798812b20da3002504c72913d5275e27d859f26d60fec39c812b189a23824c7c0410252263c2529618931f12942cf87410b4a210481f90450e7233dca2b954d21a232da472d06d04930e4c6008f30825304a402083f7049202fc85b4129825227023fcc275131e2392183c3d72cce45cc6054129849201041f983f7216e1c74159859f060e1fe41c7898f025258745b28f8928f605ec374867101b60b0c8588ba90a5d263e065867a8ff30fdc4c782b28f7f1ac4161430787e60fdc15990b70e3a0f5c81d87f90f7e04a42d288432092448c534830713ad04a63bc812893af0f2c302865f14f91efe06587be8ff30fdc85b871d07ae599c8b98c0b04c203dc1618671222d1b064208843208a1e248938c5114dd0cfe62e8c5113850bf662e8c5114d109c61fb87f884931c8402084fb07ee275c095c12b0ef209244c6412b8b4e1de44208843131a2734822903f0f124124a4881ff07a20cfc1f983092a9e2ed483492990d82) (q (ReplayFast.packedGroup 6 0x2230bc50712bd0e6e1ec875e86cf0f445c642e9874209ec8a54293ab9a59c2148c625087d03a630b82c281c70f6c65f81551816088a05dc20106ce197c1658273078a0f8c3c987990f6e41243b4839b05260a4438882e901d2038c05d85e10e921e94121465da2ea554cae68c06832318b40c8436785960dcc17383668cb7194c34d95b28ca7345478d45698ad2382a319cf151e2e115c788463192be18be24389508c4b2c8c2ed45ed9d02133c78a45ebac7a1fbc65e45db8c36434416145a38b3a4eda2d0c30912551676058885a8ad315a405c80b7123d15a644f80bd11490ebe5ee83af0bd90536093814c8a87331481844d7910640fc69e449592fe5662043c5e1010d0e66b2395510371084e61f818504250e5613d8016869710dc55f41ab830a060c4ef419187ba032c0c881aa81fb0ff41ee820904ea03f2084c72102110d262a188e885b70b6c53b433f872a1012194c1850306232a187c59f14550bd62e3913685df09ec15e429587fe09220d5d4d9181e08742b981550c0e0cfa0c8c0cb07ba53640c5821d0bd615e40aa916519d10426012810905de0a5417a859d149e24843798a310802293c29f83e70b3e1ce40d581910ff6221a17ac10905ea0a520d5c68f03550bd62d388430f124c544c14295821206b429f8b9d10864124891829514090b861d783a106550a5608482e1052a33ac1e2872b14bd0a5608482e105de00941878a4f052a0bd2187c2ef0b3e042420082e1004a293c29f863105eb14fc5ce884307ce0f14395860515de19441b8965313010b86084802505c10a863798a30852b1e74176853f173a210c82483e71f1219c426b86e9118e0f641e28af315de1b441b882a118465554194829511aa197446242e1949e14fc26b86ef0dd60b82150c3d9078a2bcc3878aef0da219441b8942f18460a8447f83a9252e01a49a442e1973a21343f488430d1e1e748248281078a546c38782e10ca6196c3f987c285df0bbc08485a7109a1fa45ab82f485df1a3c084802508020bba17ac77d144503f607e887d0cc6198433f940883fb2f840ba40fd84ea0ff41ee820721020a7458380c505ea0eec15f80fd03f906461038c0920da15a468c4109861e00940848a4f0a7e167c2d28841207e210c407873d03b60642187c68f004a0424177ca4f0a7e167c0d5c73903233d642b6856908d211d42418481089213147a68f411b223d8c30092a12d19042608481ab0321084e3798826836740ec48541ab84e20094527853f0b3e06ac0d984af2536505413a83f907ae081c42388370ad230d41dd86b117660d2431288ea836700945278725142906ae0128a4f0356231c2cf873512b650544ec41ab83560094527853f0b4a210481f8c3f118e31b44f2868b04ea0fdc42190491082203c1eb89dd07961c3c32890a7160e0a740628adf05ea036c5d98671093d06ae0d5877911e106ae0128a4f0a7e231c52785a5108240fc61f890b07ea2344159903b0d0e20dc4bc88fc832304240d681910a7e16944219471042506460d6853f0b42210481f8c3f108606ac1ea8191036622ec2d08841207e30fc187899a836706cc1878ad3177626420d9c909177623ca0c8c1ab032206b40d581b3061e264c47b89b0836714fc2d0884307aa06cc345908d1182206445c41b38a7e168442182ef0cda06ca177c8c1177622da0d5c1ad0a7e1684420903f187e06ac4cd830f121506ae0d583f907aa105c20881ad0412167c81d82ef19261adc58f42ef83660c3c29f85a1108240fc9158992836714fc46185a3120506b60128a4e8357009452788c711a20c3c4b74109835a0424012834b03560bbc1cc8495158606cc54a87050ae655ac60788952a8e29ca0d9c59f18ce19d444c889b10d2202c0d985a114e657944a9439995a62b8461f86f31ae2061444b8ab10ea630248398ada85df0bbc29f88c70b42277ca63884085df279c3aa8ac283570d2c0d68109004a0e642ed849505de06ac54a45db95c214fc4bc8a9701f218bca388a7487330e6457184958a7e16844208843207e203c0ed439993d2231c570434b835a042401285db06960e642d38841108640fc40781db0b4e210c4038841207e1e8438287c70ae61f5c855865909290e661a58ad307da0e6457f41ab81f206aa2edc34b0b4e2104822903f0bb6231c3ae45db804a27cc8938ace873314fc3798b648697167c1fa890e835b0d2c2ed8109035a14fc2d28841108640fc4078c3f0732076c56243998a7e16944218841101e40fc0ed85a510861e2410489a118ba31444bc8ab114ea2a5c83685810e09076e33990892846126c28183990fb106b61fc853f004a16944208845207e1e1461f86cb15a606b407c8c870f8e05ec4978d3701ae048c03881db04920dc45a841ad8b4a210481f880f035a07fc339863321111b2e29f85a51082203c81f86cb0fe11fd681d8a8a8fe326c429f85a510861e2462e903b15790d2e2ed8209021200941a58ae1133e2cec2d38bbb14e6210c54a878907fe03e43828c8704ea31742c082bf107e2aba1a5c5db021200941a58aff0b4e2104421903f0f121e843e387d718a255ac4cb47d7aad629b23e3c3f904ea09223d0d56b11590d2e3d08bbb135a169c421878904122cec62e87c70e0a321c81d8581069629923d0c5a71082210c81f87892456205c3458aa08bb7) (ReplayFast.packedGroup 6 0x1596af98a4f0ffe22ea024c779009209261248a768a17520445d43c78a6e29f21cac03913990926a2880be8093238c124832100910926200803904910c8616b8a0486234bb43f143018da246da177c2d712e109264f589cd1096234211fc18d0455066601d9428827714dc525412d85da53f402687248103018ca9e4075ac6e18f2026c20d05dd00e605f8039009a321c0cf819917da03e41ff808b0361013601c80bf190e01340f3837117da0ffca43819f03321c142b9857d01f21e141ca859f00ea321c07c83ff024606c40968217007625a203ac59f0e723d64a99812304f6129405887c71182595418c404d817e00e45f683ff190e067c0cc80f9009a07ec0b081b0809b02fc01c83950b3e1ce46c880f917da0ffca4386ff0012321c0f0804d00ea3044124407586420c449c98122809b3a4c7988f6f065a1afc41e8bf51e1a3d04858874b089e3d3201cc39507fe0be405f813b07b6514c110815d20ca15cc03a904d02f645e48d680392c5e521c527859f0e7236447498f411df201347ac89872be6245411f8a7c809b521c2cf853525f215942d28f310892210439f808110460134285413b87fe02fc18082ed03422fdc1c194fd2306098ca43905f291615f407d872503e204ec2fb8033242e0cb2180c3ff017e521c1808a4e816b293c2cf95f3117614dc1f392eb016a29f21cac3ff210a02fa180c487133629bca40890a817f1c8405f82f9078e167c1ca868b0e721a2c9b58d0e817f1c8401280bf02120c0473993c9181224a2180c0bf0b4a210c3c48c0902120c0205fc109017e0094af385688adb1c0495b4569925608041f98b652c3a185c970451987f609845c444f7804a229449144afa1624f84310852e884f58f42f587ef0f221e0a1e9d0db24910c3e34f8a02835b071c60640bf8e4202fc0d684fb04120be41e383d30ada0c3c6278c09021218bc83684a501aa15a21e9c3950b3e40ec39c4395821218bc0d641b1872a54ba0b6c27d058904ae340812a8123017c04840bf817e05b4ada81b0842f42ec33382c2836302fc0d684fb1812085c187416d85f20f1c2cf816d01f212ba0b6c16d07a6085c05f82f9078e0ffc1048c4f036209d483682488363042437581090b4e210c3c4904919b617620b6c3d3042e02fc0d684fb05f20f1c1ff8209189e15b472b8f21209a0c3c119857d0ae621bc83688b504f606c40b6842709ee3d0428c8f6701aa123c70548b59e420b14848908f258e33047b18f670d3e294a437d5c91b22044447143d3817e0be41e983c690cf283408781111a990f4e1e9954a8e53315c2954667857e4244847861b25b1146628c86668dcf09d41ec94d4878f1c841e3903b0e2a0954084892b28da2542369cb051af10f1e45a87290212285438a8bff125502ee05d8ce084ab095436983d310ce0f1c1c386e70e4210441d389ad175e5892433c2550da60f1c521871d14fe23dc9e489ac878f0f1c12ac6d3142a009447982548e7b4c5c0ae94530182031c60588ab010a07c21b3c3670f250f8e045873c82f31cbc1e183e30f921bb43f281790fa741143c4814d204d1b4e2cf87410da50cee1f785a510de0cec42046d38da62ffc50a479d87a251ecb0e85a5215e013a373cb970f951b4e50a879d0e2a27aa1e3c10912bd0bae519808f027a25140fc428585da0f6c0ae94530c560f1a0c4c3e5078a080429b88670dce108cb0e8841108606340c4904906fa2bccadd87d30da60a1417548f7a10a0e9c1c383d31a0523ce38e8a42829b08b4027c04f029a41a2438c38303521be41b586230a5d1c5638a87df10e22a2ca848a9890e31f7c43848eb8b9255b2474c89520920892472c6ff0012232e3798aac8d9f1b3c17b48c7aa5a59c2460c4a515c614f456a48bb8a6e269a45cc6f3121522d60848958915b30fc4a647df8e42095238ac79d0e2a2a2a308c639181e24b40a785770c211d4e084894a8e2b1e7438a87df0ea621c23efc62d0fbe00923a9c753113f2a8c443c48715211f7e3ef81a3110e022c0b085351326227c0f848a598a224ea44fc3711035226608489288f0b4194a2980c701821e12443c7df02c21f7c0d1808b03e51c563ce871511f921c608489488e2b10043fe871490df37cc57283c11169216e16588ec909f167c9be456d8b3e2bc42b68f58908f0fbca0e484587ca335212bc3fd04ad20fe007800b038120ee7a88d8903a63a3241bce891cf207346b04827807e10ba40bc00d29dd015e76880571cf607346b148138192344a405c1b50b1d201e0fa81f1011e15923f9c1f9063a07ca0d2c1a5033650c23f8c5c1211e44da3efd489262e181a3c2d22f0aea15cc11b8235074e03d4303918102750f1ea9c81f084e70f1c13987848f8f595c3e347d78bb6110a3e3c0d7218a4c323e2c2f302a650922fad5210be91f0e1658a10825b4b1c8ed812c86df48341b7475387061d4a3dbd53710262bd2282c50529111e8637f8ad100111e1633e87de8efb09d46f5429584ea0a52210c4d70841184606586070c22067c49c475f818650c4455808503f11d561f3884e8ea70ff43e2474985ce0dccadf44c787861c9c26346758cea0b4c7e5429597da0a5239ec085002d1c960a88161002d1c4637989508ddf170c31e46eb87a20f3c48f46cb848a005a343d4c9224519b61e893288c4b1cccac846198c32)))) (q (q (ReplayFast.packedGroup 6 0x2fc05a810b0e420ab40a68a4e804b021c05a87210b4e16845278959004a121a2d0c841207e03f40438721187e2542243c7210b4103f607e84868b43318c4954487810e1c8430740fd8d160fec24380870e4209d407e85a70b422102243c087017e252c043881912c505364a5814d12a1021e05a86cf090e1a2c390827100f61b0c04383e70e422d7c37989b8810f021c345872104e201ec13a83dd136e081c3734087890e1b0c345872104e201ec0a689e507ce1a2c13a83dd0216081c39083fb010e445c338909702fe554c1308263001a428c2f88820810f0f9c04389be8dcf05741c192df00020af2243c68b0e4209c403d86c30dce121c4f246e78e4209c4345807b28ba27aa367c0b50e42318a1cdc27507f621f433f817f84ea0fec43e909704c605fc330829c816b193c457868b016a0e6ca28890287371b0c345872104e201ec10388d11222240ca3683c50e56242c1cd891a816b1a2c390827100f61b0c46883dd28da242c1fd80b50b2a185c0cd80c5137a1b2e13093a6816b1c8405a89148d871c8413880230f951a2e3ef8a14804b2f6401243018e420c02043c3bf010d01361ec8383009a04b417692df29fa1b2a070c0e1119d19e639089a3066a244233ac13302e90ab639082ac8cd31c841384667a11a266a32ec2750cb9193e39084b68c5f32b466c46178b2a5762070c0e113a917de02e81b88bd7465c9dd821e8bb322aca3080168467110489f80670465174691782348b9f4aac22085a980ce048a252d049094912de0118109126d0c2620e84f082831d5c57d40eb8792210c678884c81cb0e2c0fd402384e216a463c883504e231e414a85a90b4e2104421802301ca09c413a85a906120e7484640e5a4fa2772011c84d0fd2210c42085a90f12593c0a08a01004655d481f904504e20a540ff85cf2a9a553c5da80eb01ca1f743a685070d8612da2e7ca0713d516a61388983195e032c09180db0efa1cb450a4597870617422b4d0d1084d15969f781228aaf030c13a84cb262e50c445580852c3640da096c383025914f639386748a6f13ec17e42af80220aba285c94312c10a165cb82848997032437344a58e5e56ea09cc1390d9d04260e1810888470fec52d43ef84162c721f0c61f0e890abe00a82ae879b1a5c61043c7874a19e2043c731183100a6014808685d70bac57f43c3823e4fba1a3c347072b3ddc1468e10868f3e144128fb886770bdc8a443198eba27ca181c39d2b19066e0cd87c4860322543c98843059a1692175d045207e0b362e7954e847f0dcc11f42cb82ee082c8c742b7a05a2cfa12ac23704930b9c1b9834681770efc05d422d860623f20c4c67d0ce623ea0bcc6d51edd053661f903307c104fe16580bb86e61d5205ac5370ea1013e96c864e809312342cb4039809202d402782f900721c5425282f9009e053205acb7f017d013e01c881d1429012617c80390e2a01243bc89cc8093012417c803904aa13ec50a80bf016a013c09f8569078e14dcaf9828501762b3209fc04f016a0be401c8a1507de012412a80bf03861694b0e8843109a063482487e9027e269c4c68189134504fe142813f0f9229ba05ac04905f200e412a84fb017e0e1c02780b50a6a15a429e853702ba28cc57640b5809e0be405f8039142a0fbc024825509f6167cb0e817b031a08b40ae937f1335013e17c803904aa285402784fb078e32d4afa404985f200e412a84fb0e2a0124b1987468093012417c803904aa13ec50a80bf03860fbc05a804f0a6a14f429b8aed02f257cc1c382ea845b0e1c40340b585f200e412a84fb078e013e01c85a91429012617c803904aa13ec38a80492c66013c4e64049841e0be401c825509f6285402482b7016a0cec488404985f200e450a8255009208b405f838305da0922024c2f90072095427d8715009258cc2d28841207e1d7215bc20f0aca57da024c2f90072285412a804909f6167c15b92eb0b510ade107850b2bed09261fa83cd09f6167c12492eb059a0ada124c5a525162102116c4fb078e57dc478414d80721c544e6404987de13ec1e395f72c3a06344734039809200e209dc3ed08d5013ea3b88d08093013c05f804916fe260a027c04f06020f0c1f282f9017e012426281c30492053429a879c809f0c0405f8049009e0e0c09d404f809e29bca368a7e809f0be405f80490aae0c041e183e5098a070c3ac9027045a05340274301817e01245bf9451134602fca2893c914ed04ee1e283e505f202fc0b284c503860c042d28535236e1b44386814d0276220a180c3c507ca21043e9884284930f94376813b82762f4a0a6c0bf02ca1e243c787e5111e58b45798371060104ee822814c8093012401cc0391381012605f824900920a1418c8a3107ca0e540c6813b2c390e5652780bf0cd21cf429a837108450c6605f824900920a14a2883952be62b8c2d28841108641148248318872b02fc12480490cd214d42d28843209251448918a768633338409f428587060a12124c319072a0c644c6831914fa0be405f81c306320924265962507a21e2482493a520d1132e1f283d104021694af8961d10861e248249069009e1c3426587d88633260c18c80bf28a20f342d288430f1241243878b0f109d12969e4896e86334f242ec831911861294b3c89b08bb3042c0244569917626b21e3c3c714fd) (ReplayFast.packedGroup 6 0x3aa03dc0dd01d605e43a78c4100f607b44ee87d114d20f3ca2d8abc83db0374075817907ae0fdc9f1814f02b64edc588874f09f6081c13a945d253650540f681e90e3a2d3c50f83d32122423c96382f7086612245e4417980f603ac10081790e4608bc4ee9403119623a4a1f422f92060c24534420181ba03ac03d84ed1566277439184fb047a23920bccab300f7037403d871d063605e20cfca770db251120bccdf700f503f613a82e880f701ec58880fd079628c40cf8a4a81fb517403dc0eb01ba03f40bc8201047e095403d859b07fe08dc124822e84ab13ec18c89e5112a02ec82482d72876273486589f0847f242c468859b07fe0952100c3bf047e28c20bcc0fd01ba2b1c0bc89eb00f61a1c53b4179958e30fc44d879902f2244207ec0eb280603f44e080eb01ba080411e8a0506130c445ed4201840203ac2c9834b02be1584865947311e202c4891865f1106222c3ee880909620c2424b434b8402245440884b30fb508f61fd86cb173103f606e80eb01fa244411e90cb02fd08f6a0189eb07e62b74a1d8883207e1c64338811702ff475c53b4117840e0f7481880c502fd03f607580fd0e6e0e5c08b823d07960d2c11f905715a50e5e39b80fd01d62b1c4888c3f112a226c824879928762b745e6817913d508f64f288d1047a27da1a5c74912150c0616e82d7150908be8eb8a6e82f3037c11740fd81d60374a0183010e6e19bc07e817913ee27c426b943a82f30d2c0bc8afa869705e419ad057122903f606e80eb06020f2ca018ae913d62b7407e8a770cae516a180c3fb2806164c0af8561044251cc39b83a10b7215f4278919d0be61b7c8489552833f1b540cf4273802644f4a9740b985ae197c05c8397224509c60118a82847b0b7405d422d804627d206ec0dd01d6519c54580eb28ce03741168c4107ae240c4ee93b1157a1ccc76587b9155908b611e8723172208b211ec0eb28ce0374559422d81d6519c06e8902833f5324386414d80462aea06ec14d01d60374a018886829b08b4138814d01ba03aca018723033e057c11e82d110b508b6116827189f6037407594031882053417c86ff0a6e09c40cf815f0cde1b645608a711a7609ca138c0dd01d631040a685930b36067c138871d10d6078415cd2af046e0ab61ce90fe84e350ec4588882833f164c2cd919312aa40aa0a6c0dd01d6164c62094030b360be41ee8b99219624b48158011033e17440328067029a08b448a872305a208f605d8acc845b08b43918b90845b1c8c116414d89f61bfc33786d90a6e3e5c773901509fe406c2b181ed06960cdc7ee407f889201fa08bc93110d503760a680dd022e2764391823d13e2432c15c89cc847b03740a6872307ce50ec441903f0de21c6208bc8d101bb05341f3823d04e2432ca3980b101ba21e453040dd81ba0b4408b427197be2a7c391943b25da220a11ec14d11fa1c8c11e90cb0ede23c211ec14d0e46076e1168914829b08f4588814d13e208f4588814d055a23420a6c1db047a0f5c0a687331d962c441388a9f0f722b32138c23d1622076c0a683d70e663b2c13882ad85f219bc08286d5195a394a138c4fb0dfe0be433788b904e223e43dc890684e3041436a8c851ced08f64f5827112222a6411e8a7684e3432c48882f90cde1b6454c80dd1439076e01c802309f651743d041a1804628b20cac023154d05360a680eb032a168c5544195953205363cd89f702130f2c4a040fd896640c4058865519b903ae0118a50817f1a2429e40b580462be2043c023123100e60118ae6804b0e7411b402381fa009404380b50d161c8401c80eb04ea02fc01183ff04120f641788cbb0cfe0b148ea86510b4e129442140eb810e1c8401c80bf0d1609d40118195016a0ffc07586c30b4e2104421903f101e30fc0ed8ad281fb1c840438039017e1a2ca28802304ea065405a83ff01d603f436140eb87b233a40d0838317ee5a4ca7040b5810e02fc361872100721a2c1ec80eb021202d484688950eb902d605a81098e42021c01c80bf0d16009407586c307b251b4333830081d71c840438039017e1a2ca28859f26d6165a043c721096e0ab4043872104e21b0c0ca80eb07aa0532075c72128fe03ac0438108855b021c3a9414da5ce2392084cab3262a240a075c087004a2652043c721096e021c0a680eb021105360a6868b0e4209c41ea82ad0d86423444a8c3f066a1c8413883d525ce242a156c0250d861c8413885a707aa210481f8c3f25ce266a075c721055a03aa0a6c4870e420cd439084f70b4d042601281090a7e24a2084c109055a248a07ec53709a903ae19a92da810f193c04340b5804a25ba043c721010e03f405a85a510861e2462e80eb0b42053445740eb8e421694421878918ba210481f9577103619a445687ca816b03ac39085a510861e2405a40eb810e03aa07ec72104e203f42d087210d8603f42d28841207e30fc421957710362b1a07ec6c301d71c8401285a5108240fc61f899a810f03ac04383c901f91686345872107aa1f842d243c987921a2c39086050b4a1944421878918ba280405888af214e0536a3b893e81fb0534043c08701d7121c39085a501d603f227bc721122203ae1f380ea890f00944c1414d804a226207ec0250cf102d608480250d861f2c27b40878e421a2c5bc8270804b042401280fd010e)) (q (ReplayFast.packedGroup 6 0x408a109d3df153e0f34109959127be19541e4893706ce264c0a283d114c202f49ec4213a7be0f345fc80db0e3a0f2449b813b04262a8ca468a9084271c7c1f084b30a76084c1e693df1522207c3fa43e1a7be2a7a1e6d3df08422a621e4d3df0792500c54843c987da10841e483cd17f10f2633983ed27be0f2454a9489079b036c1e5c71f08d50f263db84a315250c06335873b06023d9a1cbc3f316d90e062c8846e821b3624702810d1c9d07466028d6f03a239e20eac3810da6075c0ea8d5e870335d476b81d31cf90dd632f898a830b060c0c289e2819f0e5c067424d97822c640e28bee819f0e8c1fb84110f62020c32883750416081c1c0909d0016033c126816f0dc222cc46988a311ae050c5bd8ce28703083410483810202082410583752a1e0e8c10380cf07920efc37088ef01050f261048255045a1d8c0d0437581d60dd41d183bf0c7e2d8452943bf8e664f9a1cdc26f0ec20ed41d180830ca20a74a7a437587460fdc2088375072f03dc08e826e86eb020c328820b041a0ed41d1820716a6005c0338375053a462c37088d316f631645b14375870e082c1068b41169a0dce2b180ea864f0ecc000832686cf3104075435b9e5636240e88e8c82bb0bb403d815d07b6302452792df2bd606a4a8a836b03e215748b8434d810a09aa1a5c457214a1faa18ccf4f09fe3d12188cc4103b5008e0118aa48613008c3e1430180462a0217bc02314b90bae011854a85d3008c2a742db80462a3a166c02313310ab60118aaa8553008c4d442838046253a139c02312490956011893484a7008c580419ba8e6057c0cd8561018218ac1f181f28493260c529956f11c508fe39b93e30e6908be052811b2b290846328866301060e6a100c2752b6242020f6cc9b29f1076e2c99065014d067e2cd91b519022e920cecf0f06b637ea0ccc39d25f9050601189ae827f164c65f40bf82b2048a05dc023017e02ec4d78741279102ee05f80bb135a1c8c9e440bb817e0504a0193df027e06640ce84a701ce02ec1088acc833b500c3918687155904fe1e089951336264c391813e828302fc0ce819f094e039c39b89c103b61584422814083b73d641f2884505d61bb20cfc1ff13ba1c8c1f286ed208a40fcaa78bb50a0e1f720cec0bf05021c8c25389b10e6e0b6432b866b1f910666a348bcc824b04945fd8008817f066451280bf135a1c9c1f3889d1a7902fe0cc8a251306008c3478737033a067c5418295017e2a9a0cfc3bf0e4e500c9ef8bcd01762504548419d8d1e1cdc07589c10e4e0f9c3ab889d28ae0f347b1868f1e421a545258f670ac22fcc9de919916d106660118a510332129c55e41998332129c5424199894e066205dc1ff077e0f9c1b982e70de602ec61f9573112a225c54f87690f9e0aa20ccc3e70e6e039c4d88aff033227dc3ab889d15f615849ee85911eb215f41b382cc8333500c14a86ff15a62aa434493fb204902e603d80b9149d029e0bc807b149e03ac2c980a7017352241569486814f03ac2c9807b149e156c0538201017212e40f640b981d601ec527855b0b32164c2dc82490d6e1ae4100871d02f219bc42a8199047e067c1e2822f05ae29a453d8a7d0daa02e20ccc66f0ece244c4788915083e197c7fc40b99e7a3d7c22b8f54814f03ac03d8a4f0ab616642c985b90e3a05e405382010332092435c86b121fe04141ce83a10582434405c81a9228207e205cc855084e02e2053c0eb00f6293c2ad85990b2616e435480eb00f6293c2ad85990b2616e438e81790402066400c866f10aa092435b86b103b6067cae79551014e02e4213863321a20b4416b82c314c1029eae7819d040e06a40f981f90bd6056c10c85f9002e029c211834f176228520edc1db122615a41614249840212b205cd05115aa244c05c8a7a840303ac03d8a4f0ab616642c98200847f475c4e6423d9b1a3d7c7aa95d71e1108be1f2840a833f1c0c0cf421d86020b6c5744199a3da51cc0cc8c6083db312c1ba4179822e1fb403d8a4f17b20f74103817904ea0fdca2e9415180e0314455821d0cba08bc12986ab11222c1c14e81ed275a0eea117c3f715d6424439a889119e5087608b8179282a1c74a2e83dd07ee09d43f6807b149e2f64103855b0aba006439a83bb04a609cc17b4179822e1fb403d8a4f17b203ac2ad85990b262e642dc8733095a01ec52781a70026004455c843b01120fa40828178833b053c0ce81f283db24b41ee902b043a2c3420a4179a4ca01ba095cce50b99045e1ee807b149e081c0bc855b0b32164c5cc8221125a16e481581a70e3a04f40f68275022e019c02d95bd0a5e14ac1b88587069a1ca42e0861307c253dc213823c822f07b40bc807b149e16642c9855b0b722e640d387370d6204ac08b82c300da1ca2100c5b909421cda0f6c17907ba164c815813d00f6293c2cc855b0b721c741108b990402128435c854d03da08bc033805b2b7a109c1b8823d95962ad40c38aec845f08bc03d8a4f2912270450a8bdf147908be1ee8179044201ec52785990b26156c2dc871d03b507b6a01810503b607b44e08bdf1429076e0ed8902840305e42c9807b149e16642ad87370b7107b633786d90aaa394a0bcc02300f6293c3a0873902f247b41418f6e82f30f743378bb90c2e31841ba80c5230e17cc55c86c90bb101ee03d80dda8ce) (q (ReplayFast.packedGroup 6 0x458c666813b15090b8e21382e2827704ec53742e393c20b8c76042c782820fdca97424f87ee050401b824f060e035c079952e849f0fdc07b9657057e30241eb82b30442513a0bac14107ee42dca0a841707420b1c127817502a6058c0ac952f2cae15920bad41507ee026c20b82c7049e129c33584a30c7e18a49dd81e9074242dc88e95e3162a0c6c0ba8396849f026c1fb8417058e0e84314941502820cf4a9981e301ee128c253831b023a18fc335834b02ea0fdc3f8824f072f333453d434b894e4f7c1a593d7107e1fc4217433d87ee105c16383a1282a050425184a7078618fc33581f30ab61584148833d02ea0d2e3f8842a867b128c522431ba1b6110a171ceb91d6a3acc1718ebe858f0fdc0a083e884cf3aec0e28e8682eb0cf4133940d0d461a848038ff1089e373a0a0c3f72076050407581750e3a570485b809b082e0d5c1ac83a107460e9416082c70b32129c91342c7857e047c38e82c1057e232411289370a0e129c16082bf1192288428885b10b1d08960b984db27b5083e2e28e1482eb083c0a086e90602089418082c701d64f7c0a086e912de05d42224301a81a03aa163c0eb0e9e294c075820f27be050437489c1044b27f4acc420f81d64f7c0a086e92076083c163899513ba1fe44fe8224858f083c1fb903b0e3a42dc4ca420f81d64f7c81d820f13b908a69ae9148841f050437482c7207603ac1fb820f06ae08a45da88952092500406d82bf07420efc8378abc858f0504107835707ee1ba438e841707420b0415f867101b60fcc9ff871a845340ec114871d282a29a2114d03b045209d453442298282083c1ab83f7057e036c3749400841f03ac9ef81410dd240ec94d809b24461c7455e820f14d22af437492151769083e4e1906f02eb220c81f9088828b1c7c129414181d60504339940c828340ec0a0838502ea051449b93df094e5034114871d27ae083a114c3d106022702107c71f157a27dc1cb8afe828b08a481d81410cde05d4107838502e60b1c0a281431d1d05163378e8f028a2ada163d03b047f292c36a8a24845305041c2893682eb0b1c38e80eb27be40eca068175132a12544b741758e3a128c00c8733028218fc2d785b50b6e103c9ef83852076081c9db823f0182031c08e81211a6a09f4246858f026611bc60581750522513c11484eb058605ec2138671252227ba163c31b130508b625380ea845305041c2903b289e03dc17b4141858e05048b083a127ca036c1fd839f06d205ec5f1809b0e3a4a6c1168733150a08a44fb422d813605048b083a117c60fec1cf836902f64f9438e929b01b608b41388229aa9208a2163c14122c20e849f280db07f60e7c1b4817b17c6026c38e89c1058e50da0a0c09b22c20f541de871d0ce20504399834b06df19549f5434ba7be0d2c3ad89be86974f7c1a5875b13650d2e9ef83fb05660c042a7896486035774a2b4141a2c20f541fd871d056609c49e4814085ef0fec1b742db855a16ea166c0e71f790ab6342803f209502f605e88ec8553527c98242958b2612d48a54283a4f216e2140c5fd0c02180c7c84273abde244212ac55314ce0d74a09424587821c8c663840883ef133c1a54195816e267207cd11d085a00d40fb4023832a1a3c07c8023086508561ec8813048a0ebc14d40f9850209c415481950d1e0ffc07c820917d60a541f882750ce2423c848840729be1874583821520da050412a8bcb029908561e2868f042a0a0c139887f05990a0e13a82db05062f2c69e82ad112a19dc44642db87ce1914058897d126d0aa60ca803885030a040ca868f042a0c020cac68f05521a24011871f05ee1cd47e582cf03290aa615483f90d1e10ea154c2a90e3e0b6a154c2f706ce2f5c38f855505521a1c16645558e3e0bdc2a7c0bd09ed10ee07c843b190d0bde347894704e10b6e347873506ce0504ac883d105b6250417b42db8d1e1a24011906f110640fc16d82cf1f950b6eab582da8a9b039c00c44338d1210ca2a5c3930a950dde1bb8a3c8a973004602423184623f4a27ec4fd09fe3b9229fcec10a7e36222a3cc27049914fe0e28e8c8a7b3afc0e28e8a8a7714ec77a85df1dd914ee2f185e11e7914de28a961486ef0ddc518452383ae3af2283c8370a0e07140e98ebc8a0f36140e48d6e89ef19549e3844489af27a4570879b152d135630392ae81db03b486a8846892f0e0c584448b876a202a13bc277018602bc2458c468403048408f90810402125a25bc0850116048408f8b4707c511fea37847e896317048b544a5897206dc8d490cd07de13c42e1842e892f0b0c5f993e0890f0f9c67c446f897213040ba446b88da48b221dc73529c62dcc20b44338e7608547b54423a0221a7c804442187da1a3c254441b883659ac6cf441b8fee11642298f9c881756e42058fad08ba3eba205c45308aa3eda1f8c7050ae6303a14ccc6f0b36164c14c815b0c0e2cd21f6c3ed083603d21f6c21314790fa6314887487cb148c54e858e87c3109c52243cda2062d9a1e5ca4b0793151c522421397f2036c07a83f1079503d69ef868f07920f341fc821309460f8438e80190d1203d4119894915462a6c2a083e481eb128c2c88bf901e203d42cd8209291a12e42c7848d13f6172c2e386fd14cd0f9621b86730b6e40021f0c3cd27be1a3cac8866b0caa1a3c344871f0ce6) (ReplayFast.packedGroup 6 0x7bc11592ab0892049218cc465090e4aac0f181ef04560c64092823b006a1406107842e8457121c1158ae2890f08ac232822701d6078c0f781e906e213ec26e84a7281641f435c841b0272037c488441b806a0702115c465044e08ac08f907c847708ec22284531e6508ee7a1843b1e6908ae11d81ef149e11941b8822a8477106c347846508be03ac0f181ef03d2166425381ed09ba502c38e86b10d721adc243852f237a002403096210fae106411d84fd853e3a7a243c3710dd249ec5d882c30bea22da20dc465044e03ac0f181ef03d20dc4085848720fa106c278d40b09bb15d420a93cf10f5106e27d86b90836106406f8138896b392c72484071c8d121e0858a4f08ca089c955907d01be0844724422b878a1c8c11584870a1214049558f4288cb03ac250808f08be12d426e846500e2117c04784b509ba224c4d844dd80e2117c047833f096b230c25a891088cb11944d0433f816e037c08a87730eea41143c4833f1a45132e2cc919508da4c42263c5f511b512d648d8371098d129601a842d01b3164406c427d8aee09f224ad60f239e0e2a20dc5990836504a245cfa11f5e101c7db447b9f3e11147ce445f81d6076c0f4812123250b5651d88db05aa282a22ec1e301d6116c2cd823707fe54b4957445b823e4aba18cc3191d7d112610792b685d3112417444258892109221cc4490871116622f8a4488af1164522445588b62912229c457148911462a08a44889f14e4522444d88aa2912225c453148911162288a44887711345224407889629121f8c45d14890fa620383e8833f0edc245416982d2067a1e6c0df19090c4e23d83f0850b334c18942558b32095207bc28501ed0a669c283cc829f053c14c40bb880202ea188c10b062110de08581da864f0e9419342138426008a07ac0f5004510ce064875e808302b40204427a6ba42a220fc5e9104d106e2c880470972412c30f84f10886002ca14440b948a106c872840a86130c2413842d9a37a12e460942d385b20b4c4fc44098caa28ea203c4fd1dc2142480c4125824a22121f8c9370ac243921ddc27507aa0fdc1dd43e99dbe3ff4280900c85071664141407780ee291213cc65504f10f0e87d9639268e137436d842f189641820fdca1511c60b5452941d180ba50cc8fe81b882b3056416141c983f606fc49b41c78392071c0e84137ac260f0a099c133026e0b1a1e9ca450c7e109a1e1ca450c6e10fc21342c783e60b1a1e0ca1b091a02b409143bfa862328213bc5ed1e21075633993ec839307546f781c9039a35920ecc1d91489071e0e381cf0396359a04bc03300c24aac1df83d9012a025c98b84a704ee005a1dfd22d0b8255f21dec68f0e750ebe52289d11e81084621b8a4481f709d4331821101f6330218dc3ff21b60c6c148833129d50a3645c8916851321cc1448e0f051638c2144c289051a3e021cfc72312210dde1bb8936872f291c522435da7be03aa1a5c41f14890cf60568a88862742ac05342178aa616644488216861b190495b4307ab3a569a14ace43052a3ad217ac2f50d421a7478b42f59e421a7c7b142db887e17242e382da85c73e7c2478fb88253152409442db888200440098d00858f141c49b41ad980a06b40e8427d8afe16e2122c03906f20532110c4ff1e91085e53388a92501045ea109467022d08061f3824482db1234325816c838310bc45e842c82bb0f54ac092c50bca09f209cc1c31c8a392c7238e4d03d207dc71f41358ab607ca08dc199057d03de1c1815c81e7176c91640bf894609d40ba871d02820fdc00c820128a202fc08d93ee817f05d438e8019040251441fb814104ea1ccc3f8929b07aa02fc9ef8217019e03dc59583bb027203cc11081f3026a0d7446e81c084432f8431a87b5053503ce07982750b5a16cc2c788c905ea123210bd42104ea54bca9995e30b6e07ca100c3f7028209d40ba87330fe24a6ca1080bf071e47ac265867b02e205645a793ef2a6624dc91f824d0ced02fe0ba85b70442112405f929b04ea0f542c881750e66080425c8bb709e213bc18e89aa840305d405f82750e660fdc10b8221089202fc13a83d502ea1ccc0a0863f04022edc213411b8116046c60342218946088213ecd33176508861fb81750e6602fc13a822107aa51440a087f104fa1bfc2b085910e3a006431f8009049e2d841dd8a1f2b0a1b2407980f7159109f625189ab05b5088605f929b04ea0f542c881750e661c741fb8141094600641108553097250345db84f109de0c7418990931779085e1e9821684434f7c0dd82750b221c7400c863113c22fbc1dd85b704022edc283830d06265614277413b90721c4205fc13b04f609f41db83b5074216440ba93df028216dc2d7848d0b1e12f425c82c704420f8c05f883f02c607ca05fc0d7017d0b1e251859102760ed40ba85af076e09f413d848d0b1e12e4148814107ee1ccc33585b7074210449ef810b080224dc0dd863f071e57b416381210cd6333450242c7876e0ed428384eb05c504ee2c881750e3a0fdc9ef81410276128c2db85af00320b1c49b83c30a0e06eca9980f709490b1e0ba871d094600642d785b727be05041fb9451078607cc0fd9533081e033c07b83bb063604d412a81c0849f4fec569413b87ee093c09d80f72a02048a09dc24f07ee05d4399866b0e3a050416380db0fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x52607584370ab6158429a8a25047e293c525814913050346075810b0ab6293c2b0807d01a23e643379601051e05ec1088b1283c35734ae740d18ac219bc3fe855b0ac2580406881e703c20c9c2cb807881a3156c03c859717fa1c1c37d409d821607ac0f281ef01d615842ad8437013a0c9c0689601051e332c04a801119361b842d885ab0542049c4ed86c70db90a868368078851f042c74f8079242e2ff2068c10b065a0b8418a917101a20e741ec837e81a350bc03c409d81d610dc2b0807d021619bc11f809d20fa394a04ec10b021e07b4703407d813a01f4075409d81a203ac120948900b60274085952d09420252138c80114690906138824101d6500c2cd809d0ab64be41fc821a84e3090406880eb28060c4404e810b04e21ccc74f838b04360f64a4381a329120ea4b0d952d2ad109c607580d128060c4404e810b179a128416f85750a0a293c10d862501aa063c2278a4a848303ac03e855b2141086e37f889f00120b4417e41cd863e05da0c7cd85022638020a5c5910972504c19e858e824f042c3fd82d481a3042c04e81fa8143286402bc057149d027607583ff290e01f6a018079949e1bfc02bc2a1001101466ff844d1c05012651a82dd14910116138965d09f609c499f837b0c2a3ba4221934d00160114120843100a2366c5928d551ae600b40248d6300ae133c09382eb105620a43bd87430efe486c0a5809f014248dc0c782fb060a28041f5878c8093014430a8443001610c46cd85e321a236549a68d731b464cfc02480791b5201f4a038da680f336546aa90950d5e369416182b506962a7a024c0510c2a110c00584311b36178c8688d95269a35cc6d18b29164e170c2f38da7099a01e403e80491b5101f61a1860d0d7e0274b4c887680f3368c63e8d49051e29f2028c6150886002c21890d1269a13ec99f84571f463b3c64f8c9d1cba01f40e692b70b86179c7d380511d42012470e917f0f3e01e2024c51f0a4a1854221800b002212348fd821b01a20124243c4a70c7d01f600f8fa31d9e3e1c7d485dd0686183403e87ab0f5e43dc4198243013a1bd417c8fa70d7a477a120c27106f635f430a8443001600449a68ee91266115c00f84c509f63e8c76785dd039a24dc1758c61105643dc8bf824116b6387222fc7b310610dee1bd82719e26112c2038d9b0bd209c435a87cc84e33c4c22584071b364d7c7748da3053e112c2038d9b26be3524147863f27223694138935f1a9217a435c84a7085e0adc006800b093221ac0808d5488bb1e04174441ba3b6072220ac035085e170491643c3869602d2118c4a3078503fe07f82311f9e14247eb423189fe08c21f4c8a908850e066bf8f27039a3ada1a9c59300f6502c52742e78386026403b8d4684a3197c47842498332430a110c6b10b7107a61e48adc82730fac33640e183d204e407081e303de293c50c825083d303ac07081390942023c0f493e303c607bc265818d8e3a092209cc13903de078c07580e1031a16641c381e927c60e141b88a25130628c438f82e7044255cc9e791bd149508862cc941310f6088452541398272294a110c5752ae61c74a05418d81c204e431f838701d6078c1c281ef044228640c692ab07d2293a0c6d6751382293ca068371144a28c40c68d110de61a8c7694221895a04e607081e901d6078c1c281ef0e6613c411085b90afa129495581388443038407581ef03c61ccc27892ab03d20e142ba84a50273293c11d856d0249038607581e908ba038420d845d01c200d409c809500c2078c0f78a4f0a02049209cc22d0441038611080eb094e07a40f780eb044211740708591258215f425c85b925561ae411d40e188ba0e04110813908be03ac0f181ef03d2070c20a8383092a121c27d940b01c207b435c86b726320d4a24ac1e903de04e41c084150706117407581e309ba121e52792ab08cb1bfc092445d8442116e25080ea882b19bc08389f08703088407581e3255e116c22e84a12409088607581e304420e04957845b08ba48121c0c139138109de20a940a820f041c26940e1820a57fc721827701c1088607581e303de088439b84ca86a704a406a85388443078c0f78a4f044209462368124844303ac11094030dfd088623682210dfd08ae106820b16810886527813901d6078c0f7838308f209441158381044108ae1a981e3011e49ec09c81e90afa12549138b410456041405582c084a30d4c1c181ef03c643840478a4f24f6022409c80eb03d216d4913825109ea34841238b410456459c232848709fe50e44df44879be23ae42478ec088cb3ccc18ccdff091e3d1a115d155045509461c18a4f0272078c0f78221920a19bc110422babfe121c72142219eaa0884761413988ca08ac256846504a200d43d491070272117c07581ef03d2048420c842f21f60a7c66680d90be6161425e83e3015e585c05d89fe84a3094411584650c7d094609c846503de4aac11d413988ca03ac0f4841b03de078c075846509ba08ac31f859903d208ec0308a0f279e4a04868922d28fa170445381390116047c25b87d7176213a41288318827311940f7822b0c7e08ec8688061250213ec113837120fa04e40798486847708ec7a28f4f080e3cda29ccded1c02380c0fb8dfc8a0f3d647a084531ec5121e5d88cad11a90c6666689f884570c64232848703c6) (ReplayFast.packedGroup 6 0xbb42bd85730aea137490881af0a520654a9183610df21bdc6349543084e55020f0c0eb0ab606a41c184dd03f106762da8506832b15cc2ba819481ef16542c9903b01ee142c2b782ed033a0f0c39c87411fdd06761ed8c6b223a58320ccc0591b5906568b7852882bb114c203900682b709d41fd906d03f9033e1fb827507aa45d4aa980cf2b9a420414d830b2831054e245813988f610ec2298fac8257116c25541278cc204aa08dc7bd2ac10456391895881f701dc08a405780fa24dc51e80eb05ae1ff4024805707fa0824502827509da260c5e58a2520da0f6417880fb160d04561088dbc809303ac02484a100ad04464ce819507a2217420240a186962672024c04907220282087c34b1b0103ce99f86af05850286024893700ee03cc0508d7e81e701241bb40a18216012404c405794a60b7451e404980ae01f400280eb003a10dc05081e1022a012407986af0d6a044408d810f024e04e46d8848f1b9104e66c08407091e3702093d0b1267e0b0c0a98d56823704440f590b1267e0b0c6568d428223044c088811b08ae057499f8dde8237044c6ad8e29267e04e2079c1e101e6044c08d819d024d046e22b83f11c5503ce0f0810b02b6063c08d8105195a03ca08dd0b10216046c9d1806703f6040405581ef05821adc0cc81e683df375c2298dba8237046c0f741fba7460cc430f81f10e2637542298db883e336dc2298dd082b707c40938db1087636f2024c07d000a03ac00e84370142078408a815b009107c60f8815d03f507c6222840703e107ee6d784531b7d056e10e800518fa18ec30a818f02b6057608984570896389a09cc0591c5d0126085815d03c204e489e95cd0092063a0cec11308aa38a2093ce370226371a024c21d024e09d4024819d03e2115c26784cd1ad2374c0bb938720e907c66d981131c5506761f8814b88a6360209cd3cd029603ce6ab84531ab9015e03e800501d6007421b80a103c2042c83e8057024e057407984b480af042c03e907d000a03ac00e84370142078402b8e9f03de03cc11e405781d6042c03e907d000a007421b80a103c207c435686b5033a07ec656813900ad067635a810b20fa58848b88cfd195a06720f8c10b00fa41f4002829f2c4245c408d8cad0969078608581e120fa07c20f0c1e721f6042c14f81e124a507ee851839d218507c6085910725f6017c0f790fb053d07be0858e9f043a0b0c2a2880c822b07bc0508005022a07ec0f88111042d07ee0fd8115000a08f6271823a827304e416880b712e5085e9e681f10896044c6f041fb822a07bc05080eb003a10dc03e810b095a07ec0878cad0586203408dccfd04ea046a0fdc005096907c69e681eb021e35642038d56822b03ac00e800503de07c403e8cad086e04520f8d0b10fae0a4416185990d0a22a4362821683df036c075801d086e01f408a41eb9a9635342038d4e822b04e408a896512ea1c8c1e2946d24b61c3452786d10d09045698a80b70f0e1e2c4078777101204542498059093904e64bb81391375079e0858f9903ce25dc09cc139144d079e1f3846305dd079631f8396814303ac00e843700fa042c4f680eb003a10dc08581ed014106760ce8e691cda10ec738419d833a399c2298e6e833b101c2228e6a831b37346eb84451b89054e1a582708143054c075801d086e001403e810b193602820aec18d05ba05720c6c0df1375028665687d7022202820aec0df137d028608580d5014236140adcd83080e36020a9c0eb003a10dc002810b1aa6326c0a9815b08ae112c1f88e6721e239aa0adce6908aa016473890f11cd9054e9af92070b82110c0a98e71089a39b20a9c44b07e239ba0a5c45707e218fc73540a184ea2edc64d839d2a5d015e6ef8de308a6379200ec01d014203ac0a5801d00fa042c9118733070e0384082815327ae015a0a9c66f02a5052e00e80eb00fa042c0a592230e660e1c07081050dfe19049eb918902a708fc617414b803a028608581fa803b03ac08580a1003a488c0c6809a803b028407583f7210a0a9c00280e102a60f5413a847102ba01e42cc8aeb029619bc0ad81f3003a08fc11e8e8e82b70f5413a83f715d6077caf1852d2a5e512c5e380cf0775052e0a983d504ea03ac1fb908500f22bac07080a1000a042c0ad81df033a052a0adc27503e64b04a9992ff01a20a6a0a9c0eb07ee4214002810b02a6056c0f288eb2b1201e49eb84b914ce1ccc960846109590796825807882b7054c07083f7210a19bc0ad800500fa042c6c68c2f02264c2c8b38e0682a7038405083f7210a042c0ef819d029619bc6c68c2f02265274703414b83be038407583f7210a00140a9816300f216640238641178e4624621814b185d067607080eb07ee0014368815b00f21664023868528261184320861f26ce0cc4ae7415ba10a08fa050c0eb07ee42140858b1127c64edc0ad82b302f219bc070823f021645e4617400586e603ac00280a10b6e026a050c55b000a0e14050407b80f6293a0a4d58f07aa0ea460f40d1807645b204ece49089a3932002c09d01d6156c0a480050ffa2c6c58c807920da02961908a3c800b0524075855b03ca0524075855b01a202742db8111086e042c002819d2a623912002c111022601f408581e703d6001405281f10e4a0414648807883d7097c70541e784be395a0f2c38300f1)) (q (ReplayFast.packedGroup 6 0x8b40588145056d04ae028845b022e24dc03b833f01ea1e9c4c940f588b603d408b893700a201dc113822d0e9e041406f80991aa5038e22883c9122e16649eb8863117d014611680f50e660144a248b0280a304ac0a380f501c6203411680d50e66488c08b8937044e116c09e841707422c0c9f282c12b9a44f414990d102de351c6ff8ded00a201640e292a723b63ae209ec22d07ee2c0a071c14701ea045c49b8733045a116c2c983d727c600948a59223082e04f4172837107be4f5c0718916828f03d43999415028d0526116845b0131016e37f805a825702c40958145028f08b4581414587aa03d43998227045a559c84086ad019d04ae07a822d01624edc15b411781ea045c116873306a60adc08b80b101ea488c0708385070e08b4399822708b611c41ea941502560ea45db8105028a238c00e876d1aaa115472e414581ea1ccca0a822d079904ae35a8148822f08b447180f524460e14116873306a6007408b958b0e6650541e6411781ea488c1c2801d01c208b43998353044e116c08b847107aa50541d48bb7020a397416a8d551bba115464d90f31cc5045e07a9223070a0074116873306a6562a07ac22d025503c6052939c81db12cc227847e81c711443ca40db831a373487282cc819710bc1cb40c79f6a10ec7d540c18932391a05ccfd503323f32043d46702f100860108daa80ff3e7c2de8fac80b70a3400440578b6e057201ccff504a2375a012c1b3010e519c49b80390302009402b80ed11f9015e04393b701621d3c15a891a80730d9c46840258bfe021c3a7853080470d9c01180eb022e166c2c980b9029e464c81580c7018248bc012402381d6008c49b8367027e05540b3803901c618b430384d50426128c228835d094e1a2403480571cb216dc073876a80af0d7407a8a128073008c09f81550f760f6c9d9893706ce016c02b803909da3314062807f255e036c44480cb1e1e35f40e58294819701241398efd1d6e23642ff83430c323cb203fc4ed06ce2ce4034807f009209cc7228efd0556235203fc36706ee3c3a01cc05700b6008c09f81670f760f6c9d98593126e0d9c1038039028a034c6988f0f184a35f405481d72ab5015e01187bb00fd008e49b83670046015c0654023804624dc1b380cb8726051c78740238046238a01cce9f22f23232011c02301620d9c065835d018e00e412d838901e20aec4ff8a0b1dd619f41458f2d19923caa078c35d0046032c169940d00730d74184803880470d9c01180f12062053449b88d311b6235c1bc8200829b03c4818802300b624dc1b38057029a35f42508076829b19ac1b78f1881e30d9c49b82450046021c02b8b2c804724dc1b3835d01e2008c122803906122cb2078d421094e24dc1b380f1291a0e240a640f1a326164c2cd8b3501e24ecc1ce8ba50062129c251803f0b9e07920a6ca4d029905f62c983ad074a2e94815414d8cd6039c39b836f1fb5051e1b38a4c828b164c2cd82b8816b366c6ce843b1b41016e02d805d08fa528c8c9405b8b364abc11b805b073a533a01cc3670071008e1ee83672bca18e460780cb0c2204f42b989370322091452082e5004605340d080b50e82061a011c02304a60ff4a468257001e00c401f88ff0d6a116c2b3823307c101fe1b38390805700ac42c885f216643dc3b284250486051c03f4141889611142038d7d1e2e4aa4788409f8d5e12b2013c0270d5e4382013c02700ba027c22d84a304a6051430e93e104d6050438f83bd1ecd051604f8f5b023e393c79c84831e323c1464c8f50813f31c40d7402798e2009c0d7861d00be116c25193e104d605140a082971ecd009e090811f1e7206bc04789371e8e393c7ad860102163c647828e051d820aac013809f0f5a05f495141af9e723d6c21d8f46812f48b42e080970681057616f815d035e11147f242df9fda405c21d8ffe85ab355472e80591cbd0b3e19c8008859b0b3422584571fd10b366e284071b750ace39b82cc808b01141718e2085431c742da85be851f16dc11d42138b26303c14782a12156084c05882b313920ad643093e9162d0ace147868f0b26303c33582b30d12325c32a8fc7059e2a8a159c28f0542084c0ba871d079e1954a2a89f285432b8c1478593181e219453f428f894e2bfa138c82709d6097e2e084e10022110a128c059201d038e2c980e2847b0f84929821c840730cc6158457029502be1c182ed015e080c1d483a12a72077496e421d843a08f4222844d1b9108f66e083f11ffd08766e790170896401a10bcd891e7201647a341fb9b223d0402c8f4c83d307a46e48db508a6373a0f4c1e91fda0fc47f841e988aa115c80b41af82ba3fc20cec3750cb2263207bcd85088a360a050c0eb0b6203dc07581e1126e07ec2c880a12206269488e9385083220ec12882b705cd028607581e1126e07ec0508401035e06741cf80770132052e6c3814b1b0906be07585b5014206bc39182171e81028607585b5207602840fd80eb03c224dc2c885b103d23cd47ac8f15270a10640c7839e814340ec075859101ee02840fd81e1126e0d2c48680770222036ca86833f13e1085e7ac84571b2107f65028201147907ee0f581ef8b6203aa0f5c0eb0b2207ac2159385083258e42e08123080606520f5c0eb2076079c0ce84a701cd079e24380ea835f0784075859101ee) (q (ReplayFast.packedGroup 6 0x157c00c80cd075a16dc0988417073d04c6075811b0abe00640668553149e0eb42bc902b0b0e05a42db8353044604ac098951d075a563c39189ea826303ac08d855f01fd046e07585b7019a0d4c2bc8223205600dc2c083ad22fa08dc08d85590cde293c49b8c45120a04ae0c18bf0823703ac2bc902b0b6e03341a98a410f7a24dc3378c450ece03fe03b8b1a819b03ac2db8087875a128c25390b70a9901b62c784db0ce901a6075859307ba40ac0758069019a051ca10808709da0e4c095806d21620612036c3dd04ea046c1fd8be100da03fa095c0eb023601b41ee827502560fec5f08542825703aca108087028e0e4c276806900da414c066826d0e2e03ac3109421010e0f742c9822310da24dc2b5845b0299046e0759421010e051c1c984ed00d201b482980cd07660eb4b4983690e2e30a207fccc502b901b60759421010e06045208147019a098438b838900be01b403484ed126e03fc2af8177025501a607583dd0b2640ac07580cd2842021c08d800b00da01a4520846f0aa621ea08dc0eb0a8603ac06681472842021c1ee8207001e004cab284c10262055c097815b04da0fecae98357029e156408d415b81d6166431086230a65053e13a826d07f621f40ad82290a9a198c583411b81d65084043811b126d05360b38a4e819b03aca108087126e03340a38df6819b03aca108087029a051c1c680cd02f213b40a78bd1031a43340dd93d71481053e0759421010e05340a3838d0e2e03340bc83dd09da06441c091a9029e061c601804911c5061e07584ed029a508404381bb235205e447a90cd025e501423783c7030d06460a38736831b3b8c5a181d7039e35ea0c3c0eb2842021c2768593040e01bc16181bb253e16642c7417780ee35fa066c0eb2842021c49b8179029a051c2768717071a0334527812b1afe01dc2508176825703ac0dd8a4f071a1c5c2db8329073e3b6a066c0eb2842021c0a68147071a1c5c1ee85930446033449b902b0b6e154c2ac866f148204ac3b3839f1fbd05e60759421010e0f742c981790132157c134902a82f303ac1ee8179029a051ca10808709da0e24a678061030b1c5c07f417981d605340bc9421010e16640c0803108de2574295418181d60f74a13417981d6508404383dd09da164c64194a082cf059c0bbc6ff037605dc76c8f9b03560b740c2417783760bf4127813b05ba3b3207fca4f03761bfc07f416791720ca476c414d81d60f742c9814d205502ce24483e0804302cc010411b8166046a0aed03101d505568a193b8829b03ac0a680cd2061053e13a941b210105360759421010e051c1c980eb07ba164c11180c5040e09d41fd887d2842021c16082bf209e0dac1b283b305e6056c0cb806704aa49ca0a3c0eb07ba09d49f1874f2536051c0a695a3211e48fc31a829c829b03ac3a783dd04ea051c4d593b7018a4a6c9f1820704c20d3c863823f1889051e075929b2842021c1c741458c3604f6221812d80c216a2095c10b00ee31ea08fc3f11f5d00860108d78823735bc667838081eb077408d40efacc630a2059c0710702072c29140af898221ea053c3850e6d013607382b305323f142298faa808f011c07a84ab045a1cd2023c0f50e3a00640d485990ab616d4077804701c230dca8a941310f600c402685850596029c1428b85270a028631f823a808f03bc07a85b50ab6166438e8019035207e40f9837107060e1464a80a7008e578c05084430b82171c256863507de1adc0bb8037053e07f2050c55b03e6166443d83e10b0a240416540478ab606a407a81f9070a03bc1c180a706e207cc2cc94030142011cb3282ad0d0a1ba437c844300221c7400c8c9b01661b8405740ef81ea08b4077812b0e6d03be07780f50b6a156c2cc871d003206a4070804d023e022c61b951510f6161426082cb055e0f8a077c1a90ab603d40fc838501dd03d60d480f5045a18fc09e85990ab64f5c431940b04ee13c409a911d03d61be4af1812c827b03d411684a881eb03d49eb84aa81eb06a407a80eb0ab60d4ca058277026a07e40ca81e10df2578c22140f5835203d407540f986ae4a92059d11d085e138427540af918a131c45940a181d6028409580ae814303e4075855b0b32028438e80190352076c05785910972011c05994130dee1be412384f923121cdc86884430d6257542e1801119360b0c246829f0b1e3a7c3708b6318b2234a096c44307c103e607580a1015e04ac077c22d0e6d02be635866f01d6156c050871d003206a43f980ef266d028607593d701420e0c33740a18142156c8fc40a18ab606a4278404d8142502c0d493170ab616641c18c370a5616142c3951502c2013443880f9229a04f2026c38305da53f4026801729f21ea405740f9870606a461b855b0d7203e414740ef8352156c2cc8383186e14ac2c4852f09e205844389467262e0c8c1929259025a03bc5c2822d0d7207b427e815281df0e0c61b905d027a0d7c428805f069a459420880ee827b274c39b40ef8692054a059c55b0b320e0c0d48165282630dc24b405387a21c7c66d888b10d22024441880f207e19540ff8b170ce613dc844860b2456127c24887dd0d4a126c059843b0a06014c0778771087104ae2a9859903520e14b3291bd03f2187c23540f58ab613c2028c05101be116c08b893700a201dc42b812b01ea) (ReplayFast.packedGroup 6 0x30c0e4911d277e418410e836f010a07e40e4812f053e2e1c219908701761022061c0dd010a02cc87d822d02be0a6408980d9011e060c0618083047a08744808163085200ec920923f17e64304332812317ba085425c8649073a02ec160881704522ba2061c299022632cc87d8651053e481c06185f309c2065c06784df09d6067c1d18bb6832f194414f81df034a4fd41c54183810a036404780b302be0a640898cb3070a0c042078421176e0ed40da819f09d612e4067883f0caa08f206cc15f010a02cc87d81830ca22dd406c4183810a02cc14c81970afa044c116823d043a058c01d93c1042a4ef206cc0850166057c14c81970afa060c0bb80dd21f608b4328829f170e0474903803b211e036486181650176195426b415f810a08b4335836f043903961c3873681bb021405980dd0376057c588819b01c903ae1a5844f1e69014e2298052815f02bc0754231970a03aa071c0e301d508a61f680ea844f0a84075405780ae03aa09ac13501d5089614780ea844308840754223899603aa109c35301d5080627880ea83fb599407541f384ee03aa0f8c87b01d5036606c80ea83d7129407541e1a58203aa0edc31301d507460e880ea83af09f407541cf8b0603aa0e5c28301d502fe05f80ea8383070407541c5844a03aa0bac17501d504fe09f80ea8337066c07541bb90aa03aa0d9c62501d506be27680ea8357214c07541a190c603aa0cec25b01d506663a780ea8097012c0754197a7ba03aa0caca6701d5064664680ea831b20340754189acea03aa0c3cb7101d506165fc80ea83072f340754181a9e203aa0bed3b301d505e68da80ea82ef4f5c0754173a80603aa0b4d42101d5059e95780ea82b7488c0754157a32603aa0a7c23901d505362cc80ea828f16ac07541438aa603aa098c56101d504ae2af80ea8237156c07541138b2203aa084c59b01d503fe39980ea81df128c07540a18b7203aa04bc5b701d5023e2d780ea8117164c075408581c2023c0458085012e3c940778f26812f0214047809701d63c5425381210142441c95490fb1ea2333407f8f4e812f03ac042808f094e048404b80a11e26441c95490fb1e8e3d1414480ff853e0c3a04bc0eb0242022c04784a701c211140508419220e4aa487d842f0b223bc4666829f0be608c45978f5e810b023c045808501d6129c3d4812118e2434491687d717e6025c5d88ccd053e27e2077c445080e3c8c9538f28819f07d407081f2816b189c05a844d08aa3e72066c0cd1f3e11546cf40cd87e2114c6cd40c58c8e0f02029cc71082a3e8c3488fa4804b189ca1c81e907e21a440f8401f8c2a434419882c2800303ac2c38579075a16041dc858b005616e4150845b0946000400f90ff0cd646d40128053172a30f432a841280a71a2433580cc804b03ac1d6858b0772161c2c085790b720a8422d8709076e1c1c15f82c5211e455a00fc0eb00a615e4000902b044600dc2c083b90b16161c01585b90542128c22d80c502fa009400f8b072b6e033a00fc0eb0b0215e400f85b8804b03ac2bc858b0772161c2c0802b0b720a8422d873701d615e401585810772162c2c385b90542128c000902b044600dc062817d08b603ac2c085790b721c7404380251236235c08488d4819b06244778d288123437c9dc401f8772162c2c382a108b61cda000c0eb000216041dc858b0b0e15e401585b90542128c22d8053014e1cdc00f801d1849021e4e0905714a5014e07585810772162c2c38579005616e4150845b261d007e48d80531185000607585810772162c2c38579005616e415084a3010e007c2368001064e00c42c083ad0b0e11f4048852b29c21194527400181d616041dc858b0b0e15e401585b90542007c23c80870946116c00083b32aca033419795070d6630f45aa836e819b0c742779522803f021c015893701d603fc5e182f90b020ee42c585870af216e41508c35163603bc18e8c451962178400f82430f4a43dc87c8859183630b423b846118722124618408781d6162c1dc85870b0215e401585b9126e0a842518087019a03fc5e1830716362d640898c2481ff30d40e98b1a819b03ac2c583b90b0e16042bc802b0b7224dc15084a308b600041db846d019a03fc14d80eb0b160ee42c385810af216e415084a3278903fe3358c3d0fa206740a18bc2819b03ac49b85810af200041db83b9075a161c18381732ae200c49208015025e02bc1518ba5149e04ac094827916f9021e07585810772162c2c38579005616e415084a308b615e42c3808716de2f0c2798192810f00041db83b90b0215e42c3830702e6490415188ef187901ce07580190a9a129c1cf402b810e03fc06680eb0ac6120c2af84690902128c23a866f126e05cc08d8bc30002064c0398c2d196230c461c853b005618049dc411b8cde08fc5a240ff81d616dc066855908d2116c240847501fe298c03c40ff85f2039c08d87e6819b03ac00c85b7075a105c6fb4087819a0be409880eb0b6e021c066946701fe24da043c08701d504c607585b70fce0064234848108ea046e6838d2718e633ba07fc0eb019a519c2db811b01fe0e7c03b80991635046e1d6845b082e039a07fc0eb0b6e2e02066c0eb0af240ac2db83ad0b0e03341a9811b02d2055c2a9855f126e04c42fb841701d60d4c00c893701fe0e7a098c0eb0236)))) (q (q (ReplayFast.packedGroup 6 0x32405081330166035c039804d227e01e405381f8809b03bc06e81210166434425c8521008e0b1c0fc804d071501ce07780dd024202cc868813301ca12e429082c703f2013403987b481cb037409080b3026603bc2618441162201e4b30965681af171425d84bf026d032606e8121045a03bc04b80c90b92060406280e7212205d418081d50ca5032608d813101ba048407784c3002611041cb40c59e9a031421d844d1b75023604680bf845a03bc31f408d81de08b45f980dd0242023421f8396811b03bc02e80a1004a16242c380dd0242061c1cb402581de0384041865101de038407280a1040e083411680c901ae1cdc06e8121045a03bc05f83010d12009431f8083011a1a5468e40c98e3a020c1048121045a032401b8279058e05ec360830081cb03bc07083a3075608b404b841701ce3132070c2270b1e00ac05040dd81de481c9c290fb007649fc2e18113142e03840a384d901ba163c015c3a50055037610383a3076a0374a5540e181de0384090804f024203bc9af80e11b0e3d3c2258f4481c3481c2e18a170b8249fc87d9385088616f40a681770972089c10383a3076a037614e965680ff044c03f8cab195236847db844b01ba3eba03fc113083a01fc5948d9f164e11146ce80dd888616f4035814d23f646f203fc11307e211346528ca700fe3eb40a691fb07d10336338943901b21a447d7844b1b4102ee0778131017503166eb80591fe902be2a38936814712f42b54095801a51d2048c3ef001a220202ec6b700b9023e7db8d9f089a3eb2042cdcb20321134802405580aa052a02ec097011e194431f808500ba12b45f980bb01060314221843f044e01ac25c807301ca07e2046c0cd1f423edc22b8da080bb24dc042863f012e01746c38f4f03a601549df8e8a80bb24dc02e84ac81132b64163405d812e0214027863f011e19445f980c501060cc421f8227024612e493f83cb00ba052a042c63f012e2bdc5f9922d0475017e0a5805507e2017622a81aa80ab3d3c22b8f36809f03dc1f8844d1e8500ce7ae8f5307e2362a018c14d02263152017c4230d321a54803402d88a61a647fb40079c8e392c2298e4c8007001c001401b8b9a19fc027400780be046c02e80610112011c097823a8007017c070811b0386000c046803103ea001c00d8ea91d4e3aac90884531d59006e27d801b1e4607dc793401b8036149c792401b9e52484464a81ca800f046c0708003006207d404680470066017c27d81c3000e42c42939211003600b4017805505621e8c4168f4f099e0baa02ac2ff03ee44ac3d187d51e060374004402f805a3cdc79a8cd1059e3bfa016ce8b1d12114c742401b80363a5c74d84531d31006e7768ef103ee3bba003c0311d0e046c042805f014600bc0188f3302ae3d0c6ff84cf12f602dc46f40038236021404a846d090a000c7a2805f1e66070c27d811b03ba06a404280951e8617540fb82e9105e217c9cb8e9d27c217ec048400380be046c0428095090a11b405180e1038607d40039387005a006c0018f248037046c042809508da07c42c38575015e14bc07081f5045612bc1af801b10a2073410c8284805b00b47f185df201500b62ea85d31fcd000e27d8f01005a3f8c7fe8edf2016015419b84cd05d21174415800321661092016c60301223b740aa925c800f046c0428095090a11b402f80e109f6070c0038159005a3dcc7be8f7f1ef20544764402d8236021404a800708da038401680f51e49056608d846d015e2d040f88587044614bc07081f508b6121411580a3095e4fe413d885102b217e43358b790e6d0566191866e81eb170408d82230e3a116c02f846d014602140e1815901ea05a20acc11b04461c7422d814d010a0562016c11b010a025423684851e89001e08d82230e3a11b40f884bf0a5e116c0a6805f090a028c0708085000e05847f18fd11dbe178c016816302be3e3a0b1c055066e058c90482590c120a9c344900882c71eac87b824326960be4371900a82c3046c236845b00be028c07081c302c2058c792816983e212fc29784fb1122175c14080911fc240040b4802d145e0a1c348900324b23ffa0b4c4471db9058e08d82230e3a116c04280f582e603d20b0c11b04461c74236852f08b60534042815f8c42056659080f5810e238a003c11b04461c7423681f1097e116c02f84850146038404284fb03863dec7be8f7f1ef23b240a882e91ee620a4257877f06661b740038f83099a0cd457d40a3829a046c04281130972312462581e101ea025202fc05f0236021405180e11e49017e08d8085006a03840ac811b010a028c0ee847925f6011c02f8ebb26563c020acc47923e5024604882e882a3497422f82e8825f14bc309814d0e5104b625c81e081bb0ce41be40cf999a23c2039c00b0236053404281a703f2033c05d812d087a004c868822d008e578c8f28207034200040398159253e089c25f908f01ba0cea039c11b029a021400981a7019e02ec09691e50002578c0d08169040e002c21681f9008e03745d5827f00e50376206838a80e707a4116836e809b02140f481df045a02ec085961b070e41fc18b816102a201cc1b7829f170e40dc1df811d076a10f42ab8eb101ce1cdc026876b142607a4012909881b30874a1c869f0d2a40242258dd08187053488940bb81ba021405990fb045a) (q (ReplayFast.packedGroup 6 0x2bcaab80168193099c226853c818f00ec01f8156818b01dc08740c382763b0c3858ec680cb019408040bf873e01dc08a40a78ad6025601281310256025405a81310256009404c8143014e0024224919b072d029e098812b004a026405a8143014e0e5c04b8d91253a1c4c6c540a7826204ac01280990286293cb2e80a6812b025449b40bb8226081c90788cd0b1e00ec88c40b5826204ac01280990286293c49b80950b7a029e1088d82812b01dc471408f86560cb41ec847280f30a7c14488f0805300a46c480791e8e11347ad408d823604c49c280a680f300a410b8d89005201e47a3844b1ea101e603c81c303b501e68ec85e9004a30eca66800f0016076c872853f06b6017c0a181bd23b62b641a88179008254b2029c1ef028e163c02f8cff0b8a10aa019c1ef028e10b4215800d0b8a170c67f848d01c100a601480331b1211547ad4033992a00cc085965d029a185419890f11876043402980a10a1e0176029801101c21bbc24640538116326a019c029004a59740bb934d0c2a0cc40b390d10c7e1abc079834b11f227c43b58051073d00a6014803318763ce401cc0390b7900ce68d8cdf0bd20812014cc3b006636d459e80291bb217cc635842f001a002c2de89fb018500a659e8c3b00523d94292861f102a014c221800b038100a635f8b3d187643ec6c984e5098a00a46b585bd029a014a019cf3900ba16f4019851b26c614fa02ecf3907e200cc2de814d1a1a30ec41d805384e24472019c5bd07e200cc6868c3b0073053427281130972163c12f842f001a002c4fd4033926e04c408d84c8805f0254a69402d805a370c2228dd4805b112c1f8900c804f03240474025805a044c01280ef0066009c21a85cf279e000c0a68143097246f4625836c804f00cc180822d01de009c9548035220e10bc017908f007100be019802725520c04883809700a650e407795ad005e111484d4053804e03bc0198035016a10ba013c0ef004e02fc1124027845a03bc31f80ef060203d40298033045a56dc013405386020bd40728301045a03bc31f80f6806703bc0f3802502460174019805301650176016802501de02342e78c8f0b8e22840394053806601e4016403380a60c04077805d0b8217a42f7808d0066025c01c405d80a60094091802d060208b40778827085e0034005805d114227eca3a85c70176025c31f8039807203dc07340bbac924174019405d804a03bc217800b04de003c413802d045a01cc2de805f0c7e0b1c029802d02260c0407780bb03720424050805d006700cc066821c80bf044c0a384d901c1014e0128123005a08b407780dd119218fc05d893700be43ec05a882700a610bc14f800b04de01cc344835d15b20dbc29f40b5845a423a02fc22d01ba017a016c22d01de18fc01640579e26050478a4039818e03dc7df402d81de015c01680d90856009401c8fbf1c46123c7d040398072015c016830101ba426a01cc0ef01b210ac11d8057005a03bc06c842b0602025c05a80c7018a00e46e78ff100b2401a063c0f7203e1a6c80e40c5812e03bc06c842b00ae0c0417a8026816b00b478b405781b2014c180865b005a03bc02e8f62805b03bc06c842b060208b4016865100ba2fcc0298121011a031c34c811c80a708b491f402d860203bc0168053004e07a404b80dd016a1a8c0624053860203bc34e869f00a60374063405381de025c06e8138805b0c04077802d01ee1a4434f80971f4a114ca1c402d860203bc073809700ae07a4a1c802d00a5039e07390230d323f22073c6a30d2e3f1a06cc301045a423c06c80bf01ee1704077811f01ce048635186971f8e440c7d28455087636949168fb281cf047c180822d211e02fc0738f5d0d361c4c7e1411f81b202fc7b18301045a423c06c80bf01ee1704077811f0d323f24881808d018d047e180822d211e036405f80f70b8203bc8119103011a04767fd843b202503de07b811d0d221a7c7e5411d81ee408434a8fc481ef1a4c350869d1f810366116908f0b820c04077809700ba023406c863f023a50e2073c22d211e170c2e085c506020094077863f01ee025c02e9439011a039c08ec05702a61a5434f802f080e3fca07bc11d01de08b484785c30b8a0c0401280e7045a03bc31f822d211e03da073d103085a036400780e700a904762e0808c81ef0c0407780f58cb60eba06cd0e50832036420540e78a22130a072c22d01de48ea06ec02501de051206bce4908763932060cf3b01823cca064c0c90896047a064cd9d088a3682053c42b085a17142e1800f09860152046c02501de04f203cc02501de050c2e7839680e7053408984b901c101560a381ef001a002c246826f01c100960778025028e0374090814d00aa01aeb2e81d880ab00940a380dd024203bc026402581ba048411680ef004a07bc31f804d8296015422a83f11e69009611680ef004a4a7c02680970c7e037409080ef00d63d8c6c884551e8101ae32d830080bf03bc0f2404d8242037411680ef07a6075c50b85c70b86048405480dd045a03bc4fd843f00d651f484a805e804b03bc0f3808d004a16242c380dd0242047411680ef009a24dc0398097072e43d428a90d1087e110494e82910b92004c5d884c309b614fc17a8aa880731a8434f803880e7037409080ef00be0282026c08d004a0374090822d01de) (ReplayFast.packedGroup 6 0x116c16187d7083602ca016c45b0d5e1a042b880b280430074163401b803a006c163800300360094ae6800b001e00740028937037e532c22d87d705861abc059401b804a5734005800d000a116c001814703de008400d91a90a260fec0b6839b01c1006e01081470056006c01295cd001e00740028003126e116c0d6802d07f6000c49b824d00161f5c17b85330726098c9c484bf027e03543e0824b008500b600183908043000c22d80a680370094ae6800d003a0014001845b0036029c0f78147000624dc22d85110a3a06b412680e1091a446c2e585c70c9a1bf41fd83570591006e01295cd001e00740028003126e116c010801b038e46a41b192310166027c161401b804a5734005800f003a0014001801b06b246a200dc45b004a011c2c28ba1097e02cc04f86b500360b0c07c86408043007400180888033114407d839e801f003c103801d000a116c0018025018e06ec692842f00d2170c00c803309be00840a68073007e44640be4021801e116c0dd8025000600740028d2500d2006401984df018e10bc2e18a4f004205f4016803f874a0e74012808b01fa081c110858f11420b12016c01d001e0094527802108b6000c49b84510032031c9539253085e00a42e080051a4a01a40dd90fb0afe01fc1ca818f11e1008622d8003126e11442de8025000a349403480190066031c953808b01fa081c51482192aa200048298021054a34d40164033818e07040ab8399058d006622d81bb004a00ac0a3936309b202ea007c01d08b6006432892532206020c006800f28ea017a00cc0250006116c87d801d000a24dc0258033085a10bc08980950b8600fc0a681c102ee1c7400c83ef02de40e406a82b7199a0b9c469403f949e16f4228804f1e9d00ce00e8003004a012c22d802921f624dc005803f0076003c04b809529fe10ac2e0844300b200cc0648d8d0e16364202cc3b107461544621832f0ecd003e01295cd007e002c0078005000624dc22d82c7037e2b640db94cb06b21efc0a681cf039602842bc80388097116c00186b921ca107c95380b502ee0222002c05b00b200144da804a800b00141eb80ff082e0fd404d805908b6000c49b804b004a02641c78c091a4a03144f8405b804a18bc0258003126e016422d807702321dcc407879713b10166002804b07e6000c49b845b00ee022c06f8d231706215c82280b10fc6016416882d7031605f41ed850d14a901660288003126e116c03b80df10ae02c40ae87a70d05012e01288d1004a2c0a003c0971b21001600280250c5d00160128105000624dc22d800500e201dc5ca8b931aa600e44ae92ab00c24844006800713f6061a002c00500960094082800308b6392402c8211122d016672480311aa6027422590e50286392a018c419028600c2025c04b004a041422d80031bb639247238bd500b2354a025c025020a012a002c01d0009012e22d8e47091e035c35a8e4e803b000c0a4400588b6000c49b8077004a04143178d528007116c001802500f600740988097000a245c48a834b0966230c0ff946f01da119c4028767056e12444d2870b1e81001600e8005009600ac0f781470262000c04686a705b63c4478b843b1e25012e0128003003a293c31381310a6a01ec02588c3122a07fc10884b306961f6440184588097000c00e8a4f2cba00141088f12803b000c527804b010a007401286b521f64d7c001965d042201e2025c085003a4a9c006802521ca012c005810121f61ad49af829f2552000cb2e807b056e08444338de080af08447d6401f853e007a00ec0e500ae0094118801d11c5015e0728057010a1abc35a8003004a01ec03581ed00b601ac001802500f607b4042965d0d5e1ad403e907d018101f6012806b000601ec0f68057010a1abc35a8173009606441ff84e30dae425c66680eb11d9016e03e80a520fa092202bc003010a597401280e702e6016c03e805681cf041431784b481cb000c042965d00ad01ae001806b01090376a7d80d504ea28dc1818c1e810b000c04280d98b7a4aac02640858006293c11d8003004a021401a842f041e47c4092408f883208ea042c025000602140b98a4f004e0904016c6ff117200b2042c07101661074001802500f6260c4e080b7022e037c2498a3d28ca33b2016c02d010901c601288e2803719fc074801a808f053429592890a59007e1a388f080070094471845b0006007c038842b0b8210b4005800d270a1064023811b004a05342218729034641ecae7407188b61c7400c8003008e046c0a681130d4e00e40fe8195008b190426883e4803f05dc22d800308561704216800b0886116c02380030856190408d81ca8007000c22d801f02360132001c01f0236116c00184350475007e06e845b008e046c01286b90426007c90882010396068c0ee81e30c261bf40ad9211039631a403880250d9a023c06c8107073e27c406f87230221007e08d845b03b2046c22d80250d72084c35786b501ba43cc9a6801f193607cc09a81f92c12578c1c3829f1d3e011206ec11b022612e4277845b008e053406e8b3305b1037608d845b01ba04b401281fd18ea02ca06ec11b025a059408984b909de23ac22d8047029a48b422182030022069c4548bc7231213848fd40d9847e3dba060c21106320302069c1290319033646680d302ad02be10682070416))) (q (ReplayFast.packedGroup 6 0x2dc27b8004800f000404340058002294a001c1af02fd000622d8003126e000403b807080030014011800708b6002400080d908b6000c49b80250002293c2288009000e0014084800b0226028435b800d001e00d411d400f821259c4049823500260742006c0050212116c00180250166009c87d800d01a2567464d803b033a06f411a400d831e007a005c93708a2023c6c240018016001422d8209000200e400480070006009404c804c80030e94000400b800a0024003820908b6000c012800d0062002c002948d0212082422d811300e60654a09858b0089002e14c9385056e002a006c45b04750026003800508b61ae4004948d001a0c340e5400d800a116c9a6933f02cd002622d8003126e00940078a4f08a25974003800502121ae405081130d6a015c004800d118e08bc36b86e5003e59c403182a90a8a3802006c01901b500260bc819107fa1bfc004821b0519001e00281090412116c00181ef000e03840068011046a02548a8401183de0014084845b0412001c070800f0006116c006803f000a042449b8025013202542b59151291a1b941c8952d02e206b2006c4bf097615aa003c09708b6006c0038005004a05e40a783a9001a1ad400e95cf01aa02a4b1d400d88b6001408482351c6a025c01280110d7600bca3a8397001a44ba008c00508b6042411a8e35032216140f7820900060094a4b929f22361a3402a80110b82024c0654007804a003c001845b073e0264003400f800a116c01280ff030a0fe420b83a5001e005c00a801b815a228446494750b86171c31e86ba802f0fe407f8417074a18a40d980d50212082400189370142075c08981c5032602646b38d45079202f4071400f800a0fe407f8417074a0e8408494db004a06140c4809b0006116c007809f269a476ca318103118e54b405692a703b2005600281890412116c00181ef0a2e029a007c00507f203fc20b83a5074218a401281b3030a062422d8003001e38d400a8099072d005600283f901fe105c1d281850312082422d8053005e232435d400f81aa042410480a103ae15d40e2800f0a8a002a007c8c703d60c6c11d400b9aa2353c585844508a6353401c8d4a800b001400583f700a2066407f8003126e116c012941527ce035409480d311c60e8403b82c50526351a005c00b002a003c00e845b03b10056005800f003a001422d804d08b64344079400b812a002c0128003003607bc0a3802b002a003c00e800508b615ac12e89c702e2573401e8021072e027c35a80168043000c22d856b012e00ac0c38df71899002e01280030036002c00a800f003a001422d858d21ba025412e8021072e27ec006965a8043116c012809f0d6a0b0c32180168037025400581ef002a00140128021006e006c88c80a91a5e01a200dc005000600540108037040e00ac0f7814700da086401280fd057a0e44002801d002a00ac0058207004a07bc07e802122ce00dc001814700da116c2b589c704320af4007801b03620e9c49c84b100ea0e5a010c00b0006116c2b58005004a07bc07e8207028e00ac00a800f02fa0e741ed82e50cde040401080e100da12fc01e80290d5a0b12014c2c50d5e17e433f4021804a002c00a800302fa0f6c1728101073a05b4002401b840e07bc0a3802b08b6000c22181870b8e27ec50b8090801707bc04b802b002a0074002845b0006004c005801b21a2019c67e80210ad629040b88881015e061c287843d253e00a2010c1770521006e04b8015001e0074002845b004a006c0108c9b03f6573c1cf40218022000c010858522361234a3a85c7005202545204029840e002c00981ef028e025c22d8003004a05ac440805d0d750086103800b002600440f781470056116c001802501c2136c036856b1102145c25f910d00de32ec132867f024d006e00581ef028e025c0158015001e0074002845b0006009400d80210052081c03683db057a0e441bb8f0f017201241cf4029828e025c0158015001e007422d8003004a555c0fd84db0d4e0e7a010c3b501fa136caab401b802200940328147012e005400e800508b651d4014801b07f6010200dc48d0b8e172c2c2907b00061bf42998a4f0ad6139c0618008802b003c00e8005000624dc22d8021028e07bc00a802d049a038400d8011223612342e185c7006618f41cb4033a1a2019c161401b8042051c00a845b03de00740018937005a093407081ad000a009486e801b21a2466c94090830721006e0128021028e005422d81ef003a000c49b802d049a038486e80330036003c0028397013e1ad41618cc3002d00b600a8025005a00840f781470036003c00e800508b638d41cb809f0d6a0204b1180e121ba0b0c69f92b3002f573c12480ce802b000c010845b012a15ac25f9151000a0084001845b003a02542b58511007e006c49b81ad07220e4c28c8015002d00fe26080a2802b1624010802b001e00740028015007e16242c281ef012e00ac22d8003004a025429b81fb017e03c41cf403f800623841c84033804a00b401080970036003c00e800508b645b43eb8397013e1ad406e402d804207bc0a3802b003600740018937004a081c066821f027e004400a80a90b1e152c28981b88043001400e800f004200b40018025010200cc080913d2a1e02ac1fd82c106aa0722019c021000a0074007802d0102) (q (ReplayFast.packedGroup 1 0x1c400080090016001c1b381af00061cdc335884b294a3d9a003c00700e1002e005807123ae0d14530859d02b9002e038800117222aa2004c0711306) (ReplayFast.packedGroup 0 0x50e3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36809 : (runProg 6 (evenMask 217) (s36809,get4 s36809 0) p36809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h60 h63 h80 h84 h88 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4301 u20 20) u60 60) u84 84) u124 124)
  have u81 := (R (R (R (R Z4302 u20 20) u60 60) u84 84) u124 124)
  have u33 := (R (R (R (R Z4303 u20 20) u60 60) u84 84) u124 124)
  have u97 := (R (R (R (R Z4304 u20 20) u60 60) u84 84) u124 124)
  have u38 := (R (R (R (R (R Z5387 u20 20) u60 60) u84 84) u102 102) u124 124)
  have u62 := (R (R (R (R (R Z5415 u20 20) u60 60) u84 84) u124 124) u126 126)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have good : Claims4 f s36809 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,Z7778,(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z5317 u20 20) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1606,Z6256,Z1606,Z1606⟩,⟨(R u49 Z2578 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3868,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1095,Z5499,Z1095,Z1095⟩,⟨(R u104 Z1861 104),Z6422,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2820,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R Z348 u103 103),Z4831,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1322,(R (R Z5863 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2199,Z6592,Z2199,Z2199⟩,⟨(R Z3049 u124 124),(R (R Z7414 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z518,(R (R Z5084 u20 20) u84 84),Z518,Z518⟩,⟨Z1440,Z6088,Z1440,Z1440⟩,⟨(R u109 Z2320 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3430,Z7534,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,Z7839,(R u1 Z39 1)⟩,⟨(R Z720 u80 80),(R (R Z5347 u20 20) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u38 Z1729 38),(R (R Z6300 u16 16) u80 80),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2616 113),(R Z6975 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4734,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1145 u88 88),Z5573,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z2073 104),(R Z6458 u88 88),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2855,(R Z7228 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u104 Z392 104),Z4907,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1351,Z5978,Z1351,Z1351⟩,⟨Z2230,Z6664,Z2230,Z2230⟩,⟨(R u63 (R u62 Z3267 62) 63),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩,⟨⟨Z544,Z5144,Z544,Z544⟩,⟨(R u93 Z1486 93),Z6126,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2456 u40 40) u46 46) u47 47),(R Z6823 u88 88),(R (R (R Z2456 u40 40) u46 46) u47 47),(R (R (R Z2456 u40 40) u46 46) u47 47)⟩,⟨Z3491,(R Z7646 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z5376 u20 20) u84 84),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6336 u16 16) u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z7069 u16 16) u80 80),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z275,Z4764,Z275,Z275⟩,⟨(R Z1196 u88 88),Z5656,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),Z6500,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2901 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z465,Z4966,Z465,Z465⟩,⟨Z1377,Z6016,Z1377,Z1377⟩,⟨Z2251,Z6712,Z2251,Z2251⟩,⟨Z3318,(R (R Z7452 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z564,(R (R (R (R Z5205 u20 20) u60 60) u84 84) u124 124),Z564,Z564⟩,⟨(R u29 Z1502 29),(R (R Z6174 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),Z6851,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3545,(R Z7674 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z979,(R (R Z5428 u60 60) u124 124),Z979,Z979⟩,⟨(R u104 Z1845 104),Z6374,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2764,(R Z7111 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4793 u20 20) u84 84),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1224 u20 20),Z5739,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2175,Z6554,Z2175,Z2175⟩,⟨(R (R Z2995 u124 124) u126 126),Z7377,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z499,(R (R Z5048 u60 60) u124 124),Z499,Z499⟩,⟨Z1405,Z6052,Z1405,Z1405⟩,⟨Z2281,(R (R Z6749 u16 16) u80 80),Z2281,Z2281⟩,⟨Z3353,(R (R Z7477 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z595,Z5248,Z595,Z595⟩,⟨(R u29 Z1554 29),Z6210,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2531 49),Z6892,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3613,Z7734,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3675,Z7783,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z5328 u20 20) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1629 u16 16),Z6270,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2588 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z176,Z3876,Z176,Z176⟩,⟨Z1107,Z5515,Z1107,Z1107⟩,⟨Z1868,Z6432,Z1868,Z1868⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7195 u16 16) u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z352 u103 103),Z4845,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1330,Z5954,Z1330,Z1330⟩,⟨Z2209,Z6630,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7420 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z525,Z5096,Z525,Z525⟩,⟨(R Z1460 u84 84),Z6096,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2324 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3452,(R Z7571 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3725,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z746 u16 16) u47 47),(R (R Z5353 u20 20) u84 84),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1758,(R (R Z6308 u16 16) u80 80),Z1758,Z1758⟩,⟨(R Z2649 u60 60),Z6994,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z4739,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1149,(R (R Z5581 u60 60) u124 124),Z1149,Z1149⟩,⟨(R u104 (R (R Z2077 u102 102) u103 103) 104),(R Z6470 u88 88),(R u104 (R (R Z2077 u102 102) u103 103) 104),(R u104 (R (R Z2077 u102 102) u103 103) 104)⟩,⟨Z2867,Z7239,Z2867,Z2867⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4918 u60 60) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,(R Z5984 u88 88),Z1355,Z1355⟩,⟨Z2236,Z6676,Z2236,Z2236⟩,⟨(R u63 Z3274 63),(R (R Z7438 u16 16) u80 80),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z548,Z5178,Z548,Z548⟩,⟨(R u93 Z1490 93),Z6136,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u47 47),(R Z6827 u88 88),(R (R (R Z2460 u16 16) u40 40) u47 47),(R (R (R Z2460 u16 16) u40 40) u47 47)⟩,⟨Z3498,(R Z7650 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z928,(R (R Z5399 u20 20) u84 84),Z928,Z928⟩,⟨Z1818,(R (R Z6342 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u113 Z2714 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z285,Z4771,Z285,Z285⟩,⟨Z1200,Z5666,Z1200,Z1200⟩,⟨Z2144,Z6518,Z2144,Z2144⟩,⟨(R u113 Z2928 113),Z7311,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z478,(R (R Z4976 u60 60) u124 124),Z478,Z478⟩,⟨Z1388,Z6024,Z1388,Z1388⟩,⟨Z2260,(R Z6719 u88 88),Z2260,Z2260⟩,⟨Z3325,(R (R Z7458 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z569,Z5216,Z569,Z569⟩,⟨(R u29 Z1506 29),Z6182,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2512 113),Z6864,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3555,(R Z7681 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5440 u60 60) u124 124),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u104 Z1849 104),Z6384,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2783 u102 102),Z7130,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z317,Z4802,Z317,Z317⟩,⟨(R u29 Z1266 29),(R (R Z5747 u60 60) u124 124),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2179,Z6562,Z2179,Z2179⟩,⟨Z2999,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z503,Z5059,Z503,Z503⟩,⟨Z1409,Z6062,Z1409,Z1409⟩,⟨(R Z2291 u124 124),Z6758,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3366,(R (R Z7484 u16 16) u80 80),Z3366,Z3366⟩⟩,⟨⟨Z605,Z5264,Z605,Z605⟩,⟨(R u29 Z1564 29),Z6220,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2551 113),Z6898,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3619,Z7740,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,Z7787,(R u65 Z24 65)⟩,⟨(R Z692 u16 16),(R (R Z5335 u20 20) u84 84),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6280,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),Z6952,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3880,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1117,(R (R Z5529 u60 60) u124 124),Z1117,Z1117⟩,⟨(R (R (R u38 (R Z1945 u37 37) 38) u40 40) u46 46),Z6440,(R (R (R u38 (R Z1945 u37 37) 38) u40 40) u46 46),(R (R (R u38 (R Z1945 u37 37) 38) u40 40) u46 46)⟩,⟨Z2841,(R (R Z7200 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z359,(R (R Z4856 u60 60) u124 124),Z359,Z359⟩,⟨Z1342,Z5962,Z1342,Z1342⟩,⟨Z2218,Z6640,Z2218,Z2218⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z535,Z5103,Z535,Z535⟩,⟨(R (R Z1464 u84 84) u124 124),Z6108,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2356 109),(R (R Z6792 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3460,Z7601,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3732,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z767,(R (R (R (R Z5360 u20 20) u60 60) u84 84) u124 124),Z767,Z767⟩,⟨(R Z1762 u97 97),(R (R Z6316 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7004,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z247,Z4751,Z247,Z247⟩,⟨Z1160,Z5604,Z1160,Z1160⟩,⟨Z2083,(R Z6480 u88 88),Z2083,Z2083⟩,⟨(R u104 Z2874 104),Z7277,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4941 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1359,Z5992,Z1359,Z1359⟩,⟨Z2240,Z6692,Z2240,Z2240⟩,⟨Z3284,(R (R Z7443 u16 16) u80 80),Z3284,Z3284⟩⟩,⟨⟨Z555,(R (R Z5187 u60 60) u124 124),Z555,Z555⟩,⟨(R u93 Z1494 93),Z6148,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u104 Z2472 104),Z6841,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3505,(R Z7655 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R (R (R Z5409 u20 20) u60 60) u84 84) u124 124),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1826,Z6350,Z1826,Z1826⟩,⟨Z2734,(R (R Z7078 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4781 u60 60) u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1209,(R (R Z5699 u60 60) u124 124),Z1209,Z1209⟩,⟨Z2152,Z6532,Z2152,Z2152⟩,⟨Z2946,(R Z7336 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z488,(R (R Z4999 u60 60) u124 124),Z488,Z488⟩,⟨Z1392,Z6036,Z1392,Z1392⟩,⟨(R Z2268 u60 60),Z6725,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3331,(R (R Z7469 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z579,Z5224,Z579,Z579⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6190,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2523 49),Z6870,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3581,Z7699,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z141,Z3847,Z141,Z141⟩,⟨Z1042,Z5457,Z1042,Z1042⟩,⟨Z1853,Z6400,Z1853,Z1853⟩,⟨Z2787,Z7152,Z2787,Z2787⟩⟩,⟨⟨Z328,(R (R Z4810 u60 60) u124 124),Z328,Z328⟩,⟨(R u93 Z1287 93),(R (R Z5776 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2184,Z6574,Z2184,Z2184⟩,⟨(R u63 Z3017 63),(R (R Z7405 u16 16) u80 80),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z507,(R (R Z5073 u20 20) u84 84),Z507,Z507⟩,⟨Z1413,Z6074,Z1413,Z1413⟩,⟨(R (R (R (R u45 (R Z2312 u37 37) 45) u46 46) u47 47) u61 61),Z6766,(R (R (R (R u45 (R Z2312 u37 37) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2312 u37 37) 45) u46 46) u47 47) u61 61)⟩,⟨Z3385,(R (R Z7488 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5295 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6236 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2555 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3637,Z7754,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3704,Z7821,Z35⟩,⟨Z714,(R (R Z5341 u20 20) u84 84),Z714,Z714⟩,⟨(R (R Z1657 u80 80) u88 88),Z6292,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),Z6964,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3884,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1140,(R (R Z5539 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u39 Z1996 39),(R Z6450 u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2847,Z7208,Z2847,Z2847⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4895 u60 60) u124 124),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1347,(R (R Z5970 u16 16) u80 80),Z1347,Z1347⟩,⟨Z2223,Z6652,Z2223,Z2223⟩,⟨(R u63 (R (R Z3235 u47 47) u61 61) 63),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u63 (R (R Z3235 u47 47) u61 61) 63),(R u63 (R (R Z3235 u47 47) u61 61) 63)⟩⟩,⟨⟨Z539,Z5133,Z539,Z539⟩,⟨(R u29 Z1475 29),Z6118,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2409 109),(R Z6818 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3465,(R Z7636 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z774 u80 80),(R (R Z5368 u20 20) u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1789 u33 33),(R (R Z6328 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7017,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u38 Z263 38),Z4755,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1172,Z5639,Z1172,Z1172⟩,⟨(R u109 Z2110 109),(R Z6492 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u104 Z2883 104),(R (R Z7297 u16 16) u80 80),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u65 Z452 65),Z4952,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,Z6004,Z1369,Z1369⟩,⟨Z2244,Z6700,Z2244,Z2244⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7448 u16 16) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z560,(R (R Z5196 u20 20) u84 84),Z560,Z560⟩,⟨(R u93 Z1498 93),Z6162,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2484 u80 80),Z6846,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3531,(R Z7668 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z957 u17 17) u20 20),Z5420,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1833,Z6360,Z1833,Z1833⟩,⟨(R u38 Z2750 38),Z7100,(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4787 u20 20) u84 84),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1216,Z5733,Z1216,Z1216⟩,⟨Z2164,Z6544,Z2164,Z2164⟩,⟨Z2982,Z7351,Z2982,Z2982⟩⟩,⟨⟨Z495,(R (R Z5009 u60 60) u124 124),Z495,Z495⟩,⟨Z1396,(R (R Z6044 u16 16) u80 80),Z1396,Z1396⟩,⟨Z2273,Z6739,Z2273,Z2273⟩,⟨Z3339,(R (R Z7473 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z5232 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1531 93),Z6198,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2527 49),Z6875,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3591,Z7717,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3854,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1077 93),Z5469,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1857 104),Z6410,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 (R u39 Z2801 39) 63),(R (R Z7173 u16 16) u80 80),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z334,Z4819,Z334,Z334⟩,⟨Z1307,(R (R Z5844 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2188,Z6584,Z2188,Z2188⟩,⟨Z3045,(R (R Z7410 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z511,(R (R Z5078 u20 20) u84 84),Z511,Z511⟩,⟨Z1425,Z6081,Z1425,Z1425⟩,⟨(R u109 Z2316 109),Z6772,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3410,Z7513,Z3410,Z3410⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z5313 u20 20) u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1582 93),(R Z6246 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2574,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2574,Z2574⟩,⟨Z3644,Z7760,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3653,Z7779,(R u1 Z5 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z5323 u20 20) u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1624,Z6258,Z1624,Z1624⟩,⟨(R u49 Z2579 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3873,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1096,(R (R Z5500 u60 60) u124 124),Z1096,Z1096⟩,⟨(R u104 Z1862 104),Z6424,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7191 u16 16) u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4835 u60 60) u124 124),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1323,Z5886,Z1323,Z1323⟩,⟨Z2203,Z6594,Z2203,Z2203⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7416 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z519,(R (R (R (R Z5085 u20 20) u60 60) u84 84) u124 124),Z519,Z519⟩,⟨Z1442,Z6090,Z1442,Z1442⟩,⟨(R u109 Z2321 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3432,Z7536,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,Z7845,(R u1 Z40 1)⟩,⟨(R Z721 u80 80),(R (R Z5348 u20 20) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u38 Z1730 38),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2617 113),(R Z6976 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z218 u37 37),(R (R Z4735 u20 20) u84 84),(R Z218 u37 37),(R Z218 u37 37)⟩,⟨Z1146,(R (R Z5574 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u104 Z2074 104),(R Z6460 u88 88),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2858,(R Z7231 u88 88),Z2858,Z2858⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4915,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1352,Z5980,Z1352,Z1352⟩,⟨Z2231,Z6666,Z2231,Z2231⟩,⟨(R u63 (R u62 Z3268 62) 63),(R (R Z7434 u16 16) u80 80),(R u63 (R u62 Z3268 62) 63),(R u63 (R u62 Z3268 62) 63)⟩⟩,⟨⟨Z545,(R (R Z5145 u60 60) u124 124),Z545,Z545⟩,⟨(R u93 Z1487 93),Z6130,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R (R Z2457 u16 16) u40 40) u46 46) u47 47),(R Z6824 u88 88),(R (R (R (R Z2457 u16 16) u40 40) u46 46) u47 47),(R (R (R (R Z2457 u16 16) u40 40) u46 46) u47 47)⟩,⟨Z3493,(R Z7647 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z87,Z3759,Z87,Z87⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z5378 u20 20) u84 84),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6338 u16 16) u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2682 49),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z276,(R (R Z4765 u60 60) u124 124),Z276,Z276⟩,⟨(R Z1197 u88 88),Z5657,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2133 u97 97),Z6508,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u49 Z2907 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z471,Z4967,Z471,Z471⟩,⟨Z1380,Z6018,Z1380,Z1380⟩,⟨Z2253,Z6713,Z2253,Z2253⟩,⟨Z3319,(R (R Z7454 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z565,Z5209,Z565,Z565⟩,⟨(R u29 Z1503 29),(R (R Z6176 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2507 113),Z6854,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3546,(R Z7676 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z980,Z5436,Z980,Z980⟩,⟨Z1846,Z6376,Z1846,Z1846⟩,⟨Z2773,(R Z7112 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z314,(R (R (R (R Z4796 u20 20) u60 60) u84 84) u124 124),Z314,Z314⟩,⟨(R Z1227 u20 20),(R (R Z5740 u60 60) u124 124),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2176,Z6556,Z2176,Z2176⟩,⟨(R Z2996 u124 124),Z7382,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z500,(R (R Z5051 u60 60) u124 124),Z500,Z500⟩,⟨Z1406,(R Z6054 u88 88),Z1406,Z1406⟩,⟨Z2286,(R Z6752 u88 88),Z2286,Z2286⟩,⟨Z3355,(R (R Z7478 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z599,Z5254,Z599,Z599⟩,⟨(R u29 Z1555 29),Z6212,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2532 49),Z6894,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3614,Z7735,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,Z7784,(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z5329 u20 20) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1630 u16 16),Z6272,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2589 49),(R (R Z6945 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z178,Z3877,Z178,Z178⟩,⟨Z1108,(R (R Z5518 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u109 Z1917 109),Z6434,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7196 u16 16) u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z353,(R (R Z4846 u60 60) u124 124),Z353,Z353⟩,⟨Z1335,Z5956,Z1335,Z1335⟩,⟨(R Z2211 u47 47),Z6632,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u62 Z3169 62),(R (R Z7421 u16 16) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z528,Z5098,Z528,Z528⟩,⟨(R (R Z1461 u84 84) u124 124),Z6100,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2325 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3455,(R Z7577 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3726,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z747 u16 16) u47 47),(R (R Z5357 u20 20) u84 84),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z6310 u16 16) u80 80),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6995,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z4740,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1154,Z5593,Z1154,Z1154⟩,⟨(R u104 (R (R Z2078 u102 102) u103 103) 104),(R Z6472 u88 88),(R u104 (R (R Z2078 u102 102) u103 103) 104),(R u104 (R (R Z2078 u102 102) u103 103) 104)⟩,⟨Z2868,Z7241,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4934 u60 60) u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1356,Z5986,Z1356,Z1356⟩,⟨Z2237,Z6680,Z2237,Z2237⟩,⟨(R u62 Z3278 62),(R (R Z7439 u16 16) u80 80),(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩,⟨⟨Z550,Z5179,Z550,Z550⟩,⟨(R u93 Z1491 93),Z6142,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u104 Z2466 104),Z6832,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3500,(R Z7651 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z929,(R (R (R (R Z5400 u20 20) u60 60) u84 84) u124 124),Z929,Z929⟩,⟨Z1820,(R (R Z6344 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u113 Z2719 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z287,Z4772,Z287,Z287⟩,⟨Z1203,(R (R Z5669 u60 60) u124 124),Z1203,Z1203⟩,⟨Z2146,Z6520,Z2146,Z2146⟩,⟨(R u113 Z2933 113),Z7323,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z481,(R (R Z4988 u60 60) u124 124),Z481,Z481⟩,⟨Z1389,Z6028,Z1389,Z1389⟩,⟨(R Z2265 u60 60),Z6721,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3326,(R (R Z7459 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z573,Z5218,Z573,Z573⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6184,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2515 113),Z6867,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3561,(R Z7684 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z985 u81 81) u84 84),Z5443,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u104 Z1850 104),Z6386,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2784 u102 102) u126 126),Z7131,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u39 Z318 39),Z4803,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R Z1278 u17 17),Z5770,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2180,Z6564,Z2180,Z2180⟩,⟨(R u63 Z3011 63),(R (R Z7400 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z504,Z5062,Z504,Z504⟩,⟨Z1410,Z6064,Z1410,Z1410⟩,⟨(R Z2292 u124 124),Z6759,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3373,(R (R Z7485 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z606,(R (R Z5265 u60 60) u124 124),Z606,Z606⟩,⟨(R u29 Z1565 29),Z6224,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2552 113),Z6900,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3620,Z7748,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,Z7793,(R u65 Z25 65)⟩,⟨(R (R Z693 u16 16) u46 46),(R (R Z5336 u20 20) u84 84),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R Z1654 u88 88),Z6282,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2603 113),Z6954,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z189,Z3881,Z189,Z189⟩,⟨Z1119,Z5532,Z1119,Z1119⟩,⟨(R (R (R u38 (R Z1946 u37 37) 38) u40 40) u46 46),Z6442,(R (R (R u38 (R Z1946 u37 37) 38) u40 40) u46 46),(R (R (R u38 (R Z1946 u37 37) 38) u40 40) u46 46)⟩,⟨Z2842,(R (R Z7201 u16 16) u80 80),Z2842,Z2842⟩⟩,⟨⟨Z365,(R (R Z4865 u60 60) u124 124),Z365,Z365⟩,⟨Z1343,Z5964,Z1343,Z1343⟩,⟨Z2219,Z6642,Z2219,Z2219⟩,⟨(R u63 Z3216 63),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩,⟨⟨Z536,(R (R Z5112 u60 60) u124 124),Z536,Z536⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z6110 u16 16) u80 80),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2359 109),Z6801,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3462,Z7614,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z771 u80 80),(R (R Z5363 u20 20) u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z6322 u16 16) u80 80),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7006,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4752 u20 20) u84 84),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1165,(R (R Z5605 u60 60) u124 124),Z1165,Z1165⟩,⟨(R u45 Z2084 45),(R Z6484 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2877,(R (R Z7293 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4942 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1360,Z5994,Z1360,Z1360⟩,⟨Z2241,Z6694,Z2241,Z2241⟩,⟨Z3310,(R (R Z7444 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z556,(R (R Z5193 u20 20) u84 84),Z556,Z556⟩,⟨(R u93 Z1495 93),Z6152,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2473,Z6842,Z2473,Z2473⟩,⟨Z3506,(R Z7656 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3773,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R (R (R Z5412 u20 20) u60 60) u84 84) u124 124),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1827,Z6352,Z1827,Z1827⟩,⟨(R u62 (R u38 Z2742 38) 62),(R (R Z7079 u16 16) u80 80),(R u62 (R u38 Z2742 38) 62),(R u62 (R u38 Z2742 38) 62)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4784 u20 20) u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1210,(R (R Z5702 u60 60) u124 124),Z1210,Z1210⟩,⟨Z2156,Z6534,Z2156,Z2156⟩,⟨(R u62 Z2952 62),(R Z7341 u88 88),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z489,Z5005,Z489,Z489⟩,⟨Z1393,Z6038,Z1393,Z1393⟩,⟨Z2269,(R (R Z6733 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3333,(R (R Z7470 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z580,Z5225,Z580,Z580⟩,⟨(R u93 Z1527 93),Z6192,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2524 49),Z6871,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3582,Z7703,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z146,Z3848,Z146,Z146⟩,⟨(R u29 Z1044 29),Z5458,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,(R Z6402 u88 88),Z1854,Z1854⟩,⟨(R u63 (R u39 Z2795 39) 63),Z7154,(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨Z329,Z4814,Z329,Z329⟩,⟨(R u93 Z1292 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2185,Z6576,Z2185,Z2185⟩,⟨(R u63 Z3018 63),(R (R Z7406 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z508,(R (R Z5074 u20 20) u84 84),Z508,Z508⟩,⟨Z1414,Z6076,Z1414,Z1414⟩,⟨(R u109 Z2313 109),(R Z6767 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3392,Z7492,Z3392,Z3392⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z5300 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6238,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2556 113),Z6922,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3639,Z7755,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3706,Z7830,(R u1 Z36 1)⟩,⟨Z715,(R (R Z5342 u20 20) u84 84),Z715,Z715⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6294 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),Z6966,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3885,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1142 u88 88),(R (R Z5548 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R (R u39 (R Z1998 u37 37) 39) u40 40) u47 47),(R Z6452 u88 88),(R (R (R u39 (R Z1998 u37 37) 39) u40 40) u47 47),(R (R (R u39 (R Z1998 u37 37) 39) u40 40) u47 47)⟩,⟨Z2849,Z7209,Z2849,Z2849⟩⟩,⟨⟨Z380,(R (R Z4898 u60 60) u124 124),Z380,Z380⟩,⟨Z1348,(R (R Z5972 u16 16) u80 80),Z1348,Z1348⟩,⟨Z2224,Z6656,Z2224,Z2224⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z541,(R (R Z5135 u60 60) u124 124),Z541,Z541⟩,⟨(R (R u29 Z1483 29) u61 61),Z6120,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2412 109),(R Z6819 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3467,(R Z7641 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z776,(R (R Z5369 u20 20) u84 84),Z776,Z776⟩,⟨Z1800,(R (R Z6330 u16 16) u80 80),Z1800,Z1800⟩,⟨(R Z2677 u84 84),Z7019,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u38 Z266 38),Z4756,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1186,(R (R Z5644 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u109 Z2115 109),Z6494,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2888 u88 88),(R (R Z7298 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z455,Z4960,Z455,Z455⟩,⟨Z1370,Z6008,Z1370,Z1370⟩,⟨Z2246,Z6701,Z2246,Z2246⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7449 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z561,(R (R Z5197 u20 20) u84 84),Z561,Z561⟩,⟨(R u93 Z1499 93),Z6164,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),Z6847,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3533,(R Z7669 u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z959 u17 17) u20 20),Z5425,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1834,Z6362,Z1834,Z1834⟩,⟨(R u62 (R u38 Z2751 38) 62),Z7106,(R u62 (R u38 Z2751 38) 62),(R u62 (R u38 Z2751 38) 62)⟩⟩,⟨⟨Z300,(R (R Z4788 u20 20) u84 84),Z300,Z300⟩,⟨Z1217,Z5734,Z1217,Z1217⟩,⟨Z2166,Z6546,Z2166,Z2166⟩,⟨Z2992,Z7352,Z2992,Z2992⟩⟩,⟨⟨Z496,(R (R Z5018 u60 60) u124 124),Z496,Z496⟩,⟨Z1401,Z6046,Z1401,Z1401⟩,⟨Z2275,Z6741,Z2275,Z2275⟩,⟨Z3341,(R (R Z7474 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R Z590 u16 16),Z5236,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1532 93),Z6200,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2528 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3594,Z7726,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z163,Z3855,Z163,Z163⟩,⟨(R u93 Z1082 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1858,Z6412,Z1858,Z1858⟩,⟨(R u63 (R u39 Z2804 39) 63),(R Z7176 u88 88),(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨Z340,Z4822,Z340,Z340⟩,⟨Z1315,(R (R Z5847 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2189,Z6586,Z2189,Z2189⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z512,(R (R Z5081 u20 20) u84 84),Z512,Z512⟩,⟨(R Z1434 u20 20),Z6082,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2317 109),Z6778,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3413,Z7522,Z3413,Z3413⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z5314 u20 20) u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1590 93),(R Z6248 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,(R (R Z6935 u16 16) u80 80),Z2575,Z2575⟩,⟨Z3645,Z7765,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3671,Z7780,(R u1 Z8 1)⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R (R (R Z5324 u20 20) u60 60) u84 84) u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1627 u16 16),Z6260,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2586 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z172,Z3874,Z172,Z172⟩,⟨Z1099,(R (R Z5503 u60 60) u124 124),Z1099,Z1099⟩,⟨(R u104 Z1863 104),Z6426,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2835 u127 127),(R (R Z7192 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z350 u103 103),Z4838,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1324,Z5926,Z1324,Z1324⟩,⟨Z2204,Z6596,Z2204,Z2204⟩,⟨(R Z3051 u127 127),(R (R Z7418 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z522,Z5091,Z522,Z522⟩,⟨Z1445,Z6092,Z1445,Z1445⟩,⟨(R u109 Z2322 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3434,Z7547,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,Z7851,(R u1 Z41 1)⟩,⟨Z722,(R (R (R (R Z5349 u20 20) u60 60) u84 84) u124 124),Z722,Z722⟩,⟨(R Z1736 u33 33),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2626,Z6982,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z221 65),Z4736,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1147 u88 88),Z5577,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z2075 104),(R Z6466 u88 88),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z2861 u40 40),(R Z7233 u88 88),(R Z2861 u40 40),(R Z2861 u40 40)⟩⟩,⟨⟨Z406,Z4916,Z406,Z406⟩,⟨Z1353,(R Z5981 u88 88),Z1353,Z1353⟩,⟨Z2232,Z6668,Z2232,Z2232⟩,⟨(R u63 Z3272 63),(R (R Z7435 u16 16) u80 80),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z546,(R (R Z5154 u60 60) u124 124),Z546,Z546⟩,⟨(R u93 Z1488 93),Z6132,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u47 47),(R Z6825 u88 88),(R (R (R Z2458 u16 16) u46 46) u47 47),(R (R (R Z2458 u16 16) u46 46) u47 47)⟩,⟨Z3495,(R Z7648 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,⟨Z926,(R (R (R (R Z5379 u20 20) u60 60) u84 84) u124 124),Z926,Z926⟩,⟨(R Z1815 u97 97),(R (R Z6340 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2708 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z281,(R (R Z4768 u20 20) u84 84),Z281,Z281⟩,⟨(R Z1198 u88 88),Z5659,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2136,Z6512,Z2136,Z2136⟩,⟨(R u113 Z2921 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z472,Z4972,Z472,Z472⟩,⟨Z1382,Z6020,Z1382,Z1382⟩,⟨Z2255,Z6714,Z2255,Z2255⟩,⟨Z3320,(R (R Z7455 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z567,Z5210,Z567,Z567⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6178,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2508 113),Z6855,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3547,(R Z7677 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z981,Z5437,Z981,Z981⟩,⟨Z1847,Z6378,Z1847,Z1847⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7117 u88 88),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u39 Z315 39),Z4799,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1254,Z5743,Z1254,Z1254⟩,⟨Z2177,Z6558,Z2177,Z2177⟩,⟨(R Z2997 u126 126),Z7386,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z501,(R (R Z5057 u20 20) u84 84),Z501,Z501⟩,⟨Z1407,Z6058,Z1407,Z1407⟩,⟨(R Z2289 u124 124),Z6753,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3357,(R (R Z7481 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z600,(R (R Z5255 u60 60) u124 124),Z600,Z600⟩,⟨(R u29 Z1556 29),Z6216,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2549 113),Z6895,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3615,Z7736,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3679,Z7785,(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z5330 u20 20) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1639,Z6276,Z1639,Z1639⟩,⟨(R u49 Z2590 49),Z6946,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z182,Z3878,Z182,Z182⟩,⟨Z1111,Z5526,Z1111,Z1111⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),Z6436,(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7197 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z354,Z4852,Z354,Z354⟩,⟨Z1336,Z5958,Z1336,Z1336⟩,⟨(R Z2212 u47 47),Z6636,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u62 (R (R Z3181 u46 46) u61 61) 62),(R (R Z7422 u16 16) u80 80),(R u62 (R (R Z3181 u46 46) u61 61) 62),(R u62 (R (R Z3181 u46 46) u61 61) 62)⟩⟩,⟨⟨Z531,(R (R Z5099 u60 60) u124 124),Z531,Z531⟩,⟨(R Z1462 u124 124),Z6102,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2326 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,Z7598,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z748 u16 16) u47 47),(R (R Z5358 u20 20) u84 84),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z6312 u16 16) u80 80),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R Z2651 u20 20),Z6996,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z233 65),Z4744,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1155,(R (R Z5595 u60 60) u124 124),Z1155,Z1155⟩,⟨(R u104 (R (R Z2079 u102 102) u103 103) 104),(R Z6476 u88 88),(R u104 (R (R Z2079 u102 102) u103 103) 104),(R u104 (R (R Z2079 u102 102) u103 103) 104)⟩,⟨(R u104 Z2869 104),Z7242,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z429,(R (R Z4938 u20 20) u84 84),Z429,Z429⟩,⟨Z1357,Z5988,Z1357,Z1357⟩,⟨Z2238,Z6688,Z2238,Z2238⟩,⟨(R u62 Z3279 62),(R (R Z7440 u16 16) u80 80),(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩,⟨⟨Z551,(R (R Z5180 u60 60) u124 124),Z551,Z551⟩,⟨(R u93 Z1492 93),Z6144,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2467,Z6838,Z2467,Z2467⟩,⟨Z3501,(R Z7653 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5403 u20 20) u84 84),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1821,(R (R Z6346 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u113 Z2726 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z290,Z4773,Z290,Z290⟩,⟨Z1204,(R (R Z5690 u60 60) u124 124),Z1204,Z1204⟩,⟨Z2150,Z6524,Z2150,Z2150⟩,⟨(R u113 Z2934 113),(R Z7332 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z483,Z4991,Z483,Z483⟩,⟨Z1390,Z6030,Z1390,Z1390⟩,⟨(R Z2266 u60 60),Z6722,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3327,(R (R Z7460 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z574,(R (R Z5219 u60 60) u124 124),Z574,Z574⟩,⟨(R u29 Z1508 29),(R Z6186 u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6868,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3566,Z7696,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z5448,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u104 Z1851 104),Z6390,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2785 u102 102) u126 126),Z7138,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u39 Z320 39),Z4806,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1281 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2182,Z6566,Z2182,Z2182⟩,⟨(R u63 Z3012 63),(R (R Z7401 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z505,Z5067,Z505,Z505⟩,⟨Z1411,Z6066,Z1411,Z1411⟩,⟨(R Z2293 u124 124),Z6763,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3375,(R (R Z7486 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z607,Z5271,Z607,Z607⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6232,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2553 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3632,Z7749,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3688,Z7794,(R u65 Z28 65)⟩,⟨(R (R Z694 u16 16) u46 46),(R (R (R (R Z5337 u20 20) u60 60) u84 84) u124 124),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1655 u80 80),Z6284,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2604 113),Z6961,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3882,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1127,Z5536,Z1127,Z1127⟩,⟨(R (R (R u38 (R Z1948 u37 37) 38) u40 40) u46 46),Z6444,(R (R (R u38 (R Z1948 u37 37) 38) u40 40) u46 46),(R (R (R u38 (R Z1948 u37 37) 38) u40 40) u46 46)⟩,⟨Z2844,(R Z7203 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4886 u60 60) u124 124),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1344,Z5966,Z1344,Z1344⟩,⟨Z2220,Z6644,Z2220,Z2220⟩,⟨(R u63 (R (R Z3232 u47 47) u61 61) 63),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u63 (R (R Z3232 u47 47) u61 61) 63),(R u63 (R (R Z3232 u47 47) u61 61) 63)⟩⟩,⟨⟨Z537,(R (R Z5124 u60 60) u124 124),Z537,Z537⟩,⟨(R u29 Z1468 29),(R (R Z6112 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2362 109),(R Z6806 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3463,Z7629,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z772 u80 80),(R (R Z5366 u20 20) u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1765,(R (R Z6324 u16 16) u80 80),Z1765,Z1765⟩,⟨Z2660,Z7008,Z2660,Z2660⟩⟩,⟨⟨Z261,Z4753,Z261,Z261⟩,⟨Z1167,(R (R Z5614 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u45 Z2090 45),(R Z6486 u88 88),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u104 Z2878 104),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4947 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1362,Z5996,Z1362,Z1362⟩,⟨Z2242,Z6696,Z2242,Z2242⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7446 u16 16) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z557,(R (R Z5194 u20 20) u84 84),Z557,Z557⟩,⟨(R u93 Z1496 93),Z6154,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u104 Z2475 104),Z6843,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3527,(R Z7659 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z934 u81 81),Z5418,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1828,(R Z6354 u88 88),Z1828,Z1828⟩,⟨(R u62 (R u38 Z2748 38) 62),(R (R Z7080 u16 16) u80 80),(R u62 (R u38 Z2748 38) 62),(R u62 (R u38 Z2748 38) 62)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4785 u20 20) u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1211,(R (R Z5714 u60 60) u124 124),Z1211,Z1211⟩,⟨(R Z2157 u46 46),Z6536,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 Z2965 62),Z7344,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z491,Z5006,Z491,Z491⟩,⟨Z1394,Z6040,Z1394,Z1394⟩,⟨Z2270,(R Z6736 u88 88),Z2270,Z2270⟩,⟨Z3335,(R (R Z7471 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z581,Z5228,Z581,Z581⟩,⟨(R u93 Z1528 93),Z6194,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2525 49),Z6872,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3585,Z7704,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z148,Z3850,Z148,Z148⟩,⟨(R u93 Z1070 93),Z5460,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1855 104),(R Z6404 u88 88),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u63 Z2796 63),Z7169,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z331,Z4815,Z331,Z331⟩,⟨(R u93 Z1293 93),(R (R Z5783 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2186,Z6578,Z2186,Z2186⟩,⟨(R Z3023 u60 60),(R (R Z7408 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z509,(R (R Z5076 u20 20) u84 84),Z509,Z509⟩,⟨Z1416,Z6078,Z1416,Z1416⟩,⟨(R u109 Z2314 109),Z6768,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3393,(R Z7503 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z5304 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1580 93),Z6242,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2557 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3641,Z7758,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3707,Z7833,(R u1 Z37 1)⟩,⟨(R Z718 u80 80),(R (R Z5345 u20 20) u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1712,(R (R Z6296 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2614 113),(R Z6972 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,Z3886,Z194,Z194⟩,⟨(R Z1143 u88 88),Z5566,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R (R u39 (R Z1999 u37 37) 39) u40 40) u47 47),(R Z6454 u88 88),(R (R (R u39 (R Z1999 u37 37) 39) u40 40) u47 47),(R (R (R u39 (R Z1999 u37 37) 39) u40 40) u47 47)⟩,⟨Z2851,Z7218,Z2851,Z2851⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4905 u20 20) u84 84),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1349,Z5974,Z1349,Z1349⟩,⟨Z2225,Z6658,Z2225,Z2225⟩,⟨Z3264,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z542,Z5141,Z542,Z542⟩,⟨(R u93 Z1484 93),(R Z6122 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2421 109),(R Z6820 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3488,(R Z7643 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,(R (R (R (R Z5370 u20 20) u60 60) u84 84) u124 124),Z883,Z883⟩,⟨Z1811,(R (R Z6332 u16 16) u80 80),Z1811,Z1811⟩,⟨(R (R Z2678 u84 84) u124 124),Z7021,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u38 Z267 38),Z4758,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1193,(R (R Z5647 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u109 Z2116 109),Z6496,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2893,(R (R Z7300 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z459,Z4962,Z459,Z459⟩,⟨Z1374,Z6012,Z1374,Z1374⟩,⟨Z2247,Z6704,Z2247,Z2247⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7450 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z562,(R (R Z5198 u20 20) u84 84),Z562,Z562⟩,⟨Z1500,Z6168,Z1500,Z1500⟩,⟨(R u49 Z2496 49),Z6849,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3540,(R Z7672 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3797,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z960 u17 17) u20 20),Z5426,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1838,Z6366,Z1838,Z1838⟩,⟨(R u38 Z2753 38),(R Z7108 u88 88),(R u38 Z2753 38),(R u38 Z2753 38)⟩⟩,⟨⟨Z308,(R (R Z4789 u20 20) u84 84),Z308,Z308⟩,⟨Z1221,(R (R Z5735 u60 60) u124 124),Z1221,Z1221⟩,⟨Z2170,Z6548,Z2170,Z2170⟩,⟨(R (R Z2993 u124 124) u126 126),Z7363,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z497,(R (R Z5039 u60 60) u124 124),Z497,Z497⟩,⟨Z1402,Z6048,Z1402,Z1402⟩,⟨Z2277,Z6742,Z2277,Z2277⟩,⟨Z3351,(R (R Z7475 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z593,(R (R Z5244 u60 60) u124 124),Z593,Z593⟩,⟨(R u93 Z1534 93),Z6206,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2529 49),(R Z6889 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3595,Z7730,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3861,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1083 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1859,Z6414,Z1859,Z1859⟩,⟨(R u63 (R u39 Z2807 39) 63),Z7177,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z343,(R (R Z4823 u60 60) u124 124),Z343,Z343⟩,⟨Z1317,(R (R Z5854 u60 60) u124 124),Z1317,Z1317⟩,⟨Z2197,Z6588,Z2197,Z2197⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7412 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z513,(R (R Z5082 u20 20) u84 84),Z513,Z513⟩,⟨(R (R Z1437 u20 20) u60 60),Z6084,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2318 109),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3417,Z7532,Z3417,Z3417⟩⟩,⟨⟨Z618,(R (R Z5315 u20 20) u84 84),Z618,Z618⟩,⟨(R u93 Z1591 93),Z6252,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2576 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3647,Z7776,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3672,Z7782,(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z5327 u20 20) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1628,Z6268,Z1628,Z1628⟩,⟨(R u49 Z2587 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z174,Z3875,Z174,Z174⟩,⟨Z1106,Z5509,Z1106,Z1106⟩,⟨Z1864,Z6428,Z1864,Z1864⟩,⟨(R Z2836 u103 103),(R (R Z7193 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z351 u103 103),Z4842,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1327,Z5942,Z1327,Z1327⟩,⟨Z2205,Z6600,Z2205,Z2205⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7419 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z524,Z5092,Z524,Z524⟩,⟨Z1451,Z6094,Z1451,Z1451⟩,⟨(R u109 Z2323 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3451,(R Z7568 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z724,(R (R Z5352 u20 20) u84 84),Z724,Z724⟩,⟨Z1753,(R (R Z6306 u16 16) u80 80),Z1753,Z1753⟩,⟨Z2628,Z6992,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z226 65),Z4738,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1148,(R (R Z5578 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u104 Z2076 104),(R Z6468 u88 88),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2864 u40 40),Z7238,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨(R u1 Z408 1),Z4917,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,(R Z5982 u88 88),Z1354,Z1354⟩,⟨Z2235,Z6672,Z2235,Z2235⟩,⟨(R u63 Z3273 63),(R (R Z7437 u16 16) u80 80),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z547,(R (R Z5175 u60 60) u124 124),Z547,Z547⟩,⟨(R u93 Z1489 93),Z6134,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47),(R Z6826 u88 88),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47)⟩,⟨Z3496,(R Z7649 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z927,(R (R Z5398 u20 20) u84 84),Z927,Z927⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6341 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2713 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z284,Z4769,Z284,Z284⟩,⟨(R Z1199 u88 88),(R (R Z5660 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2138,Z6516,Z2138,Z2138⟩,⟨(R u113 Z2927 113),(R (R Z7306 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z475,Z4975,Z475,Z475⟩,⟨Z1383,Z6022,Z1383,Z1383⟩,⟨Z2257,(R (R Z6716 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3323,(R (R Z7456 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z568,Z5211,Z568,Z568⟩,⟨(R u29 Z1505 29),Z6180,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),Z6863,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3550,(R Z7678 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3827,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z983 u81 81) u84 84),Z5439,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1848,Z6382,Z1848,Z1848⟩,⟨(R Z2782 u126 126),Z7128,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u39 Z316 39),Z4801,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u29 Z1255 29),(R (R Z5744 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2178,Z6560,Z2178,Z2178⟩,⟨(R (R Z2998 u124 124) u126 126),Z7395,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z502,Z5058,Z502,Z502⟩,⟨Z1408,Z6060,Z1408,Z1408⟩,⟨Z2290,Z6757,Z2290,Z2290⟩,⟨Z3359,(R (R Z7482 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z601,Z5262,Z601,Z601⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6218,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2550 113),Z6896,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3618,Z7738,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,Z7786,(R u65 Z21 65)⟩,⟨Z671,(R (R Z5333 u20 20) u84 84),Z671,Z671⟩,⟨Z1645,Z6278,Z1645,Z1645⟩,⟨(R u49 Z2591 49),Z6950,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z185,Z3879,Z185,Z185⟩,⟨Z1114,Z5527,Z1114,Z1114⟩,⟨(R u38 Z1943 38),Z6438,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2840,(R (R Z7199 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z356,Z4855,Z356,Z356⟩,⟨Z1341,Z5960,Z1341,Z1341⟩,⟨Z2217,Z6638,Z2217,Z2217⟩,⟨(R u62 (R (R Z3182 u46 46) u61 61) 62),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u62 (R (R Z3182 u46 46) u61 61) 62),(R u62 (R (R Z3182 u46 46) u61 61) 62)⟩⟩,⟨⟨Z534,Z5102,Z534,Z534⟩,⟨(R (R Z1463 u84 84) u124 124),Z6106,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2328 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3458,Z7599,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3730,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z750 u47 47),(R (R Z5359 u20 20) u84 84),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z6314 u16 16) u80 80),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7002,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z244,(R (R Z4748 u60 60) u124 124),Z244,Z244⟩,⟨Z1158,Z5602,Z1158,Z1158⟩,⟨(R u104 (R (R Z2080 u102 102) u103 103) 104),(R Z6478 u88 88),(R u104 (R (R Z2080 u102 102) u103 103) 104),(R u104 (R (R Z2080 u102 102) u103 103) 104)⟩,⟨(R u104 Z2872 104),Z7247,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4939 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1358,Z5990,Z1358,Z1358⟩,⟨Z2239,Z6690,Z2239,Z2239⟩,⟨(R u62 Z3280 62),(R (R Z7442 u16 16) u80 80),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z554,(R (R Z5184 u60 60) u124 124),Z554,Z554⟩,⟨(R u93 Z1493 93),Z6146,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u104 Z2469 104),Z6839,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3503,(R Z7654 u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3765,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R (R (R Z5405 u20 20) u60 60) u84 84) u124 124),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1822,(R (R Z6348 u16 16) u80 80),Z1822,Z1822⟩,⟨Z2731,(R (R Z7077 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z294,Z4777,Z294,Z294⟩,⟨Z1205,(R (R Z5695 u60 60) u124 124),Z1205,Z1205⟩,⟨Z2151,Z6528,Z2151,Z2151⟩,⟨(R u113 Z2939 113),(R Z7333 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z486,Z4997,Z486,Z486⟩,⟨Z1391,Z6034,Z1391,Z1391⟩,⟨(R Z2267 u60 60),Z6724,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3328,(R (R Z7468 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z575,Z5223,Z575,Z575⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6188 u88 88),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2522,Z6869,Z2522,Z2522⟩,⟨Z3575,Z7698,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,Z3843,Z139,Z139⟩,⟨(R Z988 u81 81),(R (R Z5451 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1852,Z6392,Z1852,Z1852⟩,⟨(R (R Z2786 u102 102) u126 126),Z7139,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z321,Z4809,Z321,Z321⟩,⟨(R u93 Z1286 93),Z5775,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2183,Z6568,Z2183,Z2183⟩,⟨(R u63 Z3016 63),(R (R Z7404 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z506,(R (R Z5070 u60 60) u124 124),Z506,Z506⟩,⟨Z1412,Z6068,Z1412,Z1412⟩,⟨(R Z2294 u124 124),(R (R Z6764 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3382,(R (R Z7487 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z611,(R (R Z5274 u60 60) u124 124),Z611,Z611⟩,⟨(R u29 Z1567 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2554 113),(R Z6905 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3633,Z7753,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3697,Z7818,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z695 u16 16) u46 46),(R (R Z5340 u20 20) u84 84),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6288,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2605 113),Z6962,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3883,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1138,Z5538,Z1138,Z1138⟩,⟨(R (R u38 (R Z1949 u37 37) 38) u46 46),Z6448,(R (R u38 (R Z1949 u37 37) 38) u46 46),(R (R u38 (R Z1949 u37 37) 38) u46 46)⟩,⟨Z2845,Z7205,Z2845,Z2845⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4891 u60 60) u124 124),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1345,Z5968,Z1345,Z1345⟩,⟨Z2222,Z6648,Z2222,Z2222⟩,⟨(R u63 (R (R Z3234 u47 47) u61 61) 63),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u63 (R (R Z3234 u47 47) u61 61) 63),(R u63 (R (R Z3234 u47 47) u61 61) 63)⟩⟩,⟨⟨Z538,Z5132,Z538,Z538⟩,⟨(R u29 Z1474 29),Z6114,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6809,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3464,Z7630,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z773 u80 80),(R (R Z5367 u20 20) u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u39 Z1770 39),(R (R Z6326 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2675 u124 124),Z7016,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u38 Z262 38),Z4754,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1169,(R (R Z5635 u60 60) u124 124),Z1169,Z1169⟩,⟨(R Z2107 u33 33),(R Z6488 u88 88),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u104 Z2880 104),(R (R Z7296 u16 16) u80 80),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z4949 u20 20) u60 60) u84 84) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1368,Z6002,Z1368,Z1368⟩,⟨Z2243,Z6698,Z2243,Z2243⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7447 u16 16) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z559,(R (R Z5195 u20 20) u84 84),Z559,Z559⟩,⟨(R u93 Z1497 93),Z6156,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u104 Z2478 104),Z6844,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3528,(R Z7667 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z936,Z5419,Z936,Z936⟩,⟨Z1832,Z6358,Z1832,Z1832⟩,⟨(R u62 Z2749 62),(R (R Z7081 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4786 u20 20) u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1215,Z5732,Z1215,Z1215⟩,⟨(R Z2159 u46 46),Z6542,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2970 u60 60),Z7346,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z492,Z5007,Z492,Z492⟩,⟨Z1395,(R (R Z6042 u16 16) u80 80),Z1395,Z1395⟩,⟨Z2272,Z6738,Z2272,Z2272⟩,⟨Z3337,(R (R Z7472 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z585,Z5231,Z585,Z585⟩,⟨(R u93 Z1529 93),Z6196,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2526 49),Z6873,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3589,Z7716,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z159,Z3852,Z159,Z159⟩,⟨(R u93 Z1076 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1856 104),Z6408,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u39 Z2797 39),Z7170,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z332,Z4816,Z332,Z332⟩,⟨(R Z1304 u81 81),(R (R Z5840 u60 60) u124 124),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2187,Z6580,Z2187,Z2187⟩,⟨Z3041,(R (R Z7409 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z510,(R (R Z5077 u20 20) u84 84),Z510,Z510⟩,⟨Z1419,Z6080,Z1419,Z1419⟩,⟨(R u109 Z2315 109),Z6770,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3395,(R Z7505 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z615,(R (R Z5307 u60 60) u124 124),Z615,Z615⟩,⟨(R u93 Z1581 93),Z6244,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2558 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3642,Z7759,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3710,Z7836,(R u1 Z38 1)⟩,⟨(R Z719 u80 80),(R (R Z5346 u20 20) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u38 Z1723 38),(R (R Z6298 u16 16) u80 80),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2615 113),(R Z6973 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4733,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),(R (R Z5569 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R (R u39 (R Z2001 u37 37) 39) u40 40) u47 47),(R Z6456 u88 88),(R (R (R u39 (R Z2001 u37 37) 39) u40 40) u47 47),(R (R (R u39 (R Z2001 u37 37) 39) u40 40) u47 47)⟩,⟨Z2853,(R Z7227 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u104 Z386 104),Z4906,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1350,Z5976,Z1350,Z1350⟩,⟨Z2229,Z6660,Z2229,Z2229⟩,⟨(R u63 (R u62 Z3266 62) 63),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u63 (R u62 Z3266 62) 63),(R u63 (R u62 Z3266 62) 63)⟩⟩,⟨⟨Z543,Z5142,Z543,Z543⟩,⟨(R u93 Z1485 93),(R Z6124 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,(R Z6822 u88 88),Z2435,Z2435⟩,⟨Z3489,(R Z7645 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z905 u17 17) u20 20),(R (R Z5375 u20 20) u84 84),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z6334 u16 16) u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R Z7038 u16 16) u80 80),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z268,Z4761,Z268,Z268⟩,⟨(R Z1195 u88 88),Z5653,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2121 109),Z6498,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z460,(R (R Z4963 u60 60) u124 124),Z460,Z460⟩,⟨Z1376,Z6014,Z1376,Z1376⟩,⟨Z2249,Z6708,Z2249,Z2249⟩,⟨Z3317,(R (R Z7451 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z563,(R (R Z5204 u20 20) u84 84),Z563,Z563⟩,⟨(R u29 Z1501 29),Z6170,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6850,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3542,(R Z7673 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z962 u17 17),Z5427,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1839 u40 40),Z6368,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u62 (R u38 Z2754 38) 62),(R Z7109 u88 88),(R u62 (R u38 Z2754 38) 62),(R u62 (R u38 Z2754 38) 62)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4792 u20 20) u84 84),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R Z1223 u20 20),Z5738,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2171,Z6552,Z2171,Z2171⟩,⟨(R (R Z2994 u124 124) u126 126),Z7364,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z498,(R (R Z5044 u60 60) u124 124),Z498,Z498⟩,⟨Z1404,Z6050,Z1404,Z1404⟩,⟨Z2279,Z6748,Z2279,Z2279⟩,⟨Z3352,(R (R Z7476 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z594,Z5247,Z594,Z594⟩,⟨Z1553,Z6208,Z1553,Z1553⟩,⟨(R u49 Z2530 49),Z6891,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3596,Z7731,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3866,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1091 u81 81),(R (R Z5496 u60 60) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1860,Z6416,Z1860,Z1860⟩,⟨Z2817,Z7181,Z2817,Z2817⟩⟩,⟨⟨Z347,Z4827,Z347,Z347⟩,⟨Z1321,(R (R Z5857 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2198,Z6590,Z2198,Z2198⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7413 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z517,(R (R Z5083 u20 20) u84 84),Z517,Z517⟩,⟨(R (R Z1439 u20 20) u60 60),Z6086,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2319 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3422,Z7533,Z3422,Z3422⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5316 u20 20) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1593 93),Z6254,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2577 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3649,Z7777,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36809 ok36809)
