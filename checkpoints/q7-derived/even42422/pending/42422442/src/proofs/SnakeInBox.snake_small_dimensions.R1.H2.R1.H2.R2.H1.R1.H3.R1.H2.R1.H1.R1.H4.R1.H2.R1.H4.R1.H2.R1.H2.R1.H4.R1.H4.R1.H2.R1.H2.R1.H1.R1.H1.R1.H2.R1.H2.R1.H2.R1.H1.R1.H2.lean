import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s28171 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95667175841838) (lf 57349) (lf 57349)) (node (lf 1062952877763674252) (lf 139647641436238) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62128917192781) (lf 112162266251316) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363565) (lf 9002749773083725561864) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13624270987) (lf 13087522846) (lf 13624270987) (lf 13624270987)) (node (lf 65424633258023) (lf 1134992876326354972) (lf 65424633258023) (lf 65424633258023)) (node (lf 680011) (lf 1008923970718318656) (lf 680011) (lf 680011)) (node (lf 9445872513900345131196) (lf 8560027918612425900046) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99516339626131) (lf 109956397858851) (lf 99516339626131) (lf 99516339626131)) (node (lf 1135011022027194524) (lf 918821190637289502) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 17248821469) (lf 117661971955796) (lf 17248821469) (lf 17248821469)) (node (lf 3375389) (lf 134151425392676) (lf 3375389) (lf 3375389))) (node (node (lf 6510092317) (lf 819740903752515612) (lf 6510092317) (lf 6510092317)) (node (lf 13490512069) (lf 9298167914032467279916) (lf 13490512069) (lf 13490512069)) (node (lf 131957033566408) (lf 12349300792) (lf 131957033566408) (lf 131957033566408)) (node (lf 3490127) (lf 140753863966836) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1089541) (lf 138551552508028) (lf 1089541) (lf 1089541)) (node (lf 1071961176664260774) (lf 9297870667660967264284) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158341) (lf 918834384642506806) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 8707691939896383438856) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112709673787525) (lf 1135001675037114412) (lf 112709673787525) (lf 112709673787525)) (node (lf 1515577) (lf 10469621788) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 112163608428616) (lf 2056395) (lf 2056395)) (node (lf 9445881521099197104318) (lf 7305649324896429572116) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14429642899) (lf 13690830915) (lf 14429642899) (lf 14429642899)) (node (lf 17114325167) (lf 9298167906335885885470) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 131956428636256) (lf 1925283) (lf 1925283)) (node (lf 3506477) (lf 9445831934216913190948) (lf 3506477) (lf 3506477))) (node (node (lf 810742502000967812) (lf 783720902826508332) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13758980235) (lf 963865983540789294) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091627) (lf 16375832692) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359067) (lf 9445840952411284226104) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 963856087936163868) (lf 13221798021) (lf 13221798021)) (node (lf 1482805) (lf 783712102304301084) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 8855446061760190873654) (lf 1761367) (lf 1761367)) (node (lf 13798732086116386390102) (lf 1062924286098538504) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 87420906365067) (lf 1008905279020490804) (lf 87420906365067) (lf 87420906365067)) (node (lf 1548467) (lf 9371954881531346681884) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 1008918473160114252) (lf 16980386013) (lf 16980386013)) (node (lf 141304358904033) (lf 9445831925420820168724) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1237129) (lf 963886874261880899) (lf 1237129) (lf 1237129)) (node (lf 46734412161093) (lf 819749695416352812) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 1044920334828765192) (lf 15906676901) (lf 15906676901)) (node (lf 3473719) (lf 108863999754296) (lf 3473719) (lf 3473719))) (node (node (lf 7046750245) (lf 918833289694380084) (lf 7046750245) (lf 7046750245)) (node (lf 112713566560397) (lf 11677581358) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855504637150434525356) (lf 1130531062973005892) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3285391) (lf 9445831951809099235396) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 89620801388574) (lf 13355901063) (lf 13355901063)) (node (lf 134702322573461) (lf 819740898383806492) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101255893) (lf 1080976068271767616) (lf 15101255893) (lf 15101255893)) (node (lf 2072827) (lf 108861046964236) (lf 2072827) (lf 2072827))) (node (node (lf 9731948684) (lf 116553870237760) (lf 9731948684) (lf 9731948684)) (node (lf 4362575925) (lf 810734799580200990) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 9372081008709192351820) (lf 6376054815) (lf 6376054815)) (node (lf 3178761) (lf 8707754997987748134934) (lf 3178761) (lf 3178761))) (node (node (lf 846763051944411276) (lf 1135030259721961539) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035945575462789314) (lf 7822338316140471222316) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577847527) (lf 1130504671472320532) (lf 16577847527) (lf 16577847527)) (node (lf 3227973) (lf 140750776959046) (lf 3227973) (lf 3227973))) (node (node (lf 24741897609229) (lf 139647641436224) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556295) (lf 139649654702126) (lf 61028197556295) (lf 61028197556295)) (node (lf 1144046262788374758) (lf 134148203872283) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3473789) (lf 1099005860212703312) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1106053) (lf 112159850332227) (lf 1106053) (lf 1106053)) (node (lf 25841409253391) (lf 15033565280) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396716473473078771784) (lf 1135006070466002996) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1153054011731837160) (lf 8707610875103090622472) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 42333143932933) (lf 783720897659125804) (lf 42333143932933) (lf 42333143932933)) (node (lf 93696104703966975552176150) (lf 918820091125661724) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827037) (lf 1144031961552699456) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 882783597659455502) (lf 2089087) (lf 2089087))) (node (node (lf 14295474325) (lf 13423108168) (lf 14295474325) (lf 14295474325)) (node (lf 4362592287) (lf 112160789856286) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 131955623329876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 7305739405685070168100) (lf 3490077) (lf 3490077))) (node (node (lf 303139) (lf 1008892088102420508) (lf 303139) (lf 303139)) (node (lf 13490512009) (lf 139649520484396) (lf 13490512009) (lf 13490512009)) (node (lf 15906726091) (lf 13288824902) (lf 15906726091) (lf 15906726091)) (node (lf 3244369) (lf 8707746009480191049784) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630585349) (lf 734173611149213724) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 7527046286976412385308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308438262509879316) (lf 1008906378532094006) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104664576181) (lf 8560172030501967134728) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 95118293049477) (lf 918829992434565166) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362543157) (lf 8855392004271011168284) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 13422411848) (lf 6510321749) (lf 6510321749)) (node (lf 70927023841377) (lf 134150351650836) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 12282159239) (lf 1144026466477916236) (lf 12282159239) (lf 12282159239)) (node (lf 4362575929) (lf 9372026940224896368670) (lf 4362575929) (lf 4362575929)) (node (lf 8929278100447367282850) (lf 139653010145376) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440943) (lf 127554489745446) (lf 3440943) (lf 3440943))) (node (node (lf 8412526040113556504708) (lf 94567664304172) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921925) (lf 1135002771931004974) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127639725) (lf 17181139072) (lf 139104127639725) (lf 139104127639725)) (node (lf 3490139) (lf 9002902928456405270596) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2617319431) (lf 1080971123422527516) (lf 2617319431) (lf 2617319431)) (node (lf 29140480991253) (lf 8855220867485170778140) (lf 29140480991253) (lf 29140480991253)) (node (lf 12617996332616565440534) (lf 138550679928886) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 135805995245751) (lf 8707908112678497615880) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 96217938927759) (lf 918834384642531382) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564851) (lf 138548935098396) (lf 1564851) (lf 1564851)) (node (lf 14832803997) (lf 116561923440716) (lf 14832803997) (lf 14832803997)) (node (lf 1157564759124345056) (lf 7305649325995941199894) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1515657) (lf 14228676692) (lf 1515657) (lf 1515657)) (node (lf 7822338331541218279556) (lf 900814488306450476) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 10403020812) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440955) (lf 140749837434936) (lf 3440955) (lf 3440955))) (node (node (lf 3825508361) (lf 100065222328374) (lf 3825508361) (lf 3825508361)) (node (lf 130305886822541) (lf 8265096203806836424750) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 1153029265336860699) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 1098987168514834502) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188989884648439812) (lf 918841536971112478) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 6936804533563976614036) (lf 7896026204447548293148) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761481) (lf 116553870327872) (lf 1761481) (lf 1761481)) (node (lf 2072701) (lf 891789697402585100) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 123151745310784) (lf 10134659219) (lf 10134659219)) (node (lf 4094074925) (lf 8264961087021922041886) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 1008923970718318670) (lf 15101321431) (lf 15101321431)) (node (lf 3178765) (lf 6789149506826970382372) (lf 3178765) (lf 3178765))) (node (node (lf 8117414155484147122316) (lf 16107044931) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035945575395639430) (lf 9371864818334892130348) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 16845553686) (lf 16577781927) (lf 16577781927)) (node (lf 3293511) (lf 16375513168) (lf 3293511) (lf 3293511))) (node (node (lf 11068532865973856059428) (lf 13422952520) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100948774286038799349235726) (lf 8264961099116549947444) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144046262788341934) (lf 1153055653616320539) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3383707) (lf 1153051255569743952) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 116557896908867) (lf 1597573) (lf 1597573)) (node (lf 11142328842320922066958) (lf 16912613500) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7718215763) (lf 8855446060660679245876) (lf 7718215763) (lf 7718215763)) (node (lf 140753663525096) (lf 108860778528776) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 86321394720907) (lf 107213926957100) (lf 86321394720907) (lf 86321394720907)) (node (lf 101717107859607) (lf 8855355975473992138780) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810587) (lf 1144037459110920256) (lf 1810587) (lf 1810587)) (node (lf 115457138711704186634616894) (lf 8707754993589701623822) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 99516339626117) (lf 112161125417036) (lf 99516339626117) (lf 99516339626117)) (node (lf 8523341879) (lf 10603839518) (lf 8523341879) (lf 8523341879)) (node (lf 1876163) (lf 8855446079352376918102) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 7305793448880598712356) (lf 3522847) (lf 3522847))) (node (node (lf 1351843) (lf 810734804009386014) (lf 1351843) (lf 1351843)) (node (lf 128106595131529) (lf 819750793988456494) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 15570526312) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424597) (lf 9445624779629170049080) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 810737553593761820) (lf 9463472261) (lf 9463472261)) (node (lf 7717969971) (lf 8264916049926136627228) (lf 7717969971) (lf 7717969971)) (node (lf 16443416787) (lf 900819986267308086) (lf 16443416787) (lf 16443416787)) (node (lf 139104664330421) (lf 9445615746041636225032) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6346382602072256233604) (lf 1008901980485607470) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 499755) (lf 8265105201110486532124) (lf 499755) (lf 499755)) (node (lf 6241820749) (lf 9298122893429356281928) (lf 6241820749) (lf 6241820749)) (node (lf 70927023611969) (lf 8560172037099036901396) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 118208171532435) (lf 123151745400899) (lf 118208171532435) (lf 118208171532435)) (node (lf 581699) (lf 783720897457799212) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 9372081028500401651824) (lf 7315693637) (lf 7315693637)) (node (lf 3375413) (lf 7305739406784581795878) (lf 3375413) (lf 3375413))) (node (node (lf 127005875364007) (lf 1135001673762045996) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551661581) (lf 8855337970971087274030) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091597) (lf 1130537659237564472) (lf 139104396091597) (lf 139104396091597)) (node (lf 3408225) (lf 1062957271447371844) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9597689991) (lf 13087506460) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864341) (lf 6715425576528734748700) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134423) (lf 954873077803057216) (lf 14430134423) (lf 14430134423)) (node (lf 135805189939383) (lf 8781713103371979554824) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 783705509597364358) (lf 12215148598) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466539) (lf 8264916051025648255006) (lf 1466539) (lf 1466539)) (node (lf 9298167940976408625308) (lf 117661435084876) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3195139) (lf 107762206408726) (lf 3195139) (lf 3195139))) (node (node (lf 221195) (lf 14362001475) (lf 221195) (lf 221195)) (node (lf 1630279) (lf 963864884029161516) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 16845488142) (lf 7986864231) (lf 7986864231)) (node (lf 3350935) (lf 134153572876356) (lf 3350935) (lf 3350935))) (node (node (lf 1400875) (lf 12214992950) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 9298122879135705120814) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826438094895) (lf 1130531063107223622) (lf 69826438094895) (lf 69826438094895)) (node (lf 3342711) (lf 9003056051943247773766) (lf 3342711) (lf 3342711)))) (node (node (node (lf 13490004101) (lf 954849988058832926) (lf 13490004101) (lf 13490004101)) (node (lf 9002857884217955877012) (lf 9371765730346996776988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159665344712) (lf 639040) (lf 123159665344712) (lf 123159665344712)) (node (lf 114852675792889672658288700) (lf 1098955282677628940) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161436819) (lf 548928) (lf 14161436819) (lf 14161436819)) (node (lf 8389107757) (lf 954849988058808350) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 1144031961552699470) (lf 14967038111) (lf 14967038111)) (node (lf 3162383) (lf 9002758795676143108132) (lf 3162383) (lf 3162383))) (node (node (lf 855771350710796430) (lf 16912449603) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 40136939708425) (lf 1144008871808450604) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161865) (lf 828752501791981604) (lf 7584161865) (lf 7584161865)) (node (lf 3440973) (lf 130857453863016) (lf 3440973) (lf 3440973))) (node (node (lf 11068532865973856010252) (lf 13691387980) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535523156041) (lf 954862082686713908) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946257) (lf 8707502788712033533960) (lf 62129856946257) (lf 62129856946257)) (node (lf 3506559) (lf 1153056753127964752) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204363) (lf 1335440) (lf 1204363) (lf 1204363)) (node (lf 96218744414351) (lf 7526983236581629083676) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309215443) (lf 131953475846196) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 135249057988616) (lf 16443662515) (lf 16443662515))) (node (node (lf 112710479093899) (lf 94563235029036) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076653869361651925142) (lf 954848888547295260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 16912449600) (lf 1826971) (lf 1826971)) (node (lf 141304358887647) (lf 6051207677487115059220) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10256632915856606773254) (lf 954875284275494988) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819292335) (lf 117658348077086) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 9372026971011221946454) (lf 1892547) (lf 1892547)) (node (lf 3375405) (lf 9002902910864219226148) (lf 3375405) (lf 3375405))) (node (node (lf 1351717) (lf 86871082909726) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 9371765740242601426990) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930637) (lf 15972810779) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408215) (lf 1153022668267192376) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074117765) (lf 918841536836894748) (lf 11074117765) (lf 11074117765)) (node (lf 12282388627) (lf 6715398554930970476572) (lf 12282388627) (lf 12282388627)) (node (lf 16443416725) (lf 12214452278) (lf 16443416725) (lf 16443416725)) (node (lf 1103514964915290292) (lf 9002902895471056437256) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1171471) (lf 1144009971319988270) (lf 1171471) (lf 1171471)) (node (lf 417835) (lf 9371909845535072895004) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 9372026963314640552008) (lf 6241755165) (lf 6241755165)) (node (lf 70926084087873) (lf 1044916484390387732) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 7896026205551422750854) (lf 1597518) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1630403) (lf 9297969755648862617644) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 16845438984) (lf 15638241477) (lf 15638241477)) (node (lf 3506485) (lf 8707908129171172032550) (lf 3506485) (lf 3506485))) (node (node (lf 1035927981061849222) (lf 954858788178526254) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947084) (lf 112161863598126) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 1130512371275055172) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195235) (lf 8707908145663846449220) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10134610055) (lf 1144021518205829148) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025198314593337364) (lf 7896017197248293535772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577650839) (lf 112155421147200) (lf 16577650839) (lf 16577650839)) (node (lf 1112522164304265398) (lf 90169349013516) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 79724190736521) (lf 112155286855744) (lf 79724190736521) (lf 79724190736521)) (node (lf 2056363) (lf 8264925058224903012382) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 9371954907919625748556) (lf 8523620447) (lf 8523620447)) (node (lf 3449251) (lf 882787995705966614) (lf 3449251) (lf 3449251))) (node (node (lf 1269899) (lf 1144031966183538774) (lf 1269899) (lf 1269899)) (node (lf 56630687948871) (lf 1135001672419377196) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040927463) (lf 1071941932995690510) (lf 16040927463) (lf 16040927463)) (node (lf 3506497) (lf 127556637229126) (lf 3506497) (lf 3506497))) (node (node (lf 15772000427) (lf 116557896908864) (lf 15772000427) (lf 15772000427)) (node (lf 61028331806795) (lf 9298167915131978907694) (lf 61028331806795) (lf 61028331806795)) (node (lf 132507192058031) (lf 138004279394384) (lf 132507192058031) (lf 132507192058031)) (node (lf 3375485) (lf 9076897071433748742214) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9597722763) (lf 1008913529518686238) (lf 9597722763) (lf 9597722763)) (node (lf 31339772698647) (lf 963856087936139292) (lf 31339772698647) (lf 31339772698647)) (node (lf 761883) (lf 1080980466318344256) (lf 761883) (lf 761883)) (node (lf 141304224653533) (lf 90169483231246) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10182981059645083369476) (lf 139648916504640) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16980091061) (lf 10603724830) (lf 16980091061) (lf 16980091061)) (node (lf 8657838173) (lf 16107044942) (lf 8657838173) (lf 8657838173)) (node (lf 3162391) (lf 11006509092) (lf 3162391) (lf 3162391))) (node (node (lf 8191210140077751713934) (lf 17047249022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729796874309) (lf 8265105209906579554348) (lf 57729796874309) (lf 57729796874309)) (node (lf 131957033582820) (lf 1107975676205760539) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359055) (lf 130857722298476) (lf 3359055) (lf 3359055))) (node (node (lf 130303739076749) (lf 117657408553038) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434569) (lf 12080119860) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577380161132323242064) (lf 90169080578056) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 107212853870620) (lf 9445804952201567518828) (lf 107212853870620) (lf 107212853870620)))))) (node (node (node (node (node (lf 90119) (lf 10939924544) (lf 90119) (lf 90119)) (node (lf 8707709974640019669132) (lf 14228258900) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192777) (lf 9298077846437966217268) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363561) (lf 91268592222216) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7453250302387237781643) (lf 1134993975838007326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424633159703) (lf 1144000075715313692) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007691) (lf 1080981565829988416) (lf 1007691) (lf 1007691)) (node (lf 9445872513900345000124) (lf 8781388847497343172622) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 117108525670547) (lf 109962102161480) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 7822338308443889827870) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 8855446078252865290324) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391773) (lf 135250937036836) (lf 3391773) (lf 3391773))) (node (node (lf 158333969612828) (lf 85771571167260) (lf 158333969612828) (lf 158333969612828)) (node (lf 128106595147973) (lf 9371954890327439704108) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 16845832248) (lf 1925227) (lf 1925227)) (node (lf 3539279) (lf 140753998184566) (lf 3539279) (lf 3539279)))) (node (node (node (lf 872488965) (lf 139648916652158) (lf 872488965) (lf 872488965)) (node (lf 1071952929991475342) (lf 6420241642551826022428) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135043605) (lf 100060793143350) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 9445561702846107680776) (lf 2007157) (lf 2007157))) (node (node (lf 95118293082253) (lf 1135014320024813612) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737953558581) (lf 1134992876326469660) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 9298077857433082495048) (lf 1663131) (lf 1663131)) (node (lf 9408965512754617893054) (lf 8560027921910960783380) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671546503) (lf 13691805772) (lf 10671546503) (lf 10671546503)) (node (lf 17114325151) (lf 9371954882630858309662) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 9298240000213807661152) (lf 1990851) (lf 1990851)) (node (lf 3522861) (lf 101166210285606) (lf 3522861) (lf 3522861))) (node (node (lf 1026919682631049378) (lf 810742500590780460) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15772246155) (lf 1008901980485582894) (lf 15772246155) (lf 15772246155)) (node (lf 132507057873101) (lf 16846323828) (lf 132507057873101) (lf 132507057873101)) (node (lf 3391835) (lf 891820483728162884) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7231862348606289805445) (lf 963877533110681628) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339638579237) (lf 7822203199355556839452) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003799) (lf 123157516910646) (lf 65426781003799) (lf 65426781003799)) (node (lf 13798700558169410289718) (lf 1098953083654373384) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 96216999387275) (lf 12080930868) (lf 96216999387275) (lf 96216999387275)) (node (lf 1548459) (lf 131951865233436) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 1080976068271784012) (lf 15101304989) (lf 15101304989)) (node (lf 141304224686305) (lf 90170020102166) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1515671) (lf 1008922871206674499) (lf 1515671) (lf 1515671)) (node (lf 97926681079912863791333380) (lf 8264961094718503436332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 1130531058946473992) (lf 16443547845) (lf 16443547845)) (node (lf 3506487) (lf 12348686392) (lf 3506487) (lf 3506487))) (node (node (lf 3825524745) (lf 98965710815284) (lf 3825524745) (lf 3825524745)) (node (lf 130305886871693) (lf 1135002771931119662) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368015970476) (lf 1098986069003108379) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3375473) (lf 1044943972181082182) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13356032135) (lf 86865915412510) (lf 13356032135) (lf 13356032135)) (node (lf 103916265447589) (lf 7527091322972686172188) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761493) (lf 13690830912) (lf 1761493) (lf 1761493)) (node (lf 2089211) (lf 9395896332) (lf 2089211) (lf 2089211))) (node (node (lf 9731948680) (lf 116561319460928) (lf 9731948680) (lf 9731948680)) (node (lf 4362575917) (lf 8264952079822667284510) (lf 4362575917) (lf 4362575917)) (node (lf 8523604047) (lf 1008922871206674510) (lf 8523604047) (lf 8523604047)) (node (lf 3211529) (lf 1044917583902015510) (lf 3211529) (lf 3211529))) (node (node (lf 990878240020267148) (lf 1144037461594194016) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 963880284776317062) (lf 8265060173910305767468) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911047) (lf 81372115501076) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 15570108496) (lf 3342661) (lf 3342661))) (node (node (lf 59926403964941) (lf 918844284810657864) (lf 59926403964941) (lf 59926403964941)) (node (lf 43435743043599) (lf 9372080992216517935150) (lf 43435743043599) (lf 43435743043599)) (node (lf 9372026984762366017710) (lf 134148673929296) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3506557) (lf 1108013059601662032) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138821) (lf 112163273441356) (lf 1138821) (lf 1138821)) (node (lf 61026049777679) (lf 16107307120) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396716473473078755400) (lf 116560312827956) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507124990184) (lf 9002758780282980319240) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 42334217805837) (lf 810742501865848876) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407757334) (lf 7822338307344378200092) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810643) (lf 1080987063388209216) (lf 1810643) (lf 1810643)) (node (lf 70927023792239) (lf 8560172033800502018062) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 12147925125) (lf 13422362691) (lf 12147925125) (lf 12147925125)) (node (lf 8523358271) (lf 9298077834343338311710) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 138552693194836) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 8560118002699601379364) (lf 3522845) (lf 3522845))) (node (node (lf 319523) (lf 10470162460) (lf 319523) (lf 319523)) (node (lf 128106595147913) (lf 9372080991117006307372) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 16845946950) (lf 15906726059) (lf 15906726059)) (node (lf 3260753) (lf 9445615772429915291704) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1409392645) (lf 878288799225069596) (lf 1409392645) (lf 1409392645)) (node (lf 1466419) (lf 774704903049543708) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 1080963973643763766) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 134706483601589) (lf 8707745983091911983112) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 112710479093893) (lf 918829986596020270) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416639157) (lf 116558702215196) (lf 12416639157) (lf 12416639157)) (node (lf 6510321741) (lf 1144024264971239496) (lf 6510321741) (lf 6510321741)) (node (lf 70927023841345) (lf 828743700665794580) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 14429642887) (lf 1144026463994478659) (lf 14429642887) (lf 14429642887)) (node (lf 8657575993) (lf 138549069316126) (lf 8657575993) (lf 8657575993)) (node (lf 1876069) (lf 9372081019704308629600) (lf 1876069) (lf 1876069)) (node (lf 3457327) (lf 134151559610406) (lf 3457327) (lf 3457327))) (node (node (lf 1368103) (lf 1008900884195442732) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 1144009971319963694) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091621) (lf 17181925504) (lf 139104396091621) (lf 139104396091621)) (node (lf 3539291) (lf 9076689904751377694788) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4764803079) (lf 10469269532) (lf 4764803079) (lf 4764803079)) (node (lf 64324987412517) (lf 95667980976156) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104422856248672278) (lf 139650191573046) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310323415) (lf 9003056017858387312648) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 96217938911371) (lf 100060793167926) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564843) (lf 139648446742556) (lf 1564843) (lf 1564843)) (node (lf 16980353229) (lf 9298113888429124780108) (lf 16980353229) (lf 16980353229)) (node (lf 141304291786976) (lf 8560027923010472411158) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 101165137297544) (lf 1135023662652096579) (lf 101165137297544) (lf 101165137297544)) (node (lf 8412634141899923931268) (lf 918828887084367916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 16845471756) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 108864805060676) (lf 3473723) (lf 3473723))) (node (node (lf 7046897701) (lf 918834389206007862) (lf 7046897701) (lf 7046897701)) (node (lf 1062970472097464516) (lf 116559910174766) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826572574799) (lf 108862053679174) (lf 69826572574799) (lf 69826572574799)) (node (lf 3506545) (lf 1107994367903793222) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9731907719) (lf 89620801503262) (lf 9731907719) (lf 9731907719)) (node (lf 9002857885867424759972) (lf 8264961085922410414108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1843413) (lf 117653516173376) (lf 1843413) (lf 1843413)) (node (lf 70926889558125) (lf 8707754992490189996044) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12013707411) (lf 123158389325888) (lf 12013707411) (lf 12013707411)) (node (lf 4094074909) (lf 100066161770526) (lf 4094074909) (lf 4094074909)) (node (lf 17114603743) (lf 1080981565829988430) (lf 17114603743) (lf 17114603743)) (node (lf 3195149) (lf 7305658340891777351716) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 16107724912) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 954857684640317484) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 1130531059885998102) (lf 15503777959) (lf 15503777959)) (node (lf 3342663) (lf 16509747280) (lf 3342663) (lf 3342663))) (node (node (lf 11068532857727317475340) (lf 1135017066924834888) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100949364581849158054887438) (lf 100067638165556) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1144045712696983726) (lf 1153055653616377972) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3408255) (lf 1108016358136594512) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1138823) (lf 117657408553027) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594852366) (lf 17046831230) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5704933395) (lf 123157382692916) (lf 5704933395) (lf 5704933395)) (node (lf 7986913395) (lf 9127460872) (lf 7986913395) (lf 7986913395))) (node (node (lf 95117487743115) (lf 918828892922937388) (lf 95117487743115) (lf 95117487743115)) (node (lf 135802102669479) (lf 112160655638556) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827027) (lf 16107044928) (lf 1827027) (lf 1827027)) (node (lf 115457138711704186097745982) (lf 9002902898769591320590) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 117108525670533) (lf 112155421147203) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228243487) (lf 1134993975838097438) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 123159664394326) (lf 1876131) (lf 1876131)) (node (lf 3178785) (lf 8560172045895129923620) (lf 3178785) (lf 3178785))) (node (node (lf 1368227) (lf 819742003264143390) (lf 1368227) (lf 1368227)) (node (lf 15638012041) (lf 7379517380278345973806) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 16846225512) (lf 1941613) (lf 1941613)) (node (lf 3473749) (lf 1044936275599687736) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074084997) (lf 89620667170844) (lf 11074084997) (lf 11074084997)) (node (lf 12282405043) (lf 94568469331996) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 109963377180726) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041812513980628) (lf 891787498379329544) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7526974222789667537028) (lf 13087653934) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 516147) (lf 8855401011470265925660) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 123158724870216) (lf 8389369941) (lf 8389369941)) (node (lf 70926889525345) (lf 891794095449096212) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 100615985488007) (lf 131948912164899) (lf 100615985488007) (lf 100615985488007)) (node (lf 614467) (lf 7895990184446622285868) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 139654889193596) (lf 7852564517) (lf 7852564517)) (node (lf 3391797) (lf 8560118003799113007142) (lf 3391797) (lf 3391797))) (node (node (lf 819750800901554310) (lf 95667175817262) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114947140) (lf 109962840309806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091565) (lf 891820483057057819) (lf 139104396091565) (lf 139104396091565)) (node (lf 3490145) (lf 1098986069003206724) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10134560903) (lf 1135014318951071772) (lf 10134560903) (lf 10134560903)) (node (lf 64324987297813) (lf 810733699129049116) (lf 64324987297813) (lf 64324987297813)) (node (lf 14967038151) (lf 13422362688) (lf 14967038151) (lf 14967038151)) (node (lf 1144050111280365782) (lf 9445795890026731372552) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 783713206245908618) (lf 12214362166) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1466523) (lf 8855211861385427648542) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 8855446073854818779212) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 108861718052886) (lf 3219847) (lf 3219847))) (node (node (lf 1286299) (lf 14362894422) (lf 1286299) (lf 1286299)) (node (lf 47834058006599) (lf 1008900880973955116) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927751) (lf 882783600545136654) (lf 7449927751) (lf 7449927751)) (node (lf 3375425) (lf 135253084520516) (lf 3375425) (lf 3375425))) (node (node (lf 3154485291) (lf 109960827043904) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 9371909855430677545006) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735787) (lf 1071965573368102982) (lf 140203907735787) (lf 140203907735787)) (node (lf 3449251) (lf 9076843028238220197958) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13490069641) (lf 963877533244899358) (lf 13490069641) (lf 13490069641)) (node (lf 9002857885867424645268) (lf 918820090991345692) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778333) (lf 138546787237952) (lf 778333) (lf 778333)) (node (lf 114852675792889672121417788) (lf 6051198666989325418510) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7748434236364146507923) (lf 1597504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107741) (lf 963857187447767070) (lf 8389107741) (lf 8389107741)) (node (lf 17114587295) (lf 1080987063388209230) (lf 17114587295) (lf 17114587295)) (node (lf 3211535) (lf 101166076067876) (lf 3211535) (lf 3211535))) (node (node (lf 999886538786652302) (lf 16913031292) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729796874311) (lf 8265096202707324796972) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960349040712) (lf 1130504672546062372) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457357) (lf 134155988795496) (lf 3457357) (lf 3457357))) (node (node (lf 130303739125901) (lf 1135019265948090444) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412365) (lf 963869282075672628) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 8707529810309797806088) (lf 62129856913489) (lf 62129856913489)) (node (lf 3539327) (lf 9445795942803289505896) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335435) (lf 1179715) (lf 1335435) (lf 1335435)) (node (lf 131403384971407) (lf 711654508266242076) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134419) (lf 138550545711156) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 140746616209416) (lf 16577880275) (lf 16577880275))) (node (node (lf 112711552835723) (lf 954857684640227372) (lf 112711552835723) (lf 112711552835723)) (node (lf 9076626847213796245654) (lf 963856087936253980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 17046683712) (lf 1728715) (lf 1728715)) (node (lf 9445881521099734106334) (lf 90169885884436) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10256777044238822162438) (lf 963882476215304259) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12819292319) (lf 9371909846634584522782) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 138552827412566) (lf 1892515) (lf 1892515)) (node (lf 3391789) (lf 9076689887159191650340) (lf 3391789) (lf 3391789))) (node (node (lf 3557138469) (lf 1008893187614048286) (lf 3557138469) (lf 3557138469)) (node (lf 7181295691) (lf 918829986595995694) (lf 7181295691) (lf 7181295691)) (node (lf 68727060930605) (lf 15973179502) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424599) (lf 9445777902016500924472) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221601413) (lf 85767142006812) (lf 13221601413) (lf 13221601413)) (node (lf 16308953267) (lf 783712101364776988) (lf 16308953267) (lf 16308953267)) (node (lf 121510330671253) (lf 116560447045686) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041811574325428) (lf 9076689871766028861448) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 43433863667727) (lf 98960543318068) (lf 43433863667727) (lf 43433863667727)) (node (lf 1007659) (lf 8855446047466539712540) (lf 1007659) (lf 1007659)) (node (lf 8389369885) (lf 138551887888456) (lf 8389369885) (lf 8389369885)) (node (lf 14167680482238421401696) (lf 1062930883168305172) (lf 14167680482238421401696) (lf 14167680482238421401696))) (node (node (lf 10134659209) (lf 138546787237955) (lf 10134659209) (lf 10134659209)) (node (lf 1663171) (lf 819749694476828716) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 828747552714588168) (lf 15638241445) (lf 15638241445)) (node (lf 3522869) (lf 9003056034351061729318) (lf 3522869) (lf 3522869))) (node (node (lf 8486322024707295297670) (lf 11678122030) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939107644646129676) (lf 9371864819434403758126) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127393965) (lf 107762542051396) (lf 139104127393965) (lf 139104127393965)) (node (lf 3309923) (lf 9003056050843736145988) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208351879) (lf 774706001822973982) (lf 11208351879) (lf 11208351879)) (node (lf 93091568025198314593222676) (lf 8264952078723155656732) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116164759) (lf 954875276826345536) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144050110474928310) (lf 7231862344203410636812) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 79724123619464) (lf 112163272884288) (lf 79724123619464) (lf 79724123619464)) (node (lf 2056347) (lf 95668115193886) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 131955086458956) (lf 6510338079) (lf 6510338079)) (node (lf 3482023) (lf 8560172038198548529174) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 15033720928) (lf 1286173) (lf 1286173)) (node (lf 47834057990151) (lf 1144008871808335916) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577798375) (lf 1130534357884059662) (lf 16577798375) (lf 16577798375)) (node (lf 3522881) (lf 129755660517446) (lf 3522881) (lf 3522881))) (node (node (lf 11745452171) (lf 123154966773824) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806791) (lf 9371954891426951331886) (lf 61028331806791) (lf 61028331806791)) (node (lf 140203907735727) (lf 130849266335771) (lf 140203907735727) (lf 140203907735727)) (node (lf 3391869) (lf 9445840960107865620550) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11476770955) (lf 1080971123556745246) (lf 11476770955) (lf 11476770955)) (node (lf 65424767508519) (lf 1008892084880932892) (lf 65424767508519) (lf 65424767508519)) (node (lf 778323) (lf 14227767360) (lf 778323) (lf 778323)) (node (lf 141304224653501) (lf 6789140487533087719438) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10537312403) (lf 139646432993344) (lf 10537312403) (lf 10537312403)) (node (lf 12684992669) (lf 1134993975837982750) (lf 12684992669) (lf 12684992669)) (node (lf 8657838161) (lf 16912449614) (lf 8657838161) (lf 8657838161)) (node (lf 3211543) (lf 127554355527716) (lf 3211543) (lf 3211543))) (node (node (lf 4362330141) (lf 1144052852273938499) (lf 4362330141) (lf 4362330141)) (node (lf 44535120437257) (lf 117659287601196) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461640) (lf 11141341222) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408207) (lf 135255768875116) (lf 3408207) (lf 3408207))) (node (node (lf 846771849111306380) (lf 131951059927118) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62128917192783) (lf 1135006070465888308) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132323209296) (lf 6789140484234552836104) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 86871082819614) (lf 9445840982098098176110) (lf 86871082819614) (lf 86871082819614)))))) (node (node (node (node (node (lf 155659) (lf 9664225344) (lf 155659) (lf 155659)) (node (lf 1062952877763625100) (lf 1144030863249358932) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 101553901350691461298487368) (lf 1008905279020580916) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 141303419347177) (lf 6789149491433807593480) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1155085) (lf 1135014319085289502) (lf 1155085) (lf 1155085)) (node (lf 93694038668630720082395158) (lf 109961632350236) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 614427) (lf 14362001472) (lf 614427) (lf 614427)) (node (lf 9445872513899808129212) (lf 9002749776382260445198) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10537312389) (lf 109956397858883) (lf 10537312389) (lf 10537312389)) (node (lf 4362592311) (lf 8265060166213724373022) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 123159530176596) (lf 843877) (lf 843877)) (node (lf 3440925) (lf 140748495257636) (lf 3440925) (lf 3440925))) (node (node (lf 158336117096476) (lf 900805697045331996) (lf 158336117096476) (lf 158336117096476)) (node (lf 110514274869385) (lf 131952938975276) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 13154607172) (lf 7449976939) (lf 7449976939)) (node (lf 3178833) (lf 7305793459875714990136) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409359877) (lf 139647641436227) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664260750) (lf 6715389547731715719196) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308438262509879364) (lf 954863182198341686) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727329169461) (lf 7305793433487435923464) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112710479126669) (lf 1144008871808360492) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655861) (lf 1144000075715428380) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956932425629850) (lf 9371864833728054919240) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2105473) (lf 108861583835156) (lf 2105473) (lf 2105473))) (node (node (lf 12282224791) (lf 1135019264605519939) (lf 12282224791) (lf 12282224791)) (node (lf 1144019320927797406) (lf 131951999451166) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1990819) (lf 9372026976508780085344) (lf 1990819) (lf 1990819)) (node (lf 3359023) (lf 107763280150566) (lf 3359023) (lf 3359023))) (node (node (lf 1026915284114751620) (lf 94567664189484) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053954476615417994) (lf 1080959575597252654) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057873069) (lf 16510050422) (lf 132507057873069) (lf 132507057873069)) (node (lf 3440987) (lf 8560181070686570725444) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1105927) (lf 1008895937198424092) (lf 1105927) (lf 1105927)) (node (lf 31339638579221) (lf 7895990175650529263644) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426780905495) (lf 9371954895824997842998) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 1107960283043332104) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 87420906365063) (lf 12080144436) (lf 87420906365063) (lf 87420906365063)) (node (lf 1548443) (lf 9298239962830412316700) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 13690847308) (lf 14832804045) (lf 14832804045)) (node (lf 141304291885296) (lf 6789140491931134230550) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1220745) (lf 14228414548) (lf 1220745) (lf 1220745)) (node (lf 117111747289221) (lf 100067101294636) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 1130533257969762312) (lf 16443547813) (lf 16443547813)) (node (lf 3359035) (lf 127555697705016) (lf 3359035) (lf 3359035))) (node (node (lf 7046897703) (lf 12080775220) (lf 7046897703) (lf 7046897703)) (node (lf 130306960629957) (lf 1144009971320078382) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 1098986069473263684) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3408241) (lf 1062958370958999622) (lf 3408241) (lf 3408241)))) (node (node (node (lf 7305658333200028598407) (lf 107212987432990) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702591025317) (lf 819740899323330588) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101255881) (lf 1135019264605519936) (lf 15101255881) (lf 15101255881)) (node (lf 2056435) (lf 140746884644876) (lf 2056435) (lf 2056435))) (node (node (lf 9731932296) (lf 117660831105088) (lf 9731932296) (lf 9731932296)) (node (lf 4362575901) (lf 8855247890182446678046) (lf 4362575901) (lf 4362575901)) (node (lf 6375989279) (lf 14227767374) (lf 6375989279) (lf 6375989279)) (node (lf 3227913) (lf 9076897045045469675542) (lf 3227913) (lf 3227913))) (node (node (lf 990895282651873428) (lf 1144037459110920259) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1035937878814244998) (lf 112161729380396) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911015) (lf 1130537656821645332) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 15838576720) (lf 3162439) (lf 3162439))) (node (node (lf 59926403915789) (lf 109960827093064) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197523471) (lf 819754092523339828) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080995317913796782) (lf 1108019656671526939) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3539325) (lf 1153049056546455632) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204357) (lf 9664315459) (lf 1204357) (lf 1204357)) (node (lf 11142112669538808283150) (lf 1135039057157390448) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1728595) (lf 8265105214304626065460) (lf 1728595) (lf 1728595)) (node (lf 140753663541484) (lf 101164197019656) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9887797112474035109892) (lf 810742495423397932) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 101717107957927) (lf 7896125283639350624284) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810635) (lf 15033172032) (lf 1810635) (lf 1810635)) (node (lf 115457138711704186634747998) (lf 891790796914212878) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 14295408773) (lf 13423370312) (lf 14295408773) (lf 14295408773)) (node (lf 4228309039) (lf 1008893184392675358) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 139652204838996) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 9002839860469435924516) (lf 3359007) (lf 3359007))) (node (node (lf 352291) (lf 1144000076923781148) (lf 352291) (lf 352291)) (node (lf 15638012101) (lf 8264952088618760306734) (lf 15638012101) (lf 15638012101)) (node (lf 16040943819) (lf 1269840) (lf 16040943819) (lf 16040943819)) (node (lf 3375445) (lf 891813886658396216) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630618117) (lf 774708756574732316) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 7822194192156302082076) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262509764628) (lf 12214337590) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104664461525) (lf 9002893888271801679880) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 112711552835717) (lf 95662746656814) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416630964) (lf 9298113862040845713436) (lf 12416630964) (lf 12416630964)) (node (lf 8389402717) (lf 116561655005256) (lf 8389402717) (lf 8389402717)) (node (lf 70927023743073) (lf 7305793440084505690132) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 14429905047) (lf 117653516173379) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601592) (lf 139648580960286) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315726437) (lf 138554572243056) (lf 7315726437) (lf 7315726437)) (node (lf 3506479) (lf 135251071254566) (lf 3506479) (lf 3506479))) (node (node (lf 3691372583) (lf 1080958478233501740) (lf 3691372583) (lf 3691372583)) (node (lf 44535388872717) (lf 900815588220796974) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823949) (lf 1130511270958104632) (lf 132507057823949) (lf 132507057823949)) (node (lf 3318163) (lf 9445624786226239815748) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543626759) (lf 10940022812) (lf 1543626759) (lf 1543626759)) (node (lf 31339638464533) (lf 9297942725255005323292) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248573974) (lf 918844280247222336) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140204310323383) (lf 9076842994153359736840) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 96217938911367) (lf 954863182198366262) (lf 96217938911367) (lf 96217938911367)) (node (lf 1564827) (lf 9372080982320913285148) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 9371900864724097204300) (lf 14832738461) (lf 14832738461)) (node (lf 141304157569248) (lf 9002749780780306956310) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 237595) (lf 1144030862041055299) (lf 237595) (lf 237595)) (node (lf 8412670170696942895236) (lf 94563235004460) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 1130531059214909452) (lf 7986815079) (lf 7986815079)) (node (lf 3506491) (lf 13153992772) (lf 3506491) (lf 3506491))) (node (node (lf 7046733833) (lf 100065222443062) (lf 7046733833) (lf 7046733833)) (node (lf 990904631520952460) (lf 8265105211006091182126) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826572574767) (lf 138001997496390) (lf 69826572574767) (lf 69826572574767)) (node (lf 3211639) (lf 1153030364848586822) (lf 3211639) (lf 3211639)))) (node (node (node (lf 13490004103) (lf 86866653634590) (lf 13490004103) (lf 13490004103)) (node (lf 9002857885867424759956) (lf 100066027552796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1745097) (lf 123151745400896) (lf 1745097) (lf 1745097)) (node (lf 114852675792889672658419804) (lf 1044912086343876620) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12013723795) (lf 131954482479168) (lf 12013723795) (lf 12013723795)) (node (lf 8389107765) (lf 918821190502973470) (lf 8389107765) (lf 8389107765)) (node (lf 15101321375) (lf 14362001486) (lf 15101321375) (lf 15101321375)) (node (lf 3244301) (lf 8560036937906308562980) (lf 3244301) (lf 3244301))) (node (node (lf 2080563215) (lf 1135039060579942512) (lf 2080563215) (lf 2080563215)) (node (lf 44535120453701) (lf 1008900880974069804) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 11007123492) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375437) (lf 17180917840) (lf 3375437) (lf 3375437))) (node (node (lf 11068532865973856059404) (lf 954875280852942924) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100949364644900102929465358) (lf 918833285130879028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 1153056753127964699) (lf 1974385) (lf 1974385)) (node (lf 3441023) (lf 1153052355081388112) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335431) (lf 131951059927107) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594819598) (lf 1144052853481914492) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309199059) (lf 9298167918430513791028) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 127552476479496) (lf 16577896691) (lf 16577896691))) (node (node (lf 112709673787531) (lf 918828887084392492) (lf 112709673787531) (lf 112709673787531)) (node (lf 135801968418967) (lf 9298077833243826683932) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827019) (lf 1135039055815114816) (lf 1827019) (lf 1827019)) (node (lf 115457101795695841518534718) (lf 1044913185855504398) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1237015) (lf 112163272900684) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 8855392005370522796062) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 9371954913417183887446) (lf 1925351) (lf 1925351)) (node (lf 3244321) (lf 8560181053094384680996) (lf 3244321) (lf 3244321))) (node (node (lf 1400995) (lf 86871082795038) (lf 1400995) (lf 1400995)) (node (lf 1044945627757707400) (lf 8264961095818015064110) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722712141) (lf 15838961772) (lf 62129722712141) (lf 62129722712141)) (node (lf 3539285) (lf 1098979471933440056) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221568645) (lf 85766403784732) (lf 13221568645) (lf 13221568645)) (node (lf 12148170899) (lf 9297933718055750565916) (lf 12148170899) (lf 12148170899)) (node (lf 16443416773) (lf 112162400469046) (lf 16443416773) (lf 16443416773)) (node (lf 1135041812513980596) (lf 8560181037701221892104) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7527046280383705464964) (lf 1135002771931029550) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 516139) (lf 117658213859356) (lf 516139) (lf 516139)) (node (lf 6241820701) (lf 9371954905720602493000) (lf 6241820701) (lf 6241820701)) (node (lf 70926889525313) (lf 8560181044298291658772) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 118208171532423) (lf 131954482479182) (lf 118208171532423) (lf 118208171532423)) (node (lf 680003) (lf 8264952087519248678956) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 738675560167014408) (lf 15906709733) (lf 15906709733)) (node (lf 3424565) (lf 9076689888258703278118) (lf 3424565) (lf 3424565))) (node (node (lf 1035927981531652258) (lf 918829991159496750) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100344237589254090412032012) (lf 9371846805035894243374) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057627309) (lf 891820488761327684) (lf 132507057627309) (lf 132507057627309)) (node (lf 3514795) (lf 1107993268392165444) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 1144003926019784732) (lf 11208302727) (lf 11208302727)) (node (lf 93089501971846011145191444) (lf 7527082315773431414812) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16577650887) (lf 1135017065582231616) (lf 16577650887) (lf 16577650887)) (node (lf 1144050111280365750) (lf 6051171644292049518604) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 783713206245908614) (lf 13087719478) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 2056371) (lf 94568603549726) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 123158993305676) (lf 6510338135) (lf 6510338135)) (node (lf 3260675) (lf 130851950936086) (lf 3260675) (lf 3260675))) (node (node (lf 1302683) (lf 1135024762163740739) (lf 1302683) (lf 1302683)) (node (lf 56630151028807) (lf 1080958476085624876) (lf 56630151028807) (lf 56630151028807)) (node (lf 7986798663) (lf 891797947900542990) (lf 7986798663) (lf 7986798663)) (node (lf 3408193) (lf 140750642741316) (lf 3408193) (lf 3408193))) (node (node (lf 11745468587) (lf 112159850332224) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472097415308) (lf 8855446057362144362542) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192090799) (lf 1071965571220619334) (lf 132507192090799) (lf 132507192090799)) (node (lf 3187075) (lf 9445777909713082318918) (lf 3187075) (lf 3187075)))) (node (node (node (lf 900799099506311300) (lf 1008895937332641822) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1499191) (lf 85767141982236) (lf 1499191) (lf 1499191)) (node (lf 761939) (lf 139646433083456) (lf 761939) (lf 761939)) (node (lf 114852565098911132447113276) (lf 6051207674188580175886) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1220629) (lf 138546787147840) (lf 1220629) (lf 1220629)) (node (lf 12685058221) (lf 1008893184392560670) (lf 12685058221) (lf 12685058221)) (node (lf 1144037465621446814) (lf 15033172046) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3260687) (lf 107763145932836) (lf 3260687) (lf 3260687))) (node (node (lf 999903581552459926) (lf 17046986878) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120453641) (lf 116559775957036) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404873) (lf 1044925283906158628) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490125) (lf 135255500439656) (lf 3490125) (lf 3490125))) (node (node (lf 103915460010125) (lf 1144026465202847820) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434573) (lf 1008905279020466228) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695761) (lf 8707538817509052563464) (lf 62129722695761) (lf 62129722695761)) (node (lf 3277185) (lf 9445804950002544263272) (lf 3277185) (lf 3277185))))) (node (node (node (node (lf 1597579) (lf 1597584) (lf 1597579) (lf 1597579)) (node (lf 131403384938639) (lf 8855148809891132719132) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309182611) (lf 139650057355316) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 828737103596027912) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720901) (lf 1008900880973979692) (lf 86321394720901) (lf 86321394720901)) (node (lf 9076653869361651826838) (lf 1008892084881047580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 1144052852273938496) (lf 2056403) (lf 2056403)) (node (lf 9445881521099734106302) (lf 6789140490831622602772) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10671546515) (lf 1008918473160097859) (lf 10671546515) (lf 10671546515)) (node (lf 17114325175) (lf 8855446048566051340318) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 139652339056726) (lf 1990891) (lf 1990891)) (node (lf 3440941) (lf 8707908128071660404772) (lf 3440941) (lf 3440941))) (node (node (lf 99517413499013) (lf 10604380190) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302214667) (lf 95662746632238) (lf 5302214667) (lf 5302214667)) (node (lf 62129722466349) (lf 15972917358) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473751) (lf 9076897063737167347768) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11074183301) (lf 107212853329948) (lf 11074183301) (lf 11074183301)) (node (lf 16308920467) (lf 7379481341585722294300) (lf 16308920467) (lf 16308920467)) (node (lf 134704470204565) (lf 9371900852629469298742) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 9445624753240890982408) (lf 2023543) (lf 2023543))) (node (node (lf 9961448981879698046982) (lf 107214463828020) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 94905178124558540946620442) (lf 123155772080156) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305045) (lf 139651399532616) (lf 15101305045) (lf 15101305045)) (node (lf 141304359002353) (lf 1098959680724140052) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 12416376981) (lf 139646433083459) (lf 12416376981) (lf 12416376981)) (node (lf 1728707) (lf 7379517379178834346028) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1130511267736879112) (lf 16443613413) (lf 16443613413)) (node (lf 3359031) (lf 9076897053841562697766) (lf 3359031) (lf 3359031))) (node (node (lf 3825524773) (lf 1135002773273673774) (lf 3825524773) (lf 3825524773)) (node (lf 100344827939109294114897932) (lf 954858784151945262) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368016167116) (lf 138001863278660) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3211625) (lf 9076843027138708570180) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355835527) (lf 878296495940796446) (lf 13355835527) (lf 13355835527)) (node (lf 101716973740197) (lf 98966515908636) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 963882476215304256) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 7305649320498383061004) (lf 1024123) (lf 1024123))) (node (node (lf 79724123619464) (lf 10939383872) (lf 79724123619464) (lf 79724123619464)) (node (lf 9224227824150015983770) (lf 810734798640676894) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054863) (lf 138552156323916) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 891795194960723990) (lf 3514795) (lf 3514795))) (node (node (lf 1946329101) (lf 15033172035) (lf 1946329101) (lf 1946329101)) (node (lf 98531217785703672605851654) (lf 109962706092076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 1130493676355878932) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 134153707094086) (lf 3547567) (lf 3547567))) (node (node (lf 8633859947400709554314) (lf 1179712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523106831) (lf 131953073193006) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203773485231) (lf 130852286480464) (lf 140203773485231) (lf 140203773485231)) (node (lf 3416479) (lf 1062977062656868432) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13624254603) (lf 10940039198) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508503) (lf 1080949679992602652) (lf 65424767508503) (lf 65424767508503)) (node (lf 778315) (lf 1135023662652096576) (lf 778315) (lf 778315)) (node (lf 139104664395965) (lf 7231862345302922264590) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12147925139) (lf 139651063988288) (lf 12147925139) (lf 12147925139)) (node (lf 16980091053) (lf 900806792127774750) (lf 16980091053) (lf 16980091053)) (node (lf 12987084341976450695248) (lf 17046683726) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3277079) (lf 129753378816036) (lf 3277079) (lf 3277079))) (node (node (lf 6509813789) (lf 711654512695427100) (lf 6509813789) (lf 6509813789)) (node (lf 57729259970569) (lf 8855446056262632734764) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 16845684774) (lf 128108541542600) (lf 128108541542600)) (node (lf 3440975) (lf 140753327095916) (lf 3440975) (lf 3440975))) (node (node (lf 1062952877763674276) (lf 1179726) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395977) (lf 1144013269854847028) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577380161132188991568) (lf 8560027915313891016712) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 107212988088350))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13087408192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 14362476630) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540220488) (lf 12080234548) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1153054011731837160) (lf 8560036922513145774088) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 42333143932939) (lf 1144003926154002462) (lf 42333143932939) (lf 42333143932939)) (node (lf 93696104730989123407855638) (lf 9298059818845317169180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608356753915930) (lf 1135024762163740736) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9335178535360133824700) (lf 7305793436785970806798) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12147990677) (lf 109964249645128) (lf 12147990677) (lf 12147990677)) (node (lf 4362592303) (lf 8855355976573503766558) (lf 4362592303) (lf 4362592303)) (node (lf 827427) (lf 9371954912317672259668) (lf 827427) (lf 827427)) (node (lf 3473693) (lf 7231952429390097743908) (lf 3473693) (lf 3473693))) (node (node (lf 158336117375006) (lf 85771571281948) (lf 158336117375006) (lf 158336117375006)) (node (lf 15638012103) (lf 138550008840236) (lf 15638012103) (lf 15638012103)) (node (lf 16040960235) (lf 16845930564) (lf 16040960235) (lf 16040960235)) (node (lf 3211601) (lf 882806687403638840) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483101701) (lf 139651064135806) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664227982) (lf 774704902110019612) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544200348022960848916) (lf 963870381587300406) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664576213) (lf 882780299124572168) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 112711552868493) (lf 95668450885678) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362543159) (lf 7896161312436369653788) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 1080973869248528456) (lf 1810525) (lf 1810525)) (node (lf 70927023841393) (lf 127553281785876) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 14429708439) (lf 1135019269370642508) (lf 14429708439) (lf 14429708439)) (node (lf 8657575999) (lf 9298239963929923944478) (lf 8657575999) (lf 8657575999)) (node (lf 1597603) (lf 138553498501216) (lf 1597603) (lf 1597603)) (node (lf 3408175) (lf 11140726822) (lf 3408175) (lf 3408175))) (node (node (lf 1026919682161262724) (lf 918828891647868972) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1679437) (lf 11677466670) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 16846340214) (lf 139104127639757) (lf 139104127639757)) (node (lf 3473755) (lf 8707755023276515573828) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1543577607) (lf 1008913529384468508) (lf 1543577607) (lf 1543577607)) (node (lf 64325255864371) (lf 8264925057125391384604) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104422856248672326) (lf 131953610063926) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204310421687) (lf 1152996279988125704) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 96216999387271) (lf 13087703092) (lf 96216999387271) (lf 96216999387271)) (node (lf 2056381) (lf 9372026939125384740892) (lf 2056381) (lf 2056381)) (node (lf 16980353237) (lf 1144026463994495052) (lf 16980353237) (lf 16980353237)) (node (lf 141304291885280) (lf 7231862349700968775702) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1515669) (lf 14227767363) (lf 1515669) (lf 1515669)) (node (lf 8412670172896167502018) (lf 9371765739143089799212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 1107960283042897928) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 134152767569976) (lf 3391803) (lf 3391803))) (node (node (lf 7046750217) (lf 1135006071808557108) (lf 7046750217) (lf 7046750217)) (node (lf 121509793800333) (lf 7896161322331974303790) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007367613317292) (lf 1107993268392067099) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3457393) (lf 1071965570347958342) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1122313) (lf 918821190502998046) (lf 1122313) (lf 1122313)) (node (lf 134702859460773) (lf 7822239228152575868956) (lf 134702859460773) (lf 134702859460773)) (node (lf 1843415) (lf 1144026463994478656) (lf 1843415) (lf 1843415)) (node (lf 2056427) (lf 882782498147827724) (lf 2056427) (lf 2056427))) (node (node (lf 1543675923) (lf 123156241842240) (lf 1543675923) (lf 1543675923)) (node (lf 8389140541) (lf 98966650126366) (lf 8389140541) (lf 8389140541)) (node (lf 8523603999) (lf 1144030862041055310) (lf 8523603999) (lf 8523603999)) (node (lf 3326217) (lf 91270471270436) (lf 3326217) (lf 3326217))) (node (node (lf 990895282651873420) (lf 16107462768) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8486466154191170060422) (lf 9298077842039919706156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 10403102742) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 15972810832) (lf 3211591) (lf 3211591))) (node (node (lf 11068316684945203691532) (lf 1080973871396290632) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100949364644900102929465414) (lf 819754093462863924) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788374702) (lf 1130538762775740532) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3359103) (lf 1099008059235991632) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335429) (lf 13087408206) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594852390) (lf 1144046256412147824) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5839167571) (lf 117659824472116) (lf 5839167571) (lf 5839167571)) (node (lf 140753663541480) (lf 107761266884616) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9887797121270128132100) (lf 94562496806956) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015777091751) (lf 8265060165114212745244) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056413) (lf 1135030259721961536) (lf 2056413) (lf 2056413)) (node (lf 115457138711704186634747966) (lf 8560181040999756775438) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 14295670933) (lf 1144024264971190339) (lf 14295670933) (lf 14295670933)) (node (lf 4228309023) (lf 1080950779504345118) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 9372081013107238862932) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 9076626836764408348708) (lf 3490079) (lf 3490079))) (node (node (lf 417827) (lf 783713206245113886) (lf 417827) (lf 417827)) (node (lf 13490495625) (lf 98967723868206) (lf 13490495625) (lf 13490495625)) (node (lf 16040943787) (lf 2056272) (lf 16040943787) (lf 16040943787)) (node (lf 3391829) (lf 9076689898154307928120) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630683653) (lf 878296495806578716) (lf 4630683653) (lf 4630683653)) (node (lf 3691405331) (lf 7895981168451274506268) (lf 3691405331) (lf 3691405331)) (node (lf 14295916741) (lf 1144014369366474806) (lf 14295916741) (lf 14295916741)) (node (lf 139104664461493) (lf 9076680864566774104072) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 112711552966797) (lf 107214061289518) (lf 112711552966797) (lf 112711552966797)) (node (lf 499763) (lf 9371900838335818137628) (lf 499763) (lf 499763)) (node (lf 6510321693) (lf 117661166649416) (lf 6510321693) (lf 6510321693)) (node (lf 70927023743041) (lf 882786896194338836) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 100615985488019) (lf 123156241842254) (lf 100615985488019) (lf 100615985488019)) (node (lf 565315) (lf 9372080983420424912926) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 139654083887216) (lf 7047258181) (lf 7047258181)) (node (lf 3522863) (lf 140748629475366) (lf 3522863) (lf 3522863))) (node (node (lf 100617059360903) (lf 11543904300) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162573) (lf 7896107279136445759534) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823917) (lf 1044936279022436408) (lf 132507057823917) (lf 132507057823917)) (node (lf 3375457) (lf 1044942872669454404) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764852231) (lf 10469531676) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864357) (lf 9371729701549977747484) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134471) (lf 109956397858880) (lf 14430134471) (lf 14430134471)) (node (lf 140204310192311) (lf 9445777875628221857800) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 711647915559436422) (lf 1008906378532118582) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 2056383) (lf 7822194193255813709854) (lf 2056383) (lf 2056383)) (node (lf 16980353181) (lf 8265105227498765598796) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 91269531746326) (lf 3162371) (lf 3162371))) (node (node (lf 253979) (lf 14362632278) (lf 253979) (lf 253979)) (node (lf 8412670172895966150788) (lf 954857684640202796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 10403037198) (lf 7047274567) (lf 7047274567)) (node (lf 3522875) (lf 127556503011396) (lf 3522875) (lf 3522875))) (node (node (lf 7046897673) (lf 1008906381753581622) (lf 7046897673) (lf 7046897673)) (node (lf 1062962225558880396) (lf 117659421818926) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856700463) (lf 1044943975603830854) (lf 62129856700463) (lf 62129856700463)) (node (lf 3252619) (lf 8707908146763358076998) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9731907717) (lf 107212987547678) (lf 9731907717) (lf 9731907717)) (node (lf 9002839869819446395028) (lf 9297978754052024352796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843401) (lf 131948912164928) (lf 1843401) (lf 1843401)) (node (lf 114852675792889672658419772) (lf 1062926485121794060) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161207443) (lf 1335360) (lf 14161207443) (lf 14161207443)) (node (lf 4094009373) (lf 86866653610014) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 1135024762163740750) (lf 17114587351) (lf 17114587351)) (node (lf 3260685) (lf 8707610890496253411364) (lf 3260685) (lf 3260685))) (node (node (lf 86441664369572064459407374) (lf 16912769148) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729259987013) (lf 11543363628) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 16845668388) (lf 1908841) (lf 1908841)) (node (lf 3391821) (lf 129757942218856) (lf 3391821) (lf 3391821))) (node (node (lf 90673421238057828838834188) (lf 1080976070419546188) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644900102929432590) (lf 98961281515572) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946281) (lf 8707493781512778776584) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473791) (lf 1153055653616320592) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597575) (lf 131954482741360) (lf 1597575) (lf 1597575)) (node (lf 91277957943849737030778894) (lf 6641539521041959993372) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14295916691) (lf 9371954894725486215220) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 134149546344456) (lf 16443662547) (lf 16443662547))) (node (node (lf 95118293049483) (lf 918841537910636588) (lf 95118293049483) (lf 95118293049483)) (node (lf 7010591510958326464662) (lf 9371864809538799108124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 1144046255204073536) (lf 2056415) (lf 2056415)) (node (lf 141304358953199) (lf 1152999578523009038) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 47832447049751) (lf 954875276826345539) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341855) (lf 116558836432926) (lf 8523341855) (lf 8523341855)) (node (lf 1990887) (lf 131955757547606) (lf 1990887) (lf 1990887)) (node (lf 3277089) (lf 8781541981979301953572) (lf 3277089) (lf 3277089))) (node (node (lf 1466531) (lf 918821195066474526) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 100067235512366) (lf 1663051) (lf 1663051)) (node (lf 62129722662989) (lf 16846258284) (lf 62129722662989) (lf 62129722662989)) (node (lf 3359063) (lf 1107986671322398776) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000375941) (lf 107212853215260) (lf 10000375941) (lf 10000375941)) (node (lf 16308936883) (lf 9371720694350722990108) (lf 16308936883) (lf 16308936883)) (node (lf 14295802005) (lf 1008906378532208694) (lf 14295802005) (lf 14295802005)) (node (lf 1135041812513849524) (lf 8707754990291166740488) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7527046286980775231620) (lf 1144009973803499566) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 516123) (lf 9298122869240100470812) (lf 516123) (lf 516123)) (node (lf 8389369933) (lf 131954818023496) (lf 8389369933) (lf 8389369933)) (node (lf 70926889394241) (lf 9076689878363098628116) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 118209782210711) (lf 639043) (lf 118209782210711) (lf 118209782210711)) (node (lf 1614019) (lf 98967589650476) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 10402988040) (lf 16443580645) (lf 16443580645)) (node (lf 3473717) (lf 1107976775717748774) (lf 3473717) (lf 3473717))) (node (node (lf 1035923583015338118) (lf 95667175931950) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827885064449117683724) (lf 918829986730311726) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590605) (lf 891820486613844036) (lf 139104127590605) (lf 139104127590605)) (node (lf 3539297) (lf 1153029265336959044) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355786375) (lf 1144000075715338268) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025198314593337380) (lf 810733700068573212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430036119) (lf 1144024264971190336) (lf 14430036119) (lf 14430036119)) (node (lf 1144050111280234678) (lf 6051207673089068548108) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 783713206178758790) (lf 1135007169977540662) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1400987) (lf 783713201815928862) (lf 1400987) (lf 1400987)) (node (lf 6510338127) (lf 9298167931624653324364) (lf 6510338127) (lf 6510338127)) (node (lf 3293443) (lf 7305793441184017317910) (lf 3293443) (lf 3293443))) (node (node (lf 1269907) (lf 1144031961552699459) (lf 1269907) (lf 1269907)) (node (lf 43435608825863) (lf 11543248940) (lf 43435608825863) (lf 43435608825863)) (node (lf 6912794663) (lf 85221681266702) (lf 6912794663) (lf 6912794663)) (node (lf 3473729) (lf 13288210502) (lf 3473729) (lf 3473729))) (node (node (lf 11611234443) (lf 9664315456) (lf 11611234443) (lf 11611234443)) (node (lf 44535523139655) (lf 123156980039726) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203907735783) (lf 127553751547984) (lf 140203907735783) (lf 140203907735783)) (node (lf 3219847) (lf 9076870049835984470086) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006739467) (lf 1008893184392585246) (lf 1006739467) (lf 1006739467)) (node (lf 31339772796967) (lf 954848888547180572) (lf 31339772796967) (lf 31339772796967)) (node (lf 761931) (lf 963886874261880896) (lf 761931) (lf 761931)) (node (lf 141304224719085) (lf 6125057700878335901710) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 46732801187861) (lf 138551552344128) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058205) (lf 1080950779504230430) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 1144037459110920270) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 108862657576996) (lf 3195157) (lf 3195157))) (node (node (lf 999903581552459918) (lf 17046683715) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729259986953) (lf 9371900847131911159852) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 1130537657895387172) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3539277) (lf 140753058660456) (lf 3539277) (lf 3539277))) (node (node (lf 130304812884133) (lf 116557896908878) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412361) (lf 1080962874132135988) (lf 53331750412361) (lf 53331750412361)) (node (lf 70926084186193) (lf 6125057697579801018376) (lf 70926084186193) (lf 70926084186193)) (node (lf 85771571191836) (lf 9445831971600308535400) (lf 85771571191836) (lf 85771571191836))))) (node (node (node (node (lf 7158066364012550996100) (lf 138548129792067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855780147877691534) (lf 86871887822876) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929188018558074372242) (lf 900819985864589366) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 8560117987306438590472) (lf 16309182643) (lf 16309182643))) (node (node (lf 95117487743109) (lf 1080971124496269356) (lf 95117487743109) (lf 95117487743109)) (node (lf 9076653868811560468630) (lf 1080949679992717340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 918844280381472840) (lf 1728667) (lf 1728667)) (node (lf 9445881521099733975230) (lf 7231862348601457147924) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12282159251) (lf 1080976073842098252) (lf 12282159251) (lf 12282159251)) (node (lf 12819226783) (lf 123155906297886) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 9372081014206750490710) (lf 1925315) (lf 1925315)) (node (lf 3457325) (lf 9003056033251550101540) (lf 3457325) (lf 3457325))) (node (node (lf 125906229502117) (lf 1144001176435408926) (lf 125906229502117) (lf 125906229502117)) (node (lf 15772262603) (lf 954858784151830574) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 16846274670) (lf 68726792233005) (lf 68726792233005)) (node (lf 3490135) (lf 9445831945212029468728) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221666949) (lf 954870333855924252) (lf 13221666949) (lf 13221666949)) (node (lf 8929043885775664726162) (lf 7527055294175667142684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002017000365523092) (lf 117659958689846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975031351) (lf 1044909887320621064) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9961593097067773902854) (lf 918833285130903604) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1564861) (lf 9298167905236374257692) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 9372081006510169096264) (lf 15101305037) (lf 15101305037)) (node (lf 141304359002337) (lf 1107966880113098772) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1237141) (lf 139651063988302) (lf 1237141) (lf 1237141)) (node (lf 1613893) (lf 7527091331768779194412) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1130512367248523272) (lf 15906676933) (lf 15906676933)) (node (lf 3424567) (lf 107764488110136) (lf 3424567) (lf 3424567))) (node (node (lf 2617548809) (lf 98965710700596) (lf 2617548809) (lf 2617548809)) (node (lf 130305886871749) (lf 1008901980485697582) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167084) (lf 1044942876092203076) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3309929) (lf 9445777908613570691140) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11208417415) (lf 810734798842003486) (lf 11208417415) (lf 11208417415)) (node (lf 134702322573477) (lf 9371756723147742019612) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798001593970114710) (lf 1008918473160097856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 8560027917512914272268) (lf 1040507) (lf 1040507))) (node (node (lf 79724123619464) (lf 13086867520) (lf 79724123619464) (lf 79724123619464)) (node (lf 1548349) (lf 7527082316872943042590) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 139651667968076) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 8560181045397803286550) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663780156267462668) (lf 15033983072) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98531217821732469624815622) (lf 9298059827641410191404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 10403086356) (lf 15638257831) (lf 15638257831)) (node (lf 3195205) (lf 135253218738246) (lf 3195205) (lf 3195205))) (node (node (lf 1417261) (lf 138548129792064) (lf 1417261) (lf 1417261)) (node (lf 61028331806735) (lf 138550143057966) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773452463) (lf 130850138996816) (lf 140203773452463) (lf 140203773452463)) (node (lf 3441021) (lf 1071984262045827152) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11476787339) (lf 10603749406) (lf 11476787339) (lf 11476787339)) (node (lf 30239992635415) (lf 10469507100) (lf 30239992635415) (lf 30239992635415)) (node (lf 778267) (lf 1144030862041055296) (lf 778267) (lf 778267)) (node (lf 9445872513900345131228) (lf 7305649321597894688782) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14295408787) (lf 918844288233209928) (lf 14295408787) (lf 14295408787)) (node (lf 16980091037) (lf 109961766567966) (lf 16980091037) (lf 16980091037)) (node (lf 17248821471) (lf 1144052852273938510) (lf 17248821471) (lf 17248821471)) (node (lf 3326231) (lf 130852890460196) (lf 3326231) (lf 3326231))) (node (node (lf 6510092319) (lf 810733704497758236) (lf 6510092319) (lf 6510092319)) (node (lf 57729796874249) (lf 123156845821996) (lf 57729796874249) (lf 57729796874249)) (node (lf 131957033582792) (lf 1130511269750145062) (lf 131957033582792) (lf 131957033582792)) (node (lf 3457359) (lf 140753461313646) (lf 3457359) (lf 3457359))) (node (node (lf 1062944631225090188) (lf 138548129792078) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843418185) (lf 109963242962996) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107241) (lf 8707601867903835865096) (lf 132507192107241) (lf 132507192107241)) (lf 94567664214060))))))
set_option maxRecDepth 524288 in
private def p28171 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1114141811a8dff158489546438102034208dc11b0c861f4437f41bb832606ec0b8510783260a4c2b481b4a0db064c88347cd8ace1f323c7c7dd0f1d10ee031906c886710ec219512b8d2e194a82ec19305224172894c05d20dd441e2b49106a1db0184876445d8672018422e83668de31f5437851278032035a87ec53921f94496360912389d6140a002c005023143f621b90fca243157c2be47458fd21d1415e511f8c2a194a88ec51d0bc90d9619c855d07160d9288dc19320b90d3619b834ca23313240b151178ab615e288ac55f22130e4488446f98faa1be2888c33700764442876c55d06720e1c87651138a32146c00f511187920d2a887c3c707821292886c61905b91f463a887d08f731f5c3dc8508a217173c69741b9832606e21c1c55d0706442629c857c8ebf1d7c0345107852606e2881c5870bc943f619b9102a18b43f42de475fa18a1d7a881c03f220544162f68578a11f157c8475103871a0d32880c6570f7f0c8c27981748ed31da43df8572a1ff12541e547bf8f5a1efa87ec51d0c6543ee33d82dca17b0ce41c290bca1f3018c80c50f78c2a150c29450f58a8610d485f45e7866e179a1afc555088a0d7a14ec56700ae0d9a14dc29b05920a72879c03101b24362878c5370af943be31982370b8d43b622b836686c30ce41b046fd8f821bf2139c05d06c909be13982c104dd4176031905c8f9b11541b046418a1219043dc87d70f9943ae17382e105c62ce231dc1910072068231bc6251555171e31d850f0c6d170e2e3850d0b8543a626086c30a05439e3f0871f8f921c7a391c75d0e4543960e98212a1c7151c0d44433886612923edc2130fb61f7439350e18b0e178a86fc0790161437630a863483770c6c18f81baa1a70c6414b501b8426197c80d471ba1a61c6a86dc07901a1436603c80b48cb7410c16e861d047d195e32b85170cb53d9e7b28f670bde3d8a85cc2bd21721f62869c7dd0fd540e60aa90390949040e08190d2a1af1fcc3a7c2bd0eba1d3a86ac2870fda1cfe3e9873ea1a713247fe416782a6059a868c4150c41433e03c80cea19b06540eb801e86bb0cc41ae50cb84660b72864c1930aca14a2228c0ef08a2107a863c42f217d43163eb86e29b6342cc3c247658eca1f543704d659b6209346b250c3884a43063ef87918fa61e4285fc337071e42f601a834ca17715642bc50b98fd21d1285bc307065942d6173866e8cdb12b43364343865e0d0a859c7d50ec942c624884a3079919be32e866e8cdb197433650af8cba0bb433750ad8ab215da854c665215142ae197852f06f20d0a854c6170949429e3188682a14b05d4191831f01a9428e1cc84ab0769428627983230d4117a618d85e8a13f198c277864f0d3d189e31686270a514276178859f0ce50ef63d987b50eb105d60aa8174876f0edc23b83bca13712a427e47c5896e16643e25099a132324464586a7191d426684c8d250d56348a84cc6af0d6a34aa342c4cb0d09425e1fd86ad0b963fb284ac6610d061a1430a853d0a511b4e01f83488da3001c36986d086d301841b45093a0221eba1b4c33908ba159c1b450918a720d1a847c193052206e2846c31d0d39422e11d82dca11313141e846a38cc61a8a6adc3370322010400f46f78fae1bda6accd5b1ab21292843c54700820d2a842c6150cb1420e2ae907ea103007c041c15901050d8e19c8362a0ff0ce41b250798ac615ac1105019867241e23bfd0190efd41f62c385e0a0f7198c0dd85650ad21a8a83cc56b06c941de0c981baa00b130c802507585f605923bcc7790fd21eba089c1130206007a839c0ff021a007a838c1d5044905962648164a0df0ce41b4506d867215ac1b4506b8b660802376c7cf0dd941a638c90678fd21de2832c6150c651cee25f83cc8dbf1b7c39d506389820be4830c6610d09417e3eb875ea0bb15ac0dc47978fd21e5a828d0510f2d1b6e36d877ea0b71f7438d479f8f2e1fa43ec479b8f6a1e7a36cc6d90f3541663cf87b50e8541560a99054a0af132c1e95007899a401a82ac4cf20a91a76331869ca0ab0bfc0b347e78fce17e2829c7350fa61f7a828c7e90e61413e0ea8220a09b156c2bb45818a1619522bfc57f0a161602825c5170a3a1782824c50b0a1a17823f3c7e70fd21f0a3e3c6db0f8d40ce1779032a08f40443ec5045853e0b441145043832a065c16e504183aa080281fc66105fa16ec3435023860a408a381c7dd0e0540f6815832ca0770b9c1718b5ea07303bc0ba47338fba1cca81bc33b067a129281ac40f089540ce25d859b0ce540c6119902ca05f0b9c1728a86a05b075417a82dca057404c3aa502985ee041c7fe502785ea0802812c21305720a1a811c22d050d17a60aa812502e9179e2a1834c81ab179c28a85e881a7034c00980d4a0431d4c196501f8fe64076196875b8dbe1d6a397c6df0e5d406e80b8692a0331f243f750178fde1cae3e4872aa02b30cc1518bfe8e4b1fa439240e981d2007a0bbc15502ed1f162fc86730f8a404e3ee87da8e1b1fa4386470f8fe21ed438750118fd21f9a807c0850401403623b83eca0170bd40fe50098fce1fa43a9500782a602bc802c2fb02cd1b7636e8708a007147428682ff099e3ff40b28687020e18e20b2c15302120592800c51d0a2a3ffe0aa8175024e049432c4ffd82a605922fdc5cf0bf5) (q (ReplayFast.packedGroup 6 0x5da0c5c4bf0795046e0169022823314e41a540f9892a140a073c55b0af9001e73c81491cbe001c0a08ef71df20f747618ef302da2bf40b8831b18620a9c627402f846a03ca003c00702823be408d81450292397c78991351d9a01340b686e90aaa01542af818b037243c413a8b1107ba3c447508f1901ce00bc1288423023203e437b86fa8aab05240a28e5f0dd23b3489a816d1e2600c4367806b0da21554766913502da2c440b991470926122421f84708da343c428c851b0ab2156c78b829b162205cc8a384930da11ba6784836d1e0d1b46588817105920afc0798269003e025466283fd180a0a9461b46cfa10244d22aac3dd1ded06ee30185768237050477c811b1cea06ec8518e7f028a052487a91151ce639ec742826f1cee094413c913b0fae15520ddc0570f921f3c7408e770292071473d411b828a046a0c5c0550abe06ea08dce5f000e00c40a08ef9029243d40c58539069a431c235811a8aab2f9c14d855b2211046e29c86cf222a00c41a5833702da046c0358095014a15f428d8559003e3c5c07982c902e22bbc50d81811619046e0b6804d1d9605c40b984f30636195c3688f091d3a3c3c7748f0d01ce155408d46cf84de3b2474c83dd180d062e0a490f504de397c77c90a7031601ac02a8eeb06e60f7489c8ea2831743d40a08ef91cbe052413790a7031605b43678171063e0c6c0d987d48da327f41fb83dd139e09f478d46cf95c20dcc7508f1904a22b9a283c23901e502fe4eb8181130d02360798239046a0ab2015c7d51de5001e0a08ef9000e0514377802b1caa39f473983ad02ba03844f1898500ef13340b1402b8282001c0a28ef90dde397c72b802b1cba0f7405f402b9df2050400381450dde397c015832f1cae013403b802d075a02fc1ee8ea1228a039c04686e90dda1b3c3b08507068502fe48189e5120e01bc0358ec502da2bf2015ce57009a396c74f8f1100ee039c015816d06620f7405f86f312021b4272bce571d923b1c8a08077005a0eb41ee804f011a1ba437690b30ec21412377c6ef20f644f489a46ef9cbe3b3402686ef06da0f7472d8e9f00ee00ac0ae816d017e1bcc37a86eb0e2e02341fe81848ddf01347888e5d228a00b41d6807702da023437486ef0de21c5c05f83f703093b36764836d1d8d1e263c487609d8b05cc2498f149d333a6476282511d9945068a08e56a28f13b40b951459cba450e0ae8ea0a283057474c4007800e03844f44f1787be0f7478b513f887a179a72fc05706c5001e01a80070a720d3472f8e55028a052487a8e73223209bc73d8e8502ba094452e513d80ae1f2272fcef91cbe01ac02b9081a1023bda89dc559221142061ee89fc9e2b05c40b982c90596125407990809d9726641fb899a82f313cc0bc400782823be472f805700aa001c8514e5f806a038403a4ae19e2a3c7c75183dd04a22b8237ec3a10105062e76583731d91001e0a490a7028a3bac1988373009e3b2c72f8eed1d4609e4073816d00ee00ac0c581190dfa001a822c319208944e678f825113853bae78a90a7038a3baa89bc16d1d8914161a1850506b944d673f836d1cf93c4e7898f1506f23c4287bc54f06b9429e78583731e11428e74083731cfd42767fe80b6a0f73a041bc8e7ca06714d42bb5023875a42aa789c37306da3c4a801c53f06953a0e048801e8feb412c32947e989da05da3eec4c302c51f5e1ee83db1d051f5677d81c51dcd1f4e2b281b68f9f15ac1b347c98aba0d9a3e2c65d0f8906ee0aa81ba8f83064c83d47bb8cce400a3dac33721ed0d7e198835e8f67197484e47ad8cc2429a3d5c3f3214519d632e867482bf05340af47a98546408a0b7c14f02dd1a3e32f868e8d2b197c34a46918cbe1a42346c65f0d191d7632e90328ce3197433846738cba19ca349c65f0d251c463ae87108e171d74385474b8f6a1d2a3c0c7b50f651dd63da87808ea31ed43ba46e78ea21b9a36bc7ad0dad1dce3e487728e6b1f4c39a47498fba1d2236ac7dd0da91dbe3ee876e8f431fa43d0473d8fd21cf23d3c7c10fe91c5e3e087168f131f3c3c447158f9e1c52375c7d70dd51b3e3ea86ce8a131eec28444878f56121a3d2c7a5090d1e8e3d384868f431e84243474b8f52121a3a4c7a3090d0af63a482bc8e8f1d2c15e46d58e8e0af2003c6d5000d1b3e36780068daf1b5c003511982a64462899c56306c109ce19c8272a1c7064487150d18cca4342228c33d08a11a1633086848da70cdc3695091866e4242802c153200903ce0ab80f28c43199431041dd832a077234dc6630d351a7e331869e8d43198c35041b7832606da0dac19303690e9619d83a482c3054c0b0416382a6058a0b4c15302d106a60c881a8834f06440d341a38322068a0d2c191034906ce0c981b286930cdc1a4434f866e0d3a2c8c6670b211a0e33086828d031984340467f8cc219fa1b3c33906cd08fe0cb823e883f0cf420f41a1832206820b9c15502e505e60aa817882e305540b846878cc21a1a1a5c33706950d1e19b834688bb159c22e508f80be423a84fc31d213d428633190a0a10f0cdc843503f899640fa898c15d1315081608e801e83ff07fc1618204a25f015c896c56320fd44461c4829d8672115414e50318a7e44423a6c31920611c2638482bd0f6a1d32895c3a107a10a3614682dc8fa30574046411b8c26) (ReplayFast.packedGroup 6 0x44942358bff16ba32bc65d8cb7195a166c259840f0c4a19cc3ef87e10f221c7c21480f5049a48040b150eb8e9619ca7c0c64f23e539ee2e38f809213242472dc467195d242657f89e921d6463c484846b195924269068bff09ce0c240a7840f1cb618f431f8c331212328405290551e2a1f7465d82c1057e1aac25991b705321f6408a813b0e1a05bc05c80dc921324244868b5d241a2ffc2619109197641549018091013a03ec09f801f0536016c0d082a91cf5442625884e70cbe053c35591b70fb248543d04e5ba41a2ffc261910919760bfc82a9203014a03d465084b1081e197c90b86910d4a1a0c65486230732396a90bc7eb0e9248561cc8ca8a2131aac2599109236d44de29d81a88fcf16743f34e7b833644dc73d52138b3a48461fa87e6a41f0c8435050eb95fe43ac8c9920d898640a2905c7ed0d2148160839202a1d72bfc90290eaa413029482a520598a605ec9025207898213ac35f8502a40b13040a38a8524070bfc7fe51fd817646362e88212a1d7314c150918f21d647f48c68cbb231e2d742618aff06122ffc65b89e90336449465e86ab065a1d5482d873324021f7407a810904b618946565201810a02940f8859f194146368c68afea3fb463c57f8309054232ec5ae90eb08d647f28ffcb5d23fb1ad42cd832d0eaa404c33984b3195947ee0528162836b15a40da51f98c4a09624f2c3fb13c91c3e27383170c7e1c3a8fbc05b036547d60e9859d011607b28e0d1c10fbd47ce0968298a3e30c5c2738692a3df041c0b051ed8a8206928f5c0bb218f084c86383eca3d30bbc89386250e161f9433a4ecb8a7a3b2c2e051e7896e19ca8f2c1d31d91478e30d841e8e1f045c34a870f02dd475604291d4a3c31d1438c81e8a3930ba411682a5033609548e481f0a3bf15040d151dd835a08328edc24902bd476625f9124a3af0ee423e84fca3ab03d40b051d38a8a150434351d183a607b233ac59f096e19d28e7c2ff20c1473625b87b2a3970bfc0b251c98e6a1c728a7c625229d471e19682b304b1471607a8426a3870e641dc47e78d5e0c2c2e584e30fcd47063c88428a1a706bc86951bf8b5e169429451bd80de03928ddc30b0d2146e615490b6a313138c8c451b785da1894338518fa31e2bfa8dac2fb0146058407d810500d643348c1518b85fa462a8d6c09f235946ce154832ca3631f4c14d51af8b9a1a4a8d6c093003d46ae24a83d0a3530ea421251a7879a469629f834c8e971d2c3f151a3a07a19c28d0c32d205619ca853d0a70765467e05380e4a33b0e641d94e7f898640147fe8037012e39fa8a7c2ed229e19c28c5c4c12315466e2b281b4a333130c7fe51978bb60c84110919580b608928c7d18f13d1461e17d9186a31f463c62982fb2319464e8c68c52a31f46148c78c52882f105c0795191837e3ca28c7d187231b05ec542518b8d8645c28c4c5cb0d25461e261907aa30b32cc0bf8c52a307028c0b0820103f604142a081a6a303028c82a517f814605828abc4bb22ad45f603580d6a2f70e641f65179821e09b28bbc05b003d45d62e687e6a047143c811517380a2035a8b8c5b320c145be3f1916d8f0213f28b5c5b522d3029c10047e78fce1a4a8b3c4ed0bd1459687381e8a2c708b40d6874722c31cac107513f8cbe18fc116913ea22b0c7c88a515f8ace0d828aec77f07cd456e2718399229945668548638a2af08b48aac2ed0c4a03dc12c87390e6a1b743ef815f0cea02142c98200a2a7174434951518c7e345a8a7d05304b14536349877f07d9452e3cb876ca2931d443f851458e961fc28a0c791084944fe86b8694a27b174489dc3531fad44e627183530c7e103c22351358c7e1a42896c22d0e89449e17484b10116447607b815ea22b03243f45109a08e1a42863c72f0f0542ae3cd87f0a14f1d443f150a38a8a068a840c3a5094941ee0518166a04714742de4f19807a068278bc53b03453c5626181669e2301841b14f0f8a763c3601981a487170e2c89e40e980b203a2481c05b12053c1e02c912702713bae109872b0e8d3b3602e912c8fa7016c3e94ecb8a3a18e2764c7450e3207b2763c51722393b1601c81a488a7151c22946198c3208fa002c16d00093a8e3cc84469d4300ec1a44e9f83ba0b7274ec58f03b93a6628e850d0c71114e020834c889f114c22784a49d0b00fc89f4e8187721dcc3d14e7f81f6007a1cfc39f0b2139f611982989cf315741394e778aba0e1c2be4e758ad606da739c5530096008c1ed835d0ecb1d940344e5b8852395e3c887a49cab15140d34c3184660c6414c46f985ea4102378c0a7079d013609080f2800b013437886f9000906ee2ac81ba97cf151c0d34afd85960802570d0d70d1d286e2a381a4939f00cc0d0436580ae0d921eac10705ee13347fe43cf879e12341ea49078b6a182a481c21d0aca41da3e9c21d0fa5162e20e861d01e5001e0038e7883e70b7403dc1f30b1601ea282c02d075a14123c2c71f0e8d141620387870f0a417c85985048fab17cc77f47178ad206da37ac7170de910f621e834e800f001c3ea8ef907ba01cc4fe49018a2a16f2002c005017901ee03d81dc8feb15843fa47d78ab214d42ff85788fab001c1c48ef68df70eac85546f78802282a379c52b21751bbe18e82dc8dd3130433f46d18586059a367c56320dd1556191842389e6))) (q (q (ReplayFast.packedGroup 6 0x127e16b82cd220e46548364189859a12643eb86a11b52366c8478d670312157c0c9853505a6127c6d29105108e15443458d8908be36843108331088a184c299864112b2160c29448479b4a423c2af85350af243c42ff8d9b0d160e1c6cd8da51ace126424f8d8908be36fc2228cf0908735ec6b681bf1a6d202e421880b108d210e69d88431a81211e6d781cd1ae1202e0e7880a9087072c0e78d34901735040e48d748a0b14146eb44a382923604251806b02920b4c166814100aa0a5c0288d671a9e05540b68995054e264a2bdc54103f20692251c11b006223fc85888a902ae1264248815902aa210c00f819310160e4c03a857b1b9e18142ff8503210621ac6c484a311ba0f946ee484382a6055419c892900e60ca46c4884306a6237a41ec86f02f620f2421c15310e6210c23387658eca05ec0bf88468ecb1d9441b4843908605ec472487382aa21e4233887290f3054c0aa886590ca20ac0c088789b9f036408d48a983f222a2282c5051b9d23fe0ab815911fd202e4058d90a47715842f2523986e20d72890c4350c71444e0a4826ca20b157c031838720fd42b6237846706c11e263c48342a03305f45764e7580b6035a6acca0913f3284c35889dc922327e44888d589ba712ec17986729b7f36341ed8d889ab30b5c166811b00b60884028815501a70394069492f9b220ddc6c448dd87be0f746e9486b90d623740bf892e9aaf018c73a4d558e3e1d5a251c4a30932124424f8d571ab20f6c6aa49f992220b5c166811b044a36fc02a805f00c6441c06f8499093e117c6a78d8d1b36359c6c48da507be11144fc4dbf85ae244416682250292037c6a78d8d1b3635ec1ef820b136d24466df80e10c021264248850302aa054c488901912fa05fc4c45019830205ec4cd491182aa054c4884dbf8bfe046c02d80511a6e36d66bd81c71b21361606385e49abf05ec4c5492982a605543fc87fd02f6201a488c98313b523fe2888513003d23ae1b983791b69237e41e886f02f6237a454c033247121d6039857c80070eb4001476582fa23aa375c6050af114161b68dbe880f0e4c2be408f907221a40bd88da80070db401684070a0a1e1c00186eb011d1d7e29a85ff2159008e01180688ddb21440be8880875f14742e2435f8b0e432208dc3af1b221bb408d8d8906be34dc0198d6d039621d21afc021039e0ddc0e3804b1b0235ec8368da50286359c3b2835e82371bb401083af1b2235243af811b1a6d1d7e37683af1b2200cc1c48d6d038240646bd411b82ae05640e681cf1ada36046ad80491b0a0df46c6875f023521d60a48d80906306740fd4049809601240238d891af641746b346ed875e36440ab81590dda007c0c88193101735b40e08d7a8ddb36346a484a309220cdc6c283cd075a248a1d7cd490946055c24881590dda0ebc00f8337067236146c48d8d079a0eb41b688ff0726039440543af858a0b5c0c881fb0a42064c37683af0a6a35242518499059a12446c688311b0a0f341d685c10c0a17fc6cd82210d4222a449485d1122120c60c88d6d058a054c16990fd071a357c1a684351b4209c4129815d10612116422887502f6239a858c15702b2444a73bc20b1af51bb673b8d370dda36146a483af05ae0b346c690b1075a0dec91d83871b12012c88285590abe44846cd8d7b0442353c1ed820b176d441629a91050fae366a882c3db220a141291dce771a6e1bb46c283af1b1a0dec6a483ad216214d44f180df0afa448616b82cd02b205542ac855f0442035a73bc3af0dda0e4c6c2853502aa363473b8d8906da0ca23e8c5150b891bb61d78535008200d46b686ed1a6d1d8660d86ab18391bb60df87611af50ebe1d786ed1b0a010401a8d6d1a6e07340df8d911af614e43b0c38d22411bb66a48d95075e14c41d8923d03ca35b401e8d5f006634dc01086ed06d60df41b8923b1b211bb61a187610ec61bb4373806900061f4291ec49109460cfc1e98d491b2a0ec416282d704022d9291dd0831b11224e2af81b688ab115414c43af858a0b5c10084a3092236546a4923b07a235b40f28893075e363291dc2c505ae080491cc15702b206940c88511003d224e0ab81591126225c00f47ad898e0be43d652378b4616b429452358cce16342525233a0aa00dc78e5231826204d400f522f83b60892916c33706760f2a915c4ab238548a62d585a10a51489e314862f0a5104de18d84f1026e05d2912c5170a1618e2911c31b024a05c2910c4f1024e05ca90fc3e90db61e7290ec4f1024e05d290dc3150ba2406a90cc31b026605c20f8c5431d0a0d34055816883d707c415881ea9307260c0be8994a42f0c8c3654e3f9f5e38fc1b88fc29c9f0dec1bc8e4e9f7f3edc718837f1f7d43ae32e86b521d5480e2c483a4a30b0bfc341432995fe0ca48c251cf899e473a78ec4cf24053bbe17191d09bff37fc78e81c71ddd414e829825aa42b15140d45205899e48121d4c4810752109a900c6230851313e277869e844f0fcc6274223844e0b2c11151ff821244628f7c2f723dd1ece255916f0f6547ce2d883ca86530ca4629474b87321d2a8c9c40f0f41463e854841ea2131b04484c5db241d0ca64f48aff232624241948cbca0771a9485b4329a31e2bfc484832909860c24903912508d632ec81d91ff196d0ca62618467241a0cac1948cbd240e) (ReplayFast.packedGroup 6 0x46226b8c5dd1ae14ace17181ec816b004c00480b49f43195c7d040b1803a004405852b185f218c42638686a55f0bdc76252ad834a00cc1344ec5820e3b148f74cd38b3e334a37ec1db01321bf2955c53b0a6e09ba114c1d104514aa647283cea54f1aac5c152a58a3a145432c52a3832a064c11050e7a1ce19ba0d2c269251e06920f7d0e703dd1a5631f8694826714542df412f826604bc00f52a1a53a017c10f4daf8cca36ba94fc037007209ba94ec225043e4a6e2b281b8a53335ec6465297864644d294ac00901a13a7603f8e9ca5274a4c6934685899e054c8e7924b0b0e42822d3c4cb0d0a169c92552939a521aac64645818c2a1604319529188361292762d28f1d8a09a2947c2690a8a09b2946c4cb0b621a1a140c3150e4a0a02945c4dd20ce1e5c944c3ed0902112a943d28319194a1618a85cd0425498632c8d749c0f072c7944e05a4c20a626fbce051bee072c703439f8ba60e7a636c4e318d94a0e2d18d28a4fb13cc81b52678ab2499a8c8d27d1df6464470a527da4fa071c0e68ee6a29b138c8a6528180a2015410f50d38252434a925c6610ed642842798561249549fe70d8f2f037e3c1293ecdf90382380a93dc5190a3e178293cc2f50c5e16e43405277892a025c04152758b9631b2719c36f1c6549ce11982969b1b17447fd405380a63632938c17500b205da937c2f5022202a40b0526d8fb249ae8088872a1b7436c0b852699a72360c0e78d92a4cf156c351420984ee0822932c2d103f5498e3198270a4c315a402d81b6a4bf156c32a525d883e1292570c5d119e509ee2e78cf684130c3413d820915c144162799104a4b7089410f856524b301540dc464d86421932924c4df1329375e18f85db2492375a92bc13502e50a1610682b9050935ee6bd8d26a10713cc1919082a04b13cc850876b02ea05dc2e4863d022a02e4812525585ce19c2929c64f0d45494617282e31461168e3578d20873f168c1cf4d3785ea34dc134464d8bbe1774326524f8b2607b2926c5b503fd492e81b9094a4930c842ef8221248f15a46ba52458b621a12921c5c90c7a35d28a9c4e322a549060a18174a47f0e6491ec3530af548e60cb8ddca457176c850521f8362413a8d5c4892355479e33381d905b946de3a883b685030a041074205824608128dac05100e9108e19180b9084546be08e8416a32b404c339518582ae08d48165035819a40d28bbc71f0e0d45d61538c42a26b05dc03c8da0a22f13cc2f4510789a21292882c2dd02ee01fc6d050e38c6609b2862c1010222007a858c40f090d42be183830915b1423e1d08da0a1071f0402d8422a0f706b4791506d835a0a9c79150358196007a7c0c0fd003d39fe11b86209cef09ac136803d03491d5e3e387569ce7166c5b14ddd846a007a326c2f5205a410c11b85288c8f19343234dd78442372c1124dbf9ffa36fc0b34dcf86120c145744db5860e36d26e5c05b037136fe01b80b49b77059c7fe803721b136d61828b949b5f08dc16e4da98a1e142c32c4da580be1f026d0c17502ee01640684d9b80760d3a6c8c61b0a51363602881789b1301540d941dd80fe07726c0c19d03fd097612e82dc9af71ad46904d7589e60c8c3514d718bbe14a2323c6470a51359e24986a29a9f17248504d498e3e3bba6a0c49b079534ee2cc91e69a6f0b441014d358b363df262fc3b90bb31d4439045d58baa17642944a1b862a45d223bc68f23690ea623b83a883e3150c0f84995862a46ba282c4d5206906260c485049327012c91c4959863a3e02497c3f3245524a61ba8e7290f3139c43c4873862221ca488c4b3236d19d6178867491d70bec83d47cd86721f322a8d03d215d07e62a081f884c309842a8443d8a8610f2472c0411435237e26791848f9f018c3e748dd8082438a454c167246602d243cc3170d2121ce26f913483e30d1c26681f090d70bec73f468f814647ba23fc0a523fd0a0680886930d1e11fc1408744908f0b2c15f81fc8faf0bdc0b2476b89e60c8c34f4487873212c424346eb824a0c6c14b468b82ee0ca2320c221044a01e48bb4433807e10cc8d24619899a059a2c1c5bb0d090f1619085db0d3905e6191817883f300e40fc81a885170efc1e284a485130a2c15982888af71374207921f08911546075861883ef15040fb81a4887b00fc21e40d382ae056406944a38a7a4312024d05f0091126602c80d6859b05ec62f418991d6372c1b78dba81bf126416686bf0d41034e0c88039003d012629783428047365406980491b6a037c299811b00c6034c0248db501be14cc08d805b1b12353c01183dd1b19037e6c881cd1ad901262518d368047034c06f892f1b12364402481cd0a9e35b41ae85330ed63524373802281bf36440e78d8081a71f5c6cd84a3031214cc69b80d3023615ec0318d8900b6353c1f281890a66046c2518d3701a615ec02d80df13f9034e0698535031214cc488911681a715440698da48aa3128c0c485330236018402c87d71b36353c6c4811b00b20b3402f82d7043e0f9473b80db136d034e0c485330236128c16b82cd02aa15442ae855f0ab2019411080d28af735ec0e18d808aa314d424c82cd0af21f5c2be86050d42366c1c38da90d1636fc67e4533807215ea0c4c4a31a6e128c42181891ad9127e29a86ea8313157c29a81c91b021f5c24f86eb0311)) (q (ReplayFast.packedGroup 6 0x497e332866324bd357e21c863293b7119c72f499b9abe27724c4c97d1336276c0bd89889b9b115c7884dbd9b7a0dcc1bc8db89b7b37341b78dbc9ba3142c3294d438cce19940c883370a8e14a23c4cdd11b820dc46a14531875614c43c4840a941b1ac48dd49efa73228342cf89eea73316742cd89f28c9b198c326539782ea0ca2960c26525814e5617a902d23ce1792760c24d049e3b029c9c0a5079d4e460de8f2e9f2b3be47ca8eab84a63aaa9c7d1150bc94e364f383fd13dd278e20189e28aa30b842cd8550a2f308cc1559178a7170c7c279855502ea047481a5389895e262a9c3c5b10d7a19fa9c2c2a306594c760cd8ef88c5b15741b045b78b6e18b434350d78cbe074c86b8994a383244431291c082df0c5c0b752e58342068c004850b03711a1617f86848b471ac42d1430f861e4c72970c4d925c146be07f91aea2a70c548a9423d847a4b9216bc2d70046164c1628200a2ab12cc8aa5163861a458a320d2a30c8143ae17390eaa27f0c4489f518385f6460a9c1c31117214e0622b9370a6ff0c2c183830517314df61358e8504d14dee1788670a6f309b4419c2bf053120a641488329c3f067470f519585ce4652026c0fd00994dde70981bf1e4d4dd60c08af8a6c314e49b041c39c1e3c940e18f3e9637136426d84d516354dce2a1834ea6e301841b3536f8ad614a26cdc3c91b354db63aa832ca6d7142c1b3536985f21a1a9b3c2c9057e09aa9aec19126b94d96267868684bb464412e8d931a724d8e0e38d7c9cdb3ae40ae8e6ca56316cc95850c5a18a3ff29b0c03b06994d7e19e85230a32195422f535d832a07f29adc4ab0952316a9acc453079d4a7e94f90d8809b106c0265357895612a44f65355883a438a9a9d087068e1b4c2a1826e9153133c82a807911514d4670981c31e4d4ce699c89e8a69f14e41a6534d895a12a463e534b8c7e32129a4c2e505c628ca9a3c87318494d1625784ab09522a2a48cc4ab095224629a1c2f9244e1a1a9a0c2f7022200ec0b0533f89960f2a99ec23526790ebe28783aea67b0b5411b925ca67713341e5533987fa27c299bd2a51b52171299ac0a1003d4cce2a08f0c809b08d402647d18a161f42998c17d265f05fc53f532595f239de0c08a1e952b12b425784ab152918ae3158e76a033274c0c089849f0335d4191845d02e93cce17a826c906721840be8832905305fc0c088289e5300dc7c04f0b816e039250cca19203229ca50cc17f03022862776c53f068d366e29f8d9a9dd34c9457c4e1f8216010a6fec2e505c60b9c51a4dfb80ae00cc03a4263806646d212ec26304b91bbe33182330ddd37de6fe8e1f1bf607040e68df69c3f37f40e781c51bed37ee6fd81c71dd137f66fe8e1f037a07246fb4e1f9e6606fc70f4dfd9e163bb40e18dfc9c074cbc7918f29039e380a997d32f1c2a0714706532f838e070c7a2532d846a03f407952738a76039a4c1c05900b649ca4bec983030205fc4be48a185c60b9c450532b87fa1eca6eed0431bba0b72994c05701c54c9e28b850b0c6518660528618a64b0a9c575485d90d221748e68884999712b425584a919954a3e24580f2a1c74a3c871532389aa111a990c5230a32196298fc4c911d54c76270811702dd4c6e29185110c71169e19185a68e37474438d8994a6330c2c1848b22a62f074c107531591ca477c989c63b079d4c4626386270d05411e4ca90471a754c3e8238672a61b08b466b4f198c763c640b0530b82ca18e2984c8dd035215041e5530781da0b72982c32302a6198c17f90430d094c0e0548295820a0582076c29501d94a560059294a60313bc3504d91a06e36442524ea9849e093475450a3a146477c33f45a782aa198c82185a681db03b497fc61d047d447617584b522394bf60d98d8900be052a97dc0b924454bbe266810525dd4be680f8872a5ef0b9c1518911205740ac85b4211a02e0842383c11721a909160a68707048a057a97ac2a919191a560e38f2e8cdf0c4434a41e185d2078412782430cdd4bce042905484b30b8412c52f1807a07ea977c0ab02c54bb61738672a11f12548474e73861e0c5c6224cd783a60ba436a424ba0b61b5412581e899a7334c66b8b810b3a348a669ccd30b3239ca669ccd316f9160e17e8582a5d70bf416e52e98a8216f2925c3230cc60554821924b20c14b9e1a28042a49716a4925512d861a44b2972c41d0c414b8e90e8656a56f4adc62152e189be138c674469589be1a5296ac2ed1a752b8657092d517b52b865708bd525bf172c5df4ae18b9a2b82059c0310165178e28585e2a5bb08e414c52db8b6219fa96cc30506163112929c31d24a54b5e2ae8528a5ab09ec69242158c4608523c2c40f084d091612682450f0a079a383c2e90e0d092612481e6a5a70b7474ec21b1d391c1e38087070e8a1c7c15cc2b90486079a968d0a10ed6400491d50d5862218fc86a88728cdf1d3c3f2866e9c0b488c0928e050dd54b3e2a082b4a59b06bc10f41a783aa41040fe80390a76069a965c11f082d0ad601981a6842b066412b4211842a0ad410852c98a7607fa8fcc0f723f1453e25d80f7229d4b1e188918897cf01045f352c58a6e18d2152c2a517d20aa461442a5854a0a9c5fa52c3840207f4960c0391ca94afe01c803704d14af635e922aa577310c95ccd29256f18fc68952b58616) (ReplayFast.packedGroup 6 0x237a9cfc2fb273d32e628f851924f6225c432895f273a179405782fb0a2232e42de939fa082028c8f9539da4f6225c432936f273713cc9604897903a238c44b82da91c749ec28f851911c5225e40e896b24f6147c28c85e5222a198c90385190a220ce419b846f112e15dc19481890a96393a44bc89712e54e660c08806a71b13041474e4f86720cdc7db8fcd06de3f9269ece4f1f7d1e2669e8788a6df1a6465c86cc815f0cec19b84cd015e0f328f9d1f3100d4d8e26585be8ffb1fe40be87fca6bf23cc35c896a91c7179440bc0c90aa9203e293881707f6203a45ec4ab09b605fc27e87b311c61ec444890130d1e244445e48db91b605fc43452e9910a05fc47b52e390f605f442449e3a71a10044f1525586720cdc92a8e3f06de389e1bb8e26a4ab0ce419b8fa30b0a3f0a3bcc33b066e17fc99d468586a60f9a309c6b724a9149e479852725ae184c35e86850ef145c681481652635184e47992d70c263cdc0a984cd22e247ce0bf87fc8c27248c3098db98ef223ca309d1f311e64b5c0a9917112720fcc1cc861292670c846dc477982fe2202309c3230912135c499855502ea02e42f486130b920fb43bc84fca5af23cc969c18110a14b063b586558bd2195293ec07301c549a60aa9170a4c30d4c1a08fa2a3f716c48e751f3895a12ac49351c38a22148c31a87d70c65468e28f851909e60c8c2aa85e902ea03242f28612a2f30ce42788127026e4d7a8b8c66324f9444e17e85b30d01433e17e9170a193066c779489f8996227a849c23f25a53cde19d8337099a02941e64dc1a3023702719c3f52385370690485c09b73176c112416985fe05a26d6c4c9087d35fe0d68f368cab146429186590caa35ae191921c9ab701cc1ca4d51899a47ea6a6c2831f1d350e17c826c9a7f0b9c8d14cc385da40f44884cb98cc2054c267903699570fcc3d94bb5a0262442499c6b712e524a684984fc923f1c2c243491592f21aac4b9489f86760cdc8f948978d6a23ca3b1c4c10cc20cec19e876290cb054c261828e8ec705543b147bd8d4e25e23dcc7b9123e167c44f47b98b32166c44b47699eb63bdc0f28e608ecf0b2c0fd476586563cfa3b1c4ed09491bee18f921c8dcf12247fe418f86720cdc0c746138a32148c09392608bc70c7c0bb45c5897e48b22c2c37d1c65063e7c88f8b06de3e6a0c6c18d031e1b522b9c4bb214e374a2a6c31f02e9152e28084ff206d151e2a38915080224d22a3c3f307f6247a297c92307e624e2147c66309d640da146c28f0519145628585150b8114ae3189178893b0bc42cd84ad0ce511568b392e287bb3d8c0e58f4285b71d9443240478b0e178c2de402d9a4215c465940039b1e000c5f382c705aa00b46d680030a8e42fc016c02d008e4dbc6c54047805a362c0c880030a8e4b5c2b78046805b000c2a38667066e199416d90c9005a365c6cf853307b603944fe42db805a000c6a182db1a72365c6c985330ab2352c4948d9e85b715bc0018047808e2f9a016c02d1a72000c472859305b20b1c100845505b60b3c24b838f0d150b6e0018be700820cdc16a849d0322014406c8079219e356c1028f2901e5011e16c82db059e0974934402d8006350c0238565005a0e342974047800600b41c685930c16239416c82c704020e040338d430a962f9c22a82db059e362c6cf8d930662012c1ed85850be214b41ae893324d209743b392c10ad2184c3dc402d800612842c9908711ca123c1e880a708aa27a2001c1910006171496b852b00c615ac1ee8bb5005a363c22a854d1b8200a41d583430ec61b9c83784571ad6011c034454d8322000c2e292d70a56446c1ee8bb5005a019c6c784550bea361c37d905f0f7a49a41498da70a9a15ca2e2c02d00062ed4297d3631b250f760018bb5005a06446c98d97038e15049cd402d805a000e0018d8a805b34e422a8497059e0e240a093968007363c6c38d3f0cce19940c88003005a14ec2ac852907ba365c1d5892287bb199c33085ff0b7900b66c9802d00060f7433382d9059e198c2f080d50aca087a016cd93000617b46c384550a9e14bc1ee802d1aa10f763e981c59afa071c0e28d390292360a016c76907b9000e6cf8d3f1b0e0f6c0018cc31b2e199c33092e8800734fc6c38cab0bda32e43078d870a66000c1d68d4a8007361c1ed85331a7e199c33085410b8a077c001852f08aa00b41a1905f1afd000e0018d4c805b14cc0168d4a9aff0f6c22a86610cc61e1c20284f70d8d32e669f8d870c1632ae1ed86670cca064429d8cab0a760f6c3338661197216f46cb8cc3875617c46614cb988aa15d46544cab927214a21eec04f07ba43da1f0c3e10f41329e65385cf0ba232e2653ccab0b9a329a22acd7f08aa362c69c83751b1d34fe250848f079a14cc1e54d3d9b7234fc1b78d3c9b5b043c0a490f504d935fe16382d5222611546c78d8706da362a22ac36b27324e7469c936f059e0b549cf8141029211546d681c51afd4e7e9ce8d39058e0b54889cbe721ea444a9ced36f27320dac0e3939d21f235fa9cec1910a8e4e6e96b8d7ca7334dbc1bc8d8ea2270514889536f9b262ed60c8853b1769115688d84550f9d1bee01486faa5af199c332833926dd368e1cc84dd1cad184e6d386131b45405680a8c52976b199c332833925ad2ec65da85cb176136e61bb837d1b71)))) (q (q (q (ReplayFast.packedGroup 6 0xb3454740b19462167455d40af855630c200ec2e12365005e18d8125055639f2008c5190a4600440a982c5002e119c43284c3241a4c6c329801d22ce13b43b180b1206e152c6f3401d80220b144a4801708de0ca4233801106720cdc40e89531e6e248c2f192611271005e4af8db9027624e400b865522f2207428f88f312f228348a980b1107e22ca00bc655103a147c00882c51e6e24643f887810a5e13f2008c81d11e6217400b85bf003a00440c783e510a1007628c85110aee195406f801d015e0ca2008c5bf002e23cc4bc86ed08ce146429186530022459c88a876301621b147fd818903f224d22dfc85911e5005e47980170d4a04ec4af801d10a224541f2c17b0ec6220200ec46700221ee200bc85d11e6004400b801d25ae257c42986550d8213ac8ec85bf107a483c1f280d71d2d214e96b895f08ce25e44a992d712be119c28c85230ca6004442e88f3067221440bd8939110224348b3911506a602c442988b290bb23cc2378859a5a6257a429c5d11fad21268e28f1c907f032491148398f221dc21f0c4df0cbe103c25484fd0f5e40443cb86910d1a111c15b83e08f7313ac3dc48378d96160a417c0c9063e41c21f2c01106723f341f28fec81bf004406f938c9057100c4948994904f13c42e047bd89d61a6a057c339066e140405786c4827704ec9af47b98d421a6c18e93208f13123c24b85028ef313644ca45278d524732015c02b0a4e06f47034655802235d427986548b8b0c5486b454b92e6231c312894887bb0f7477c451f89b21ee219dc1e51ec90a3610c828c851f0dcc1bf8e2483f3004419c8ff11ff60f6c7ed418f92d61ef44b941898b9a172c45740b191aa25e431f8952811f4ddc77c40118022257c058846b241a4c6c0c7808f11be25cc008895f08d602c4906931b031e023c46f8865105606220c7c01112be11bc486408f816200444af84c302a6023c19c83370c06152c1638789028a3ff20c4c1890022257c23580b1241a11bc98d83371246252446385e3068218947d941898022257c23580b1241a4c6c261808f06720cec19b85c50ef20f3430081f91c9e3c4c69e8149028a063c76088c6816300444af808f0b920cec19b8189097e171444f83cd0b2616d40588023051e147c413882f1056374c3ec901112f247c4440482f91ee05ec442482b9056245447e482b8d5623ca413c08f031200444af85c50b6a0cdc19d84bf079a02c42c98023051e147c44f85c9106e214c42c882b1bfa1aac18584e70d261fac8098673096611ac41f480786820d4c16dc3f11f450626479881d05b6201c28f801112be11bc19485190a220ce419b857d24aa06240a4833d0a9636f46ec4807903a0b6c28f801112be11bc2df451f8022257c28f8519222a17aa376c85102f6220216dc2db103916fe194883d07e220e40bd886885b716fc16d89230bc724e41f8890c8b7f0044237895e8a4f3c8c0e08f4485b7023c008895f0d82176c16d833d9e860cac7b642db89d6005c00e92c10292035c07142c5867a042478e91c28023004440e413b8a4e178a008c827100e0b6c04785270b92147c28c85eb002202e406488f306161ac446d817f22b621ba008c2db0a32147c04785270bd60384071813b104e201c26c8011003a16fc05b82c5028a3c722dfc0e101c604ec05186ec858b0b1442e413b802e004400e831f0b7e488c0b88489253a04ec16181d52139209e16d852e9043357c134480f9f6e3f341b88e46900f023c29389788ffb3e4c7c3836f1f191fe67b18f4d06de3d5a3dcc4d7127d0cf619b833d021236b22f1c8f30d6225e216dc08f0a4e147c28c833b066e0b6c1e5933b091220742f586ed0b8303242f145bf819205da2a3d30f23e10b6e16d808f0b6a164c44f85270b92151c79b885910a620bc26c86a9095a0bc433987d920221a4c18588368a8f023c44f8527058a023c44f85930b6a16fc41084ad0a8e19ca2dfc08f0a4e1f6480888270b921364349830b100d151e17382f111210b6e0c088f2858b25e43548972815f0624147408f858a49ec33180af09d6023c0aa854b2581023e90382db0b8a219423783290a8e0ffc0474547909223b40bd887a85b7147c28885930b7a12fc011828e815f0b1493d851f0a22257c05785470b7e203c6e082da8b7f49a433c939a8a8f257c19d8337267e151a057c6cd12be147c28887b90b8216fc05785bc8f7349ec4af82c50a32144419c83370f72238c97184030af2356c19447b992be4e6c3fe45c1858a0cec19b933b0a8d0b1693d866306760cdc44b85c10ff24e74162895f05b64d7c8f98153239e1ee481b84d310ba02941e9485da5d212b427e87b12026236c42e87b302fe22423dcd1cf25d247cc9af84cd0992236c45e8880858b14642888339066e13ac162846f0aee0ca428184bf0f723f147d8836f1fb90b16260938d058a41823fcc5c1112e49ec34c88a30a02257c9b782db0ff220dc8d193988ff306048d187f89147198c934903702a6365491687b90d7e0b6a2e0d27b112e147c28885bf114649a42e0833b066e249c4af896d079a0294376496da4f6225c28f85110b7e228c934892723e6257a493c59324f6008c9c648a38a3e14449b185c08f731ee44b688a30b3a249a44bd27b112e21949b7851f0a324e742f28cb909120bec057895f0a3e14449cf85bd22e2) (ReplayFast.packedGroup 6 0x6d434d4d8b8616407c8c44d87833a1952373c6e702e9128e33b84a29b0712d407b842888733c7421c895e9afb0bfc9b24d778a6e14d433f483d82e605c4244883c9ae7024c247851f259535c60ab848f05ad35be0ff8d6997ce0f3a6b2c0f70589162e23381450b16194a19dc33b1cc5235634791828b0b0de42c247798d5a1de22c8c6bd0b211fa646a87e8913f0c8444f4d618d5e4ad2295c2f90a5516de26585b6878714dc86e416f89ce05ba03ec3c300f90ad629d82b4893b1acc24e4d5f861a4092125c2e9049507860f281e0848b0bbc122420984160822140c65f0501357626f913e8ddb0bdc3764d5b85a64cf215cc2f323f10abe15782b89a9713cc7c04d3985fa492a65cc4ef0d1a1a7a310c23b0c41329e35e924480e31afc0384c9f85fa16ec8b44bad85fa2eb24b1c0a72499228633092ea91170c8416e482d914220b4902888a905b0b8c172882c90ab20a419188550302258a618c22d0e0d2ec62e78f7e9207064c4818f2f03823dda491c923123225d60c98191029246424b3c8ef12ce1ae44ad86af240e25d212cc2a3045a09625d6c5b326b925ce0c9819512e52a3e2898525241a4c2a506c2f9224122de1858307116d25ce190897293f71aa443949ef8ca60a7a4f3c52112df213443ec18112b51f6e360876a8a43119c426817b10fa25bc28d852522ce196429088188ebb074c2e787db0eb91486290851b0ed635d4360938e93cb173c86349b189da05d24b7c84d12de459c0bd887c929f40444a7496f92de234615388d092df25d44b789b1129f253c43988d0936326c44b7c6ab12dd26c63f9875b06162134172832c935b13ac88449a78d6225d2309c4ad0c2525e6265938692e7176c110490d8326065418f890c91170b84171888a92db1364349496b8cbe074c2e6828092bf1afc46f48b39166256a4a9cd750c061daa0b4c4cf02d125269c88f48928b17fc77f493f83363c02387c5d101761c3a49cc1d321711c263849126926b10bc887492789da140a491c191032600ac48cc51b0a2615e2422c96f108a230a48acf011e5606fc70b490d8192087a481c1911e0923f67798e0d037e3c8a422c625128920a6414884491ef454c479d009216d23b608a90d491c708b4151914e910f0c24185888691b7053c27283991d0123560a9866105fe410a463c6cb20c10a5e15f8296917b23bc459c6b712dd16462d088b30d42122424a906105861642459c2bf0596418424685908b7f16fc84648af8c962162451c3f522f5227e2ed86a28807100c4f289e68807100c1fb89fa912f27bc4d389ad0b3226c21afc22506be087a448c2252546178a434c013001221a2442c233055609b2440c65d09661d22240c3b50902109a43dc4ed0e9921be1a983ee90d70c7c064817090d313b410280c502e5219629b906490bb46a43d0468d8c96191416643d78cbe0f5c1ed87490fd61a3208dc1d5043e410408d81fa90b313bc34d485385f21a0a038c4eb09821a7c2c386a080db01c4036801e806f0dcc2028db121ed004603c8037002121460bb883d857e059a3f4c4c109da0bfc7fe8f1524661fa40ba80790021161e2b090610b0e0b3a410c05d06c520761e788dd1df11ee618b86a723111d8e20784d508911d3625f850284cf047c094818e83eb00e40fa826724291bbe32c86ef0ca5162601d8d9b069e03a62a1868680fb162403e83a480230044074471780224e2a376c01121891a2e00893428cab004491c464d80223772323c011262119060088f28825f0044097420580220812313c0111ae1178e00890348bab004432645bf8022191a2bbc0110c810d7e008835e8a970044435452f802246fa294c0110ba9148e00892308a3f00448394519802248a2288c011246d125e008922682270044089448f802246b223bc01108ed0b6600890cc85ab004431342cf80224252166c0110a51007e008801e858b103c14cc4b32381072e01a834883931c5c14c81b2838b1f64808915280ab01540e282910396360a02ac1c500aa000c6c18d6f039234e202acd93038a000c16382d500aa0b3413540559b2605043308dab0cc61b1c02a8539006a11ac1a640559b560b1402a855b0abe144202acdab038a146416782c7058a181424784a10796180c00182d903fa0b5428f829700aa224c11290f3092e2cda28fd25f24b2144630285108a3319943308241258a051400185191ae635dc1288d5c8a33359412782531ac1125e0018d6f1a9607946cb43378abe4962148c0031add071619b8d93038a0cdc28f8497059e364c6c782910d160dfc0a48d388523125c1678ecd1206146414893968a3f0cdc28f8d8f1b3e148c6c583db1951148e28f8497059e41749cb451fa1f214666c98d8f06e6362a1f2c15d14950cde0088dab07ca157c24f857f091e12843328667032614a429c83cb0c0643e46c78d9f1b160cdc6cb8d8707b60eac64f4511891e12841e582d5059e0a7c6be8d8f1b2e369c6c38d6907560a0c61a43e58292000c6be8d6f037e34e219ccca717622eb219bcd8706da363a166c0030cca0b1c33082d50a6e2084962415980220c640ea82330e9a46140ac82d7257e007c4c192cc858b198433186c483f33c4c77c41eb833607aa0c7c011012a4cd20c4c011013a3a0a08dc0110a820d7a069c01101a6046a09dccdf0d62318a06fca19160a)) (q (ReplayFast.packedGroup 6 0x1c5c75141f183e21b044b447f78bae1ef23abc1f1116e25a22fec1f112d115ce233865f074e0cbc19a833312a2137c2358947096215cc8b3887f029e05ec3d0884f0f1a48342128427118a03d43128f1d12e115ce4a3895109be1a2432f846f065e0cd419883330cae234c31f84470f321e3c3a48427029a371c07a884f1d421f7221cd03d23990a0672b842683e30a040f886af061215cc49b442388d6251a0f8c8d1084607c44b843eb8c8e1d5c2fe41f191a20fac3fb81f1087225da0f8c97705fe11bc197895f0d7e07c47db47f792ee0fac35288d1239e164c46f86230fee0cbc19a833309620ecc8a087708fef10e44a34423865e0ccc3fb43eb905a0a0621183eb0502481c42b830b0d5e15cc41d428188464154042887f0fd20c7c18d8323060617b41d3846f0502461c402897685030cbc140890f117222941ff859d05c647448db872085031abc2b988ad119622640e985cd0b3a0b8c8e882810e3115ce198833307ea138c4229188884725c4237832f0666166435a84b705ce34ec3f08773114e0eca1f5c87f0bda0e9c47783eb1012201440688c3104a108c40f43eb91de12e40a685ed222a0fac2b984318d7e42843b585612476440c2184573a22a17b4237833506620ccc06a88f9060e15cc41485cf0b0e119c4ab836309ba37543a4877b07ea0f9a2b9c4ed127a17a4465857308ce24b22b9c65f066a0ccc48143eb91de12e40a683a708de0fac3ff830b105224142b9893a87d723bc25c814d066a0cc419988d10aaa230c05c88b512760c1c2e78d6b07d625543bd84dd0e920aec86348ef8bda0cc419986a50d6a23bc850876b11a215543df8561017204544869115271e440c218893b1ad611ac4aa857b129510c6850858d0a3a0c8c3df86630ed613b40aa84c1246a19fc81c84590862107a486d207103d240e26f914510e520a632f8335066620a247cc335066622e4456865f061620a6271882891df1abc4bb48d188de229e1ff88a691870cbc19988228ae716642b948a787ea2412038c32100e115ce197833307fe15ca3ffc8b912f624ac49e87c585ce1ad41fa85cf0f891fde17384b70b321ad4453442386460cbc198833309821afc69c90a10fd21ffc2e487f7011616741db876d20ce108c1f54805901a138c40248a98c461092453d0a71a75221e11982ab12b121d61fa914c90d347342cf87e10ee60eea42ac78f084d213627684c30a0521062c98d7c902b246c9048840900b0cc4199880d100a20544048d61108b172c8ae483591c2472c41a4809901a20241fa8814908701cc072482d82f6213a414d1452311208e2cc857290330c740384475a2821e92215c42b08ea10b2401d29310061adc3588d3290074a4c64c86a919351f260ea82c1047207f48208039003d1ed61198d428e2f0ccc19a87488ddb01743e446d183121b44041468d81f60622345cc131a0a189469341bd837a3c9a323c2e30659190617f88a88c6b164c35291ce8c4f21ac19c400f801e35ca2f1c00f1ae116fe0078cb88023003c0084587801e21a22a5c00f0b7d01b6007806c84cf003c133452f801e1a32294c00f0b0d01c6007807082b3003c0ac4189801e06220c7c00f031d149600787168a47003c3764521801e1a2a28fc00f1b21146e00786468a33003c320412f801e04ba102c00f0409144e00786268a23003c2f1449f801e14ba24bc00f0a51123e0078522880f003c28f42d5801e1462167c00f0a210b3600784968227003c089426b801e123a0cbc00f0a95065600787b48327003c16a4191801e0b3a087c00f0599007e007801e802b4434341400f8326065c00a88ef001e064408782f705f214840ca86eb105106560c888d111dd064640c819303220054015851b0a2621d46c7410f918623ba007c819001e23bc0c880150a2614940cb8923032a09a41358107021e18cc361896e832b23bc0c98191002a00ac28d85130afa01cc4618d8e802b2064477851b0a2600544ba857d08d2101c0c88195001e127c805807312320a84155863505f21af440181931086198482186c30d4a20b41968753129e215231ac84d104623ba203c0150a2614940cb819105ee041c90287d724c5005647781470322064c0a491911232146c289857d0a4a005478e8635122a11b44224015855a003c00a89e6803705840b182bf091205d200ac6c30d7a27bc414400f910e229c4b3800f080e064c0c888b2801f229c00a800f1031005640c851b0322064c93f895b12e60054292801b01c6035c279876b06463ffa430c4cb25b5003e5d6800f003621845478f0a916f130c89248a7914e06440c991911167052401548a7910e146c28988b308de15f2443c193032249fc48184078a36144c203487d862a406a430c4c10a26149436190e90b62491424a867f141a0f2a411c52110f9200e401830b110e22dc48688229007200c47c8317062a218448688a69b7313b48744a8f85fe248c54786c311bd369e6d38f469b5b37fc6d68f39037e39226d6c1cd038238224f7c51b032614940cb831b243a04944f74da78bd20ab26cfc2f70c31269e0e9928492b723bc4d3895a9a7b3efc69e8fe506fa391a461c2a91185365e17891cd0b3e45926c9c4ad22de2442473c4ed135a368245ec7df0fca1cd43ad91c6916722f445988e69b1f064c0c888fc8d37132c34341b5a336) (ReplayFast.packedGroup 6 0x220c3fd91cb241221c4433847307fa11a419446df824e487491082c9057e0c7c0b28763020a03ec36f890510011d8e78e801b1ffa207c04e848b01e6241236fc32f066a03d408280fb120a204440684a91052454a098c335066612cc72b832f066a12cc213411190120adc427811112e225dc098801110fd17f635e91cf11be16840c982818bae22ba088c11112a104d626b8caa822325dc4048111026305fc4784111901221fc40d86690cba0cbc3df8135026215540c480c1120a20ec4a3893709ae17f407a803f02220a0446285c70c4a370a2fec4ad02c223c417b86b70bfa231223ac4c9095a4c7c0b1808510d1106e44f86cc820340ac8e6402f883604c4080802e88e712ac197833308e64bcc1da4473865e0cd43b8879110910eee1fd84fc856f213c40d88b903e20adc8e5907502ca47fc16082bf013a024419883bb08e62494255896088e707c425684b712390eee04281f1065e0cd4199847312c2247443b889d0cba053c270859f0f421db41dd4473810a0cd419984d508e6053c4b8865d02fe1e843b688f88253047c094818888e722244414331a35e24141028170856f22e43ff84731e3a48cc07d84750dbe0cc4438801112162534466865f11c218fc35882b686633c7482a80f5010a0cbc19a8331084e1e343c987970ee64c8c3b188670f5621b23b1cf1d01f641540429233065e004448587630c7e23243d588ca8ec70cbc49e87ab12551b7e78e80fb01ea48cc0f8832f066a0cc44a18877084e0044485878d12ca233c3cb84df0c7e111a23ac1f1106a250c258891c88e707c436f84a708e611e4665902908ea258236fc1f1065e0cd4198879901ea041407d86df110625844a589051216109c2aa88d70f1a25ec3cb863f26451b7e3cc80fb020a03d41978335066619743cf84270f1a1e4c3ca87970ee61b7c3b180850146215c433884510b5215e051808503e2222447c886312391d8e08380fb020a03d40f8876310ee23044858625119e0964474476381f604141988763022a21fc41ec90510791e7e0f8894310e224144858555119a215c4a6863f056d1e660f8833506621e644a1894b10e2245c26a888902c2006c47082fb022a1adc44d84490f3e47323ccc1f10f32258448e8877111a218c474488d83e20cbc19a91ef02c2230417d8625113a109621290c10ce9218e0f8832f0666021404e80910146081444e886b0b3e22c41dd85d91ddd1e6619787991106249447a8863010a0274048820510d61efc45a893b12f6229c477486386620ccc0b181610036122415f811502ee02e449d83f30af51e6626a8335066222248f7816105f622343cc8449022a006c431885f0d6e230a446c32f066a1e3c80984250c4a22fc45d888d0d6e4732444c65d09aa021404e8091014621a4102886b0f7e222446c892b112a22ac48986b7056e074c2e8863f10fa4bec4644889865e234c44788891132229435b88ef8f5645248a948d3865e0ccc2cf83bb0ee61f848e685270d6e23ea434c32f0666218c42d88670d6e21a23ffc8b9121a1ffc41ac4a90956245a3ffc8b9121a234c3ff878d11de0cbc19a8f1d01ea109c0bf88348fff243446984e1029e0cd419883330f2e1e8422489030ffe05fc46c4903a0aa23ba3ffc7ff1e3a23ba3ffc08501ea1a34481843d121e1ffc4a5490f87e624ea481c32f0662240a486c8d309c2053c0f8832f066a0cc419989611286247482a8f1d087a12c434680f5084e1e343cb87a10892240e6db816d00ba354a469c4e1029e07c4197833506661974469902923de1a3c25380850f421db447c817f113a211448e48f9865e0ccc447884511b1234e270814f11a611d60f8894308ea230245cc1f1099a206c23f80a5205241546a892ef01f620b447c887712c222e44a188c1029e11d247cc0f511f225c443186b7120520b60b382bf120a05c44288123105a0812482c0c51209242e9118717120b030400f4903866a21c414c885e91f3135446988ef82fe23d2469c14f02fe238423a88ba91a30c7c2888170918712cc2fe48b983e2137449844758cba0cbc19a83330966189423a4281865e0cd419984a9050122b610287be8e2f031490c42b789aa0cd419893230e2e1b6415b920a914f1adc358897a90af252c354894c908b167c1dd483b82264462416c4950da110f617f84cf0b1205a401f843d069e14fc6be482990aa1faa412c05726d642f2404c1f112b900463df90551e3a00442aa47ff865e0cd419987fe900b074c8634717866a0cc438b47ff89621e961da8839084d07c60f888f0884715547668d4a83e3108c4bb81f1124211bc48591d912d21e94427846b08ce251c4a8880506620ccc2aa87bf017224dc08a83f90af51e96211897709d6206c0f88921097e140c352920712e20cd46a8861901ea0bdc462829908fe251a211c81b03e2248419a87a51aa2482430c80f512e20bdc35588c50532108a3d2c65f065e0cd41988333109e0534233842312a212d426f87a50f221b6421384250892111c07a80f70c46045431e863f118a234c11982ab26f11fde8ca87ea8eaf00ec2f3466b8d820d848af87f68bfb0cbc19a89110c4a430a2b9c66b084907c62b989770eae213c23585fd03e213ac23383a708de0cbc19888050f7e17a43ed87ff028636a41a38fad06563e12402c17b10fd1ffe3e687da8e2f))) (q (q (ReplayFast.packedGroup 6 0x24664808c708dbf0c5436f4285854e0a1214ac00d0529245e3578d8a91cf0c8c47345458d6a1512477c3f311dd232e35992988d5b1ab484c482585c2232a1c2c3851049244e1918d5e87af138c1eb41e18cba0782104c65f0411154635a855091230c7c448415985ea0562487c0b910f9243617e85b30d0d14be35e84750a5d21161f98b108a5f0be442282cd09161a042d582d50a5e39fa481c6b719b9240635b8cfa844f089c62c83f71899089e1fe822691f7083c1ef820c908b0be416686828ec729f41fd8a748c970fcc63145a58b4a31841f98c6e8b4b0fec2008c588b1f13dc40145458b324bb2247c1d30e11097e5248d61149d080e3b586450c964284191815505fa123c2a28d39108a1a043b184c70b1e3a648f3825f0405151624783230d7a11d42d291130a8a16fa247c09f0126123a47cc2e3216d16962d281fe82030b9c08048f584d60382478c7510e591c26177814d045a1c222bcc92922a506a62e68c6e815302a44ea4169a55615e201ec1a9007a00e40b440d383aa034a1a7c035069d23be26b917a8ec7035491d8c4e849f093c75540d3835e1d8c06982dc8cf319e42d490808ec708ec0d8876291d314d496448e1891243fa46cc2d101e60b62310c4ef24a5106620c86208c9308040fd85bc853b43e414e829a8c43192431048d7a6a23d0a469cf2f1eee070478248cf806a4dca2a0c50b120107ee100854103f5212600f8849010523364ee86b71421232e17682eb15011ace35986b90d6e34b2356c6ad0d721ac435b8d308d67324c3598c988d5b232c35486ad1929232e64b86b31939232664d86ad1925231627789089187122c6a048598a5e2162247c48f0f7d23061828307172d0fa626b839907e60fa245fc98507ee261a239c4ef08e522ee2548aaa90d321a459548b9895e12a453b48b589364cfa458c4af09562a4a22cc4590f7d02b60568d6e915f00d480145ef9fca17bc7f448ab82ae4a42445c66303aa222a453d0870a7237da452c9ff07e627ca450c2fb1ff905e66ba8ecd02f1227e74c8d7c8b1b163404083a48b5f2fe464c862518f5169619185a50b5e14bc2df86011ae922768a989fc913727b41f989f6913327144888a02912b280c50886251389223e119829e88670f3421983d0911b17445d348899c7e16147138fa282570c2c18a9382815f04b4057412182560482424c0971091220e11c88a090ff237c6be85b30d9521de25484ab160521c63128b0290db0ac41074869962e219e3128ae690c70ff484d41218242007a37bc6f713e116064fa83f3140107160e28910805f00bc22fc9dd056f05fc4ce427189ae0fcc6c940a987e6275a017c4f110be0bec017831f03aa05dc0ba80cb091e02a4978816084d311ec14c402fa43a0b2442f88152442049c15b8d6b05f604dc27884f710da09a4156802f240a40a408391ef0d8e122c04b8469003e017422f858104e214cc939861084d348741649221024e217c17d826910da04dc42f8d6b09ee487416582b709e2218c43386c690c713dc6ac886310d22742436c85f1ad613dc6ac90070d9611a44f18f6c84d3041c0a5826908d2098a434c9dd1376280c4e292f71421219e80382fb02aa16cc26790551afa1eec0fe80970a8a0e948ac486382aa133c82a91cf11be01f42dc915884231744108915290bf277442dc181131503ae00c80eb1d3d215e33f862304b1213e09f91468fd30c7c3f44249a0b60b8418381d30492335a424c0a9003d186e2e790e481df186c077841e908b16e42d4810e906b173c451482d863e075417d88150dce2344288820524ee05da373c11d01f61b9a414d0910c11207e8a98cec90370afc89a43b586820ed236bc6d7181d205617d93029027173443e46d78c4a3402088c6d70221204652281ad14d1203628b851d0bca35d2404c665211520063558d1c8fff2ae48a98a9a8a1334648a98cea8223044428446d782221b5a369d00922a511e675086d30fb9092e809865d25da42d423c824a8ff7135c67646fd8a221bf23e4c4d715351eae6d786ee8f3f135c6784799846638123b8c08b1ddd1d8e24f87c88dbf17441f9915a8d2f1584330923b272a08cc95242858e7a1c9418282848acf1af48674285835a0a1214ac18905290da62b383688ce702e49104111822220240c088f08c9f131c0c9867e86d341bc1b4859180ba05e2294c5b1031e46aa293c5d923a111d62e9859088e7193c44f40ab813202ac00f433583124152199c6970a510ade0b282bf243907c60b291ff05820afc04e8091066104c66a880a5099a4bbc07d882c8037006c910810501f62412088c2b7109e0444404847312a2206c09881f0865f0bec8bf41f19aa212b435484d90cbe0cd4199801b03e2053c0bf87a10fb20cbc16f82fb0ce6223c2cf88d8865f1aa400d81f1095a0ccc19a84d90cbe053c3d087af09fa1f646a881610146248429383f3113107c66a884ad0d5207c40b08085014621a20f8cd5105ee11d442f88c310e1006e093921d2442006c16482bf018a3ff4947818882631aa426c86890cbe03d40f8803f02121d8c4618131029e041c07d86df10bd07c607a81f108c61d8a0f8c66903e20cbc09886c71b911d8e470817f020a03ec43886df920a4882239c8f102222024358884f056e05fc36f89551026472c40a894108e60fcc49646df8dbe) (ReplayFast.packedGroup 6 0x1756357830b0baa0cb2058cd4101611c6e6c8871b163e1a243658ad122ea1dc2568c6af0d1217a491184d30172035465c92df1efd1c6e357830b20aa3c74902923301f60214568801b12160a9438d92e118be0b841968753202235845744ad195b22b4457182e30b3a00746aa91d09b2305ec34486cb1ade2af2383c22d05461c1a058c17b0161357e06a849099e740448a98cf28ee31abc928830b065a1d4c8088d61177e1d5482d80b116fe16743b84cb98d5e0c2c2e6887d1972074c5b64ae990e633a238dc6af16862e5457482e30b3a006c970871a9a831a24692d1cb240a1e8a62fcb351a822e323d1c6cb1abd17563a98521a022358458640b18162484454e44918b9a3dfa032c0651919067e17e81d503fa41041908663230a067c2bb85df0bba1754248852080cb01943d18c5f1a4a3482695c2a9198534962cc8d2698bf317c69281d51a562c8c6c7c83f063e25ca695c1d511aa05ec5604d259a5634945ed87c519ed362e366820298bf317c40b8d8b163d24ee1738309234205ec49d4d8b9b16317a52dc30902f6007452d4d8b83aa23546bdc17b157935ce1538ae898bf1b341018b1f1af60c2469382e7096e468497a817b157a1a3c6094ab182f62afa535d1030d4528c63458e7a8eef053c0e98307096e1974171810125da365c0bd87d90fc22aec3a2871f04863bbc3bb8c108f4701943d1493b854e29aa489c06b003d228e11992ae8f47334c2e18d7b0d9a3df23bbc08523dd080e279832325a101966908065040634a208dc86b063e032408e81230235080e10188170a4e2c7a10ac2fd0429149e0bd82ba84070aec2938bd70eee36d4172817b163e33d46098d6b0aaa080c68980b90d4a137441a9175203a1e0a3bbcbd704820a94172817b163e33d46218d6b0aaa344c05c84dd106a1df43c1873f0eb61cbc81d89128a4f445c272c17b163d0aee8c08abc845302ec41a40659a4233d415d806502f634a40d7c817163d01965bf82bb1a522af41908817099e415478e9029239603d43468b1f00ca304c042859d2392310a032c4e5018e01ac042859d07ea0e6409481af00ca0d441148e3309623412114c76d0eee419c39183e704524aca15dc3f507320aec5ed8b8305c616743d18ac10972022c1dcc52707711e8e2ce90552396021468391d10962317a15dc3f5073224ec2798d6b002215542f480b9018236d45188b7f05ca12e40a6855501720c8c6b584f302aa0e64330808b0b3a38cc3b687770ee6419c39191d125662f3415d84dd1a861e8c4518bc9081a172426384a51aea40041d24a31956228c452384dd0b9e201249dcb7f17ae24ec58f4d7181fa042c00f4d6f899e40a48e58d5fa39e3b2c46f4d3784de19dc69b4d59982603dc6824d538db2113241cc8390855236e1f888da8fb7074c90d445988b21f6a6a4c59f1a92473269cc1d309ce34e26a5d26d239935266a487e08e7b42dc3a987250e7a244a43ac3990b9621d26a1c4dd23250ed6258839907e20ed26a0c59d05c61c6a698c5cd07320fd46984d398ba202ec43e468589ba0e641f88684923f0534893840f123d21662e488589a6302ec8a6493b87ea139449d43618586076c6df42d58c520b52111c22306c1346677690910c2133c616a906082cf06240b348838f361cb234bc6bd1605080e19190a10ed6055493c85d504061a5a139d07f04e64ca2111c8210445158e0ea83191105088e2b190f9044533ae7aa8e65075a3db265cc39910e932ae0a982fb1115300e25b85449207300c35b8bec8a97240c63142298b9208a21adc50b0bae152a1acc35906b60442630c1db003d313e05c90c6975b1c043cb8504960742842eb85d30ed616cc88989f50c9e185431c8ad78a6e1842569cc2306a6307a55cc59f23a12a3e0ed80b687531c0438283a90f4108560fe82150d0d20be2ed882e9083188c420892e941b20d455049f58d7a444c23a876b2142158416649ef8cc60c848c281d505ea24cc8cb80c30bc609ac418864c82d3380c933816893cf15843d549e585a20b0c13642af855e335a1d4c7910751227644e89ba825f13f43d79011113e292a075c66120aa48cc0758091025e21aa4f1d34b18592616255897b87e615e24bbc3f30c7e0f824bac3f307c125ce06492a110d525c6439889f147125be1f98a40913f454c550452387e645b2089cc73239a2d32075d05501223c7417f84cf02a60c6c38b81890226148c07585a1113d25a63d78967a0222e9c64d8965a2a631c24b0c5d115411e7e26a879e92bf427c23986cc92bb0fec544411ba0e209ac17e904b0235256e2ce8c9492b324bc638495789ae136463a475184b21d4449746a98d521adc566495597121ac45ab49518f662caa4a7c31921951d463a88738929b0c640a982fb03aa028c82081fb1012127c24b921e9297030c063801e81a70d048ce40038006034a4a3cc1b239a2cda354ca810d522a0a2d1c4f71192168c35c8d2e928704d4588494183362b5205bc0e101c600c405b493d8802135c1cc89e48cdb0c340d6931688434674210866c9277074c18983990b9e47aa49bc4ab0f021d448eb416f817205ba498c92f15ad24b60e983990ba2431a495d32b065124a63b9892e924b0fcc2008a9e92470c5432f930c924307945b2491d960e0fec580491b964e473456948498d4e411a16cc2d91091)) (q (ReplayFast.packedGroup 6 0x1d4c80886999ac22b4209ecac1182e066c09e43d391ba477c1e9451b80e6037209ecd1519ee32d478883531e12397409e914285a706bc94181af0e3a146c928917505a61d4c80887250e361a646228cf70b9e19b234cd01112d6358461b451b835e105494185e909a6488c05c81370a3516de1fc886e8a37146c2db8d15132a2f3228dc7ef0e5634a44d38bd685a70cb485b830b17b506be16981af082a445c2aa8db50172080c35291750c8e2f5c3a987250a3516de694924917ad146e30d8cf4882b0b4c58f4333879e0f441a283a1003d0b4e38e8d7a851716dc26586610bba177c19985130a36064c20a90d10d321a6c21f82d305151dfe1b580688e734bd4609471d85fe1864023403d85fe133c8e9803c8e372efc6b08bda8cdf304c0e88b1e8663407c8a942558a4e01ea0e8c2ab0e350666337877f0d09003e170824100f60bf402385b3001e36d40cc90cf2226131c31182bb029a05ec10a8c431a523564682822d0cbe096439887390e8a1b740e8900f223908565818b1e8333090400782a51b6a0b8403d9181008e16cc3528d7b157a053438e865f0332131c5eb8c43045a08543f5915319e9085639982150da9066625c814d04820a941708bd7188635646828b1f045a33d41cc85d122a6138c08d87eb1a261ccc90e82550332211a10ac1d10429003e023807b0576003c86784890bd21392007c04700f60aec35286bd02f634a497a800f026e0b8456c90b70ea640448a98b0c801f1af412082fd0b662c7c38b85e9024a488c18d84890182243496182d1107a489400791bd066120f688f81b7053d1c7635e8d2886bf0b2412dc2d1046e0d7a03dc07b04b61c742ea883d10b1228e06480e290b3056c58f831f01922a3c4b9483d82f6175238ec71d16fd1fde23a83c5121212240c8471d84820a9415690c9139e3c5c9728e0284b701ec12d883f09c9096e55e8245899e0bfc7fe90550d1a01ac06380e280f72f5c5bf804704b6091403d8d290baa310c609917503a60c1c0bd871d163e33d4910839909c6174405c90c707e211a4659471d85ca12e40a68d1309be1dc435287ad1a0a33d4384c3990ba2046a124c3991a8509165bf82e104b60c1c023807b03a61c7425c808b02f634a432f8249048a1d5447c86a50cbe022c0a681d318862c7c11687091d9234142c984c720c20afc90e8d1319ea1c7e2e88d5c8e3b34a438e871f0d4a0b841208abd054a310c26782ff1ffa237c97980f50c461e660f682588e3f0b841208abd054a310c58f87710036344a38ecd290cbe074c1708307029e1c743528abd188641548e7822d010a164c764471d829e18d612082a5188623e4491875483db074c39b87330e3e1d540f6863511f1096e023807b04b61fdc5bf814d060e074c3cc817b0cbe2c7c609871d0bd204dc295872f09a6344c67a90b11a091e6660b8233055605ec3cc8b228fef2dfc25c830703a6022c0bd8d290cbe0924393871c8f330c6c702471d963e488c05c918d19e90926172814d0e0609240af425b84b6175655e92051825096e5bf8abd05c2133c17f8ffd20aa03d404292f50baa1a948e788df0b26188c777871d0e6a096a2eac1d305c2175230ec1d305c21a9497a85d591f21d5482d819b03cd01ee5eb8b7f00f6175455e817b011612e41718db508ea1af43308b1f02aa13cc6b5855506461dac85080b903ba16346d485c90bae4394087852f0e4e187438182dd02be0be46ac45d59b6a11d435e84cf0022481417f91cf1ffa237c82a85930b5603d43118085054a3bbc38c871d0e1a1c9439a85d515c62fa460280bb061e439442c8c0c8bab0b8c12dc19b04b501ee35e831d00f6445c2a2cd7b163d14be23a8661098e36a428f452182aa1554191876b214207744f342818d7a0a04297407b82a641548e5920505fe473c46f807b10120bce2d5863885db075446a41598556228a058c2e70546092c9b640658bd2488c269890e808f3354032868901621ab40238c8b191e056469d87d920220bb457a8c6d10922e8c37d883f190221cc61442ed80ca1a2405886ad008e323c64581590b3212dc93a854682b30bb417982f117ea29ec3478b52808f019434480b10d921ab40ac80470a42348c58e84b70df620fc3bb8d111882334c3fb88728a4317543bb8b21096e151429087d88eef07546c740479a42019434480b10d921ab43bb84b70b3215143ec90111ac22efc3448491008e3df23bbc6891abe2f6216cc0a3120a20f409182d882b3019405881591a421a2436486ad0f32075446a8ab1096e16642a280230fca1d6c52d82f51b56253c49d44e782f62a720b1c10502c50566032868901621ab40ac8d2317aa139c3bb817b15751dde98f868f1a0630444888cf30fb1139e6918cd30eee2df20acc4e70f322afc0bd8158957f028c23b80e48f331a2436486ad0bab170c6698f7c82b32afc52382e7109102c664680650162348208dc65f081e451433740b18162198434487990236175415085271ae60aa40ac8ae28bab1a2408d9181157a0b940bd85d48f3302c48c0879905424bd455e917502f62c7c38d8c128f3302c48c08abd05ca245c67a477186164be2058c0b11a411c6e18d879881631a2438d80b11a4a49443b84ad199d230dc31f91ba8ee31dc48ba883f163d1dc6357830b065a1d4c80885d50df620fc97092b72375) (ReplayFast.packedGroup 6 0x1bc08e832309e649c4169c18f01c9082626a87fa8083149c10480410b4614bc8c08635008214bc8c084f709b206043658ac30b061de44588a930fe210048b640418a5e0be42d980410e361a9486782d30126146238dc52f230218d4958918103a21a7435d8181152629b45558ab512ee2a82297d2050a5e1b7635886348a5f4814297863583022b2a297c4d905f214bc9029349030228cc53681d30c6a0c5c55a420989ee200c1048527030218c4565863109ee1b743648d5f15851b7626c86310d3a2a54550897b15251aee17a8545243a027c0ce87668d53442c67e469d814e0bd42da82d28413149c0c082090d6218c43544209830218c41048aca8cdf074c18382a7035a23e43a987590e4a1e0447d84fc841f03040628d7104de4aa40c780d9023a052a104c631030228cc0e9818109b218c46fe830709ee18d43638ab51542454c2e887ef0fe6019443e872b0eb629b432b820f216e18fc6f682088c6b18c491080b924362a82318d02923de027404885188a4f149c4dd46298c621eb494686ca8c3b1adc60d45278a4e2712304d30510b5149e293920510b5181e01890de8b4f1a942d392450b4515d625788ba8a4f233442d852707aa47bc8148815012e1224102929702e602e44fe89f10dbe284a293c8cd07aa47bc04285268acb4a5486c4527942226bc6a489f089cf1b1c7d044978d6e2b22205c63f10e642ac28243c3826a26da18bc2a70ee10aee1ea929f23dd099605385b51ad2258a0e0c2e90626070203dc1550cc60c8c850876b0aaa01ec3df41ef89761974174808b03de47343ec87e30e8a1b748ed425584ce03fc0c741ef8b3e022c0f791cc848f47fc0b2809d02520b0c07f857684870f0c86e853d0c11085631d83d283d3244431280f720a5076677c91df1039071e08f92dc8383074c2cd865d0382090c0f091e4838319748f0824721ce07a2023c0471c023c7c0e38ef0837f0b040794139801a002409c413da54e2e0203dce9d260d011e02381c1039a382a023cf3b037e392a020c09f1b01003e03d82fd008e16cc007903f12c645ac0ec86f100824ac4166826508a615d4483856500e6380a020c04700f6003c4b185b30de2010472a903e801f323403d800f0eee125a007cc8d00f6011c00785b3042a0bf415d8255027a45d41728b1f05a6024c04f85190a8a433c95b86a525c20c2c80f91ba85a707fc100819d0596075c102817502e2124c0628d7111b10aee03d800f03a2149c15d400f80f6003c3bb84e6801f3234609800f19a90aee2058af4850b0c5c6984047842a1a2403d8837008d08566468497057601ec17e8215014e16ec1428963194e1bc41698be6850b01ec17e85bb014e41046da85830d4a1b2c09e82e50f7e155408a80b922ea310c5eb828520411516910804d12091466102848b091205d40b982c9018a241428c80f285a701ec3bb8c4505fa07fc100819d0596075c1698205243a05c432b92b923ee3cb210acd29008e085412ac25519a9085603d86bd04290aee24b807b0576029c2dd91ab0bd10aee03d849702d6011c34b883f0576336224bc4e50279102e58282bb801e19ba09ec2bb00f72dfc64685450c0e01ec09e82f908164a34314862f248a1a94171830b0a5e125c8ba832d0ea6404467a915317ad125e064831f10d6125c071922f00de0812303cc8d09ca102c03d82f90c322af22eac0a101c9151609e807b05f2102c6538d28833317440cc45218d7a0be423a922b1ad61482297c2332446049438b82ab018235c4130d2ad029507ce13081f2852f405c33640db85d2074c38f407b96fe304c64680db054a04f403d85b1055a0a5c864452982aa1af423184f30ed642842aa85d70b1a14ba15ec5b10d7a11d4653864f057e175c34e855b0c0d036e06d813d09ce049438b80ff0816131c38d429791ba4c4a122c0c3245d079e160829681ff08e407f841681b7304c64684e703ce091409e8545057a036c6828bd71a521bec2e0886b0cbe33d468992e10246047448f852919a9036e1528a4701920ab406d90c8857b079c12284e70a8a4b64174813d03a62af40a68c431a5218d46ac822d0cbe1a9403d82bd099616c439a88568a8b04f435e84751ad61dac8508da90bae043c30a897900f5079e60981e709ce07d641f8bd683cf04f410381e703ea139c09285e9063604dc38b8489081616c4922867f0582489441e44e7848a151464641f5827a07d42f4840b0b6246ac042861d1919102e646807b80f633520fac1e7048a34a40fa8c8c86b722ac0c741f5963e1a9469c84e683cf081c09e86690d121af423a831d213e0d6c41383a70b6225e46538195010a07d4646873903a60ba42f6819b1df2079c82d875511f211c41b5840b0f161e9c35d4195a3560f3c0ca869e848b056c2ea824517ae4824103882799aa003c646471b8b621c6a38ec6bd08ea1dac85085610c9d1c6e0c783328d330c548fe40db8c76273c06d451b92461faa20ac2ef23e90fae26e827b85de1674045883520d247420d7c1af04f62f6a169cbdb035a31120d7c5cd25bd04f66468d2116fe1c749288047099606bc16984150192209c2e0886b092a134c41f92d9024604740c7851b027a4a0c38d859307d61a643f9875b22ea0cb21f5d2d9188a33dc65a82a707f215c41f5471b85f2231a09ed2d9054a0f4c09e86af0c8e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x195428980330c5e09ba16bc1410f7d096e83289e51bad0806279841b0ed507ee3318321230a0bd405381fb05ae222a0fdc2f503aa029c0618831040207ec12d801e916336a4073488f8362223a061c1db01860e8404a808284b7031c12d479f89b21e7a455c17102ea437c8d5486fa35600ec47046959c361a547bb47ab80be06e21f0c63d07c11966630929c84370c7c0aa821b214118ae6d4862b0cb1086e3b5821b0bbe1eaa289c2d1046e144c1104859843a491c6e5483183aa0bd4418406180c2083a425cb15093a2b3a408cb250d722be2394c04113391c9e07180e100d6063a090c04d020e47bc048809d03120484035814a852f0c5414b896c877301bc4894113822601041dc817f16310ee6642811390b205fc42c88110e4e186c02081130e5221bc9ad817d14fe13ec45584f7240a1a3c8f7846910062d5c0428329110e30b448c831301760e64425859f05e20ee2425cc7d076a23c442548ab93f20a04466486f8a960a0409d411390b2044c394c7d70e51044e42c84db102201040be8a7f05ee041c0b0811318c622ac5ab84691255044e17b810702c2021490289df18ca31f4347846906520ff484d87b10ede404c1da811290b31c9c020885710b21ac442382811659216642b88110c3601040c08859143e0bdc0838161161221bc455c0a3005d21be17b810702c202146a48ad490b32cac9028e7690af010457c484b83a64772408c81100821e2c998484795f21adc59548118082204241ec0a7108618a241bc2f9194d20464088af8904f03848b980e4902306043c58a1e900b0cfc82b47fb924a2a423e1c7eb22a51e2e6cf878a8f4f100448e478b87aa25f2393c0410e4e1e2c592817f19251e2e27b88cb0d721e2a393c0410e4e1f0c0bf8b190f8606040bf84f70ff61b343d38a1e8ff71f0c0c0817f240a287a3e1cc850f162be40be84f70d9a29fc3d3c2f70fae186402691ef013a0624234834900d60ca42bf8d3c8f174814396caf90e5305f453f4727808213dc503802f12fa48141ea85c30d9a225c7be426184660bdc08391ef0252098230dc04115b605fc5d345fb8c3617ea35dcba70d6e2f7a336c2f9248908363f6863f0db20f82020c041041a2e9a30fc3531aa513e64a38c00873b01ac06280e285df18fc5f542898c3e08fa106c20d00822fe212ec02b139e380a106c04109f208343d3420f86d21b3c6ba420d8f7e1554060820500de04741ce8555064602e40e8921d0c62198c0aa81dd041a0be429082dd045608265ab820918e2324c53f8c2d03a60bbc1fd85cf029a0c34241420d83a2420c27b820d1b1507762aa84f30646077474e90011ae908363df855501820814037811501720c8c0aa8b57185a32640e9830d035a0834393872920261cfc36c820f05420a2431e876b1aea180c74e825c841f18c453f84af064631c490e8c8504121efc2aa8115041e1a943b5863d0a0a113463d835308da314a107c63114fe2d5c9bd91cd1ba6188c1078c628c371af43d645d594fa29d45138a610b9e0fec26b830d0c36169e3b3872c8907431c2418eea89f301043d38c9b09ee13e436588c903a203542d3865713c63fec0d4c5d10351169e27c88c90c621514231806f11721f0c2ea85a489f313640e8863109ee1aec33684f90d4a200c6428c7105f2169c3d68a7f18f630b42e88c63029a1e2a336c1d10d7631c42e891530fde1cac3fd880507ee19b423682268cdb1a742368b490cda307a402c1d10d76195c63889e303a217446168feb233635fa3fdd1530fda1b6426c863111721f0c1f987fb18ba316c53989e307c11fee26c863122a61fbc39587ed0db2174434e87fb190a278c1f08c250cda2d3a3fdd1530fde1cac2e88a610cda289a35dc31509b218c4026854508c61aec9108469001201bc05c88b905a6089c3e18c7112aa24b409d47c389b215e463847798ef221cc615478b8732046a1f0c4af029a103c3c583e0841f164c10747a7808227723c5c3d7088d1dd631e801713c51d9e3c08775201a13f2197d153065d1d1e31f8a6c8e4b204498b471f8b9e31d2293c63f13a10cbe3bc8a9e80830cbc0208b8e857b1af415e432f8a4e0104197855501720c1c0c0871f0e4a1a9435b90a10b921d1c52e801105b2302459c84d707e60e6440247479206004452a472583021c946038a5d00220b6460d8135166d1c96600871f8262297238dc30100f50cbe020871b065d176677785d9125d0cbe38f8041180e135c60e898518010b6619788eb102a03ec24682d88e3f149c09880410e3d0af63b584cb12f20af42d886150c7235dc308471f8302297238dc6b1183918a605385b526b2258a2fdc2f90c51010602085270c6214b2297cec70b1a4972296c18114951216492895c873b13cc1919271073709ac07243598b9e3fea118c3f309f9067626c84d7154901062938041064613cc29780111ad6445c2aa87bf24e2030408e8d71040a148410186a5046209ac0ce92411a6d08c601080b9030208be9a48209060e28cc561884b156a2a8453681d30b9e0fec30d90c70e5a1cac3928483090a0e6c1ce87750f861d1c1f785fb0bf208bc118852d06b114864fa85208a5f14bc35b863103022b22297c4f3064614bc2aa87bf24e218d6060811d04d646f4102452f8c6214640c08ac9154228cc09a8a928a331efc2aa80c1040a) (ReplayFast.packedGroup 6 0xba451f8a7314c60a7e15190b6852f2a5c51b8a7115062a9452782a307e60a5c47c421994aa010452f86fb107e296452b897714a103ce2ba821901e608ae0c089dc843303cc4c5420d9a3624443ec9011103d03ce28c825b01e601041158181174e005c1068219169e31a463f8c7d22a61fac80985af26f5086609b818101ee0a7c1dd9153065e1fac5da8218877731cc1628c6a86631744032429f993a0b14644420d83020534020820d18d231fc1de87c2841b01044128181029a0a7c1068219038a2d32106c20d00810a7e64e8c2f16b61974488830d045a24e2115c0f304b601041158a77150229d451d89110fb214648089153150508ae079825b008208ac88b8a4b053e2a645168aaf065f17440e98064853f445c565823904320714515423983a62584032422b81e6096c02085190a26292c115915315322a8c97b8a6484571fcc115875b145a085c533422b8fd61fcc809875b122208645378217854623e20d5cd7502173b1c84940f384b6010400b810b030203cc15e8555222e35ac05c8ba7185a08b410440f380820bac0d585b1042e17a409b8717024a124c8d588e1010a063c19f823901e603d40af87010e0a40443c8822b12ca31fc3c28c8884572e7c3c28ba0842f01045d38c9b16ae0836638814d22a61fac4918c2c83c7083443941ab92ae053402081e30bd2488c09b81250636125405c8ba7065e197c18a81a90d261fac3f687ef0fe21b6439587810662074c66b89a7042e08ac6418c6f18f206ac1f0829e86632d541dd8b4c865f255c63a8c7f192e32241fd80f70b9e103c27e87670f621f2c381878f0bf244742138593010a20120f1c95700820bac0a681e3065e488490e80b906060cc40d486930fd61fbc3f883bd0e561e042848b55169a0fec84d433192ae31d46178c9716b60fec11685cf03a6120a197c1e301aa0cbc0f18957029a0cc43f587ef0e061cac1de911d010a038405c850916aa2d341fd85788a13248c4d38c2a877b2d3c4918c248663255c3bc89950a110cbe4ab82eb029a31d46178c9716b60c3411683fb0b9e074c27e87af1bbe1d120f1c2eb029a2eac5c88b31173e2e745d2865f025608b41fd85cb258e1fac3f787030daa1f1c88e81e30bf1042e12d801702160af42aa87bf222e35ac05c80c1040a0cbc2ea8a3a865f0084117c22f14950a5e1de84fc842713543e4410b84b6010408585e924461c5c092831b092602e410985b12356063c11c80f3028e3812109c19d065e084c12f87f30eb60c2c00e4213833a2a9451b8ac7149e074c1fd83070b9e169c109410b84b6042c5138a7514c22a0c51d85d1052d042e12d810b26fe0cc4289452b8ea6404444f433180820b842958a3914ca0aa4198452b80820b8411682a30ee20cb43a9875520221ccc4b6852b04ae188c94682bf243a2ad2295c52b0ba2066c515452b8336288a289c19d154a29c4527866f146d042e0ce810b065f1d8c53a8a830af228ea085c04105c24dfc085825f0fe61d6c8d9425f865e097c520410b81aa2a9451b8ac714e2293c2e781d31b3a36648b14017802e129c8149389002e129c81484ab095e2a4c12085130082042a289c017094e40a42578a7f002e096c2539029090b05fc992425b883621ac0648123023a096a15dc4850ff5096e0c780dc802f09040858041002e086e064841b01c5086651a818116b105a6593859d1ef9042e3c5810b07aa48143938b2b16121c9c4a1410b8e4e4c92029ca1d03022bda019cafb0302288200bc01720521224120888b00820c7c9208017240a1f5c120888b00820f548f7902909120c7c0bb90d9268243cc90e84f7016a041c17b8ec505764c9c877847120de4aac1ca40178066005c120897d00820c7c279924100a501b61d2910680a709044be80410aaa445c18f921d0a4a216408580530bb635d46d484f3063e375c28982c3255a18ac9338e0280a7176c6ba8da9257a096a00bc24112fa010418f921d00a617a41199223002e0aac86981250926032c3758d710362086410e889080a725f41208041063e487450387750e8e195c27b80530d8e3e0a029c24112fa010427b82f900da0aac092852b00a501b60198775048225f4020831f243a281c3a3877509aa09044be8041063e13dc03688730fe21e0427e821b0b621a542fd811502d11a560ba886f1155086e42d80a882d321cc3f686d90a0a280a036c9c903022602029c31f243a05c406580cd1ae2052c23892ad046a01b2019c72704821ca439384f70fea0c8401982f7240a1b344ce921d04361552019c32109ee25f490e85550a4a445c42c80530d9a08048508da921761a5401988d280a725f42aa91170a4a042c19084f324822164279832100a605a23fac4f70d961fd490283d50b861bdc44b8fe88feb25f418f921d119217a41199223002e0aac86981250926032c3fa86eb1ae206c410c889181e6052c88f8891006609ba464c77512fa0c7c90e8a0709ee1b2c32b87471f051dd64c6818113c11d1e3ba81810e8d231e4398a6691171c9c4ce478b95aa1c9e0bf933102d61c9c3c5888b18c604d463848bba66e1832445c17f16ad1c9e445817f1931031e0618727018e063c8de801e91174814998465992362c1a130c2ab04c118be23491290729106e4358123023a20fc064831f00de1962029c2f90196014c18f8859255a)) (q (ReplayFast.packedGroup 6 0x445c6b58045025e281c3df81150aaa02e40088076825f02a401380eb864613cc93887bf023a06242aa91bd120901de26a8041095207bc03b80eb025e27fc97b89cc81d727cc97b89ca80ef26f44d083c3136901160548027007a004440b8134807b1efc08e832309e649c4055813f00ed009e01e8027140500f601380eb008a00f426c84a9137627c44bd89fc808b03ac0138045026b04d40dfca1113e209c44fe4135802e268c4e189c1026a271a022c0a91e3a48cc09f804481d703ac0548069008200f4013818393fa26ec0e28a1081d702a4013803d13ba1364034804120aa021478e80f513fa26ec4d781ed0ba2074c4e892fb10f901a69778045023a1bf41024045863e23440ba80fb0dce124c0df403d9426009e054801b02621e7c0b180eb004e00f49ad8b9f18b625ec634403d9a1a009e02280a901d6009c01e84a902c6010400d879f026201a44bd8c7080d333148a987eb2026244466e4045804e02a40988cdf19fa058c2418040807b058c020840b02c604c45dc4027895203ac05481630082006c3cf813102b605ac00b8f1d2466415421e803d01f60244346890b120a0814022806b0cae05c418181e107760ef464d89e30d22060c3f587f10e2a248c3c086e51a8e35e46e384fd06f6009c03441e197420ea45c840eb8152058c020801b0f3e04c40f08bcb01d6332c10c827b16d625ec5b0427b9a02074c1758ce5066230ea10ccd0f16ee339c09a8ccc81d702a400d813102c607845e580410f3e005c27b8f1d20aa1e8c07a808501d6086413d8b6b130a2d8213dc1ed187508665bb81ed1879078605481630082006c3cf813107c2078410c829f16dd0866054801b03c20f84254816300821e7c098801709ee3c7482a87a301ea0214075829704322dec31f8b6f12ea2d9210ccb71050e2da20f0c3e10152058c020801b0f3e04c400b81d3084e171c0f0827b091e33b42e88065187d078627b86c703a60c1c2548219091e14244bd8cfb0c4a04046a48d971bd20782284cc3506623312247ccdf19fa120e1388d32884f0f8405481630082006c3cf8131002e13dc78e90550f4603d404280eb03da12a46258c3912f630d21f0c0a902c6010409883e11772102e5e0827117bd0f8605481630082006c3cf8131002e13dc78e90550f4603d404280eb09522ee45e08287172d0ef65ad8b4d12f62d2a1ddcc2f184625ec61043a997562e744bb8b9a85d70b8415181e31a1e0404666429f89520a7c8a985790fd60fcc809891116cd0a7e5c5827116d10a5e5a38b4112f62cfa143c3f309fa1ec4399876f1082096213dc2a325ee23e468f86d319dd086625482e10546078c97b88f919c233fc291875883db074c17082a303da23e412c87550c46416c9278d7c82c7170443580c909121254091811d03121b440b1801e82bf0c1c1858a4e82572a0c4398a6081e70a8c53640a9825602a40af818113b102a605487bf022a155405c8d6b025603cc9a2815f0302281c0f7c4d513aa04bc4eb40a98256280c095815f01e64d140c080170eea26944df89d509b2449c38187b1015213f20afc98b025703cc9a2812b102e15546b580c104320a5c0c08c7719921efc08e911709aa0104175814d0f7e04542aa80b909e6198c0aa8017169e2e7c6128c690116074c13d822d061a07bc63c8c7d0d7a11d403d90a10ed60e942e4863d23c623bc252877b0efa19f43818cd70e7e057c6f58251050d0a5e10c812b102e010488b80f3151628b45218a67153229dc18681d305d2155405c82a3127a040439e8aa90d7a2ab210cc12b0aaa02e440b8d6b01e64d1410c8181052e33440208b51174231ac89391e909ae1c04643827b20ce320c47786bd1a9d0a5e3df8555022a02e426a8c63025e31c210cc12b102e01046b5911701e64d1410c8a4514d22a345178a9b14f20ba418681d30aaa02e415192f7127a1cf455b86bd1565086610987bf022a155405c8a93154204be1f9839909fa1ebc833879707da490c282412b81e604ac0978181043231fc62d8c7724421bec05c8b9f0dbe31a210cc12f030204ac07993451a1a332463484d507e615e427e8b9f0f5e20fc8089346825f04ac079934515162abc10c812f154d086691086fb0172290c36f8a98825f04bc54c41e385461dc2097c3f309b215e427e8a430f5e20fc80888c6825703cc9a2812f0302078c64d84d9043204ac10bd223026e02e462e8ba10dbe31aa095c017042e053414b812b169a2d441dd8b30825704ac32f91270e0240444b6888d1846123c5ce429798b230845a58b9b0a36454a10cc017042e1bec62e8b5118d6449c1f987030f6213f210bc0410df62fca0f1cc9b042e005c0f180f70cbe103c26a814d04320a5c3258c59169a0ea4893429789fa15e43d88c59169a1c0c893421997362cc448f8b9c842f005c0f1865f09aa21ac41f811508163084611891f1675078e26a8041107e2fbc0f18be4825f03cc9a2821b042e17a42698acb053e04bc11c896f147d085e079934504360a5c00b8219159604ac52583e1042e298c1de8a6487c328ac5148a2f077719cc36f42178a5604ac1dd8217077b17448a986df0fde02e439592210e490a7e5158a2912f6288a10bc21714e90a5e00b821909aa0a5c4b887f10fe61e043ad84fd053e28ac1f98a28853f0ba41dd83f314ea290414f8a648777) (ReplayFast.packedGroup 6 0x2fc0bf80211636026400b84f710ee047c36385c7026a13f45848b2b025e1f643ef8791162e19744338de910ba103c58c41358f62404c595812fa39a184c4388ade823f0264010807f09ee043682a80911e3a03ec17f843d099e19840a984f5021a1a1c3dd83a5231e1292086cf1d20aa1a3403580fb099e19840a9807d094a107c28b861711be1814071862f08e102fe0bf807f0042026427b80bf23961b242e1810d1a6a2c92086c169161502fe0bf8021013204bc43b810d0fc61e0405f410d90ee0b8c32c811f021a1e9c58587e7162504be04c807f002e13dc3d140bf825e21dc58380bf161d04be58d87a709f9026604c89dd013203fe01082b6813301fc904847f01324d346a880f5002e03fc5fc812f067e31ec3128911218210b2097c0a525de354407d84cd079a0e8400f806b01c903fe03f80992412326206ecd5101f64bbc05280c31296037204cc07f0c320b7c6a880f5241211fc010812f013205fc07f40998132189448882a9117902660bf8098825f05fc092c0211655037648980dc823f005c24e867110961894572410d9652127459740ff80422c5a076c11f01fd03360108ad48197449c8bb8414817f135c11840a98042026600b8ae680ff01fc010872c80ff0084242406980d22b740be8a5280d305fc0c08a16804f196c6ba402180d2026401080270aaa01fc2b291ff015101fe03f8099004e118c27983232482155416b80690cc6055427b8201019602fc8ff84c90bd2149480080391b520e9428f92670ad237da05fc02708da01a4010933900d201fc54a80270042118c50384d509fa1ebc3cb807f004213dc04c8027040218f42318a0709aa11b43df8115089a02fc1a9901880ff02642aa806909e6198c0138155098e01fc23a86bd0e3a42843b585ab0ac202d62c6851e80ff01fc020802100d2009c04c84f30646490400b86f71e8602d446e8435086e3aa477c40b58132009c2318017004201a450380110dee03341b480b4819b13cc19192411e8611b42aa8d751d9a445c7ab901506a627f203fc0270042026403482d70aaa11b427983232482004403f92bd0dee032c263866302aa005c06688dd085e12941d2850d209a0f72066c02708c602642aa80cd041e01a401086f7016b118c88b8da9021901fe95e86f71aea087446b4069804e008404c84f3064601a4231807e80d347fc034913480ff009c010807f08da22fc05f818107ee274a03fc125013202d400b807f060200843df83230cc605540769104824b005c0108099140e01fc05a938909aa009c2aa84fd019603343d784070f2e1efc31e84c5022a0494102844b1b520d1420690dd087d02d603f8021140e135404c8d750b921dac0109389004e005c27b855509fa02e410086cd0f5e4a54300906721be422440e839706760fb44d4407f8132008401380b500fe11b4201407f813201fc3df40b58b621c7203fc099004202d41b48027002e049407692a51b5204bc262832309e6198c0aa908f1b42147c2b0807f214104be95e8525068a043616b846d2032413444440b58132009c01080170ed61af46ba832309e61efc88b811d016a3684763823f00fd02d63b58d75098a14942ef85dd021a0d140c9828b087e19ec45a4099804e02640108463140d026601089af004202a401391cb013204bc27b86c723fe02d40b282c1235e0afc220846d06c604d4092922321b62344879803b267213544f8880f0f6627aa09ac4f70d8e110432b89d10c7e4ce47f840ab82ea08b415188ec8133009c0548165058246bc8ff82bf0992472c01092ef00d20264055908f040a05c4028805b09ee1b1c00b821524fd04be0108a12815302a4010822a80ff0e84330815502ee44d403f90fb211102a6010898a808700ec0724021808604bc88b8027004214a440b801703e21efc0ee832309e636943318155060201ec16e80ed1aea180c0a1825c8043009c0f88043222e00845368181185900860218817004e07c4231855501821efc1028021008202e488b8135045a02a41044135804e07c42318043102e155406087bf040a008405c911701522e9a097c519008502a60c0822e80ef2a4c8e68a328087010c0138463015201dc097821b184e085c64440778086009c26a8077025e04d4257821b08da089c27e87af202231c48a98ba6826b04bc03b80a9004e07c410d8a6114ea289c1978a3a825f01dc0548181004e07c40978a33149608e4536412f907e29b203bc077193502a6013846303e202a40978135038a053410d804118e22e9c06d8b56838b009c0f8812f14fd04d664d812f804e07c400b807710e61fb439f81c5030218fc43581150f52297203bc181004e07c45654043804e005c02184c50bd2488c38b8125092a030412a80ff042a007c203806f25cd010e013813100ee118c02180a9825e3212021c02708c61e7c00b8043008204c40548c9b062a278c34887eb185a29fc0a6892316ad02a609881350152005c0138043038b00f40204135830204c4565412f83022ad2054c18114d901de00b802700862e9c00b8027008604c42964043898a1704435841b01861254091811d040a04fc0c7834507a6010a022ca4503022e8201ec2e103c5009e05480271ad604bc50384d5002200f46658045026a332403b87e30f02226c27e41358022342a03bd1cd16e901160548027007a))) (q (q (ReplayFast.packedGroup 6 0x8493e826501721b7c63141ef806606045d3419d840a1262051c19d0042047c051419f848205a40b040a381460084019818102c205a42aa87bf222e090406091f7040a31c4156806f07ee235a051c0a3033b00cc0c08c528147008408f80330146060464d40a3814600cc0c084d9006612bc5d3882b1925057e0c0803281470084051811f8eee047a051c0a3023f058401940a382be00cc0c084af004205a41208265023e118c9108957044e02e4051411f804205a41208265006606043cf84af023d057e27b8021033a00cc0be818102be1ddc57c419d907a17ec132416182fa4dd208fc227023d057e0198181044e255c257811f92d213f2019c021157e00ca051c0a3023e364c30d8bef0af22ff208fcc7f173e31a436f8c5a814732746398ba90dbe3192022c2fd0b6611d435e85670d02183430884890a6e175c166810f25861854165869e80670084019807301ca029c5498021006601cc0728093013e0114456811e808b29fc0518021006649f405c877715422b2c36f8a4a80670114019802114fe028c53f8169105e155488b824101e6292c8fb8a6d024b0ab483d4045808a047a051c17f143d011654280210066011453f80210eee05a417080a307fa12ac0ce84fd0f6e1d6c52580cd85c246e2022c5b512c607bc41e80a7008a422434e80e101ca0e848be40a3947e2a5c5398a8922a60aa447940458b6a258c0f780a70df100ce0928033008a057c1098c9309b600848c080a30d1e0bb483a88eb094e0bec0b0819f01ea318c0668c9925aa1f64833822918e103362008ba9019a2e7a109c03302be2be20cfcbed15ba2fec5fb8bf10c362fbc2cc84db029e10041cc82290ef61dbc80984211101057e0228033024a05fc592802123020bb40bf8b0915b62cac3e28b10808b011453f412b8cc60c840f49185033e252c2c985b906be008c8164045890a00ce01082d914fe008416c8ac300420b640228d6b0aaa02e488b877702d200cc10980f305c2292c85b875320ce2832019c02105b21ddc27b80330cd2362a022c12500420b643bb819d008a2a7c5638a49130a2a42022c0210eee0b640af8169024a01140958c0304571f9400ec75b003904ae01082d915250116010877705b2049415d8169006604ac022802105b2067425584fc825712ac01082d9033a13f401082d9033a1ddc0b487af02564044833922304be02e45528835149d05c6804812e808b06743d78171202204dc3ff8044824b0494010900714fd0496092817f0042401c50f4125874e008480380330cd213dc3bb8d8b0249087626e85b684331abc2484217892e29fa10ac44113c504be170812e841320dc15e42018d7a1fda0f7c265262907b62d1928683d71a3c13041e9813e20c20e8c83f03a1055e0ab856283c3186c5c641138482044a078c0f105110716330867883271efc31340158cca0052092cac3006619a427b86c900421ddc06a8a4b17622a82019c0330302318c0be8181004213dc092819315f61ddc6c58c9518e600843bb84f7193a1b2406a9096832705f40c94125804209040b49324806700cc5498021024a07144128a81158a05fc51087771546293426b83fb0b9e078488b855514de02e409787670eb107865268ac509ee1b246af8acc838b4cbc0c9d325004216ec05384cb05fa41042c1903f09ee1b2c0c985550f7e031408e833283273a643659217244a35ac88b84f30bca421435141718f6e1d6c3d7901102e2097c4ca8a3a82e305c4541412b8f6e1d6c3d79011025625c40b8c2e1025e29c2092c16900d100ce010824102d228640928a8102fe00ca0b4c7770081049605382f5048216ec8208041023f4cbc50f410d8c76273c07240cd84d2364a054c94103d22c5a04cc17d15850086054802116ad01fe63d834118a5008605489dd015201fc010810d013203342348329239a1f843b987e30f02167c0c983fd0f6624dc26d808523fe2bc2066c017004202a4086865d0cd212b404c91cd0fb21f7c3c880cd023e1ecc57c8c85029e11b42d78c7b081e217208fc0cd125504360548c9901320434054807f0042472c78e905508d203d4042811f06510266054809918c50436054809918c6049464c80a9013201fc01084f723963c7482a80f5010a043435e8c7b11be188c8e78593190a04d6255840f08521e4c3b98958824b02640548c6319320084054807f20aa021404c80cd0b4a12ac27e87b10ede12ac649859d1c6631c208fc13518f5033626a84db15e502fe2cf895a815305fc066817f004202fc0b480a9024a118c58b91cd0fbe1cd408f412582e204920c9c3fd09560d04431847d076505c60bf807f1e3a415405f808501ea472c0b4802108d22c5c57f813589560ff41a081350f6213f423e847b0f4904d63b7878f0901047e31282e303360aa412b82b3198502fe0bf802102d204d403f80bf02124464042811f165505a6010809902fe2c2209ac07f239602fe0bf80be81ff1a3478e40bf8042026405f8b09163203fc09a8021108904d601084d512a103fe04c802110ee01fc00b884520aa021417f84d515ce04d435e91cf11be164c91287f701fd04d626a84fd0f62416c592859d03d504be182938481ff13f449b87b10e421dbc7778930817f03fc03f8099004205fc05f8109239644640428b2b1612047e8e6859f0fc21dcc4978b10817f) (ReplayFast.packedGroup 6 0x4c1455a40b580d21adc0228d1b1ad608ba034c0450d4a02ec05a8475026a231414084ef00d2237c8e791fb0bfa057a05ac6a5016a3214462811281771a9405d813502c611d465389790b620afc56b85be82c7090435280bb04ca05f4180821700f6058a0bec2410d4a02ec1328b57026a13bc27d80a50c320afc16193010d3e0e7c2eb864508c60b3c0ca85af03b23f9c0f28e7081771a9409a8d6b09de02ec23a872d02d3237c0cf91ce817704d448c84631ad6211c0be82170d4a427c616822d118a1aec05d8313029e152c12085af0b8e31ec2348227068205a45ab881506923d420b4c2410b8e152c35288c50d760ba40e981690ef623bc2e49301057e152c3528227068207bc3a28dc51dda20a20f7c3410eda1e341da91d5085505a627d8de319ad04d60228c8480a705fc0294099864a07ca022c4f7008a07b40b48135102e026435c872c813301140b48817102204d404c41a3858220ca0b4c045026a135435284fb02d21ae4358818102fe014c56380410ed642842aa87bf222e18f42e480b9022a2a7c62381ef0f5105a609a81690e5905de2078685068221543bd4169808a13dc352820303d90326783814a808b011409a86dd008a1a940bb81a30cda04ec3d68241026a31ec53f816103a201040b481a7019231c44aa927d011608c462941a3808a04d436e81a2834f085464d41a3808a1a940bb81a7098e433c27d8bf912aa1a940cd8ef90346477c285850d0c9d069e0bb81350d4a22e40d384cb0b6219fc3118c7b14fe103c5fc8d8304521e54385911d010a210a114c40f0d4a05dc26585b10cfe04d426a81610436053431184fb00d203dc6c1878d0f2a1c2c88e8085079e0f4474283971ac61e820d3c177008a1a94114895505fa444c2d98e99244a183430881a70bd508a609a804514fe31ec09d84d51936197c5fc891f18e10806102817280d30104034417789ee011440140b58c3a2fe2022c04502fe01140be813514fd011605a81350d4a13ec0228181064e4c94915911704121a5c2948200808b02d4022820915f10116352804502ee48ac57c4045808a02d20bbc177222e2be20bbc0b502ee14a457c4177816a04d43528a7f04522bbc2908176845304d411488568463103c1a983b522964c8a114c4fb0d4a2d5c63d8c63264a449c3b590a10aaa1efc380863d0b9202e408a928a840313543b590a1008215543df863d0b9202e408a8201153228ac520850511064392100c7bf022a155405c90a10b921dac31e81ef0f5228945318a3903a60e6411441ef8e821d0c36d879b251105de62c8aef169a31a45f7876b0f7e449c31e8115175902d609a8217016a14640b140b5826a085c0b180b50a96135435284f306461dac850817502ee18f42e48919022a02e4477846d0efa187c11340b5826a085c22086a509ee134405a816382fa211a05ac66302aa13cc191876b2142445c0bb92a51b52175c05a4135826a08048c092090d4a35ba09ac16302d604d410086a5239e16848fd81ef11bd058e09a820102c608fc3588b2d0d623c7407d80f520aa021491986a523f6473c2c988df0c460104485823117322eec3a88bc484631ac435288df23f6133c86791cf0b26188c09d8c4b1e3a03d482a808505460964118873712522dc211fcaf904023c7407d9233120a4154346806b01c508e641c83b6826b08048e5813484630b8482a8f1d010a03d43cc413584021a948fd91cf0b26237c31190551e3a021407a823102fe318c09a8c7a8463080478e80f502c61a948e79055010a4c1426790cf23f6164c46f8623161208c456a8adb0bb22c42118c13515e108a685085550b92313a100c4f70402200a109c625084908061098201014a210a109c2130401089e62986b71975084e22084f708fe11c2100c54b02c61a9410086b7042632ec2368d0b045e01043df876b222e045431e8c490a0a41643d4421392020ff435b839906a608bc3df81f10aaa045468580b90af50806100846d0a96058c48c8213108e32640b186bb0176053c1cc84ab09aa1a9432e8c7b081e350c24387490fb21c443bd830f11de30b42e481eb063a1a842d784890cea23ac5ab42138a960fcc35d86a5008242840f882d90c62445c2aa85c916ae16bc2e38c2d017223bc0e982e91bc63784186822d0e9e1e0a100c213108e152c0b186bb044e246405d8c990956314c1a983e90ef61dbc3c7820118f641d48ff8b57010a167c49742138d4a1efc3b590a103e2155408a863d0b92246405c822709aa084c3ce86db11de0fbc1a98c4c84271354226850506a63142100c40f068215cc8ce41638426058c352820105da48246b7420185fe0f142ed82010ab6183a0b1c22902c608be0bf8846845308a435940d38732350c3b680d28453084c3528909092a12242ed822f04522462117c0a508fe4bbc42183cd234a1832114c2130d4a24242449029078a176c1218493064211042a583f3045204248ff846d048e10fc04e8da9069508a612185af1ed1084e2c785a30d4a473c2d082ff248a237c0b181ef888213dc27a819fa39648140afc53d099e054c31c90a9074a004c00c8334823f16ec37840a383521c7a019c021023e028c0be8032814700cc010819f03de0084051807302be2be42aa87bf01ca030404f820483df13dc0f7815f193631c410986cb01aa425c64942138146)) (q (ReplayFast.packedGroup 6 0x7c0a390d2800701a400880f1135a000c4ee801513a2284c4ce84ed063e02aa00ac011135a05a2001c06901e2459c4ee899d00d211ac0088069063200545088045061213840a789ad00a6130c5018899081e12cc3ec90110f421a4c1cb85c9000626bc04b89f125de4c244fe83d92639025e1cc89fc808b26b4509400382a60bec802809700050056261815305fe472c8c580450d860d8400a88df05e6473a078c06902c203c40c186690d8a2774426817e830703c40b0806913ba284400887e902ff26740b4c9d10e0e284a078c06908d601a4275920702c2130c0088a1113ba03c4501862513a22674182882d02d103c6501830909c2053c32e866302a6103c31284b312221f643d08397094a03c4655816993a2282c4d782a30aa1058650589dd02c2284c17082a9122e27f20b0c06922ce267403489dd02c211ac1848d2b1405058603492071421016e31284b300b5048e00b8b7e81b7005c58f401180d2483400889c480b749b43384041802e304a008c01100b601a4020812302122f2a008c01100b601a40209167088205a40b089110fb22f849358b9680b7036c02d844100820044034816922ce05fc0918109035105fe23581b081b7016c2208041002201a40b4818280b71104020801100d205a48b3805b0cd2090432b81a702fe048c08485c70b5e31fc6128b4f18d2379406d417f808201a4220801102d205840bf4181857e36ea0bfc91112ce1f62091c4c309da1f7440d8ffc80b71104020801100d205a4261916709da19a412082fb032e41d440a8ffd0026048c100805b00ba05fc0c041b18d5634320d4cc3b007a34320c1c66914261aac0c141818882195c2e385af034e3cf47728fd908de051c56982791f3905a60c08168833f195c0af8f8283031efc2aa88e7027e01e43ee41698f7e047419185550cc6130c2768153226a36848ff8081094a478c406841e802326ec02080690986004450882ff1e3a01148c58dbb109d0046034804100220586352884c80232774034804122ce11040088657022603540b0803d13a1058650a8a0f140205841ac401180222842020c99d02d227740208a1313761aac0c09075135e34e44fe4181808227740b4817f94261aac3348183140505a64ce806909864494034846b13ba01a426180410612053c5058a0313761ad42078cc30532070407a88a1135d04ee00b813a82c7005c5eb415f802e4aea04cc59b0b322d2a020c9bb142201a4261804113ba09040a988b7008a1b0c8c591cb20aa237c8e7808500fa14f42c986392152134c50989f113fa280c4d7865f081e3bbc391899d029e121a020ca1113762774034899d2396026402088df239e1a24120922521c2086450540418cbe13840a782ff1e2a021418382e10d4a282c4ca87eb0fe61d6c85b8041135e401c4f8828513f9026678e82ff1e2a19840a9815f02c2237c8e792070131058635f8a1282bf0bfc40c8a128277066c5a14137802e3412034c0171411011636191fa8083416c1574033802e3232017c0171a4d0086694801782c6060409b80450042005c4168160802f058c02280330302262c09d806900820114019802120ea401c00b89b7137209c44da4017808a00848039075002e04ec2568033005e281c26a815f13ee25ec4f6415f80d2011401082fb002e04ec0208033005e281c48882c50fb203d48088ffd13f6454c24485e91399005e09d80690082058c0228033004200bc5038181002e263483a9007140a16040b4413b82c601140198181131604ec0228033113a01140198021005e41d48039357140e135400b84f70fd61fc43c7878109fa229444d8f1d10fe103c0af406982c601140198021005e281c26a817f002e13dc4c48069133e41d48039357132e25ec4cc417d835205f20cac2bf02e904de09b898a8007075418c8809209e06c4001849f03f905f65d285cb173904ee02280331426005e0be8045002e198c0b08323027601048c288170aaa1444937885e82fb0114019813b008a06540be8021027620b4020417d827605f20cac97f030226fa0bec9bf02fe26420b4c4d5008a364a0afc0f5240104ee09d815e82c7011401989dc827704ec0088161826e117a09dc13b008a00cc0af82fb02ca401c0df8a0282bf0114019885e827701140104137808a00ca05dc55f0535011605d8044826b414489c4045808a27e2089c527142502ee05d804513b902ee05d80450d4a182402282b68177011446640b58682084a034c98f02fe26ca029c65f0cba34ca022c0690d62014c0228d1d030205fc565801b165901a627b805310061a940f68069248a0afc8fd8a7f008a321490e816080d3014c02284f7100601a45fc920514fe044c64286fb02c101a602280530276321427b880303da326c0348a7f0e5a053490e922108c61bec09b8c71057e0b2c05c8c7b174e30b42e888ef0ef61c0c491911d12aa0214835406989f60114029813b190a13dc40186a511be473c8e5846920aa3c74311859318f601fc04280f50471014e02980bb0d7213dc03488cb03024824561405380d202ec35c80451a2e13dc46586a51ad602d402940bb817601a427b88cb241201146428d6b0e5902ee0348045190a35ac27b88cb0d4a1cb405ad1811add01a603480450d4a02d405d820923f6121205dc475030205fc05d84ef02d235ac99240bb9632) (ReplayFast.packedGroup 6 0x2b459286af0552060c588401d803a2652056d0e90d8611ac2378b11162e06fc48f8b0881532b2c52e8a1f0152292c0568ac315421abc18582a9030502b687486c308d611bc550822315562a140df8353152634640ed40a983a602a456186af015902a60a784df0cbe43a4361846b08de2a8455581bf0d32103c549872f090d0036013800d042a0b8c0ef817b16562cb4355807788d60aa4054400d80a6009c5658a1f14ba2b2435580f3019a292c18c82e303be2a8403b80c7001a03b40d085c70c6e24fa03bc14f09be077c54980770b3e0e6425b87d90a8e1c3480887a10b9221e4122844302de02da066c6ab015b34e455040718aaa0c8c331815500f60b7436092ff0355016e02e86ce804f005c02d80271a3a2dec55a8d1302f6033458c4027802e016c0138abd16fe34a400b817b163e1ddc88b8bd7054a310c8418124804f05dc170805b00e202b42f6819922ce44540138d3318922f7c1018555054633ec35280b9216e173c3a99067043a11bc65d4027a22a459c0aa85ed03ca198c19187bf0aaa0474066830103ba042c01341e58d6a459c4608c4b08d60a8c6618d0c833301c40bb80ad03ca06640388177015a079423586b502f6359458b41e595921ad40f28a1f22ce44545368a4b25ee11ac55541e595921ad41848ac908d634ac55540ad82ee016c03881e50402161c8b384ed222a02b46998c4917be0c8c3e082a3024902b610687bf023a1554482806f222a459c2c3846b015a080c6238d090d4a238a106c4bb0cba459c0a68b891a5e312c13282a3045a33f42358cdf1a1a0e646a182098e620ae2100c199041212ec32e814d08d605ec5928b1710d247642078b091622368c6c141e5958628cc56582650d8211ac549846f154219ac5558a851a32201a0edc34105b507661bc832882ef005c02d8a5d166e3074609817b15ce03362c387bf0c6a1552056c6c107361c6a02dc01700e202b4357817700b62ad4689817b163244542358bcf041a340202dc01700e202b40bb86890bda1b1435781d9019a349c0cc911510f611ac02d40cd802e1a242f686c503b607945bf8777019a2f5a0f2c4df05c21abc8b3911510f600f45cb88491869076e00b84e50d5e0c2c0bd822b122211ac58b41d985c20aa41004177802e01c434480ad0bda1b1452e8c1b182605ec573911510f62e3c60087c5180d033606a8218815b005c3448071015a200c0208abd16fe05ec58f877717ae033467a40ad80e202b452e8c0f166e306c60c814d09be099425d8c0102f62b9c8b3911517d611ac5c78c070e12302a056c071015a2dec5198b8703b61aac8b381e4815b02b4132817703de11ac0ec40cda2a61fcc3ad80cc83b309940bb81d90d562cac0bd8ac883b3137c32f81d91556287c5498ac9154212cc2078911029e1d2a0ecc1990976053426f865f02f62c5c5888b09081e1d2c488419982f62caa0bbc6890eee11ac07b8d011a362f3c400820c81ef11ac8b3817700b7459c17080f7155629b402d8ac882ef1aac23781d881ef459c23781d9097606645cb8c35186630ec61c85d101ee05da0ccc2a3045a453c5e58cad19ca066466441d999ba31245ef8cfb033232ea056c6890d8a025c56180ad036305ec59240ad8d12459c3bb8657188e2f7406a8cf922a23632038c1d9036202b41098c1d002e003c23580708427005c056800f14ba084c10ac17b15cd084e60c8c0f0d12161c8b3877708de0d8c32b82ef171e03545ff8c070b9a44ea0c8c3e3088d02b600b800f015a11ac00b800f00e22b2c0c8820982f62cb20c8cd2f1a3a161c3bb846f06c603545f08cbd19fa1aa40b8c35307f23f1a038c01705fa003c03882fd09821afc83086830b5248940c891030f7902b6056817081e729b40798c3083df2c640bd8ab482e305c40f782a905c205ec100c917154107be357830b1622462400ec01d0fe505c6592817b158502b600b830b001e161c8b3877708de07cc0568d1719da30fc3578171231102b61b186890cae07f435781ef207e16ec08f80ad0bcd07f634480d50cae32dc6238bdd19f2454489e41f3802e11ac00741ef8d12035418581ef03e607f401e8c3883fb172c8c483530fde3f5c36d863f0d0a30d20f9c03d186507be66d8cb7188e2f740cc8cf8836306c459b41db82f62b520d8c01703b2003c0d881db171207b600b800f222a10c20edd16703b62dec0f2c03d1689076e3578b8483b3005c007918b1b7206c20dfc5b110c223843ab91aa83632b540bd8a328303000c5039221030248720d4c017166a2e044888b72827b005c09e4183a3121fcc3ad864682ff005c59a8b8119862dca0b4c0170b8e1a2c7cf4161802e2d4c0cd8bf4826b005c39c40f5802e32ca078c003016b281c23380688157005c5184045802e310a00ac6ab10e5000e001920d00d1000e00189c48023103c25980b48007000c02280ab00d2000c3528045002a03c423780110fd2472c78e905511be473c8fd80f5010a188c2c989dd142605845758b1716222bfc09a825882c3197c50189f113d227f420784b111b503c64ee8a130d5e282a00ac011000601143528015015728444ee86ab1425025e04b80ab0d6a1aac69740ab99261a9c64d40979a5a34cc3578c98808b000c35280690986448a00ac31902a60bfc8e58f1d2466237c8e780fb0a7a18e411d880903b6)))) (q (q (q (ReplayFast.packedGroup 6 0x1efc88a819d023a0ee408280b9009e050c9a98265024e2a1c6588b5f07d6328a093c7c51941041623580f4817b1ad465d40b1820a03d46298cbd0d5e02c408e80bd0b0e0cd454282e5024e0c5c6574127824e02c2088d01122a632a205ecc53197a1abc07a85ed0d8a21ec05e8ca8816332f462980b101ea13b40b980b902ea0c0c6548875194203d402784ed02ea0c0c18d8c53195202c40b982cb0bda064c852887b0d8a02e46b084e304221fcc3ed88130eb60ac41968ed5193e09e459e410581ea459c61940bd809e02f4271810518aa31342cc83f514350416650804f0f8a32ea05ecc57194a1f1465f40b18d5e32f2044c58709da130c3468105120a2142043c57118a617b488a833922ce013c1838ca9197a30cc3579153054e06b43f789170e5621b2038c3410161013e0448087011244542f680d50222161c8b3804f026221ec23784670d4a0d8c5e086570b962f3c2078171172628f431f814d096a3fac1eb8fd6809f070488a804f22ce2e5a027c089222a17b406a8bc1027e0e6427185cb07ea0c4408884b102d61abc6b0921310ea1fbc05c86db24420f9c0278071023605340a881850dea02f2038c1110b0e44545998197148a11bc0388bae827f172c1fa8111222a04fc2338ba0827f0e6427184b11bb6046a088d11508d62f2a044c46f222a2ecc6b5911501122f3c1a98bc0811302242aa911501821efc0ce8d6b00c204441fc8bc0822304742c3911517724bbc0c7813f1cd20f9475940898bda07b488a8bdf01120ffc1d387bf222a17b40f68d6b00c2459c276859902223f142358bc706a62ef2088c3230a82440c6ba90011b5216f2044d1151ad6155405c87bf022a0ffc2f681ed01120d045d385990962300c3f08773233a2f02044cbd1247e2f0a043d11517c101c6172911507fe0d041cc88230972056c0a68281017215548a3811524420044038876d0f1a0ed48ce8089010e164c2ca8597050a197c8c485cb09c61fac3f78749031a1b6c208841307ce0d541ab8110850b2f8c5e984c126d2103c4544071a0221e5c6b0807117a50a0643a911507fe0d041cc882305022f8c6b587bf17a2045491e428190ea44542f681ed17c1070688a8bb8837f06fc00781c084f7048c0cd80408267142c09940038006281a0acc13500d220fc06d817b00a625340ac42778d8e02aa138c00f0d9909a629c853f0c21096e019804520da058a04fc2f505ba19346c3809f04b5099604f8e1e84c34c9c878425f8066014c12ec17b01b5096e160926484b34d54996425785ce46820dbc06b036d09561c88035069909061bd824084970c64328888e802f005c8574247802e2b820d7c017035d003e00b800e8487005c3454037802e00da016c0170059090600b8530847f005c98c423b802e39ca11cc01719a508c600b92d8845f005c152422b802e373a114c01722e9089e00b8cc0843b005c66a4219802e102210bc0171729085600b8be88427005c614420d802e3112104c0171791080600b8d0683fb005c66741f5802e344a0c2c0170309061e00b818683df005c57a41e5802e2cd20f1c0171819077e00b8bf483bb005c60a41db802e305a0e0c017135506fe00b8b808357005c5b64199802e2d8a0c1c01716a505de00b8b7282df005c202412f802e338a092c0171745045e00b8d208217005c60240f7802e3242079c0171645033600b8cd88197005c5ed40c7802e2e0a05bceaf1d720dbc75940b380f2036405940b18bda0ffc2ce85c31f6102b63328667021d02a60d681171d9d01ee15f8afc80ef015c1b3407189ba103c1a9844880a7005c55e403d802200ca013c017168618fc5bc401d8632071c0634011802e009c0ef8011001e2af418080171a2600740078d2703be05ec58f8817222e01ec28c8bd7054a1a940808cd4803b005c694800f1006304c0bd8b1f003a335467a803d04b62f5a01ec01705c6074c2e881e300ca310a00ec017001e349c0458d4b1a9207d46214011801a481c006802703be0c0400e81ef03be0c0400e82e30022085401e817b16562c9435a8076807b4764235817b16562c248f48b16803b459c88a87bf03ba0474038401194ba2b240088a5d15922b0c00e8a4b222a287c184859b05c6077c01e846f08d64c542bf8a850b8e18dc0cd85711e3d00f635a8a93096e0aa48d0401d8b361ad418381d30162092c536875522ce23e450f814f038100468ec846b08de2a4c555801115090036013800d1a3a2ad4607814d02f62c648b39115187e2f3c4918755025e20043578d1b1b72345a006c02705c600342c39167222a014c6dc846f0152007460e8be1189634bc01e812f0d4a11ac43d8d0d0196337a01ecbe103a632f40a68753225a035467e83630d520d4c6ea401d829a11bc6dc911522ce161c056801d0d5e0d8c0fe401d89be00f488a91671182311c00e8b96815b137c46082e3171e30645f581d30d5e17344ca85c50ee21fbc13b916081530b8c5658a5d14da2b0c35781e280a7003488a9167004e0b8c029846b015205340568c1d1a662f846258d0d03a60a8c116912d041102b6013800d22ce02a423580ad222a02dc352887b01ed02de8b3803d1892359461d40ada2ce1d845f58c0b10e61fb423786d9180e44e45ff40a985c62b2c52e8ac914da1aac0f1400d804e0034054817b15ce2cb432f830b09be) (ReplayFast.packedGroup 6 0x3a20c9c0290481022607d808883230364303418d80120a52077c45b01dd056e29c8254810f021c0ec41579b72003a092c1410b1502b6056851e823f1b043de411199be1aac66e40fd99fa1aac67d40f783b21b1a074c46b2121038630580b7141502f60718068816f3d9c1088f670be617d47bc40a781863b3430740938022324a00cc0190126003c8c580730afe080c2338e5f03e60bf408f80e90116029c903857101aa1fe47b883ff03190066049800f231601cc2bf820308ce397c0f982fd023e03a4045806b00de029c0279207230e02dc00c81570cae049405c801101fa19540a4814104da4cb40ad80bd01c2124c33b850281c31be4059816d022102f60c98ee90ff902de135894b01c1029e049811f03e6029c467800f2316336c903918708ce01cc0458e5f0afe06b45619167036231e463780bd06820fc47d740a781260514007846f014e003c17e820303e6024c08f86870b720d3c903918b0116119c0a48e5f01ee02dc0d687b518324b3c0c841ad8cae0a1c092411f812606b408f41f981020382049c09301c507b62b5855f0185024e049800f2316119c2378821038b15fc06140a7801e462c237857e8127024c21a80e504060bf405385888127080c17e86870b26008c341903f001e13fc07280930b1210bc0e241d587fe022a0cbc3930afd064612981f8830b080c260806882df01a400788ca809310ec894821e806f0d4c045400182de00dc3c380010091057e0898a0682a7054c045821b08de01a207bc0f702be0db41b78fe082bf3ecc1b98fba82a7086c03484ed063e05d40a0821b243a281c4d6845502a6044c7b58e1906ea3d7a0a9c36b063e4874111411b82be139a088c2891d123a341b78e9481eb09a41a640c3872a061404540b18682022e0458cbd0222314a045cc53065203d404586c1018632da045c9e906520c8c07a80b1222a21ec4d88215196e2ecc6548ca1116e36e4892845907322a1465d902f094e12f465782d7029a047432e8cad0736350c5ae871901162ae2088c15301ea0ca44f480b1222a32dc5d98db9197604446508ca922a6138c2e887ed0db2459c098846b08ce30cc5428cad0c5232bc0a684bb16ba103c31f811b03221f6a088c0f513d20ca40888a85029a11ac6568ca901ea459c61980b1196e36e465d84b7222a2ecc27185d10732046c72d411181ea27a419480b1196e36e465d91151766054c8c38b5d239a04443ec415381ea1a2435281ed0982249c19440b7816e054c75a836d1d61054e1b9815282b7065c7718ed906de3b720a9c3791d5904ae229937c824f461c07840d393362672061c0b113d101c617884388037271400d824303d216ba00dc01b00e2090c45b87610b5d006e00d8071048621a40ea8a5d138a22dc06980a51aa2049c06180e501f60ee2093d187166e30745c78d39180d034e121918709f21f64600814f1836302c259865d08ce1b5c1248c0680e3090c2d7801b10d22254069812b098623ac59b8c011832302c2378bff08f201c2069c2430b5e006c4348895029e306460d8c0b096612fc2338011014a18646a888eb0dae054c97782c7166e11bc20784e1024e166c87584ff072e10ca00dc2431836302c259865d02b6297426180f111d6006c098846f0b0e2cdc36b8c0117fe11e41b18c070b3e0d4c1a083f11b66034a0adc2430b5e056c44a81e988ce00420eac17b0b5d04ae0bd8a5c813f306469686251a11020e0f48663064246144a581d5025607ec17a89ef01060a142f1809e83070b9c1788182842b1efc02c8554827704ec10a402f83b200ba145c4f1018a495a144c2891d160db4747428986f20dcc74342879a5e45446234285a502038a0cbc19706f20dcc76b42818a1e3742123c4b7043908467b785f11ee1080e260800e81d30d1c77680e883db32ec3558cbc82e305c42f785f10be63fca092c12503da3f8c1b68fbc83db0dcc1b78fb4824b3f2c7d583791fa503de7e88fc906f23ea2065c0cb024a0c5407b40cb86160c1c06541d9801e01a20b4c8030d8e05a20ebc6c90d5a091c06a8f7e838339840ae8ea4825f04bc312810a831b063466d417d8712397a051c0a302fa325a0d7c46108ca0d320d6d0f5207d06160c288890b0a0a3a0cbcee31dbe0db476d419387f20ffc580418d831a2eec2e78cc6831b17342e58bb6830b22240c2837b06da38d20c2ce2906ea3e920b8cff91fea17d47f640a382fa028c5d5416ba34a0d242f3869a81f3123407c4151802216ba09fcfef1fee07647e04127897e1d348d58495234d04165768c671736317462c870f184102f62b88c928107075c049808307461922043c4c110a5013e04385ed009e003c082841b035e035405e4105810e17b408288a301a90416043804f020a228c0d74105810e013c2f6800f017b1b243568f7e810f205c2f6804f001e362a027c5ed009e02f40438105017a445406a857f1ee104162e686a8817b04142aa80c11ad64454276820308d6140405e41058aaa03043df811d0772161c16940bd8f7e04742aa83230cc6055405e852f1ae902f60aa900123c6420205cc9e3034e3222058cc53016203d490380f5016213b419192710f7e02e408e808903121f7205cc0f5020a02f4058804f0f7e155406080b9023a0ee46548cbb060e2a143ae919f16b9041665480f5016235ac00885550182)) (q (ReplayFast.packedGroup 6 0x96233802d08c6119c034800f0b8e08cc84f8803264e04b401280af0536068c0db90f9025602a61448218804b0094432853d0c21019e3618066812338f47e68289035a3f54021934e811b085c11681e080cf13046784061847608fc0f7401f863648740308089003d01860e88068803f00f4034401780ce005c17b80ea802f019c046810100c2005c00f80eb23de041c0c68091034a0b4411a86550772465c06480e2811b03ac03382f7015205240839029031a050c071848b011a252a054c1010292038c8fb8143002e007c06d8163008a02a40fa410180ce02160f5820e80cf0214033802f0cd2171c12181351e8d03be7a0832b1ec103ae00f825e810b005c01e4067829203941568129029200bc334824300c2171c0728147013a0244071801f055a0c740d08915052639d44a585070fa6359a030c01f157e097a00bc02f00d200cc00f8061002e11cc1154061810a0184033805305ee186403684ef026e058c10e84b30106242409186a50b3e095a042c06100ce014c17b861900da0b9c32e84ef003e081c183868f01b604dc091821d029e04042cf81eb0d4a47bc0908469008a050c0428ea1016247940da8f2504fe3b42036c2a10241019e019801f04b9018633485c70486007c030820f12be427c31084190bae174c3018601021e019c03484cd03d9019e0788469039609cc2a4806708ee273a030c2ad045e19a42e382431e8d007e034800f09e60c8c0aa8663222e48743df8555042a047406083b9003e03bc95282d3011201b200fc55501821efc08e83b9042a007c191921d00c2254c014c02901c90226044813101e10226075812709da130c0c080890fba3ff404e8091040a0652081c2b3057103ae034810305ee03ac00781f1100609da075c0eb00d1040e01982cf00d204ec081810b0c6213cc00781350486171c6d3410b859e00cc0858068820713240818166821707c43188f190002019616a821b0196003c03281e502ee06fc09e8d2a80cb086c007819b021607840ee85d103a60a343558065045d04ee10d800f042a1c5c14580cb005e060c0f886311e3208bc000813b05aa1aac3b8817f0336078a16ac0c70336076a167c12705b201a2166c3c706b50b1e30580b7022d0b1616282c71f9e07cc7ee42c7848207ec7e242c59f723e9c1088fb0857b3ecc73883b112410aee15d8f4c843308647db42039f0e3e341018e1c82db05b458b42b985723ec215dce1304063d5a15ccfc50406390215bc6bf0dd10ace15981f3043e38aa159cfa7049238da02dc60f00b6030a14ec2c3057e496c11286ff038d07b605281ec85230a447118f99043e06b47c883831f350a467118f8b04923e62146c2e70d5623da023c5af0b8e011a0c3d15f22663c44822400582da0014389818685130a240f9821f1c610a2671e82491f59019e0338fc91c86080c7d942879fba0924724425584820a1472042519c4209247c4424ba55609bc993857c80cf019c7d4821f1c59019e1248066817f09540ea8c588133326404c8b550b3602fc66d41118222318a06bc24b01ad072e75081cb01c900b60b7857f005a3dda107d11704bd01860308591041d086672382031f9907b68958826839f09ec0004193849a3af2067c079019e03420a9ca77016229ca067c153019d02f649a934e810f38bc0f98e3a80ff3ed47e582031c89019e71c81f31c85018e16a8086809701fc6314041a222019a014c03b018500960ec906480030104237804100023bdc1c48df9004a00a477d82911ada46440e781ed1de602f488d8d5700c63be43e9828d0faa045c307860b0cf61b1c239906e8003009477a8ef900520d44061804b000e00040c98e58800300a477d83ad04321f4c3ea8eff07b6000210cc0291165064e06c8068809711a4020402580820e3c6fc83811dee012c0148efb0a9e3be40c981471d360094034877f01c61b84859828707b63bfc3e99190832737e477d81cf1de501060148efb04323bd477c8211035a3bdc6fc9111028205240a290f51e063b0c7798e9b1e0209bc13e825103260e142338040843300a477d828503f637e477b8141029244447618ef31e0609f44ed829d0089064e2358463008a019e3e7829a80530acc77b80291bf20e4c0338ef903e63bd4235815a80cf00a46fc8149005237e41c982b31dee3be40f98ef521ea3c0487e8e9b02b63bcc137825108c6078c01b810a80533be41598ef7043e11bc0c982b31dee087c1c68ef50052012c033811700d2038c10c877f0dc61b8482f90b3050e0fd41ed82890de63bfa0c9c2b31dee087c1c681931de908662a985571dfe1f4c77341938bda064c10c8efd0aa6251210cc5ed043e064c77e85ff1dfe0f6c10c8db113250ace1c383651bf23be412483831de90ac6004834c84b305240a08258855f397c41080e284d309a4824418b91ca062c299873a855327c44d7859f142108a61148032837714e40dd42a5842207ec7d942a383362fe20d8c08b158606c414fc08b19250a6614080e6852f062488c429582f6014a147c0371fb508661b5821885130dac1a1428786d60d72045c57101150a161be808a84ab0fe4045425387e2022a124c37b011509061bc808a84470ddc045421f86ea022a108c3730115080e1b8808a83f70dbc04541f386da022a0d6c37f0115012683c804880030dcc00040e9871a) (ReplayFast.packedGroup 6 0x261c0538037140d04ae09581fb1d6644c4734412b9cce44c475740839f963f8c0fd8fb480fb00640538003017e04b200cc0a70252017409580c3028a046c00c405380fa07e490140198252017409580c30032170c33b806f029247b4137810700a60f7200cc01901061efc3624083810604a40d88f6281070064811812900ba04ac06185930046012405f86c500a602a400881490946279417a826d0dde020c1648a6a82372afc78e85c280bb046c05f80690d4a01540908155019205d402e8821063e190c227412d82e6034a095c043200504a6302857e824f0e2c37680e2824b3a9c7b98f450247093400d412181e2034a08fc0cb01a501d612781928027002c009807481ff03fc82a411d80320be40d2411b809209ca033c15d02a5003e033800e822f0adc007410fa0c6003a086c6e9001d042e0c5800e81d303a40074109823e003a083c1e9001d03e607c800e801b0034007410188f2003a07dc7bd001d03de45b800e81e7239c00740ed824a003a06fd0ad001d0376906800e81b7449400740d7a316003a066d1d9001d032e8b3800e8193451c00740c78fba003a060c73b001d02fe27f800e8157118400740a988d6003a053c467001d027e25e800e813b11bc007408d8d86003a044c6c1001d0216275800e80e313b4007406d8a06003a034c501001d0196261800e80b712fc0074053817e336c1298c6e809b40cc024c5150032150201ec00f09d2039405080e30bda030c0d783c90782142c28680b71b0a0b3201cc039007a39141208e4c807b0a141248fe280733ef471781ad1f6900ce10882231c8900be903800e805b003c02a86a50f11009e8cc800e80433b6c7de84451f49007e76c8edd03f63b8a00bc02d13e1003e00f8069002e0f5423f800f02de01a40ec82710155005e00f8069157e076400785c3047205bc00b8068803f0134019401784e23df2007c03300d2003c55f804c801f00bc0ec8021007a003c2ed8049002e009c3528052802f008400785db007a00bc00f85930c1a005c091859f01bd005e010800f009201a400b84630071009e114801f0456091c12b400f807a0084007802f03b2009c401809f018e03340ac807080a7231445d83c4809301a400b820f01da059408482970586465a01cc0210bb60c840348017007a00bc3eb91ff02ca0424117809d05820b0c02489330aee036420b846d00a6030c0a186050406094401c82530439014e8018119058d00f601e8069002e11fc026403d801e007c0ec80270d8e200c079805305290086007803d0041014e03481d903d6030201ec03d009b014c00f825c807b01a400b803d02121f5c15692fd04b500f6034820f010a47fc31d81ce801f076434486c700d200f4013804d008a11a4007404d803e013412f40458c22038c072805b1b3611b4818403d8d1200f4032817b00a60764034802703d61b1c401804d008a090c55f80e5013a44dc2e3827b1e410136034802703d6076403580c901da06248ff404588da032a01ec4690d12003c013c04d00ca01a401981d9004e05ec02986c7045e01b40cf402780ca02a40178033007a0234022806905ce05ec02982ed065a03743a987552022404c0448879002a009c8e681fc811b035c034814900ca0234019817b01c6039402980a508d2118c0e580f7014d035e032803302f6014c034812103b2118c0b440a980ca07644018069006602a455f8294815302a40a48d8901b600ac78693330a16143406b40db8292076478780010d8e2522065cf6d1c3606b410f8f770c5a3d82054c069006607643638f6d1c36067c2348463049205ec0728f5500a60294750408d811a0764364802f0066007c06d816f00d2045c0ec817b00a60bb4054859b1efa170c09992ef0c32354483e82bf058603ec4a582248153031c0d582e703b201a43dc87eb202634ec0bd805305da02a48f791ff0351030623f80aa815301a417680a5033102360ec81d68113031c8e680cc80cb007c06d4061837a3d0a026c1d9100500f600f8060807306ac2cf8226803f01a400f821b007a13cc84183230aaa1efc060819d045201bc0728039248223f201ec08900d20234026810d007a0004231806502c1013600f806904360e740d981d9009a052440180a8809b01a407280e3009a241401c81d901ee200c93f404d803e07640268100811b01a400f81d9011a032c2a2810181ee200c0cf40cb80de010c132408d80d2086c065801f005e022402984bb045e00f4231921d057e0b2c080810b020e02340f091550411042e00f802f041a076c8ab8200820f1aac146812f1a7d040600f802f042631ec8ab81de8153007c07b822900d2076405484690a8a01bc14840eba69e010e01a804281af17ac16340a99006046a04fc23f003e08c2016c1d514150096045809e801f119c007909f004a04b401681d9100601a4075811708c603940718079003e427c08080a904e601742ae80d7048604fa080d03100764d3c1a6826902e103ae016800f03b2427c401806901c6039423180a7007603d2053c0a91cf2029a016c1d908c6003c84f80c9004a051401640c9829204d40b4402d82922214137802d05ea3c3c9998610801f119c2318069001e09c400b86c6817715f407380ba815f00d40b5402588ce0094034800f08c6171c44386c6804b119c03480250556119c00784630b8d))) (q (q (ReplayFast.packedGroup 6 0x29c01ac127015203ac0124013813a15fc00580a9013a004c22981cb0086179c8d2800101ca038c01a80a5012a099c026814b26ce260c6b840018152027402191a50bce072c22980a7028a354413780110002324a009c00b000a029c04e80130083050402081348027029c04e80c30f9e070a005c0130152027400581cb0292029c045403d8c7a042405c4013813a0524054800b0396029c04380e30186011476680130c15002e054809d007a114c005408b8afe04ca01ec03d013a05240729031014e021c0a48047813a029c099403d8292039405081471aa2038c05480a7013a002c9a78035007a004402680450c1602343e98046809b029c049403d813a052407280a101520d34285934f01c60aac6e59190801f00cc7ba400b8292027405382af0049001619f803d000a0f3c050809511861bc49c9809d014e0abc01280a7028203641dc932d0342004400382a316ad001604e80a7055e09040f98f590016027405382af03e60cfc01281411da605240a280a70116143c28585372556013461a809d029215fc0378141028a01ac05480a7000a0a6401780f702a23d72002c29b0346224c013800f040e0c640088151000a071c4a58e92809b09d419b8da90099022e04e8149028215f407380bb0abe30d4026c04d04fa09e479a404d9a9a3cc2005c09d014e02a401e82af03e60eac1d680b1001639ac0a080d91dc203240b68e90807b027405382af009a027401e404d813a029c157804d048207cc2bf8f58809b01340a28d51013a029c157806f0282052412081f30b6216b42da80cd23da3d6405480a7013a02ec13080e7049600340a880b91fb1013604e804d0162094c0548ce4809b02741208249067e029c0268e15010f049c012404d813a029c02682af00ab0904043404d813a004c0a4806f0282051403581f3014e049c02685350ebe15f407380bb01f6157c0458055011e04740ab82c905a208840778104811f04447b0408b80ca23ac07f87d080ab041c6314025804a00f60f982491c210096707821f1e95000604e85ed000200942bf8035801617dc02a85f5016e3854124821f1e9e3d6401a9132804b02740008025016e038c76680c3013a114c01280b70002038c3e9808e806b038c0e58ecd0079009604e809680030094000809d006a0b1489780b6806b17b40cb402582b602dc04e8035069a43d400085ed225e4124017809f011600947f3409f82b63dba045c2111eb5000604e808b0002027c0ad8f628003027c0ad80b7013a00d41a6850d0a16114c87a85ed0bea000405581170bc102ae0a481450249027e04e8097016e027c2fa8f4f03e644bc7ac409f813a025c05b912f00b9025e2f6857e810f07cc7ac400b813e021c08180a92122016c9a7803b235601b404f8087020602a4848805b269e00ec1e884a1007e114c0058d95012e02b410f80aa815b031c7e28e6f1d76057409740ab83fe1da44d7400b813e021c081800b015203aa04bc0bf01d60394021842f221e0462005c0870206027c71b8e4121fa35146ca800b0156394c05f81bb1ca20f6c0568df31bde031c04b40ab810e38dc04f8103017a00ec9a780ab140e00dc4fe40bd8d4a002c02d91ab00d902b601d80bc8017021c081809f21fa0464848803b1bde00240058df3107644c204fc087013e38dc72082111c91027e04f81ad043e3f3a04fcfdd04463f1204bc15d130d021e04b808704aa0a1a043c091010e3ee404bc55d01bd021e0438e2b012e02ac229856f21f236b204bc7cf1c1239044108df11b9a1f348998df51ef63944141820b07be30e40c38bc0810f021c048c0a70152037c1b1850b0561021e0d68fb080ff3adc1088ebe806700cc71d81ad1f9501f603f80870492087c7d5405d82563d8a029c57f0186150c08680a9012e02440298e4704463f92029c2111eed012664288011a3500a607e8c708033027c02d8ea08027004c6e680290026050400c9003038900a600c8013015205047768029038a02a47768141014e4e04876845d0a8200e4017802280530064009804902524e0401440198c0a004c05380a90282050c77680c30f9e380a009c0bf00d20064302808d00fa014c00980ac8047000c08f815e8027029c0548013028a052400180a900461f3c6fd802a80470174096826304de2252009c593004614f431990a90026480a056c01900a601f405386050006022408f80818cae057c01c4053814e0abc0548019014e01f4300808d011218140618149028a01bc029805d010216bc13781f7110a09b432b82370275020603581450292029c2c98023011a022405f8069026e195c140813d0ca603b428e83af077223d404080ac827b1f442b48abf03ce2214008413780d605140a480a9014e18040468605017e01a409b813b020e4b3c55f80c71ffa00ac3e880d903120a740db413b80de01ac137933303ee127c87188850ada0b246c3824525f904de03580a7075e08f455f83b911ea00440408d5b1e65014e05485930046023405f80690a7a18cc02990a880bb017409b824103e63f4209bcfa904223eea09acf4d1e9e08447a54133855e030a098c2111db504ae7ab81fb1e9901767f082a51f91006602e80190afe030c03ec0a91dd9006603e80190262170c320812a8263051403488a1025701f405988af00ba00642bf8145002e04ac7e18e6d025f) (ReplayFast.packedGroup 6 0x2a4053810106920d1c02180d301961efc6d480230065001604e80a71042032415781208007000c00280a7001a04840659100801b029c0018005013a000400880230019004600180050f7e0482001c09d014e000c3e68fe3055e0274053802302f20482001c09d01520004061845300723be2000c141002603c40698007000601cc053800080070324028807102ea0afc2a687bf0022001c00a80a7013a000c00b819101521b1405786430181005e003801500e2032402881750f7e153400880d1013601ec2dd86c4802b1efc065809d016a001c00b84410046195c7b5401180220054038854c802b0484009c0a7000e01cc000c005029215fc00082af00b90046003801100e600140a281490002005419e8013009e324a009c0070afe0cf4009802f053e028c06a8fde802b001c0a480730afe000407c800500b60f341e5853307b9004e00380a9067a004c03280dd11d6046c2e385af01323f9a009c0070afe0cf40d8804b1f5d0046090807100da032c3df80a700b6001c04e8657002e011a006c035001d002e04e857f000f027400380a70152005400280e502920514063800b08a643d477c826f008200445fc400b8016004c003801501ca05140538149028246f400280a9003202ec19b800d030a023406b803d2146018477c400d800e00540548005014e03940a48145003215f42ac80e70212050405d800b04c200343028f6d009200a401b833d034e3f2a006c0e5028a0f3c006826f13ca409c7874019818e029c29d88e90a6e021c29a92ab1df205441e782bd1fcd00560538003131602a45018a070016001c00c8015003603d401f89fd006e070200dc0a7000e000c0548a030032005407c801b001603044f880b113ba1d940a480248037029c00380030152280c00c8015140e002c00d80db13fa195c089828e8037029c00380030152280c00c801500b627c468c8cea802b27444c5814d096a281c20786a5011a022403480bf142227745098113002a137c06987eb0fda404c44086d925da0e5c225859307a20454154807b02e9006605380268017029c316800b014e001c02b80e501220082005c0a706c5001e05480a7003200ac002801f029205040a2803100d6001c0c2808d1aee00bc78e803d020e02ec05c8044800f0364130800b056a001c020801b1ed1007e054801926c2007c012402b815200649b0801f014e00ac066802d0006034c01180cb0cae01f2016c0a70006050406980cb009a0322015c0a7000600ac0a080b30192034a015c019014e000c074801f005a034c03c80cb0aaa00aa016c0a70006034c06580f30057195c0af8052803f0064053862c8033006404880a700320abc00f8019014e008600180d30196108c040401f8032029c0be40198152029c02a802b003e006401d834d01b60a04016803b014e000c0a080d3236a032200fc0a70006030c0a0801f140e034c22280cb0f7e195c010402b8026001405480431d42114c07a86291df20234015803880ab01540028f5680ab029c00180550186050406980cb0f7e195c0af80218042020a02ac0a701520064818803b0bce0d3422980db0502184405380a9011a008c0078fd31fb23c6c0a2814900fe09bc0918f8e80a7027403e404d80a2033a010ca0700460082023c0a700463daa010c047042207cc01040479f5609047e9403d805e035c08e810f007a08cc8f68ef907ba011c2af81bc808f195c7cb833d0171011614c8f6a801709bc0058f0f046a09aa006c0c7013a02a40e58005014e171c00681511f663af40338e70805705146a8809d014e01bc0358141029202a406c8095031e011432a932d04b2126c20e82bf02160a740e4824b0055011600280a9014e171c0a88f68806b02740538091006900f6031810e8073384c0e68f62803f007c01e80391dad010603a8f94807b09040f98ede807304c400f402d8046003a004c0a7001200e4013c003023d00260538027028202a4229814300120d34285803c801302a401384530286010401680390282002402283bf1bee4a6c070404588a60d1c28581b91bed010601381410152016c1a483470012142c0a181b9114d00b6013802d028605040548453101637dc02f81b90a2e142c228834d094a01c409c403d8f5637da01cc027028202a4072803b069a143c2288ea10072038c016805911fe443c04280bf206200ec07a80528073115c9b8850b0039009e0a08026806b18b48af8038804f37340614025804a0aea009c05d00aa04d2005c26d04de0bd47874005813a029c05480050016004c01380eb024e010401a8145028222c4023803d1e7e0a9c61f8f4b088a3b4201ec0450ab200f2023c0eb1ea501162be90f1010e4aac0454035813a029c01a8026808302742bf80278026002c054809d004e01ac0208453217e142c0dc802a808302740538005055e04d2013c09d014e04cc04e80a90016004c071801d0a16372c7014013804e002c00280a9014e0274009801d0082011a00ec0430699004e0138013001602a4053809d003a0394071804501120a0409981cb0a7e099c8d8860a803b143428580270026002c002809d0152029c03b8135039614fc066860b0bd60a0400e40278016004c00280a9014e0274075804d028a050405d85372556021c0458107004e03dc14c81a2811716bc7a84087830a02346bb404d813a)) (q (ReplayFast.packedGroup 1 0x140618453001a003c07280a5003a038c0d8850b0002032c10d80c520ee4642007c0050002027405380f101a6032c3df80230cae003a006c001013a) (ReplayFast.packedGroup 0 0x404e80070afe0022000c00b0002027405480070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28171 : (runProg 6 (evenMask 217) (s28171,get4 s28171 0) p28171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h24 h60 h76 h80 h88 h96 h103 h104 h108 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28171 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3995 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1145 u88 88),(R (R Z4882 u8 8) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2044,(R (R Z5622 u60 60) u124 124),Z2044,Z2044⟩,⟨Z2868,Z6803,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4244 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1375,(R Z5146 u96 96),Z1375,Z1375⟩,⟨(R u45 Z2306 45),(R Z5738 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3206,Z7089,Z3206,Z3206⟩⟩,⟨⟨Z491,(R Z4557 u103 103),Z491,Z491⟩,⟨(R Z1552 u96 96),(R Z5277 u103 103),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u108 Z2473 108),(R (R Z5840 u60 60) u124 124),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3451,(R (R Z7509 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u16 Z793 16),(R Z4756 u8 8),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u108 Z1846 108),Z5501,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z6450 u24 24) u88 88),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3686,(R (R Z7686 u24 24) u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z35,(R Z4044 u8 8),Z35,Z35⟩,⟨(R Z1196 u88 88),Z5071,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2144,(R Z5654 u96 96),Z2144,Z2144⟩,⟨Z2942,Z6834,Z2942,Z2942⟩⟩,⟨⟨Z286,Z4362,Z286,Z286⟩,⟨Z1413,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1413,Z1413⟩,⟨(R u109 Z2325 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3261,Z7206,Z3261,Z3261⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4611 u60 60) u124 124),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1594 93),Z5305,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2517 113),(R (R Z5863 u60 60) u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3533,Z7565,Z3533,Z3533⟩⟩,⟨⟨(R Z930 u84 84),(R Z4799 u8 8),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u109 Z1906 109),(R Z5536 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2762,(R (R Z6482 u24 24) u88 88),Z2762,Z2762⟩,⟨Z3733,Z7732,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4167,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1307,(R Z5107 u103 103),Z1307,Z1307⟩,⟨Z2189,Z5698,Z2189,Z2189⟩,⟨(R Z3020 u60 60),(R Z6858 u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z328,Z4451,Z328,Z328⟩,⟨(R u93 Z1485 93),Z5186,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),(R Z5791 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3298,Z7291,Z3298,Z3298⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4651,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1723,(R Z5446 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2555 113),Z6006,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3577,(R (R Z7634 u24 24) u88 88),Z3577,Z3577⟩⟩,⟨⟨(R u20 Z993 20),(R Z4829 u8 8),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1957,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1957,Z1957⟩,⟨Z2783,Z6548,Z2783,Z2783⟩,⟨Z3823,Z7767,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4210 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1343,(R Z5127 u96 96),Z1343,Z1343⟩,⟨(R u108 Z2269 108),(R Z5721 u96 96),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6973 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4527 u96 96),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1501 29),(R Z5239 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z5816,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3351,Z7365,Z3351,Z3351⟩⟩,⟨⟨(R Z718 u80 80),Z4703,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1812 u103 103),Z5474,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2612 113),Z6192,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3635,(R (R Z7659 u24 24) u88 88),Z3635,Z3635⟩⟩,⟨⟨Z1101,(R (R Z4858 u8 8) u96 96),Z1101,Z1101⟩,⟨Z1989,(R (R Z5585 u60 60) u124 124),Z1989,Z1989⟩,⟨(R Z2834 u103 103),(R Z6617 u104 104),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3877,(R Z7805 u104 104),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4015 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1160,(R (R (R Z4895 u8 8) u60 60) u124 124),Z1160,Z1160⟩,⟨(R Z2055 u8 8),(R Z5630 u103 103),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R Z2888 u88 88),Z6813,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z265,Z4315,Z265,Z265⟩,⟨Z1384,(R Z5157 u103 103),Z1384,Z1384⟩,⟨(R u109 Z2313 109),(R Z5742 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,(R Z7129 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4578 u60 60) u124 124),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1556 29),(R (R Z5282 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),(R (R Z5847 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3456,Z7513,Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4763 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u108 Z1853 108),(R (R Z5507 u60 60) u124 124),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2713 113),(R (R Z6458 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3691,Z7692,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4122,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1200,Z5093,Z1200,Z1200⟩,⟨(R Z2159 u44 44),(R Z5658 u96 96),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2979,Z6842,Z2979,Z2979⟩⟩,⟨⟨Z290,Z4386,Z290,Z290⟩,⟨(R u20 Z1424 20),Z5174,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2330 45),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3267,(R (R Z7235 u24 24) u88 88),Z3267,Z3267⟩⟩,⟨⟨(R u76 Z546 76),Z4618,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u16 Z1618 16),Z5309,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2521 113),(R (R Z5867 u60 60) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3539,(R (R Z7572 u24 24) u88 88),Z3539,Z3539⟩⟩,⟨⟨Z934,(R (R Z4805 u8 8) u103 103),Z934,Z934⟩,⟨Z1925,(R Z5540 u96 96),Z1925,Z1925⟩,⟨Z2769,(R (R Z6490 u24 24) u88 88),Z2769,Z2769⟩,⟨Z3739,Z7738,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4176,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1315,Z5111,Z1315,Z1315⟩,⟨(R Z2211 u44 44),(R (R Z5705 u60 60) u124 124),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3041,Z6869,Z3041,Z3041⟩⟩,⟨⟨Z334,Z4479,Z334,Z334⟩,⟨(R u93 Z1489 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2362 109),(R (R Z5799 u60 60) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3314 u96 96),Z7311,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4664 u60 60) u124 124),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1760,(R Z5454 u96 96),Z1760,Z1760⟩,⟨Z2574,(R (R Z6054 u24 24) u88 88),Z2574,Z2574⟩,⟨Z3593,(R (R Z7642 u24 24) u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u20 Z1003 20),(R (R Z4838 u8 8) u96 96),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1969,Z5567,Z1969,Z1969⟩,⟨Z2787,Z6565,Z2787,Z2787⟩,⟨Z3830,(R Z7773 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4220,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1354,Z5132,Z1354,Z1354⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z5725 u96 96) u103 103),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3158,(R Z7001 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z434 65),(R Z4535 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1505 29),Z5253,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),(R Z5823 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3372,Z7490,Z3372,Z3372⟩⟩,⟨⟨Z722,(R (R Z4711 u60 60) u124 124),Z722,Z722⟩,⟨(R Z1817 u103 103),Z5480,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2616 113),(R (R Z6248 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3649,(R (R (R Z7664 u24 24) u88 88) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R Z1117 u24 24),(R (R (R Z4865 u8 8) u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1999,Z5593,Z1999,Z1999⟩,⟨(R Z2838 u103 103),Z6705,(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3881,(R Z7811 u104 104),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4023 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1171 u24 24),(R (R (R Z4901 u8 8) u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u45 Z2089 45),Z5643,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6820 u24 24) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z275,(R Z4328 u96 96),Z275,Z275⟩,⟨Z1394,Z5161,Z1394,Z1394⟩,⟨(R u109 Z2317 109),(R Z5746 u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3234,Z7140,Z3234,Z3234⟩⟩,⟨⟨Z502,(R Z4590 u103 103),Z502,Z502⟩,⟨(R u29 Z1566 29),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2509 113),Z5853,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3467,Z7522,Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4771 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1860,(R Z5521 u96 96),Z1860,Z1860⟩,⟨Z2731,(R (R Z6470 u24 24) u88 88),Z2731,Z2731⟩,⟨Z3710,Z7704,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4138,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1267 29),Z5097,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u108 Z2165 108),(R Z5664 u103 103),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2991,Z6847,Z2991,Z2991⟩⟩,⟨⟨Z294,Z4403,Z294,Z294⟩,⟨(R u29 Z1470 29),Z5178,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),Z5777,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3274,Z7251,Z3274,Z3274⟩⟩,⟨⟨Z551,(R Z4631 u103 103),Z551,Z551⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5420 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z5871,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3563,Z7579,Z3563,Z3563⟩⟩,⟨⟨Z980,(R Z4811 u8 8),Z980,Z980⟩,⟨Z1943,Z5547,Z1943,Z1943⟩,⟨Z2774,Z6524,Z2774,Z2774⟩,⟨Z3759,(R Z7743 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4180 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1323,Z5115,Z1323,Z1323⟩,⟨(R u108 Z2219 108),(R Z5710 u96 96),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3045,Z6874,Z3045,Z3045⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4502 u60 60) u124 124),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1493 93),Z5217,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2381,(R (R Z5804 u60 60) u124 124),Z2381,Z2381⟩,⟨Z3319,(R (R Z7333 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4683 u60 60) u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1765,(R Z5458 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2586 49),(R (R Z6124 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3613,(R (R Z7649 u24 24) u88 88),Z3613,Z3613⟩⟩,⟨⟨Z1042,(R (R (R Z4846 u8 8) u60 60) u124 124),Z1042,Z1042⟩,⟨(R Z1974 u104 104),Z5575,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2807,Z6580,Z2807,Z2807⟩,⟨Z3857,Z7784,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4227,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1358,Z5137,Z1358,Z1358⟩,⟨(R (R u108 Z2289 108) u124 124),(R (R (R (R Z5729 u60 60) u96 96) u103 103) u124 124),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z3181,(R Z7013 u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4543 u60 60) u96 96) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1509 29),(R Z5261 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),(R Z5827 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3382,Z7498,Z3382,Z3382⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4723 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1822,(R Z5487 u103 103),Z1822,Z1822⟩,⟨(R u20 Z2647 20),Z6358,(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3674,(R (R Z7674 u24 24) u88 88),Z3674,Z3674⟩⟩,⟨⟨(R Z1121 u24 24),(R (R (R Z4873 u8 8) u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2031,(R Z5601 u96 96),Z2031,Z2031⟩,⟨Z2843,Z6743,Z2843,Z2843⟩,⟨Z3885,(R Z7817 u104 104),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4038 u8 8) u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1186,Z5064,Z1186,Z1186⟩,⟨(R u109 Z2121 109),(R (R Z5647 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),(R (R Z6827 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z282,(R Z4339 u103 103),Z282,Z282⟩,⟨Z1409,(R Z5165 u103 103),Z1409,Z1409⟩,⟨(R u109 Z2321 109),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3245,Z7174,Z3245,Z3245⟩⟩,⟨⟨(R Z533 u12 12),Z4596,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1590 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),Z5859,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3527,Z7536,Z3527,Z3527⟩⟩,⟨⟨Z883,(R (R Z4776 u8 8) u103 103),Z883,Z883⟩,⟨(R u45 Z1873 45),Z5531,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2748,(R (R Z6477 u24 24) u88 88),Z2748,Z2748⟩,⟨Z3718,(R Z7711 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4156,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1292 93),Z5103,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2178 108),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2996 u124 124),Z6853,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z300,Z4419,Z300,Z300⟩,⟨(R u29 Z1477 29),Z5182,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),Z5785,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3284,(R Z7266 u104 104),Z3284,Z3284⟩⟩,⟨⟨Z564,(R (R (R Z4640 u60 60) u103 103) u124 124),Z564,Z564⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5441,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z5984 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3569,Z7618,Z3569,Z3569⟩⟩,⟨⟨(R Z986 u84 84),(R Z4819 u8 8),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1948,(R (R Z5556 u60 60) u124 124),Z1948,Z1948⟩,⟨Z2778,Z6536,Z2778,Z2778⟩,⟨Z3767,Z7754,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4188,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1330,Z5121,Z1330,Z1330⟩,⟨(R u108 Z2225 108),(R (R Z5717 u96 96) u103 103),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3049 u124 124),(R (R Z6947 u24 24) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z380,(R Z4519 u96 96),Z380,Z380⟩,⟨(R u93 Z1497 93),Z5230,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),Z5810,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3333,(R Z7354 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4692,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1782,(R Z5462 u96 96),Z1782,Z1782⟩,⟨(R u113 Z2602 113),Z6154,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3618,(R (R Z7654 u24 24) u88 88),Z3618,Z3618⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4852 u8 8) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1980,Z5579,Z1980,Z1980⟩,⟨Z2820,(R Z6608 u104 104),Z2820,Z2820⟩,⟨Z3873,Z7794,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4236,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1368,(R Z5142 u96 96),Z1368,Z1368⟩,⟨(R u45 Z2301 45),(R Z5734 u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3198,(R (R Z7083 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R Z483 u12 12),(R Z4550 u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1533 93),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u16 Z2451 16),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3422,(R (R (R Z7504 u24 24) u88 88) u104 104),Z3422,Z3422⟩⟩,⟨⟨Z776,(R (R Z4728 u60 60) u124 124),Z776,Z776⟩,⟨Z1830,Z5494,Z1830,Z1830⟩,⟨(R (R Z2676 u84 84) u124 124),Z6393,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3680,(R (R Z7678 u24 24) u88 88),Z3680,Z3680⟩⟩,⟨⟨Z1140,(R (R Z4877 u8 8) u103 103),Z1140,Z1140⟩,⟨Z2036,(R (R (R Z5605 u60 60) u96 96) u124 124),Z2036,Z2036⟩,⟨(R Z2864 u24 24),(R (R Z6794 u24 24) u88 88),(R Z2864 u24 24),(R Z2864 u24 24)⟩,⟨(R Z3980 u8 8),Z7845,(R Z3980 u8 8),(R Z3980 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4006 u8 8) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1146,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1146,Z1146⟩,⟨Z2047,Z5623,Z2047,Z2047⟩,⟨Z2871,(R (R Z6806 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z244,Z4247,Z244,Z244⟩,⟨Z1380,(R Z5147 u96 96),Z1380,Z1380⟩,⟨(R u45 Z2309 45),(R Z5739 u96 96),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3207,Z7091,Z3207,Z3207⟩⟩,⟨⟨Z492,(R Z4558 u103 103),Z492,Z492⟩,⟨Z1553,Z5278,Z1553,Z1553⟩,⟨(R (R Z2485 u80 80) u104 104),Z5843,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3452,(R (R Z7510 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),(R (R Z4757 u8 8) u96 96),(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨Z1847,Z5502,Z1847,Z1847⟩,⟨Z2681,(R (R Z6452 u24 24) u88 88),Z2681,Z2681⟩,⟨Z3688,(R (R Z7687 u24 24) u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4046 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1197 u88 88),Z5088,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2156,(R (R Z5655 u96 96) u103 103),Z2156,Z2156⟩,⟨Z2946,Z6838,Z2946,Z2946⟩⟩,⟨⟨Z287,Z4364,Z287,Z287⟩,⟨Z1414,(R Z5170 u103 103),Z1414,Z1414⟩,⟨(R u109 Z2326 109),Z5759,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3263,Z7209,Z3263,Z3263⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4612 u60 60) u124 124),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1595 93),Z5306,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2518 113),Z5864,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3534,(R (R Z7567 u24 24) u88 88),Z3534,Z3534⟩⟩,⟨⟨(R Z931 u84 84),(R Z4800 u8 8),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 Z1917 109),(R Z5537 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2763,(R (R Z6484 u24 24) u88 88),Z2763,Z2763⟩,⟨Z3735,(R Z7733 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z87,Z4168,Z87,Z87⟩,⟨Z1309,Z5108,Z1309,Z1309⟩,⟨Z2205,(R (R Z5699 u60 60) u124 124),Z2205,Z2205⟩,⟨(R Z3023 u60 60),(R Z6860 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z329,(R (R Z4458 u60 60) u124 124),Z329,Z329⟩,⟨(R u93 Z1486 93),(R (R Z5187 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),(R Z5792 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3304,(R (R Z7308 u24 24) u88 88),Z3304,Z3304⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4655,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1735,Z5449,Z1735,Z1735⟩,⟨(R u113 Z2556 113),Z6008,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3578,(R (R (R Z7635 u24 24) u88 88) u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z4830 u8 8) u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1960,(R Z5564 u103 103),Z1960,Z1960⟩,⟨Z2784,Z6557,Z2784,Z2784⟩,⟨Z3826,(R Z7770 u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4211 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1344,Z5129,Z1344,Z1344⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4528 u96 96),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1502 29),Z5242,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2396 45),(R Z5818 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3352,(R Z7371 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z719 u80 80),Z4706,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1813 u103 103),Z5476,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2613 113),(R Z6203 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3641,(R (R (R Z7661 u24 24) u88 88) u104 104),Z3641,Z3641⟩⟩,⟨⟨Z1105,(R Z4859 u8 8),Z1105,Z1105⟩,⟨Z1990,Z5586,Z1990,Z1990⟩,⟨Z2835,(R Z6619 u104 104),Z2835,Z2835⟩,⟨Z3878,(R Z7806 u104 104),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4016 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1167,(R (R (R Z4898 u8 8) u60 60) u124 124),Z1167,Z1167⟩,⟨(R Z2056 u8 8),(R (R Z5635 u60 60) u124 124),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6815,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z267,Z4318,Z267,Z267⟩,⟨Z1385,Z5158,Z1385,Z1385⟩,⟨(R u109 Z2314 109),(R Z5743 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3216,Z7131,Z3216,Z3216⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4579 u60 60) u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1557 29),Z5283,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2506 113),(R (R Z5850 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3458,Z7516,Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4765 u8 8) u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1854,Z5508,Z1854,Z1854⟩,⟨(R u113 Z2714 113),(R (R Z6460 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3692,Z7696,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4124,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1254,(R Z5094 u103 103),Z1254,Z1254⟩,⟨(R Z2160 u44 44),(R Z5659 u96 96),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2982,Z6843,Z2982,Z2982⟩⟩,⟨⟨Z291,Z4387,Z291,Z291⟩,⟨(R u76 Z1442 76),(R (R Z5175 u60 60) u124 124),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2331 45),(R Z5767 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3268,(R Z7240 u104 104),Z3268,Z3268⟩⟩,⟨⟨(R u76 Z547 76),Z4619,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u16 Z1625 16),(R (R Z5310 u60 60) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2522,Z5868,Z2522,Z2522⟩,⟨Z3540,(R (R Z7575 u24 24) u88 88),Z3540,Z3540⟩⟩,⟨⟨Z936,(R Z4808 u8 8),Z936,Z936⟩,⟨Z1936,(R Z5541 u96 96),Z1936,Z1936⟩,⟨Z2771,(R (R Z6492 u24 24) u88 88),Z2771,Z2771⟩,⟨Z3741,Z7739,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4177 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1316,(R (R Z5112 u60 60) u124 124),Z1316,Z1316⟩,⟨(R Z2212 u44 44),(R (R Z5706 u60 60) u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3042,Z6871,Z3042,Z3042⟩⟩,⟨⟨Z340,(R Z4483 u103 103),Z340,Z340⟩,⟨(R u93 Z1490 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2363 109),Z5800,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3315 u96 96) u124 124),Z7314,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4667,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1761,(R Z5455 u96 96),Z1761,Z1761⟩,⟨Z2575,(R (R Z6056 u24 24) u88 88),Z2575,Z2575⟩,⟨Z3594,(R (R Z7643 u24 24) u88 88),Z3594,Z3594⟩⟩,⟨⟨(R u20 Z1004 20),(R Z4840 u8 8),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1971 u104 104),(R (R Z5569 u60 60) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2795,(R Z6570 u104 104),Z2795,Z2795⟩,⟨Z3831,(R Z7774 u104 104),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4222 u103 103),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1355,Z5133,Z1355,Z1355⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R Z5726 u96 96) u103 103),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3169,Z7004,Z3169,Z3169⟩⟩,⟨⟨(R u65 Z440 65),(R Z4536 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1506 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2411 109),(R Z5824 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3373,Z7492,Z3373,Z3373⟩⟩,⟨⟨Z724,(R (R Z4712 u60 60) u124 124),Z724,Z724⟩,⟨Z1818,(R Z5481 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z6272,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3651,(R (R (R Z7665 u24 24) u88 88) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R Z1118 u24 24),(R Z4866 u8 8),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2000,(R (R Z5595 u60 60) u124 124),Z2000,Z2000⟩,⟨(R Z2839 u103 103),Z6707,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3882,(R Z7813 u104 104),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4027 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1172 u24 24),(R (R (R Z4902 u8 8) u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 Z2090 45),(R (R Z5644 u60 60) u124 124),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u49 Z2895 49),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z276,Z4334,Z276,Z276⟩,⟨Z1395,(R (R Z5162 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u109 Z2318 109),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3235,Z7142,Z3235,Z3235⟩⟩,⟨⟨Z503,(R Z4591 u103 103),Z503,Z503⟩,⟨(R u29 Z1567 29),(R Z5290 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),(R (R Z5854 u60 60) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3469,Z7525,Z3469,Z3469⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4772 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u108 Z1864 108),Z5522,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2734,(R (R Z6472 u24 24) u88 88),Z2734,Z2734⟩,⟨Z3712,(R Z7706 u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4146 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1281 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,(R (R Z5669 u60 60) u124 124),Z2171,Z2171⟩,⟨(R Z2993 u124 124),(R Z6848 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z295,(R (R Z4412 u60 60) u124 124),Z295,Z295⟩,⟨(R u29 Z1473 29),Z5179,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),(R (R Z5780 u60 60) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3278,(R Z7257 u104 104),Z3278,Z3278⟩⟩,⟨⟨Z555,(R Z4633 u103 103),Z555,Z555⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5425,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z5872 u60 60) u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3564,Z7582,Z3564,Z3564⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4815 u8 8) u96 96),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1945,(R (R Z5548 u60 60) u124 124),Z1945,Z1945⟩,⟨Z2775,Z6533,Z2775,Z2775⟩,⟨Z3762,(R Z7745 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4184,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1327,(R Z5116 u96 96),Z1327,Z1327⟩,⟨(R u108 Z2220 108),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3046 u124 124),Z6877,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4503 u60 60) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1494 93),Z5218,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,Z5807,Z2382,Z2382⟩,⟨Z3320,(R (R Z7334 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4684 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1770,(R Z5459 u96 96),Z1770,Z1770⟩,⟨(R u49 Z2587 49),Z6131,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3614,(R (R Z7650 u24 24) u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4849 u8 8) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1975,Z5576,Z1975,Z1975⟩,⟨Z2815,Z6586,Z2815,Z2815⟩,⟨Z3861,Z7785,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4232,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1359,(R Z5139 u96 96),Z1359,Z1359⟩,⟨(R u45 Z2297 45),(R (R Z5730 u96 96) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3182,Z7039,Z3182,Z3182⟩⟩,⟨⟨Z455,(R (R (R Z4544 u60 60) u96 96) u124 124),Z455,Z455⟩,⟨(R u29 Z1510 29),(R Z5262 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2424 109),(R Z5828 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3384,(R (R Z7501 u24 24) u88 88),Z3384,Z3384⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4724 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1824,Z5489,Z1824,Z1824⟩,⟨(R Z2649 u60 60),Z6360,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3675,(R (R Z7675 u24 24) u88 88),Z3675,Z3675⟩⟩,⟨⟨Z1131,(R Z4874 u8 8),Z1131,Z1131⟩,⟨Z2032,(R Z5602 u96 96),Z2032,Z2032⟩,⟨Z2846,Z6759,Z2846,Z2846⟩,⟨Z3886,Z7836,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4039 u8 8) u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1190,(R Z5065 u103 103),Z1190,Z1190⟩,⟨(R u109 Z2122 109),(R (R Z5650 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),(R (R Z6828 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z283,Z4343,Z283,Z283⟩,⟨Z1410,(R Z5166 u103 103),Z1410,Z1410⟩,⟨(R u109 Z2322 109),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3258,(R (R Z7203 u24 24) u88 88),Z3258,Z3258⟩⟩,⟨⟨(R Z536 u12 12),Z4599,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1591 93),Z5302,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2514 113),(R (R Z5860 u60 60) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3528,Z7537,Z3528,Z3528⟩⟩,⟨⟨(R u20 Z894 20),(R Z4779 u8 8),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u45 Z1885 45),(R Z5533 u96 96),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2749,(R (R Z6478 u24 24) u88 88),Z2749,Z2749⟩,⟨Z3719,Z7722,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4159 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1293 93),(R Z5104 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2180,(R (R Z5690 u60 60) u124 124),Z2180,Z2180⟩,⟨(R Z2998 u124 124),Z6854,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z320,(R Z4427 u96 96),Z320,Z320⟩,⟨(R u29 Z1481 29),Z5183,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2339 45),(R (R Z5786 u60 60) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3285 u60 60),(R Z7267 u104 104),(R Z3285 u60 60),(R Z3285 u60 60)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4643 u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5443 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z5986,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3570,Z7620,Z3570,Z3570⟩⟩,⟨⟨Z988,(R (R (R Z4823 u8 8) u60 60) u124 124),Z988,Z988⟩,⟨Z1949,Z5558,Z1949,Z1949⟩,⟨Z2780,(R Z6538 u104 104),Z2780,Z2780⟩,⟨Z3773,Z7756,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4195,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1333,Z5122,Z1333,Z1333⟩,⟨Z2231,(R Z5718 u96 96),Z2231,Z2231⟩,⟨(R Z3050 u124 124),Z6949,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4520 u96 96),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1498 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),(R (R Z5811 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3335,Z7356,Z3335,Z3335⟩⟩,⟨⟨Z671,(R (R Z4698 u60 60) u124 124),Z671,Z671⟩,⟨Z1783,(R Z5463 u96 96),Z1783,Z1783⟩,⟨(R u113 Z2603 113),Z6156,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3619,(R (R Z7655 u24 24) u88 88),Z3619,Z3619⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4854 u8 8) u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1983,Z5580,Z1983,Z1983⟩,⟨Z2822,(R Z6613 u104 104),Z2822,Z2822⟩,⟨Z3874,Z7796,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4240,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1369,(R Z5143 u96 96),Z1369,Z1369⟩,⟨(R u45 Z2302 45),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3199,Z7084,Z3199,Z3199⟩⟩,⟨⟨(R u76 Z486 76),(R Z4551 u96 96),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1534 93),(R Z5266 u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u16 Z2455 16),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3424,(R (R Z7506 u24 24) u88 88),Z3424,Z3424⟩⟩,⟨⟨(R u16 Z780 16),Z4731,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1831,(R (R Z5496 u60 60) u124 124),Z1831,Z1831⟩,⟨(R Z2677 u84 84),(R (R Z6402 u24 24) u88 88),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3682,(R (R Z7680 u24 24) u88 88),Z3682,Z3682⟩⟩,⟨⟨(R Z1142 u88 88),(R (R Z4879 u8 8) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2038,(R Z5606 u96 96),Z2038,Z2038⟩,⟨(R Z2865 u24 24),Z6795,(R Z2865 u24 24),(R Z2865 u24 24)⟩,⟨(R Z3983 u8 8),Z7851,(R Z3983 u8 8),(R Z3983 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4007 u8 8) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1147 u88 88),(R Z4888 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2051,(R Z5627 u103 103),Z2051,Z2051⟩,⟨Z2877,Z6807,Z2877,Z2877⟩⟩,⟨⟨Z247,Z4248,Z247,Z247⟩,⟨Z1381,(R (R Z5154 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u45 Z2310 45),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3208,Z7092,Z3208,Z3208⟩⟩,⟨⟨(R u76 Z496 76),(R Z4559 u103 103),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1554 29),Z5280,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),(R (R Z5844 u60 60) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3454,(R (R Z7511 u24 24) u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),(R Z4758 u8 8),(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨Z1848,(R (R Z5503 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u49 Z2682 49),(R (R Z6454 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3689,Z7688,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4047 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1198 u88 88),Z5090,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2157 u44 44),(R Z5656 u96 96),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2965,Z6839,Z2965,Z2965⟩⟩,⟨⟨Z288,Z4367,Z288,Z288⟩,⟨(R u20 Z1415 20),(R Z5171 u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2328 109),Z5760,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3264,(R (R Z7229 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u76 Z544 76),Z4615,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R Z1604 u96 96),(R (R Z5307 u60 60) u124 124),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u113 Z2519 113),Z5865,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3536,(R (R Z7568 u24 24) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4802 u8 8) u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1920 u103 103),(R Z5538 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2764,(R (R Z6486 u24 24) u88 88),Z2764,Z2764⟩,⟨Z3737,Z7735,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z88,Z4170,Z88,Z88⟩,⟨Z1310,Z5109,Z1310,Z1310⟩,⟨Z2209,Z5701,Z2209,Z2209⟩,⟨Z3037,(R Z6861 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z331,(R (R Z4459 u60 60) u124 124),Z331,Z331⟩,⟨(R u93 Z1487 93),Z5188,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7309,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z4662 u60 60) u124 124),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1756,(R (R Z5451 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z6012,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3589,(R (R Z7637 u24 24) u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u20 Z998 20),(R (R (R Z4835 u8 8) u60 60) u124 124),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1967,(R Z5565 u103 103),Z1967,Z1967⟩,⟨Z2785,Z6559,Z2785,Z2785⟩,⟨Z3827,(R Z7771 u104 104),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z139,(R Z4212 u96 96),Z139,Z139⟩,⟨Z1348,(R Z5130 u103 103),Z1348,Z1348⟩,⟨(R u108 Z2273 108),(R Z5723 u96 96),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6981 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4532 u96 96),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1503 29),Z5243,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2397 45),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3353,Z7395,Z3353,Z3353⟩⟩,⟨⟨(R Z720 u80 80),Z4707,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1814 u103 103),(R (R Z5478 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2614 113),Z6224,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3642,(R (R (R Z7662 u24 24) u88 88) u104 104),Z3642,Z3642⟩⟩,⟨⟨Z1114,(R (R Z4860 u8 8) u103 103),Z1114,Z1114⟩,⟨Z1996,(R Z5587 u96 96),Z1996,Z1996⟩,⟨(R Z2836 u103 103),Z6701,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3879,(R Z7807 u104 104),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4019 u8 8) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1169 u24 24),(R Z4899 u8 8),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2083,Z5638,Z2083,Z2083⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z6818 u24 24) u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z269 u8 8),Z4319,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1388,Z5159,Z1388,Z1388⟩,⟨(R u109 Z2315 109),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3232,(R Z7137 u104 104),Z3232,Z3232⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4580 u60 60) u124 124),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1564 29),(R Z5287 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),(R (R Z5851 u60 60) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3460,Z7519,Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4767 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u108 Z1858 108),Z5516,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2719 113),(R (R (R Z6462 u24 24) u88 88) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3707,(R Z7697 u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4130,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1255 29),Z5095,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2162 u44 44),(R (R (R Z5660 u60 60) u96 96) u124 124),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2989,Z6845,Z2989,Z2989⟩⟩,⟨⟨Z292,(R Z4391 u103 103),Z292,Z292⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z5176,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2332 45),(R (R Z5771 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3272,Z7248,Z3272,Z3272⟩⟩,⟨⟨(R u76 Z548 76),(R Z4627 u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R Z1628 u24 24),(R (R Z5311 u60 60) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2523 49),(R (R Z5869 u60 60) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3542,(R (R Z7576 u24 24) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u20 Z941 20),(R Z4809 u8 8),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1937,(R Z5543 u103 103),Z1937,Z1937⟩,⟨Z2772,Z6496,Z2772,Z2772⟩,⟨Z3756,Z7740,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4178 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1321,Z5113,Z1321,Z1321⟩,⟨(R Z2214 u44 44),(R Z5708 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3043,Z6872,Z3043,Z3043⟩⟩,⟨⟨Z343,Z4487,Z343,Z343⟩,⟨(R u93 Z1491 93),Z5192,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),Z5801,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7317,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4671,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1762,(R (R Z5456 u96 96) u103 103),Z1762,Z1762⟩,⟨(R u49 Z2577 49),Z6080,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3595,(R (R (R Z7644 u24 24) u88 88) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u20 Z1005 20),(R (R Z4841 u8 8) u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1972 u104 104),Z5572,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2796,(R Z6572 u104 104),Z2796,Z2796⟩,⟨Z3852,(R Z7775 u104 104),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4223 u103 103),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1356,(R (R Z5135 u60 60) u124 124),Z1356,Z1356⟩,⟨(R u108 (R u76 Z2283 76) 108),(R (R Z5727 u96 96) u103 103),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3179,(R Z7010 u104 104),Z3179,Z3179⟩⟩,⟨⟨(R u65 Z446 65),(R Z4540 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1507 29),(R Z5259 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2412 109),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3375,Z7495,Z3375,Z3375⟩⟩,⟨⟨(R u16 Z729 16),Z4716,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1819,(R Z5483 u103 103),Z1819,Z1819⟩,⟨Z2626,(R (R Z6354 u24 24) u88 88),Z2626,Z2626⟩,⟨Z3671,(R (R (R Z7666 u24 24) u88 88) u104 104),Z3671,Z3671⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4869 u8 8),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2001,(R Z5599 u96 96),Z2001,Z2001⟩,⟨Z2840,Z6709,Z2840,Z2840⟩,⟨Z3883,(R Z7814 u104 104),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4035 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1173 u24 24),(R Z4903 u8 8),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2115 109),Z5645,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),(R (R Z6823 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z277,Z4335,Z277,Z277⟩,⟨Z1402,Z5163,Z1402,Z1402⟩,⟨(R u109 Z2319 109),(R Z5748 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3237,(R Z7146 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z512,(R Z4592 u103 103),Z512,Z512⟩,⟨(R u29 Z1568 29),Z5294,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2511 113),Z5856,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3471,Z7533,Z3471,Z3471⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4773 u8 8) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1867 u104 104),Z5527,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2737,(R (R Z6474 u24 24) u88 88),Z2737,Z2737⟩,⟨Z3715,(R Z7709 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4147 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1286 93),Z5100,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2176 108),(R (R Z5677 u60 60) u124 124),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2994 u124 124),Z6850,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z296,Z4415,Z296,Z296⟩,⟨(R u29 Z1474 29),(R (R Z5180 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2336 45),Z5782,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3279,Z7259,Z3279,Z3279⟩⟩,⟨⟨Z556,(R Z4636 u103 103),Z556,Z556⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5438,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z5974,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3566,Z7603,Z3566,Z3566⟩⟩,⟨⟨(R Z984 u84 84),(R Z4817 u8 8),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1946,Z5550,Z1946,Z1946⟩,⟨Z2776,Z6534,Z2776,Z2776⟩,⟨Z3763,(R Z7746 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4186,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1328,Z5118,Z1328,Z1328⟩,⟨(R u108 Z2223 108),(R Z5715 u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3047 u124 124),Z6887,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4504 u60 60) u124 124),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1495 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),(R (R Z5808 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3323,(R (R Z7339 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4687,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1771,(R Z5460 u96 96),Z1771,Z1771⟩,⟨(R u49 Z2589 49),Z6134,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3615,(R (R Z7651 u24 24) u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4850 u8 8) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1976 u104 104),Z5577,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2817,Z6587,Z2817,Z2817⟩,⟨Z3866,Z7786,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4234,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1360,(R (R Z5140 u96 96) u103 103),Z1360,Z1360⟩,⟨(R u45 Z2298 45),(R (R Z5731 u96 96) u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3183,Z7054,Z3183,Z3183⟩⟩,⟨⟨Z459,(R Z4547 u96 96),Z459,Z459⟩,⟨(R u93 Z1531 93),(R Z5263 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2433 u103 103),(R (R (R Z5829 u60 60) u103 103) u124 124),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3386,(R (R Z7502 u24 24) u88 88),Z3386,Z3386⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4726 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1825,(R (R Z5491 u60 60) u124 124),Z1825,Z1825⟩,⟨Z2660,Z6378,Z2660,Z2660⟩,⟨Z3677,(R (R Z7676 u24 24) u88 88),Z3677,Z3677⟩⟩,⟨⟨Z1138,(R Z4875 u8 8),Z1138,Z1138⟩,⟨Z2033,(R Z5603 u96 96),Z2033,Z2033⟩,⟨Z2852,Z6774,Z2852,Z2852⟩,⟨Z3890,Z7839,Z3890,Z3890⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4040 u8 8) u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1193,Z5069,Z1193,Z1193⟩,⟨(R u109 Z2128 109),(R (R Z5651 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),(R Z6831 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z284,Z4351,Z284,Z284⟩,⟨Z1411,(R Z5167 u103 103),Z1411,Z1411⟩,⟨(R u109 Z2323 109),(R Z5752 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3259,Z7204,Z3259,Z3259⟩⟩,⟨⟨(R u76 Z539 76),Z4603,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1592 93),Z5303,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2515 113),(R (R Z5861 u60 60) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3530,Z7552,Z3530,Z3530⟩⟩,⟨⟨Z926,(R (R (R Z4781 u8 8) u60 60) u124 124),Z926,Z926⟩,⟨(R u45 Z1886 45),(R (R Z5534 u96 96) u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2750,(R (R Z6479 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3721,Z7730,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4160 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1299 93),Z5105,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2182,Z5692,Z2182,Z2182⟩,⟨Z2999,Z6855,Z2999,Z2999⟩⟩,⟨⟨(R Z321 u8 8),(R Z4428 u96 96),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1483 29),(R (R Z5184 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2356 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3292,(R Z7269 u104 104),Z3292,Z3292⟩⟩,⟨⟨(R u76 Z594 76),(R Z4647 u103 103),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5444,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z5992,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3572,Z7630,Z3572,Z3572⟩⟩,⟨⟨(R u20 Z991 20),(R Z4824 u8 8),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1950,(R Z5559 u103 103),Z1950,Z1950⟩,⟨Z2781,(R Z6540 u104 104),Z2781,Z2781⟩,⟨Z3794,Z7757,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4196,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1335,(R (R Z5124 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2235,(R Z5719 u96 96),Z2235,Z2235⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6950,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4522 u96 96) u103 103),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1499 93),(R Z5236 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2393 45),(R (R Z5814 u60 60) u124 124),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3337,(R Z7362 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4699 u60 60) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1788,(R (R Z5470 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u113 Z2604 113),Z6180,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3620,(R (R Z7657 u24 24) u88 88),Z3620,Z3620⟩⟩,⟨⟨Z1091,(R (R (R (R Z4856 u8 8) u60 60) u96 96) u124 124),Z1091,Z1091⟩,⟨Z1984,(R (R Z5581 u60 60) u124 124),Z1984,Z1984⟩,⟨Z2828,(R Z6614 u104 104),Z2828,Z2828⟩,⟨Z3875,(R Z7803 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4242 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1370,(R Z5144 u96 96),Z1370,Z1370⟩,⟨(R u45 Z2303 45),(R Z5736 u96 96),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3203,Z7085,Z3203,Z3203⟩⟩,⟨⟨(R u76 Z488 76),(R Z4552 u96 96),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1535 93),(R Z5269 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2456 u44 44),(R (R (R Z5836 u60 60) u103 103) u124 124),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3427,(R (R Z7507 u24 24) u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u16 Z781 16),(R Z4751 u8 8),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1834,Z5499,Z1834,Z1834⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z6404 u24 24) u88 88),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3683,(R (R Z7681 u24 24) u88 88),Z3683,Z3683⟩⟩,⟨⟨(R Z1143 u88 88),(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2041,(R Z5607 u96 96),Z2041,Z2041⟩,⟨(R Z2866 u24 24),Z6800,(R Z2866 u24 24),(R Z2866 u24 24)⟩,(R Z3984 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4008 u8 8) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1148,(R (R (R Z4891 u8 8) u60 60) u124 124),Z1148,Z1148⟩,⟨(R Z2053 u8 8),(R (R (R Z5629 u60 60) u103 103) u124 124),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R Z2887 u104 104),Z6812,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z256,Z4250,Z256,Z256⟩,⟨Z1383,Z5155,Z1383,Z1383⟩,⟨(R u45 Z2312 45),(R Z5741 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3209,Z7128,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z497 76),(R Z4560 u103 103),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1555 29),Z5281,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2494 49),Z5846,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3455,Z7512,Z3455,Z3455⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),(R (R Z4760 u8 8) u103 103),(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R u108 Z1852 108),(R (R Z5506 u60 60) u124 124),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2708 113),(R (R Z6456 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3690,(R Z7689 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4048 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1199 u88 88),(R Z5091 u96 96),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2158 u44 44),(R Z5657 u96 96),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2978,(R Z6840 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z289,(R Z4378 u96 96),Z289,Z289⟩,⟨(R u20 Z1418 20),Z5172,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2329,(R Z5764 u103 103),Z2329,Z2329⟩,⟨Z3266,(R (R Z7232 u24 24) u88 88),Z3266,Z3266⟩⟩,⟨⟨(R u76 Z545 76),Z4616,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u16 Z1616 16),Z5308,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u113 Z2520 113),(R (R Z5866 u60 60) u124 124),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3538,(R (R (R Z7570 u24 24) u88 88) u104 104),Z3538,Z3538⟩⟩,⟨⟨(R Z933 u84 84),(R Z4804 u8 8),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1924,(R (R (R Z5539 u60 60) u96 96) u124 124),Z1924,Z1924⟩,⟨Z2768,(R (R Z6488 u24 24) u88 88),Z2768,Z2768⟩,⟨Z3738,Z7736,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4172,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1311,Z5110,Z1311,Z1311⟩,⟨(R Z2210 u44 44),(R (R Z5702 u60 60) u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3038,(R Z6862 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z332,(R (R Z4460 u60 60) u124 124),Z332,Z332⟩,⟨(R u93 Z1488 93),Z5189,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2361 109),(R Z5795 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3313 u96 96) u124 124),Z7310,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z4663 u60 60) u124 124),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1759,Z5453,Z1759,Z1759⟩,⟨(R u113 Z2558 113),Z6021,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3591,(R (R Z7640 u24 24) u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u20 Z999 20),(R Z4836 u8 8),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1968,Z5566,Z1968,Z1968⟩,⟨Z2786,Z6561,Z2786,Z2786⟩,⟨Z3829,(R Z7772 u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z141,Z4219,Z141,Z141⟩,⟨Z1351,Z5131,Z1351,Z1351⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5724 u96 96),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6993 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4534 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1504 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2398 45),(R Z5822 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3359,(R (R Z7489 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4710 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1815,Z5479,Z1815,Z1815⟩,⟨(R u113 Z2615 113),(R (R Z6246 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3644,(R (R (R Z7663 u24 24) u88 88) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4864 u8 8),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1998,(R Z5590 u103 103),Z1998,Z1998⟩,⟨(R Z2837 u103 103),Z6704,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3880,(R Z7809 u104 104),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4020 u8 8) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1170 u24 24),(R Z4900 u8 8),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 Z2084 45),(R (R Z5640 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z6819 u24 24) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4327 u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1391,Z5160,Z1391,Z1391⟩,⟨(R u109 Z2316 109),(R Z5745 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3233,Z7139,Z3233,Z3233⟩⟩,⟨⟨(R u76 Z501 76),Z4587,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1565 29),(R Z5288 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),Z5852,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3465,Z7520,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4770 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u108 Z1859 108),(R (R Z5518 u60 60) u124 124),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2720 113),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3708,Z7703,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4132,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1266 29),Z5096,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u108 Z2164 108),(R Z5662 u96 96),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2990,Z6846,Z2990,Z2990⟩⟩,⟨⟨Z293,(R Z4392 u103 103),Z293,Z293⟩,⟨(R u29 Z1469 29),Z5177,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2333 45),(R (R Z5776 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3273,(R Z7249 u104 104),Z3273,Z3273⟩⟩,⟨⟨Z550,(R Z4630 u103 103),Z550,Z550⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5312,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z5870 u60 60) u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3543,(R (R Z7577 u24 24) u88 88),Z3543,Z3543⟩⟩,⟨⟨Z979,(R (R (R Z4810 u8 8) u60 60) u124 124),Z979,Z979⟩,⟨Z1940,Z5545,Z1940,Z1940⟩,⟨Z2773,Z6510,Z2773,Z2773⟩,⟨Z3758,(R Z7742 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4179 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1322,Z5114,Z1322,Z1322⟩,⟨(R u108 Z2217 108),(R (R Z5709 u96 96) u103 103),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3044,Z6873,Z3044,Z3044⟩⟩,⟨⟨(R Z348 u103 103),Z4495,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1492 93),Z5215,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2365 109),Z5802,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3317,(R (R Z7320 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4682 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1763,(R Z5457 u96 96),Z1763,Z1763⟩,⟨(R u49 Z2578 49),(R (R Z6122 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3596,(R (R Z7646 u24 24) u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u20 Z1009 20),(R Z4844 u8 8),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1973 u104 104),(R (R Z5574 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2797,Z6578,Z2797,Z2797⟩,⟨Z3854,Z7782,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4224 u103 103),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1357,Z5136,Z1357,Z1357⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R Z5728 u96 96) u103 103),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3180,(R Z7011 u104 104),Z3180,Z3180⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4542 u60 60) u96 96) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1508 29),(R (R Z5260 u96 96) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2420 109),(R Z5826 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3376,Z7496,Z3376,Z3376⟩⟩,⟨⟨Z750,(R (R Z4722 u60 60) u124 124),Z750,Z750⟩,⟨Z1821,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1821,Z1821⟩,⟨Z2628,(R (R Z6356 u24 24) u88 88),Z2628,Z2628⟩,⟨Z3672,(R (R Z7673 u24 24) u88 88),Z3672,Z3672⟩⟩,⟨⟨Z1120,(R Z4872 u8 8),Z1120,Z1120⟩,⟨Z2002,(R (R Z5600 u96 96) u103 103),Z2002,Z2002⟩,⟨Z2841,Z6726,Z2841,Z2841⟩,⟨Z3884,(R Z7816 u104 104),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4036 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1174,Z5060,Z1174,Z1174⟩,⟨(R u109 Z2116 109),Z5646,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),(R (R Z6826 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z281,Z4336,Z281,Z281⟩,⟨Z1407,Z5164,Z1407,Z1407⟩,⟨(R u109 Z2320 109),(R Z5749 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3242,(R Z7151 u104 104),Z3242,Z3242⟩⟩,⟨⟨Z531,Z4595,Z531,Z531⟩,⟨(R u29 Z1569 29),(R (R Z5295 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2512 113),(R (R Z5857 u60 60) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3472,Z7535,Z3472,Z3472⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4775 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1871,(R (R Z5529 u60 60) u124 124),Z1871,Z1871⟩,⟨Z2746,(R (R Z6476 u24 24) u88 88),Z2746,Z2746⟩,⟨Z3716,(R Z7710 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4148 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1287 93),Z5101,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2177 108),(R Z5682 u103 103),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z2995 u124 124),Z6851,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z298,Z4418,Z298,Z298⟩,⟨(R u29 Z1475 29),Z5181,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2337 45),(R (R Z5783 u60 60) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3280,Z7263,Z3280,Z3280⟩⟩,⟨⟨Z557,(R (R (R Z4639 u60 60) u103 103) u124 124),Z557,Z557⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5440 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z5982 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3568,(R Z7610 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4818 u8 8) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1947,(R Z5551 u103 103),Z1947,Z1947⟩,⟨Z2777,Z6535,Z2777,Z2777⟩,⟨Z3764,(R Z7747 u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4187,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1329,(R Z5119 u103 103),Z1329,Z1329⟩,⟨(R u108 Z2224 108),(R Z5716 u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3048 u124 124),Z6918,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z352 u103 103),Z4507,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1496 93),(R Z5227 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2384 45),Z5809,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3325,Z7353,Z3325,Z3325⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4691,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1772,(R (R (R Z5461 u60 60) u96 96) u124 124),Z1772,Z1772⟩,⟨(R u49 Z2591 49),(R Z6138 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3617,(R (R (R Z7652 u24 24) u88 88) u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4851 u8 8) u96 96) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1978,(R (R Z5578 u60 60) u124 124),Z1978,Z1978⟩,⟨Z2818,(R Z6606 u104 104),Z2818,Z2818⟩,⟨Z3868,Z7792,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4235,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1362,(R Z5141 u96 96),Z1362,Z1362⟩,⟨(R u45 Z2299 45),(R Z5732 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3195,Z7082,Z3195,Z3195⟩⟩,⟨⟨Z478,(R Z4548 u96 96),Z478,Z478⟩,⟨(R u93 Z1532 93),(R Z5264 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,(R Z5831 u103 103),Z2435,Z2435⟩,⟨Z3413,(R (R Z7503 u24 24) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4727 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1828,Z5493,Z1828,Z1828⟩,⟨(R Z2675 u124 124),Z6392,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3679,(R (R Z7677 u24 24) u88 88),Z3679,Z3679⟩⟩,⟨⟨Z1139,(R (R Z4876 u8 8) u103 103),Z1139,Z1139⟩,⟨Z2035,(R Z5604 u96 96),Z2035,Z2035⟩,⟨Z2854,Z6793,Z2854,Z2854⟩,⟨(R Z3979 u8 8),Z7841,(R Z3979 u8 8),(R Z3979 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4043 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1195 u88 88),(R (R Z5070 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2133,(R Z5653 u96 96),Z2133,Z2133⟩,⟨(R u113 Z2939 113),Z6833,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z285,Z4356,Z285,Z285⟩,⟨Z1412,(R Z5168 u103 103),Z1412,Z1412⟩,⟨(R u109 Z2324 109),(R Z5753 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3260,Z7205,Z3260,Z3260⟩⟩,⟨⟨(R u76 Z541 76),Z4608,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1593 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2516 113),Z5862,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3531,Z7554,Z3531,Z3531⟩⟩,⟨⟨Z927,(R Z4783 u8 8),Z927,Z927⟩,⟨(R u109 Z1905 109),(R Z5535 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,(R (R Z6480 u24 24) u88 88),Z2754,Z2754⟩,⟨Z3722,Z7731,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4164,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1304,Z5106,Z1304,Z1304⟩,⟨Z2187,(R (R Z5695 u60 60) u124 124),Z2187,Z2187⟩,⟨Z3018,(R Z6857 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z322 u8 8),Z4435,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1484 93),Z5185,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),Z5788,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3293,(R Z7270 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4648 u103 103),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1712,Z5445,Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z5996,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3575,(R (R Z7633 u24 24) u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z4827 u8 8) u96 96),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1956,(R Z5561 u103 103),Z1956,Z1956⟩,⟨Z2782,Z6546,Z2782,Z2782⟩,⟨Z3799,Z7758,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4203,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1342,Z5126,Z1342,Z1342⟩,⟨Z2241,(R Z5720 u96 96),Z2241,Z2241⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6953,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4524 u96 96) u103 103),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1500,Z5238,Z1500,Z1500⟩,⟨(R u45 Z2394 45),(R (R Z5815 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3339,Z7364,Z3339,Z3339⟩⟩,⟨⟨Z696,(R (R Z4700 u60 60) u124 124),Z696,Z696⟩,⟨Z1789,Z5471,Z1789,Z1789⟩,⟨(R u113 Z2605 113),(R (R Z6186 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3633,(R (R Z7658 u24 24) u88 88),Z3633,Z3633⟩⟩,⟨⟨Z1095,(R (R Z4857 u8 8) u96 96),Z1095,Z1095⟩,⟨Z1987,(R (R Z5584 u60 60) u124 124),Z1987,Z1987⟩,⟨Z2831,(R Z6615 u104 104),Z2831,Z2831⟩,⟨Z3876,(R Z7804 u104 104),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4243 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1374,(R (R (R Z5145 u60 60) u96 96) u124 124),Z1374,Z1374⟩,⟨(R u45 Z2305 45),(R Z5737 u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3205,Z7086,Z3205,Z3205⟩⟩,⟨⟨(R u76 Z489 76),Z4556,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1536 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u108 Z2467 108),(R Z5837 u103 103),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3430,(R (R Z7508 u24 24) u88 88),Z3430,Z3430⟩⟩,⟨⟨(R u16 Z787 16),(R Z4755 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1837,(R (R Z5500 u60 60) u124 124),Z1837,Z1837⟩,⟨(R (R Z2679 u84 84) u124 124),Z6412,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3684,(R (R Z7684 u24 24) u88 88),Z3684,Z3684⟩⟩,⟨⟨(R Z1144 u88 88),(R (R Z4881 u8 8) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2042,(R (R Z5614 u60 60) u124 124),Z2042,Z2042⟩,⟨Z2867,Z6801,Z2867,Z2867⟩,(R Z3991 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28171 ok28171)
