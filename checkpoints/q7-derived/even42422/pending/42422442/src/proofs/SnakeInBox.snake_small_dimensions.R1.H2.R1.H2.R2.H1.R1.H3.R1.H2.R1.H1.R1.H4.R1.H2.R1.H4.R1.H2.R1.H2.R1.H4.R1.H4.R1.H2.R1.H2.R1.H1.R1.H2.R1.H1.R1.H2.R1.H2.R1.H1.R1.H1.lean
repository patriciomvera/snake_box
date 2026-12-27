import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s29627 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506487) (lf 155653) (lf 155653)) (node (lf 125356406513796) (lf 116560312827956) (lf 125356406513796) (lf 125356406513796)) (node (lf 127008023060679) (lf 1071984265065775208) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 7305739405685070168100) (lf 7852597349) (lf 7852597349))) (node (node (lf 109961364447364) (lf 3457393) (lf 109961364447364) (lf 109961364447364)) (node (lf 96218744414351) (lf 1130531058946473992) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082829) (lf 1153012773199069192) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016382146554406048989228) (lf 9076861025044543668262) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117110136283283) (lf 138550008840236) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091735) (lf 891797948437413910) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 140746884317196) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896691) (lf 9076861041537218084932) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759285257) (lf 7896161310237346398232) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150015983770) (lf 1044936279022436408) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827019) (lf 828743701202665492) (lf 1827019) (lf 1827019)) (lf 139104664527037))) (node (node (node (lf 1409392645) (lf 3260741) (lf 1409392645) (lf 1409392645)) (node (lf 7046897703) (lf 138551351017536) (lf 7046897703) (lf 7046897703)) (node (lf 44535120453641) (lf 1130537662861443182) (lf 44535120453641) (lf 44535120453641)) (node (lf 9003074085041038983332) (lf 8560181053094384680996) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887797112474035109892) (lf 3416479) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7717953587) (lf 1130531059214909452) (lf 7717953587) (lf 7717953587)) (node (lf 7449747527) (lf 7674737322161552801800) (lf 7449747527) (lf 7449747527)) (node (lf 9298240007368016167116) (lf 9002902921859335503928) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7822230220957885309060) (lf 109963377180726) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515577) (lf 891802896575283236) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 7231862345302922264590) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706483601589) (lf 9003056051943247773766) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 101165338640520) (lf 8265060165114212745244) (lf 101165338640520) (lf 101165338640520)) (node (lf 12685058221) (lf 1130531062973005892) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 6789140491931134230550) (lf 6241820701) (lf 6241820701)) (lf 3195139))) (node (node (node (lf 1006706695) (lf 3244369) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964965) (lf 9298122900026426048596) (lf 59926403964965) (lf 59926403964965)) (node (lf 110514274869385) (lf 8559955857719852957704) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 140748494929956) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154370575) (lf 123155503644696) (lf 3154370575) (lf 3154370575)) (node (lf 101716973740197) (lf 936833944174329870) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192781) (lf 9003056017858387312648) (lf 62128917192781) (lf 62128917192781)) (node (lf 131957436235950) (lf 9003056044246666379320) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 100615985504407) (lf 116561923440716) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719541) (lf 140748495478820) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108003719927611542) (lf 1153022669206519822) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135805928259798) (lf 1062977062656868440) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 990878240020267148) (lf 8265060166213724373022) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292319) (lf 1130534361642156102) (lf 12819292319) (lf 12819292319)) (node (lf 6510338079) (lf 1153022669743390742) (lf 6510338079) (lf 6510338079)) (lf 3162383))) (node (node (node (lf 13355835527) (lf 3490139) (lf 13355835527) (lf 13355835527)) (node (lf 15906218125) (lf 698140414741495816) (lf 15906218125) (lf 15906218125)) (node (lf 15772262603) (lf 7305649318299359805448) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 9076626837863919976486) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161207443) (lf 94568603549726) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 828747553519894548) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 1153012773467504652) (lf 16309215443) (lf 16309215443)) (node (lf 16175194345) (lf 936856480538820676) (lf 16175194345) (lf 16175194345))) (node (node (lf 7896026205551489900678) (lf 1966192) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 94905178124558540946620442) (lf 1071947981182058534) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288969) (lf 8781695092272004923406) (lf 6510288969) (lf 6510288969)) (node (lf 1693418338862694456) (lf 9076861061328427384936) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 6509813785) (lf 8265096202707324796972) (lf 6509813785) (lf 6509813785)) (node (lf 11953940561512800755716) (lf 1130538760359821392) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 140752589668572) (lf 8707908120375079010326) (lf 140752589668572) (lf 140752589668572)) (lf 3326247)))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109417990) (lf 8265006136212335362102) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 126458200129735) (lf 1108013062084804712) (lf 126458200129735) (lf 126458200129735)) (node (lf 7852564549) (lf 8707691955289546227748) (lf 7852564549) (lf 7852564549))) (node (node (lf 5033287691) (lf 3252619) (lf 5033287691) (lf 5033287691)) (node (lf 16174669997) (lf 1130534357481406472) (lf 16174669997) (lf 16174669997)) (node (lf 130306155323589) (lf 828737104132898824) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 7305793459875714990136) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516071190661) (lf 109962840309806) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669463) (lf 1062934734277804054) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470204565) (lf 9003074034455920082956) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 8560226107782356140102) (lf 16577880243) (lf 16577880243))) (node (node (lf 5972893705) (lf 131951596797976) (lf 5972893705) (lf 5972893705)) (node (lf 4362575901) (lf 1071957876786708536) (lf 4362575901) (lf 4362575901)) (node (lf 2056403) (lf 1153022669609173012) (lf 2056403) (lf 2056403)) (lf 9335178535360133824700))) (node (node (node (lf 9463472261) (lf 3211591) (lf 9463472261) (lf 9463472261)) (node (lf 7046733833) (lf 9298077857433082495048) (lf 7046733833) (lf 7046733833)) (node (lf 48933703852101) (lf 140753461534830) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274535) (lf 9076689887159191650340) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093899) (lf 3539325) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282388627) (lf 1107970729880502284) (lf 12282388627) (lf 12282388627)) (node (lf 6375923727) (lf 1153030365385375752) (lf 6375923727) (lf 6375923727)) (node (lf 9298226494919463764140) (lf 8707800052675719594040) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 47832447000599) (lf 131953610063926) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558553) (lf 936838890701586468) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038939215151126) (lf 8560027918612425900046) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134705544077493) (lf 1062963868517204048) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 221195) (lf 8264916051025648255006) (lf 221195) (lf 221195)) (node (lf 16980091053) (lf 1098986071620747332) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 8560027923010472411158) (lf 15101305045) (lf 15101305045)) (lf 3449251))) (node (node (node (lf 1543626759) (lf 3539285) (lf 1543626759) (lf 1543626759)) (node (lf 11068532857727317475340) (lf 131955623329876) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107132035269) (lf 6789077433839769534472) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 9076843009546522525732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 783713206178758790) (lf 86871887822876) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573477) (lf 1130531059349127182) (lf 134702322573477) (lf 134702322573477)) (node (lf 132506252353741) (lf 9076861008551869251592) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946257) (lf 9003074058645175894072) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782161559) (lf 138552156323916) (lf 118209782161559) (lf 118209782161559)) (node (lf 864792845495992472) (lf 882796796832153638) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48934106603593) (lf 7674737325460087685134) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805122822326) (lf 140753058463832) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1302559) (lf 116558836432926) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 140754334302278) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321431) (lf 9076680872263355498518) (lf 15101321431) (lf 15101321431)) (lf 3162391))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 1130494775062216712) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 8707601867903835865096) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 8560172046994641551398) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190542357) (lf 105563719991326) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 137998642118676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1744981) (lf 8707691942095406694412) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 1153035866970128452) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13745439023113) (lf 7895918115857467949080) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 1107976778201088038) (lf 1548443) (lf 1548443)) (node (lf 761939) (lf 9076897040647423164430) (lf 761939) (lf 761939)) (node (lf 2072827) (lf 1153056760107286632) (lf 2072827) (lf 2072827))) (node (node (lf 6510092317) (lf 7896026214343152943150) (lf 6510092317) (lf 6510092317)) (node (lf 112713432342661) (lf 127551604064344) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 1153055655092715542) (lf 843877) (lf 843877)) (lf 3457325)))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (node (lf 126456052433063) (lf 117659958689846) (lf 126456052433063) (lf 126456052433063)) (node (lf 126458200121478) (lf 1071986464089030764) (lf 126458200121478) (lf 126458200121478)) (node (lf 15638241477) (lf 1153022670682914852) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 131954281660588) (lf 1130538755527983112) (lf 131954281660588) (lf 131954281660588)) (node (lf 121509793800333) (lf 1153022668803866632) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823917) (lf 8707746009480191049784) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108525670533) (lf 1425454) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322663) (lf 1107967979960582166) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098995421161226388) (lf 6051207674188580175886) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389566579) (lf 1153035867104346182) (lf 8389566579) (lf 8389566579))) (node (node (lf 84122774184073) (lf 6641602571436743295004) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107765) (lf 140749837656120) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 8560181044298291658772) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141303419248833))) (node (node (node (lf 10000375941) (lf 3342663) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 8265105225299742343240) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 140754334695542) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798663) (lf 8707800041680603316260) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835717) (lf 94568200896536) (lf 112711552835717) (lf 112711552835717)) (node (lf 29140480991253) (lf 698140415144149006) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322920488879407054862) (lf 9076734907762302648328) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7449960495) (lf 1044936275599753272) (lf 7449960495) (lf 7449960495))) (node (node (lf 84023517438318590189256710) (lf 123158187999296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737953542169) (lf 1044925283906158628) (lf 35737953542169) (lf 35737953542169)) (node (lf 118211661586583) (lf 1153011674090078222) (lf 118211661586583) (lf 118211661586583)) (node (lf 1103514964915290292) (lf 140751447720016) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269899) (lf 7822230222052832739358) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 1130517868967493702) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 8560036930209727168534) (lf 14832804045) (lf 14832804045)) (lf 3211529))) (node (node (node (lf 4764917767) (lf 3490135) (lf 4764917767) (lf 4764917767)) (node (lf 11611234469) (lf 138553498501216) (lf 11611234469) (lf 11611234469)) (node (lf 1044949476249747652) (lf 675614716802023432) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7584161865) (lf 1153055656032239652) (lf 7584161865) (lf 7584161865))) (node (node (lf 95668115988614) (lf 105563585773596) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702859493557) (lf 1071934784895041550) (lf 134702859493557) (lf 134702859493557)) (node (lf 131956429430988) (lf 6051171644292049518604) (lf 131956429430988) (lf 131956429430988)) (node (lf 1657386792662171728) (lf 1153055657374416952) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 100615985488007) (lf 138552693194836) (lf 100615985488007) (lf 100615985488007)) (node (lf 105565532897432) (lf 936839992360697894) (lf 105565532897432) (lf 105565532897432)) (node (lf 53332287348761) (lf 936826793724870670) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986913337) (lf 1099009158747635800) (lf 7986913337) (lf 7986913337))) (node (node (lf 999886538786652302) (lf 7527082324569524437036) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17248559293) (lf 138002668650576) (lf 17248559293) (lf 17248559293)) (node (lf 6510321753) (lf 1153030366324899862) (lf 6510321753) (lf 6510321753)) (lf 3359007))) (node (node (node (lf 9740205143286557491204) (lf 3162467) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745452175) (lf 1130511267736879112) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162573) (lf 6789149491433807593480) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 1044926379995103270) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83418980840616371656237074) (lf 123155906297886) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 30239992635415) (lf 1130534358286712852) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327403610133) (lf 8560172032700990390284) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175177937) (lf 1098986069003272260) (lf 16175177937) (lf 16175177937))) (node (node (lf 3825410071) (lf 7896017195049270280216) (lf 3825410071) (lf 3825410071)) (node (lf 1564827) (lf 882806692436803640) (lf 1564827) (lf 1564827)) (node (lf 1007699) (lf 7231862348601457147924) (lf 1007699) (lf 1007699)) (node (lf 14020088513050675347548) (lf 9076897093423981297774) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3557138469) (lf 7896026217641687826484) (lf 3557138469) (lf 3557138469)) (node (lf 1026937276964864197) (lf 130852286480472) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1925349) (lf 7305658340891777351716) (lf 1925349) (lf 1925349)) (lf 3375413)))) (node (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (node (lf 3825524773) (lf 112163071557696) (lf 3825524773) (lf 3825524773)) (node (lf 57729259987013) (lf 1108015261108060268) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 8560172045895129923620) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16107700396) (lf 828747552983023628) (lf 16107700396) (lf 16107700396)) (node (lf 8707800064226900869260) (lf 8560172030501967134728) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590605) (lf 891813887195267128) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7822122132367603810436) (lf 131953475846196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651925142) (lf 1130494776941264932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106587207) (lf 9076473702282449567758) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329169461) (lf 1098987168514900038) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 828746454143238280) (lf 7822239228152575868956) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559221) (lf 1130517868833275972) (lf 12953559221) (lf 12953559221)) (node (lf 8389402717) (lf 8707908119275567382548) (lf 8389402717) (lf 8389402717)) (lf 1157563658807279808))) (node (node (node (lf 13221666949) (lf 3539277) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 9298113888429124780108) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 8559928836122088685576) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 1153035864822644772) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891447050372) (lf 105563317338136) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337380) (lf 882790748645785614) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7583965261) (lf 1071931485487562760) (lf 7583965261) (lf 7583965261)) (node (lf 131957436268774) (lf 1107986671322464312) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 87421443301523) (lf 117661166649416) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 1071946881670430756) (lf 3825639449) (lf 3825639449)) (node (lf 135804116066455) (lf 8560117990604973473806) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 1153049061915164752) (lf 7986667575) (lf 7986667575))) (node (node (lf 6241361941) (lf 8855256897381701435422) (lf 6241361941) (lf 6241361941)) (node (lf 12953575607) (lf 1130531063107223622) (lf 12953575607) (lf 12953575607)) (node (lf 14832738461) (lf 828744800714293270) (lf 14832738461) (lf 14832738461)) (lf 3195149))) (node (node (node (lf 11208302727) (lf 3359067) (lf 11208302727) (lf 11208302727)) (node (lf 11611185293) (lf 698136016694919176) (lf 11611185293) (lf 11611185293)) (node (lf 1044949476249747592) (lf 9076473698983914684424) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789388489) (lf 828753596807315494) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10134659219) (lf 117658213859356) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 140747018821646) (lf 103915996881045) (lf 103915996881045)) (node (lf 7718232147) (lf 7674584201973245181964) (lf 7718232147) (lf 7718232147)) (node (lf 132507192107217) (lf 8560181070686570725444) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6715326495144419672198) (lf 131956428636256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499739) (lf 1044926383417786406) (lf 499739) (lf 499739)) (node (lf 6510288981) (lf 1071934784022446094) (lf 6510288981) (lf 6510288981)) (node (lf 7852597337) (lf 140753863868504) (lf 7852597337) (lf 7852597337))) (node (node (lf 2080612377) (lf 8265006130714777223212) (lf 2080612377) (lf 2080612377)) (node (lf 46734412161093) (lf 1130533262801600592) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345490641) (lf 1044917583902081046) (lf 141302345490641) (lf 141302345490641)) (lf 3162407))) (node (node (node (lf 900803497552822404) (lf 3244397) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040452263) (lf 1130517864806744072) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939109294114947084) (lf 8560036922513145774088) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 8707908129171172032550) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516071190675) (lf 105564659515436) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957927) (lf 738675561106538518) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 8560226075896518934540) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248952529) (lf 8781695121958818873412) (lf 17248952529) (lf 17248952529))) (node (node (lf 48932092846103) (lf 109961363914776) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056371) (lf 936849887965347896) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 8560027921910960783380) (lf 1810635) (lf 1810635)) (lf 114852565098911132447113276)) (node (node (lf 99517413499013) (lf 7822320306140008218676) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276964839556) (lf 138005219033176) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1990891) (lf 8707610890496253411364) (lf 1990891) (lf 1990891)) (lf 3522869))))) (node (node (node (node (node (lf 155655) (lf 3522871) (lf 155655) (lf 155655)) (node (lf 1026919682631049348) (lf 9298167918430513791028) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 118210990497927) (lf 1130534363923857512) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 7674674287159932289060) (lf 7047258181) (lf 7047258181))) (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 1062934733338279944) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 7231952413996934955016) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 9076870032243798425638) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 86321931657349) (lf 1409068) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802505339063) (lf 85222218203158) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470319253) (lf 8707908114877520871436) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662547) (lf 1153051260133146692) (lf 16443662547) (lf 16443662547))) (node (node (lf 48929945329673) (lf 8265096191712208519192) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548349) (lf 1130531062167699512) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 8560117993903508357140) (lf 2056415) (lf 2056415)) (lf 9445872513900345131228))) (node (node (node (lf 4630618117) (lf 3293509) (lf 4630618117) (lf 4630618117)) (node (lf 7046750217) (lf 7896125307828606435400) (lf 7046750217) (lf 7046750217)) (node (lf 57730333745223) (lf 1108016360619688046) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 8707755005684329529380) (lf 1892455) (lf 1892455))) (node (node (lf 9887797121270128132100) (lf 3441021) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12282405043) (lf 1062934733606715404) (lf 12282405043) (lf 12282405043)) (node (lf 5436399631) (lf 891787498916200456) (lf 5436399631) (lf 5436399631)) (node (lf 9298240007368016167084) (lf 9076689898154307928120) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1237015) (lf 112162400469046) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 1130512369127571492) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426915254295) (lf 7305649321597894688782) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461525) (lf 9076843028238220197958) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101165338624136) (lf 116558702215196) (lf 101165338624136) (lf 101165338624136)) (node (lf 12685058205) (lf 1062957274601717828) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 7305649325995941199894) (lf 8389369933) (lf 8389369933)) (lf 3219847))) (node (node (node (lf 1543577607) (lf 3391829) (lf 1543577607) (lf 1543577607)) (node (lf 59926403915789) (lf 117661971955796) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 1153002877594271752) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781959) (lf 8707908128071660404772) (lf 16577781959) (lf 16577781959))) (node (node (lf 9961448981879698046982) (lf 131951596797976) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716973740181) (lf 1130517865209397262) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396716473473078755400) (lf 9076842994153359736840) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 131407344877742) (lf 9076843020541638803512) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171548823) (lf 117661435084876) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107974297) (lf 140754334023716) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553853078) (lf 7305793436785970806798) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 135805928259766) (lf 1071984262045827160) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 990895282651873428) (lf 9298077834343338311710) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819226783) (lf 1130537660177088582) (lf 12819226783) (lf 12819226783)) (node (lf 778327) (lf 7305793441184017317910) (lf 778327) (lf 778327)) (lf 3244303))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 103915460010125) (lf 738675560167014408) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 7674584199774221926408) (lf 13758980235) (lf 13758980235)) (node (lf 131957033582792) (lf 1153022670817132582) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 7748434236364146507923) (lf 95668115193886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 1130512368053829652) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 7231952416195958210572) (lf 14430134419) (lf 14430134419)) (node (lf 17248952559) (lf 8560226106682844512324) (lf 17248952559) (lf 17248952559))) (node (node (lf 7896026205551422750854) (lf 2064508) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 1130534359494672422) (lf 1564861) (lf 1564861)) (node (lf 6510288921) (lf 9003056021156922195982) (lf 6510288921) (lf 6510288921)) (node (lf 1693418338057388088) (lf 9076870068527682142312) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 6510092319) (lf 116559775957036) (lf 6510092319) (lf 6510092319)) (node (lf 11953940565910847266820) (lf 140754334384208) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1153045214564942032) (lf 9076843001849941131286) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457321)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 105565330604086) (lf 100617059360903) (lf 100617059360903)) (node (lf 117661167575174) (lf 1130538761970434152) (lf 117661167575174) (lf 117661167575174)) (node (lf 6778560549) (lf 8781478931584518651940) (lf 6778560549) (lf 6778560549))) (node (node (lf 80396297311661228071944203) (lf 3309943) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16174817455) (lf 1098963530357309448) (lf 16174817455) (lf 16174817455)) (node (lf 114912724033677) (lf 8560117987306438590472) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 7674728341350577111096) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108257235077) (lf 116559910174766) (lf 117108257235077) (lf 117108257235077)) (node (lf 100617327796375) (lf 1071941933532561430) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364932) (lf 9076861010750892507148) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16309182643) (lf 8707800060372300988486) (lf 16309182643) (lf 16309182643))) (node (node (lf 5973155865) (lf 138548666662936) (lf 5973155865) (lf 5973155865)) (node (lf 8389140541) (lf 1130534360702631992) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 7305793440084505690132) (lf 1728667) (lf 1728667)) (lf 141304224686305))) (node (node (node (lf 10000343173) (lf 3227975) (lf 10000343173) (lf 10000343173)) (node (lf 7046897673) (lf 112163608428616) (lf 7046897673) (lf 7046897673)) (node (lf 57729796874309) (lf 140754334629998) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986864231) (lf 1153030367264423972) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552835723) (lf 3383707) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308953267) (lf 1130538755796418572) (lf 16308953267) (lf 16308953267)) (node (lf 7449665551) (lf 936823495189987336) (lf 7449665551) (lf 7449665551)) (node (lf 9298240007367613317292) (lf 8781587028970692018232) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 47830836371463) (lf 138550679928886) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362543159) (lf 1130517866685792292) (lf 4362543159) (lf 4362543159)) (node (lf 103367511405016791359471638) (lf 8781388847497343172622) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1135041812513980628) (lf 1071971067906162768) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1286299) (lf 94568603549726) (lf 1286299) (lf 1286299)) (node (lf 16980091037) (lf 1130537660042870852) (lf 16980091037) (lf 16980091037)) (node (lf 15101305037) (lf 9076536757075279380502) (lf 15101305037) (lf 15101305037)) (lf 3482023))) (node (node (node (lf 2617368583) (lf 3359063) (lf 2617368583) (lf 2617368583)) (node (lf 11068532865973856059404) (lf 138552693194836) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912455598217) (lf 7231799291609604079624) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 1153049058962374692) (lf 1908841) (lf 1908841))) (node (node (lf 86871016292486) (lf 95667980976156) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702322573461) (lf 1062934733740933134) (lf 134702322573461) (lf 134702322573461)) (node (lf 132506252353737) (lf 9076870015751124008968) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 9076861034940148318264) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985488019) (lf 1671244) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565532897460) (lf 1130511269750145062) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973401685) (lf 891790797451083790) (lf 5973401685) (lf 5973401685)) (node (lf 1112522164304265398) (lf 1071986461069115480) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 2080563215) (lf 123155906297886) (lf 2080563215) (lf 2080563215)) (node (lf 12953575609) (lf 114355115524123) (lf 12953575609) (lf 12953575609)) (node (lf 15101321375) (lf 1153029266813255702) (lf 15101321375) (lf 15101321375)) (lf 3277079))) (node (node (node (lf 1122313) (lf 3473761) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 828747552714588168) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710789) (lf 9002749773083725561864) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 891803991590617126) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801155093) (lf 109961766567966) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 1044920335634071572) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 9076626823570268815372) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177961) (lf 1044942872669519940) (lf 16175177961) (lf 16175177961))) (node (node (lf 31337759301653) (lf 94568200896536) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056381) (lf 1130538757541249062) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 6789077440436839301140) (lf 761931) (lf 761931)) (node (lf 2056435) (lf 9076870070726705397868) (lf 2056435) (lf 2056435))) (node (node (lf 6510092313) (lf 123156980039726) (lf 6510092313) (lf 6510092313)) (node (lf 117111478853765) (lf 138004279394392) (lf 117111478853765) (lf 117111478853765)) (node (lf 942181) (lf 1153056754604359702) (lf 942181) (lf 942181)) (lf 3506477)))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 1204363) (lf 1204363)) (node (lf 126455515504774) (lf 123157516910646) (lf 126455515504774) (lf 126455515504774)) (node (lf 1646665) (lf 1130534364192292972) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 7305793448880598712356) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 16107552940) (lf 140747891343368) (lf 16107552940) (lf 16107552940)) (node (lf 130305886822541) (lf 7305793433487435923464) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091597) (lf 9002893914660080746552) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117110136348821) (lf 100067638165556) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 140747891458070) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 6789077437138304417806) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566549) (lf 1044943972181147718) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715094462613) (lf 94568469331996) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094009373) (lf 140754334187576) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 9002902902068126203924) (lf 1810525) (lf 1810525)) (lf 141304157569248))) (node (node (node (lf 11074117765) (lf 3391821) (lf 11074117765) (lf 11074117765)) (node (lf 11611234443) (lf 123158724870216) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 6051171642093026263048) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 8781587017975575740452) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552966797) (lf 95667712540696) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638464533) (lf 738675560569667598) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 1153035862943596552) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 1062950674377670712) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517546408279848181778) (lf 131954281152576) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 4362543157) (lf 1130531060825522212) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164759) (lf 8560036925811680657422) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298262528114529304756) (lf 8707908152260916215888) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1286173) (lf 8264952079822667284510) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 108862053744710) (lf 4362592287) (lf 4362592287)) (node (lf 16980353237) (lf 1153012774138593302) (lf 16980353237) (lf 16980353237)) (lf 3326217))) (node (node (node (lf 4765048839) (lf 3178841) (lf 4765048839) (lf 4765048839)) (node (lf 11611234445) (lf 138554572243056) (lf 11611234445) (lf 11611234445)) (node (lf 936859236700815496) (lf 8559964864919107715080) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 925801) (lf 1153056755543883812) (lf 925801) (lf 925801))) (node (node (lf 783713206178758790) (lf 109961632350236) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 1130534357884059662) (lf 101716973625493) (lf 101716973625493)) (node (lf 131956429430984) (lf 8559928838321111941132) (lf 131956429430984) (lf 131956429430984)) (node (lf 1657386792662138960) (lf 1153056756886061112) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 118208171532423) (lf 1736788) (lf 118208171532423) (lf 118208171532423)) (node (lf 105565532881048) (lf 1130517866820010022) (lf 105565532881048) (lf 105565532881048)) (node (lf 5973401673) (lf 8560226076996030562318) (lf 5973401673) (lf 5973401673)) (node (lf 7986815065) (lf 1108016358136594520) (lf 7986815065) (lf 7986815065))) (node (node (lf 999903581552459926) (lf 8264952087519248678956) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17248559289) (lf 1044949473161969744) (lf 17248559289) (lf 17248559289)) (node (lf 6510321745) (lf 936831191771381782) (lf 6510321745) (lf 6510321745)) (lf 3408159))) (node (node (node (lf 110511187370119) (lf 3195235) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040452267) (lf 891797947497889800) (lf 16040452267) (lf 16040452267)) (node (lf 59928551661581) (lf 7305658325498614562824) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 1062940778773020710) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840614172431630340) (lf 131951999451166) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638307581975) (lf 1130537656821645332) (lf 34638307581975) (lf 34638307581975)) (node (lf 51132995510293) (lf 891789697939456012) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419314385) (lf 1107993268392230980) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5972893719) (lf 98966247473176) (lf 5972893719) (lf 5972893719)) (node (lf 2056383) (lf 1130511270958104632) (lf 2056383) (lf 2056383)) (node (lf 104576584825608356753915930) (lf 7305649324896429572116) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050675347516) (lf 1153056760509939822) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 29140078338053) (lf 8264961099116549947444) (lf 29140078338053) (lf 29140078338053)) (node (lf 954875284611965060) (lf 138004682096728) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1990885) (lf 7674593222366639472676) (lf 1990885) (lf 1990885)) (lf 3391797)))) (node (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (node (lf 2617548809) (lf 116561118134336) (lf 2617548809) (lf 2617548809)) (node (lf 40136939708425) (lf 1130538762238869612) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 9076680879959936892964) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1130512367516958732) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 8707745983091911983112) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 8560181064089500958776) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230220957885309074) (lf 138550545711156) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076626847213796245654) (lf 828752501791981604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106587159) (lf 1153003977508569102) (lf 48934106587159) (lf 48934106587159)) (node (lf 112434676543674628493180980) (lf 1107994367903858758) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 84122707067016) (lf 100066027552796) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559213) (lf 107762542116932) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 9076843000750429503508) (lf 6510321693) (lf 6510321693)) (lf 141303352131776))) (node (node (node (lf 13221798021) (lf 3359055) (lf 13221798021) (lf 13221798021)) (node (lf 15771984011) (lf 116561923440716) (lf 15771984011) (lf 15771984011)) (node (lf 57730333745161) (lf 5534689829625983565832) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257831) (lf 1044925280483475492) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828892453707914) (lf 112160387203096) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93091568025198314593337364) (lf 1130511268139532302) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223433) (lf 1107960283043397640) (lf 6510223433) (lf 6510223433)) (node (lf 1080995317913796782) (lf 140749837107256) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615582834835) (lf 123158724870216) (lf 100615582834835) (lf 100615582834835)) (node (lf 532537) (lf 1098968479434702884) (lf 532537) (lf 532537)) (node (lf 1108007568553951430) (lf 8781478919489890746382) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13798700558169410289718) (lf 9076861048134287851600) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 85837127663780156267462668) (lf 100066161770526) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 1062958374113345606) (lf 12953575599) (lf 12953575599)) (node (lf 16980353181) (lf 8560117995003019984918) (lf 16980353181) (lf 16980353181)) (lf 3244301))) (node (node (node (lf 13355786375) (lf 3391835) (lf 13355786375) (lf 13355786375)) (node (lf 15906218149) (lf 1130481580922486792) (lf 15906218149) (lf 15906218149)) (node (lf 1044949476249731208) (lf 1153003977105915912) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1080992019110461640) (lf 8560118003799113007142) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013707411) (lf 123155772080156) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460757) (lf 140754333843470) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150867) (lf 738667310608580620) (lf 14430150867) (lf 14430150867)) (node (lf 16175194349) (lf 8707755023276515573828) (lf 16175194349) (lf 16175194349))) (node (node (lf 7895918115861830975622) (lf 138553498501216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 1130531060959739942) (lf 516147) (lf 516147)) (node (lf 53332287332377) (lf 1098956382189322254) (lf 53332287332377) (lf 53332287332377)) (node (lf 7852597305) (lf 140753998102616) (lf 7852597305) (lf 7852597305))) (node (node (lf 4362330141) (lf 105564659515436) (lf 4362330141) (lf 4362330141)) (node (lf 55531042086981) (lf 1071971070926241872) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345474257) (lf 1071939182068957206) (lf 141302345474257) (lf 141302345474257)) (lf 3211559))) (node (node (node (lf 109960357789828) (lf 3309933) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819226767) (lf 85221278679048) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114897932) (lf 8707610875103090622472) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 9003056034351061729318) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108257235091) (lf 112161729380396) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107957911) (lf 1130493676490096662) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974708232082422267924) (lf 1153035863212032012) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9445818464107210014928) (lf 9003056050843736145988) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1677893641) (lf 7822338305145354944536) (lf 1677893641) (lf 1677893641)) (node (lf 1400987) (lf 1130517868027969592) (lf 1400987) (lf 1400987)) (node (lf 2056413) (lf 8560036929110215540756) (lf 2056413) (lf 2056413)) (lf 141304224719085)) (node (node (lf 98967590576260) (lf 8265042163909842763828) (lf 98967590576260) (lf 98967590576260)) (node (lf 1630279) (lf 17181925464) (lf 1630279) (lf 1630279)) (node (lf 133056612319460) (lf 9002758795676143108132) (lf 133056612319460) (lf 133056612319460)) (lf 3359031))))) (node (node (node (node (node (lf 155659) (lf 3359035) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 131953475846196) (lf 1368103) (lf 1368103)) (node (lf 127007083520135) (lf 1099005862830047336) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852630117) (lf 828752497295687716) (lf 7852630117) (lf 7852630117))) (node (node (lf 1006739467) (lf 3506545) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 1130533257969762312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 7305739390291907379208) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873069) (lf 9076897053841562697766) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516339658901) (lf 100067235512366) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107859607) (lf 1044920335768289302) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 8781695091172493295628) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662515) (lf 9076870048736472842308) (lf 16443662515) (lf 16443662515))) (node (node (lf 48932092846101) (lf 116558433779736) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575925) (lf 1062950677531951160) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 8707691946493453205524) (lf 1826971) (lf 1826971)) (lf 9445872513900345000124))) (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (node (lf 3825508361) (lf 8265060189303468556360) (lf 3825508361) (lf 3825508361)) (node (lf 48933166964745) (lf 1108016358472204398) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944167) (lf 8781541981979301953572) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797121271134789636) (lf 3473789) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12148170899) (lf 1130533258238197772) (lf 12148170899) (lf 12148170899)) (node (lf 7449747471) (lf 8560181037701221892104) (lf 7449747471) (lf 7449747471)) (node (lf 8855504637150434525356) (lf 936849883469054008) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 30238650343447) (lf 117659958689846) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655861) (lf 936838887815544859) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 7674584203072756809742) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 9076861042636729712710) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 237595) (lf 131951865233436) (lf 237595) (lf 237595)) (node (lf 16980091061) (lf 1130533261996294212) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 7674584207470803320854) (lf 6241755165) (lf 6241755165)) (lf 3260675))) (node (node (node (lf 2617319431) (lf 3424597) (lf 2617319431) (lf 2617319431)) (node (lf 11068316684945203691532) (lf 9298167936022699835476) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455614601) (lf 6051207670890045292552) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 8781695104366632828964) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911371) (lf 138548666662936) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025331) (lf 85221681332238) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709085556937) (lf 1153049057083326472) (lf 123709085556937) (lf 123709085556937)) (node (lf 1974385) (lf 1153049060304551992) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834823) (lf 123158993305676) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719513) (lf 828753601303609382) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798001593970114710) (lf 882783598196326414) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928128694) (lf 1099005860212703320) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 990895282651873420) (lf 7896161313535881281566) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864796144030826654) (lf 1107994370387132486) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376054815) (lf 882787996242837526) (lf 6376054815) (lf 6376054815)) (lf 3195157))) (node (node (node (lf 13355901063) (lf 3375457) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 1130493675550572552) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 738665111585325064) (lf 15772246155) (lf 15772246155)) (node (lf 131957033566408) (lf 7305793449980110340134) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1220629) (lf 98966650126366) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 1130517865612050452) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309182611) (lf 7674674273965792755724) (lf 16309182611) (lf 16309182611)) (node (lf 16175194321) (lf 8707800059272789360708) (lf 16175194321) (lf 16175194321))) (node (node (lf 1253401) (lf 7526974227183351070744) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 1098969578946330662) (lf 1548467) (lf 1548467)) (node (lf 5973286937) (lf 9076861011850404134926) (lf 5973286937) (lf 5973286937)) (node (lf 1693417238545760312) (lf 9076897090125446414440) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 4362313753) (lf 9298167914032467279916) (lf 4362313753) (lf 4362313753)) (node (lf 117111747322053) (lf 127550328864795) (lf 117111747322053) (lf 117111747322053)) (node (lf 140752589668560) (lf 1153049058022850582) (lf 140752589668560) (lf 140752589668560)) (lf 3391789)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 7896107283534492270646) (lf 127005875364007) (lf 127005875364007)) (node (lf 126457260597382) (lf 140753058881640) (lf 126457260597382) (lf 126457260597382)) (node (lf 15906709733) (lf 9002839860469435924516) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 3375481) (lf 9597722763) (lf 9597722763)) (node (lf 16174817453) (lf 1130537656016338952) (lf 16174817453) (lf 16174817453)) (node (lf 130306155323533) (lf 8707691939896383438856) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091621) (lf 882806687940509752) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136316053) (lf 117659421818926) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968418983) (lf 1130537656955863062) (lf 135801968418983) (lf 135801968418983)) (node (lf 990909030104334484) (lf 6051198666989325418510) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9224480056519836713138) (lf 9002947965552190685254) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 48932092846089) (lf 7379409283991684235292) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094074925) (lf 1130537659237564472) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 8560172037099036901396) (lf 2056395) (lf 2056395)) (lf 141304224686273))) (node (node (node (lf 11074084997) (lf 3260743) (lf 11074084997) (lf 11074084997)) (node (lf 10920940896786177097736) (lf 7896161336625625464904) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 44535120437257) (lf 1130538762775740532) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927751) (lf 936838888352776228) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293049477) (lf 85772107743256) (lf 95118293049477) (lf 95118293049477)) (node (lf 1089971177462849682) (lf 140754333827084) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12322920488879407054918) (lf 8560226073697495678984) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1957999) (lf 9002947957855609290808) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 1490998) (lf 47832447049751) (lf 47832447049751)) (node (lf 466999) (lf 90170356072484) (lf 466999) (lf 466999)) (node (lf 103367511432038939215052822) (lf 9002749776382260445198) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135041812513980596) (lf 1098992666073038928) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1302683) (lf 8264925058224903012382) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 1130538759554515012) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 1153011674626949142) (lf 16980386013) (lf 16980386013)) (lf 3547567))) (node (node (node (lf 4764852231) (lf 3424599) (lf 4764852231) (lf 4764852231)) (node (lf 90673421238057828838834188) (lf 123159664394326) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595131529) (lf 7305586267904576503816) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161893) (lf 9076861023945032040484) (lf 7584161893) (lf 7584161893))) (node (node (lf 95667109314694) (lf 98966515908636) (lf 95667109314694) (lf 95667109314694)) (node (lf 103916265447589) (lf 1130533258372415502) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329734856) (lf 1153055654153191432) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129722695761) (lf 9076870042139403075640) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171532435) (lf 123159530176596) (lf 118208171532435) (lf 118208171532435)) (node (lf 864792845495992472) (lf 891803996086911014) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48934106603545) (lf 8560181040999756775438) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986913385) (lf 1099008059235991640) (lf 7986913385) (lf 7986913385))) (node (node (lf 86441664369572064459407374) (lf 131951999451166) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17248559295) (lf 114359611883600) (lf 17248559295) (lf 17248559295)) (node (lf 14967038111) (lf 891795195497594902) (lf 14967038111) (lf 14967038111)) (lf 3490073))) (node (node (node (lf 4899020805) (lf 3490145) (lf 4899020805) (lf 4899020805)) (node (lf 11142328850567594852366) (lf 1130504670667014152) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928820162629) (lf 9076536749378697986056) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 8560181054193896308774) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801187861) (lf 112160789856286) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772698647) (lf 1130531059751780372) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610181) (lf 7305793435686459179020) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419347153) (lf 1062957271447437380) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 48929945346069) (lf 6715425574329711493144) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564851) (lf 140748629696550) (lf 1564851) (lf 1564851)) (node (lf 761883) (lf 675621313871790100) (lf 761883) (lf 761883)) (node (lf 2056427) (lf 9076897092324469669996) (lf 2056427) (lf 2056427))) (node (node (lf 1297089473536049176) (lf 138550143057966) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 125908377247941) (lf 129752774836312) (lf 125908377247941) (lf 125908377247941)) (node (lf 1594336947366314084) (lf 6789149506826970382372) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3522861)))) (node (node (node (node (lf 80273610948740) (lf 3506497) (lf 80273610948740) (lf 80273610948740)) (node (lf 126456052375686) (lf 131953610063926) (lf 126456052375686) (lf 126456052375686)) (node (lf 44535120453701) (lf 1099008061853302892) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 7674728330355460833316) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 131954281660588) (lf 140754333794312) (lf 131954281660588) (lf 131954281660588)) (node (lf 8707854109071898132676) (lf 7674728314962298044424) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091565) (lf 9076680890955053170744) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117110136283269) (lf 116560312827956) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 140754333909014) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 7305586271203111387150) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389566517) (lf 1062958370959065158) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715094462601) (lf 8264952078723155656732) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107757) (lf 891820488761327684) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 1044916484390453268) (lf 6510321749) (lf 6510321749)) (lf 141304157569216))) (node (node (node (lf 13221601413) (lf 3457357) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 8265096220299510841420) (lf 15772000427) (lf 15772000427)) (node (lf 57730333810761) (lf 6124958618387998687240) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040927463) (lf 9002947946860493013028) (lf 16040927463) (lf 16040927463))) (node (node (lf 774704907278172292) (lf 98966247473176) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864357) (lf 747682759824424974) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448841) (lf 1044909887320686600) (lf 5436448841) (lf 5436448841)) (node (lf 132507192090799) (lf 1071957873766629432) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84023517546404981246148614) (lf 138551351017536) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825639449) (lf 1062939682415673380) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068487) (lf 7674674275065304383502) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135041811574325428) (lf 9003056057440805912656) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1946329101) (lf 9297969747952281223198) (lf 1946329101) (lf 1946329101)) (node (lf 4228309023) (lf 138001997561926) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 7305739397988488773654) (lf 14832803997) (lf 14832803997)) (lf 3391755))) (node (node (node (lf 9597689991) (lf 3211609) (lf 9597689991) (lf 9597689991)) (node (lf 15906218155) (lf 698134917183275016) (lf 15906218155) (lf 15906218155)) (node (lf 8560226109437932765320) (lf 8707538817509052563464) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 860233) (lf 7305739406784581795878) (lf 860233) (lf 860233))) (node (node (lf 1543675923) (lf 112160655638556) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 1098963530759962638) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 7231862344203410636812) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792527921232) (lf 7674737355146901635140) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 118209782210711) (lf 123159664394326) (lf 118209782210711) (lf 118209782210711)) (node (lf 499763) (lf 91269867700262) (lf 499763) (lf 499763)) (node (lf 48934106505241) (lf 9076734911060837531662) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986815033) (lf 140753461166168) (lf 7986815033) (lf 7986815033))) (node (node (lf 999903581552459918) (lf 98967589650476) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151800) (lf 1130531063778312272) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510288977) (lf 9076734915458884042774) (lf 6510288977) (lf 6510288977)) (lf 3244321))) (node (node (node (lf 110511187370117) (lf 3228003) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819226791) (lf 1130512367248523272) (lf 12819226791) (lf 12819226791)) (node (lf 100344237589254090412032012) (lf 7674593206973476683784) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478765) (lf 1107976775717814310) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 83418980840616371656237060) (lf 138549069316126) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 65424633159703) (lf 1107970730417373204) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 8560181039900245147660) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248952553) (lf 140750642413636) (lf 17248952553) (lf 17248952553))) (node (node (lf 31337759301641) (lf 7084369463003828371480) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466539) (lf 891813891691561016) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 7674584206371291693076) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675216444) (lf 1153056760912593012) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 55528894341157) (lf 100067638165556) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878649892996) (lf 134150821412952) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1925351) (lf 747687704002871332) (lf 1925351) (lf 1925351)) (lf 3424565)))) (node (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (node (lf 7046750245) (lf 123158187999296) (lf 7046750245) (lf 7046750245)) (node (lf 48933703852103) (lf 140754334613612) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547813) (lf 7674737337554715590692) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143932939) (lf 3375485) (lf 42333143932939) (lf 42333143932939)) (node (lf 3691421747) (lf 1130517865075179532) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 9076680864566774104072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 8707755016679445807160) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7822230218758660702340) (lf 1474612) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651826838) (lf 1130504672546062372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775720983) (lf 6125057700878335901710) (lf 52232775720983) (lf 52232775720983)) (node (lf 139104664576213) (lf 140750776631366) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101165338640532) (lf 8265042150715703230492) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559197) (lf 138001863344196) (lf 12953559197) (lf 12953559197)) (node (lf 6241820749) (lf 9076861015148939018260) (lf 6241820749) (lf 6241820749)) (lf 3162371))) (node (node (node (lf 7231862348606289805445) (lf 3457359) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1053937981860438154) (lf 9298239989218691383372) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912455614661) (lf 6789068426640514777096) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 1062939679261392932) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828892453707908) (lf 116558433779736) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93091568007182266614972436) (lf 891797947900542990) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 7583965257) (lf 140746615881736) (lf 7583965257) (lf 7583965257)) (node (lf 1080995317913796782) (lf 8707908139066776682552) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118207768879251) (lf 131954818023496) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543129) (lf 1107975678689460260) (lf 4362543129) (lf 4362543129)) (node (lf 999917328870719638) (lf 9002839848374808018958) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135805995245751) (lf 1153051260938453072) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 121506572181645) (lf 8265006123018195828766) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575583) (lf 1130533262130511942) (lf 12953575583) (lf 12953575583)) (node (lf 6510338135) (lf 8781478923887937257494) (lf 6510338135) (lf 6510338135)) (lf 3260685))) (node (node (node (lf 10134610055) (lf 3440987) (lf 10134610055) (lf 10134610055)) (node (lf 12684992653) (lf 698139315229851656) (lf 12684992653) (lf 12684992653)) (node (lf 1663051) (lf 6125057697579801018376) (lf 1663051) (lf 1663051)) (node (lf 131957033582820) (lf 8707691956389057855526) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 14161191059) (lf 138548935098396) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 738675560972320788) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309199059) (lf 8560027917512914272268) (lf 16309199059) (lf 16309199059)) (node (lf 141303419363561) (lf 9002902928456405270596) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7896026205551489900690) (lf 1835104) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516139) (lf 1062940781927301158) (lf 516139) (lf 516139)) (node (lf 5973385289) (lf 1107963581578280974) (lf 5973385289) (lf 5973385289)) (node (lf 7852466233) (lf 8781713156148537688168) (lf 7852466233) (lf 7852466233))) (node (node (lf 6509813789) (lf 7527172396562072010796) (lf 6509813789) (lf 6509813789)) (node (lf 11953940565911115726917) (lf 1130534362313244752) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1153045214564942032) (lf 1107967979624792086) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260711))) (node (node (node (lf 900803497552822404) (lf 3285391) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040583343) (lf 137997836812296) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082885) (lf 9002758780282980319240) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 9076843010646034153510) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516339626131) (lf 123156845821996) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669491) (lf 747682760361295894) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400518164) (lf 1044912086343942156) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1990771) (lf 9076843027138708570180) (lf 1990771) (lf 1990771))) (node (node (lf 3825410069) (lf 8265060162915189489688) (lf 3825410069) (lf 3825410069)) (node (lf 2056363) (lf 101165472350264) (lf 2056363) (lf 2056363)) (node (lf 1810587) (lf 7231952420594004721684) (lf 1810587) (lf 1810587)) (lf 141304224719037)) (node (node (lf 125356406571173) (lf 112162266251316) (lf 125356406571173) (lf 125356406571173)) (node (lf 5839069255) (lf 1062977065811017832) (lf 5839069255) (lf 5839069255)) (node (lf 1876069) (lf 1153012775078117412) (lf 1876069) (lf 1876069)) (lf 3408183))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3391803) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3691372583) (lf 138550545711156) (lf 3691372583) (lf 3691372583)) (node (lf 127008023044231) (lf 1130537662458789992) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693637) (lf 8560118002699601379364) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885804043) (lf 3277173) (lf 2885804043) (lf 2885804043)) (node (lf 12953444525) (lf 1071941932593037320) (lf 12953444525) (lf 12953444525)) (node (lf 130305886871693) (lf 7674674271766769500168) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 1153055656166457382) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117108525703317) (lf 105564793733166) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669479) (lf 1130531059885998102) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 9076842996352382992396) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880275) (lf 936857580050448454) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825410057) (lf 117657945423896) (lf 3825410057) (lf 3825410057)) (node (lf 4362575917) (lf 1130533261190987832) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 9076626827968315326484) (lf 1728715) (lf 1728715)) (lf 9445872513899808129212))) (node (node (node (lf 4630814725) (lf 3162439) (lf 4630814725) (lf 4630814725)) (node (lf 7046897701) (lf 8855355999663247949896) (lf 7046897701) (lf 7046897701)) (node (lf 57729259986953) (lf 1130538762373087342) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 9002902910864219226148) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049483) (lf 3506557) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308936883) (lf 1130534357749841932) (lf 16308936883) (lf 16308936883)) (node (lf 5033746447) (lf 8707754990291166740488) (lf 5033746447) (lf 5033746447)) (node (lf 9298240007368015970476) (lf 8560226100085774745656) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 47830836387863) (lf 123157516910646) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655861) (lf 936838892849070116) (lf 3825655861) (lf 3825655861)) (node (lf 103366625961301253300994070) (lf 738668410120208398) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664330421) (lf 1044949469739286608) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 253979) (lf 138548935098396) (lf 253979) (lf 253979)) (node (lf 12684992669) (lf 1130534361507938372) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 738672808166719510) (lf 8389369885) (lf 8389369885)) (lf 3293443))) (node (node (node (lf 4764803079) (lf 3490133) (lf 4764803079) (lf 4764803079)) (node (lf 11068532865973856059428) (lf 9298239993616737894484) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147913) (lf 6124994647185017716744) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 9003056033251550101540) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911367) (lf 1245208) (lf 96217938911367) (lf 96217938911367)) (node (lf 99517816152213) (lf 1044920335231418382) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178579145) (lf 9003074032256896827400) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946281) (lf 8781713129760258621496) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118207768879239) (lf 131955086458956) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703129) (lf 1130504672680280102) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348821) (lf 8560172033800502018062) (lf 53332287348821) (lf 53332287348821)) (node (lf 1112522164304265398) (lf 1108013059601662040) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8117414155484147122316) (lf 9298113863140357341214) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 1130538759688732742) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 8560172038198548529174) (lf 778271) (lf 778271)) (lf 3277077))) (node (node (node (lf 13356032135) (lf 3408225) (lf 13356032135) (lf 13356032135)) (node (lf 8707709974640019669132) (lf 747682759421771784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128656552321162) (lf 8560027915313891016712) (lf 128656552321162) (lf 128656552321162)) (node (lf 7449976939) (lf 882796792335859750) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004497941) (lf 100066161770526) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 85222083985428) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1089988771796639890) (lf 8560117989505461846028) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 141303419347177) (lf 9002947964452679057476) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1677910037) (lf 85772107743256) (lf 1677910037) (lf 1677910037)) (node (lf 1548459) (lf 1130537658029604902) (lf 1548459) (lf 1548459)) (node (lf 103971162662587912732344344) (lf 9003083042754686468110) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1024123) (lf 1153055660595642472) (lf 1024123) (lf 1024123))) (node (node (lf 6509797401) (lf 138550008840236) (lf 6509797401) (lf 6509797401)) (node (lf 125907840344261) (lf 127553751547992) (lf 125907840344261) (lf 125907840344261)) (node (lf 140752589652176) (lf 9076861016248450646038) (lf 140752589652176) (lf 140752589652176)) (lf 3440941)))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 1138823) (lf 1138823)) (node (lf 100067236438150) (lf 116560447045686) (lf 100067236438150) (lf 100067236438150)) (node (lf 1035945575462789254) (lf 140754334580840) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16443580645) (lf 9076626836764408348708) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 12886327468) (lf 1107970729612066824) (lf 12886327468) (lf 12886327468)) (node (lf 130306960629957) (lf 8781478916191355863048) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823949) (lf 8560172056890246201400) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516339626117) (lf 123156980039726) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418967) (lf 1107970730551590934) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653364884) (lf 9002677718788222386190) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007157) (lf 9076734941847163109446) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252196339615170568) (lf 86871887822876) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4094074909) (lf 1130538758749208632) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 891794095985967124) (lf 1663131) (lf 1663131)) (lf 141304224555201))) (node (node (node (lf 13221568645) (lf 3293511) (lf 13221568645) (lf 13221568645)) (node (lf 3154485291) (lf 9298113886230101524552) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 140754334679156) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 8560226089090658467876) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093893) (lf 86871619387416) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 698139315632504846) (lf 1482805) (lf 1482805)) (node (lf 12322848423588385046542) (lf 8707800026287440527368) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 7584210991) (lf 9076734934150581715000) (lf 7584210991) (lf 7584210991))) (node (node (lf 84022336846697872777953286) (lf 116561118134336) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3825655833) (lf 137999715860516) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164807) (lf 9076536752677232869390) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513849524) (lf 1107999865461997648) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1269907) (lf 95668115193886) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 140754334285892) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 6789149499130388987926) (lf 15101304989) (lf 15101304989)) (lf 3178761))) (node (node (node (lf 2617434119) (lf 3473751) (lf 2617434119) (lf 2617434119)) (node (lf 11068532865973856010252) (lf 131955757547606) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035209) (lf 7674521149379438624776) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258185) (lf 9076870031144286797860) (lf 7047258185) (lf 7047258185))) (node (node (lf 95668115988618) (lf 100066027552796) (lf 95668115988618) (lf 95668115988618)) (node (lf 103916265447573) (lf 1071941932995690510) (lf 103916265447573) (lf 103916265447573)) (node (lf 131955422757064) (lf 1153056753664835592) (lf 131955422757064) (lf 131955422757064)) (node (lf 1657386792662171752) (lf 9076897063737167347768) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 118209782145171) (lf 131955623329876) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717040857240) (lf 1130512369261789222) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510288983) (lf 9076689875064563744782) (lf 6510288983) (lf 6510288983)) (node (lf 7986913369) (lf 1108015258624950360) (lf 7986913369) (lf 7986913369))) (node (node (lf 855771350710796430) (lf 138549069316126) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559225) (lf 114357464399952) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 8560181045397803286550) (lf 1843297) (lf 1843297)) (lf 3522845))) (node (node (node (lf 4899151881) (lf 3514795) (lf 4899151881) (lf 4899151881)) (node (lf 11745452199) (lf 882790748243132424) (lf 11745452199) (lf 11745452199)) (node (lf 44535388872717) (lf 1153011673687425032) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 8560226090190170095654) (lf 15772246187) (lf 15772246187))) (node (node (lf 83418980732527781374738436) (lf 116558836432926) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65424767508519) (lf 1062934734143586324) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972254741) (lf 882782498684698636) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248952557) (lf 1071964470836396100) (lf 17248952557) (lf 17248952557))) (node (node (lf 1677910025) (lf 7084360455804573614104) (lf 1677910025) (lf 1677910025)) (node (lf 1564843) (lf 140754334040102) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 1153003977911222292) (lf 778323) (lf 778323)) (node (lf 2072701) (lf 1153056760375722092) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 7084369478396991160372) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 138004547862616) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 7231871364596804927524) (lf 1892581) (lf 1892581)) (lf 3359023)))) (node (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 138550679928886) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964805) (lf 1130537662727225452) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 882795692824231972) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 3539321) (lf 13624500363) (lf 13624500363)) (node (lf 16107700398) (lf 747682759690207244) (lf 16107700398) (lf 16107700398)) (node (lf 8117504253868195217548) (lf 882780299661443080) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057627309) (lf 7674737348549831868472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6641530511650192507012) (lf 123157382692916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925158) (lf 747687708499165220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 675618015336906766) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 1071965570348023878) (lf 7852433461) (lf 7852433461))) (node (node (lf 101715094446217) (lf 98966515908636) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107741) (lf 1130512371275055172) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 140747421188116) (lf 6510321741) (lf 6510321741)) (lf 141304157438144))) (node (node (node (lf 11074183301) (lf 3490125) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 8855392030659290234956) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852041) (lf 639585919782993928) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577798375) (lf 9076734923155465437220) (lf 16577798375) (lf 16577798375))) (node (node (lf 918820095354028164) (lf 100065759117336) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987297813) (lf 828747553117241358) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223437) (lf 1062924286098604040) (lf 6510223437) (lf 6510223437)) (node (lf 132507192058031) (lf 1098979471933505592) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84023517546408279848181766) (lf 1572928) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 466997) (lf 1130533259848810532) (lf 466997) (lf 466997)) (node (lf 122609976533143) (lf 828740402667782158) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986896983) (lf 9076843033735778336848) (lf 7986896983) (lf 7986896983))) (node (node (lf 4093878293) (lf 7896026205547059920926) (lf 4093878293) (lf 4093878293)) (node (lf 4228243487) (lf 1044943975603830854) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 7674674279463350894614) (lf 16980353229) (lf 16980353229)) (lf 3178765))) (node (node (node (lf 10134560903) (lf 3277145) (lf 10134560903) (lf 10134560903)) (node (lf 12684992677) (lf 1130480481410842632) (lf 12684992677) (lf 12684992677)) (node (lf 1044945627757707400) (lf 8781325793804024987656) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404873) (lf 7674674288259443916838) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3422740499) (lf 116558702215196) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025301) (lf 1107970730014720014) (lf 134702591025301) (lf 134702591025301)) (node (lf 7718215763) (lf 7305649320498383061004) (lf 7718215763) (lf 7718215763)) (node (lf 132507192107241) (lf 891820484265033796) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782145159) (lf 1753174) (lf 118209782145159) (lf 118209782145159)) (node (lf 499755) (lf 137999850078246) (lf 499755) (lf 499755)) (node (lf 5973401625) (lf 1044913185855569934) (lf 5973401625) (lf 5973401625)) (node (lf 7986683961) (lf 1108019656671527000) (lf 7986683961) (lf 7986683961))) (node (node (lf 8191210140077751713934) (lf 100067101294636) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 1062963871671484496) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 1153035863883120662) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309861))) (node (node (node (lf 83572078723204) (lf 3309923) (lf 83572078723204) (lf 83572078723204)) (node (lf 11745419407) (lf 936833943771676680) (lf 11745419407) (lf 11745419407)) (node (lf 100344827885064449117683724) (lf 747672310840082440) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930637) (lf 140748629147686) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 86321931657363) (lf 1294366) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 140754333892628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 936825694213242892) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175145169) (lf 8707908145663846449220) (lf 16175145169) (lf 16175145169))) (node (node (lf 48929945346057) (lf 100065759117336) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466523) (lf 1130512370469748792) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 738671708655091732) (lf 1810643) (lf 1810643)) (lf 14020088513050138345532)) (node (node (lf 10773348927599370608644) (lf 8265006135112823734324) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1026937276696404100) (lf 138005084799064) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1990887) (lf 8560036937906308562980) (lf 1990887) (lf 1990887)) (lf 3473717)))) (node (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (node (lf 3825524745) (lf 131954281152576) (lf 3825524745) (lf 3825524745)) (node (lf 57729796874311) (lf 1099009161364930670) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 891802892078989348) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557187603) (lf 1044920335097200652) (lf 3557187603) (lf 3557187603)) (node (lf 8707854109071898083468) (lf 1153029265873731592) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 8781541992974418231352) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7822230220957683957892) (lf 105565330604086) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 882795697320525860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254343) (lf 6789140487533087719438) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576181) (lf 8707908146763358076998) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 828746454143238280) (lf 7822338307344378200092) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980123837) (lf 1044942876092203076) (lf 16980123837) (lf 16980123837)) (node (lf 8389369941) (lf 6125057705276382412822) (lf 8389369941) (lf 8389369941)) (lf 3187075))) (node (node (node (lf 1105927) (lf 3490127) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 138552156323916) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 666607517547266056) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 1071946878650351652) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 117657945423896) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 1130512367651176462) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7584096337) (lf 8707908112678497615880) (lf 7584096337) (lf 7584096337)) (node (lf 131957436268718) (lf 8781695115361749106744) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 87421443301511) (lf 1638472) (lf 87421443301511) (lf 87421443301511)) (node (lf 466969) (lf 1130538757407031332) (lf 466969) (lf 466969)) (node (lf 1108007568553951382) (lf 9076626824669780443150) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805189939383) (lf 9076870055333542608976) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 846763051944411276) (lf 105563719991326) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 1071965573368102982) (lf 12819292335) (lf 12819292335)) (node (lf 794719) (lf 9076626829067826954262) (lf 794719) (lf 794719)) (lf 3293453))) (node (node (node (lf 11208351879) (lf 3473755) (lf 11208351879) (lf 11208351879)) (node (lf 15906349229) (lf 1130484879457419272) (lf 15906349229) (lf 15906349229)) (node (lf 630859) (lf 6789140484234552836104) (lf 630859) (lf 630859)) (node (lf 1080992019110461640) (lf 8781478932684030279718) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013723795) (lf 1277980) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 747682760227078164) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 8560036924712169029644) (lf 14295916691) (lf 14295916691)) (node (lf 132507192074449) (lf 9076689904751377694788) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7896026202252887867526) (lf 138554572243056) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 417835) (lf 1130533259983028262) (lf 417835) (lf 417835)) (node (lf 5973385241) (lf 8707908115977032499214) (lf 5973385241) (lf 5973385241)) (node (lf 7047159865) (lf 9003074085033454960744) (lf 7047159865) (lf 7047159865))) (node (node (lf 4362330137) (lf 7822338316140471222316) (lf 4362330137) (lf 4362330137)) (node (lf 11953868503918762827780) (lf 1130537660848177232) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 123709958095056) (lf 140747555405846) (lf 123709958095056) (lf 123709958095056)) (lf 3309863))) (node (node (node (lf 109961364447366) (lf 3408241) (lf 109961364447366) (lf 109961364447366)) (node (lf 16040452239) (lf 1044920334828765192) (lf 16040452239) (lf 16040452239)) (node (lf 130306155323595) (lf 9076545756577952743432) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016824881924623630630988) (lf 1153049059096592422) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 117108525670547) (lf 131952938975276) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091751) (lf 828747553654112278) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470319301) (lf 1062926485121859596) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913395) (lf 1153049061109858372) (lf 7986913395) (lf 7986913395))) (node (node (lf 5972893717) (lf 112160387203096) (lf 5972893717) (lf 5972893717)) (node (lf 2056347) (lf 138001058037816) (lf 2056347) (lf 2056347)) (node (lf 1827027) (lf 7305739396888977145876) (lf 1827027) (lf 1827027)) (lf 141304224653501)) (node (node (lf 125355869642884) (lf 8265096207105371308084) (lf 125355869642884) (lf 125355869642884)) (node (lf 12027736550504451858438) (lf 1130533264412213352) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7315726437) (lf 7231952429390097743908) (lf 7315726437) (lf 7315726437)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p29627 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43de318851f07fd43d613c902aa1e709741298380a1e33f6441450ef84d638ca876c80b106143ae1e98e38a1d305940cb8e2d1aea148406a90d0a1cf160424a50e58c7a1d2c2fc86c2a1c712ac71950e1861238da86fc5f90e55150e30484ed07c515062a0857f0a8543760338ffaa1b7136c29f50d989de0f8a86bd0cd219e04d286ac75f0eb2380c16b8e34a1a7007400c8cd8a1a30ffc09890cfa17e20b2866c6310a4a0ffa18ec64300b6103a18dc31b06da0c72865c029210d432602481cb0261431e3078660a18b1cac153872ea18700340048158a18300240ad50bf90fa1f2a174c06108190b96174836505c942f62d490bb8b92177a7ebc0671fad42e60a185cd0a7d42de08385b50a1d42d62628734a1671124308865a82c300a403b800f017105760b0801102b942c601981faa15f0cfc19d896ea15b036408b47358b52177a397c7350be61cba355c01301523e5a353c6ab0be21a9a855c4c5215316ac24f50a7914a1fa644187e8a14b1e542f250a391523e8c3f6c8190fd909b6117826ca143187c101509f8a02164284ec6690d75426e04680b4a1331c0439650978e02186c39650958b5a1e52848c3bf0629358e6b19090a12703640ad50919a6e34e43ac8d3c9ac7358c3af875b1ab5358e6ab875d1ac5423e7958f270d8e3ca2756cead1e6a3c9c3ae8ea69d5b3ab4796875b1d493ab63af87591d59423606c811ca11702340665089811a0322843c08d017142163b48796a107160c1c047498e021cc23a2c7450bee1d2283fc0ff20fd085e3228216a1030334119808d04cd179e2d485ab07f117962f385750bc91ffe44987fe92ef1ce44bb44e58be613941fc85b501fe143a83fc5b51ef141f63a18741062614f283dc3090a7907160d581c4a0f3172c2ef5077811a02da83ac1b1035602da839c4dd0e1941c604680caa0df08cc00a506d915e22b40ee88c0a0d72a2c3a78a7aa0d318d435c506784f23d5e32086bc9d9f3b3c3ad87591d713b3e767875f1ead419602983fea0c709fc35f488790fa221a830c2a30701417e3a8874f1d61417682e891b0e26245282ec7150e2e254282dc89b0f6141664518845912621127c2c7671f09415e2fd876b0e0e164282ac6350cb9414e1d883c89123228c3b087a98f522242828c899104d1dce3b38772a09f05ec0b781871ad5413645781db11711dc63b38770a0971d9c1c887728e071dac3815049858a0e02823c60308560f824c1c17f09de260a822c25507011c0e381859088eb074c1e186be817b117c2cb8474817702ec00580bc9f1f0f047c750438b620f9424b50418e461c742fd447b872a19f43bb41d3835a074a23bc4770ad611ea3c3c5b70f0d04863b487850f0e1c0430a85fa8237046c0068120a07f00b481ec61d20770b5410040818102002403f503980ae01fa81bc03907e51e8e00387a30f4140d60488481017140ce03285391fd140c630883f0a05f0c1410a502d8df2134a282c6f70886198a27fc4ff0a0a1642815c63b04250a060498281019140a637a90278c1e1972812c6430e020c243a3502385560e02810c5b10935407e72c87531cc1407673a8e710eae39f273ac75f0eaa39d280dc2a3062d3cde79b8ea51d4e1d4c7574f37a0363c9c3ab8f36a0371d7c3aa8f2ea03303640af50178076005280ac4db0b21404e30b848f07f1404644d87c4959f2b4c5678590a01f187c01d83f4a01b218c411500b8dee0a5a804c7010e8d401e22190058c721032801c0db070102660d88098a00309d4137838090af21f442b4fff812a032a399c2c90c3a1c143994ffd802605627fdc64708193fe632282149fef037c0ac4ff581b205627f9c4c50bbd3dee2d78f7a9fe30e9c0e14fef822203fc00a4fed81f6042c00a41c38b6a070a7f5c5b10a193fa632184109fcf191c2084fd383563f4a7f2c5ab098a125a7f1c81f0f7722243dd4fd183563f4241dc8ab10753f864108fdf90fa1f1a43cc88910f13f76380872a8ff316ac24b47ad8f5a1fe27edc7690f0d3f6644d881c9faf191c10a484b90f2222440f483d9156212a3d5c7ab10791f9645087e49fab227c433485190de21427e4c1ab1f913f4e2dc8fd1873a07127e7c82310c61f5a7e6c81d113621527bec5b91ef93f262dd8fc89f9706b40d880ca9f930eac0e24fc78e2a0e443ba4fc58c6e196a332c5ef0e85198e33185ef0cc93f0e2fb85f90d713f062f785f10d713efe31e874291031eac4404fbd863e3eee1ba82849f7302bc0e24fb788c616427dac76907521a7c3c44fb38ca61b4a7c9c7671f253ec602a807b0016032a7d7c3af1f293eb67cd83c89f57203c3f9c8a10fe53ea614e82ba9f4f152c26a84f89f4b02c40fc82669f073e0c36a4fa38cf2092a7d0c2a31f3f08c41d083809f3b1d9c199871507921dcc7cdc89f101d3e661d181051ef13e5e0e281c1074604727cac29d05ed3e4e2d387749f2304340d14f8f835a05040e947d98c360fda360c8990fb11afe35f85f50d81033e067800f01a121c6262893e902f1eb440b479f8f3e21c42f64f8d828a06827c5c3bb0f291fbe45587ee9f13036400a41d5835a07527c3c4db0a1d3e1636887771f0721fc44fc8a1113d3e0602a80ca8fa322ac3e84f7f8ad612c21aec35d04953df60d580b31ef70e9c0e241c38356041c0e14f798356070a7bbc4610929) (ReplayFast.packedGroup 6 0x201602d840c8fef1b8432f47c191321f0203fce2f00fe104c892434f800a04ba06bc8ab100a0d8203fce2f00fe0d3c02d8c6300ca369431c8e2d01ae448a3e5c6390df90d3e03f803f1c5e3874894834f00ae016402a8da51be6349431985151c5a14841ff882d10fa1f2c0e58173026e0bac87c47c382e61f0a3f0c6370cc217cc3a140f381aa05b4277802501e514560e590e8869f38bc03f8c632256145402e8d250fee0d3c6f99129007e207441388990f5e38b46318e1d00e2007c70a86111c720f4c37a835120aa43bc3f0481d9c5a387487b84ab1c6e38cc31b86e121a51fde0b28e1d18c644a401f8515028e05140c98e2d1aea006c03887b3101620c487b882a8a2b38741a78df30c6644a401f8da51c5a14841ff882f10c61f7c28a8e3705ea082471c826907a61bd414b45158c6e4484869434f80be18ec70e90d31a4a1b8487140d78c22183c70a90eb1c6901fe717834f18c61f1403f409d9fc208b203fc34f18c638bc70e91290fee01fc03b8e2d089a003400b802b005238546ba8cd909de02743da80d71be6014c31983ff1052226c40e851507be0f8c71a846908e617f471886eb0cba17d4350877b1c7102761a78c631c5e44a43fb8077005635d403f844d1c2a38b46d2816d01391fde717834f18c644a40b2819510a601ec22687f690a70d3c6318e2f225206540b2802f0fef027470a47e38e021d0a3e2c639088e10323d0c19100f9145600b802f0a863852288c02b00ed0af628885770a29035e28b851f21c2057a04ece2d069e318c70e8da500a2148406b863307fe20a444d881d0f421f1415e8077002e00ac0148d7519b20354277800701de02741ef42bd8a4201441ff88271132214c414889b0f8a065c8748d7501aa009427780ef03ba159a06bce1d1c5a369429080511c5e0d3c6318df301ae18ec10a819705d60c1c6ba8e3701aa435a116c02301aa13bc0da80ee81af38747168da50a420144717834f064237cc31d821505d60c1c71b8541219a20b4116874f10fa1f8c71a87cb110604d43fb80d701aa0af46ba82d712e11f8631982eb0612082471b87e121da43da415c7451c6d1f0e026852103960ffc868882b000a22243e180c2a25344a470151358b6a0702899c60f225f18dc32e51299c5a1d5c3ae8e371c7238d4814c6372051449e226912ea22f009427780d507c604d440d911191321f22445c03511150b3e138838085870b3c1618380a20f199c34050f584d2072484450d38cba198c3088452a08b09dc81547498c1a1d22445c49307e9124624884850b211bf630891108bd314bc2c8434f9c5e1bf42fe834f0c7244c4883865c869f43d471b90d31be6087c70180450bfa17a40358e1d208a0d3a39dc27104aa17ae049823c869f38dc02285eb0bd238c43028e351c5a43dc28f882f104e218c44c888b0f5e1cec71b804505d60bd48948da500e2006c6ba82d703260d3a87ad0d31be6087c70185fd0bd218dc87d86611c6218143038e351c2a1c0421f8e2d1c3a449c3a150d38bfa18ec10a865d0cc20bac87a8e37222e380c8178da521a6441e70a8607220e38c2869c43f1c5a434c70e5117a22e38b287ac63b042a43ec1838e311c06181c87a91311c2944b60a481a0a23b011c87b51198e0a0e02885c30d06220e0237ec6fd1c5d43ae0bb80432259434e0bb863122391bf637e860d21a618e488550d38dfa43ec71b860d00d638740238631223218ec6f9821f1c06411637586631c5a114c87b882f104e218c44c87df0f5e4114875834b06a2059403880170036434c6ba8493021a0fe2822ce2d05d6082413490eb05220984869913290e7226c43985ec8f031a843528781208943ee30686370e931bac32e46fd8dfa18e471687491c6e448432e860f0e9e38d23a4d1311c2a007c71690fb1be6011410f8e030e92207444d87b12267062403850fb8c7243ec10a51318c7210fc897c6110cc143ee71683070626380c6d2818d008643ec308860f1c2a38d4896c01f223f150c82dd05b00e143ee87e8e388dfb387471890f51c06447c6f986fd0bee17bc31a86371c66199c87d912b831238b2894c16521f144968908662a1f738dc31980471c5a43dc41488271136226443987af0bda01c437f801f003638d470a8d752033142416b87308dfb38c47168189008e449488f8df30c66449c02390fb00e2006c6ba901907fe20a444d88730dfa1d0a87dc7b10f66226c405887310621bf487d83fea24f06241758047223a369418491259c6e43dc41388990f5e01c400f8e150c22448e32e91218dea38e288ec0470a420ffc413882d113221f43d787cb223943e687583508dfb17cc37e865d0bda1b8487c511f808e18ec81782151b4a0bac1838e37219a1494413882d113221f43d787cb1c5a05dc88ec071000204d287ace1d043e37cc31d90f50425446e306865ca233183488551178eae38da88ac6690d49444e7c58380a22310fc32d510f860e0852886c01f07c5406628b85211b4a064c80c46bd8dae18d435e510ba20e1972884c7010ef61caa883c6e71c71441629b85908e93007c1f1854309de1d2471a82d71ae9416e82d881ca207007c2a14749803e0f8c2a184e91c6a183c3a450f5a1ea09dc880ce330956349287fc7010e8143f631d86f50cb91ed631d902e81171ed404550fb8a2e1d1a87cc6671c65)) (q (ReplayFast.packedGroup 6 0x4116691841d1a4d40e602d889aa05f18d48934da7a04a016c0178d250c220fdc1fa85b111a6013c6d381cb205e073c0e883c3077a160414b86eb093540be02784bd0976129425188f311e2389436e85e4a04b00bc03d4da79b4e10746d14d25809e349402d88aaa03f118c04c4ff996422c8c2c84007a17e001a7dec3bf1f793f1e0e58da89f73072c6cf4f93839636826d5c2ed05de36aa469cfb900ae3e4c44d8faf005600a4469804e9f73015c7c9889b1f5e00bc594804e9f273ee40278faf005e00a47c9802b11a53e4e02b8f929f73015c2054f9388163e4c710842b1c253ed621a84291c313ebe02b807a9f47349c21a8d289f2f11bc8234f93883e105470c4e2388d211bc2388e131c463dee30b83f49ceb1b743314e378dea198a71acfc10fed38b67e1913a9c3b0f0470ac5cb03a9380e1fb861b1a5937ce693875f1a51234e6f984a31a4e34344698cd09be7387c66b8d7311a717540da893b11a636962d781c09aeb35d4695c4a3094234aa6bacd23094a3892692c40b009e22ae4558e1f083e38ea66cc279165719041094b299652387c20a8e16965310a420e8e12964b3f7c00348ab886a107471048a18c8e103a44dc639081d1e0630a8780913305b488b48938c8a41f2068c05d01a1222602890d0910706ac7cb422d82fe08b2272c00d09c921f673a901e90ef0e547d14875805201da437c05500ed1fde31a87f690db1d3482f447b8ece11ea05ec4b70179218e2dc8fb88ef31d9c3bc41bb834a06ea430c3231f5d07360d381cc90bf1d9c7e347758ece1dd23bbc7670eed206621790d49007206440147cf90321f3a403c86f100d211e437886c907f21bc423483790de20fa405c86f106d1f3643787cc8f67202c3d947a790c61e9a3dfc8630f7d20d644188348feb224c3fa47a591421e921b0c8a106c1022e450808a906722844194859915621623fdc8ab0ff5210644488408fab22243ea47b991361ee23cec8990f3917b643b85ec90bb21d42f6457390ba15ca42dc85f0ae5216642c8572900f21842b947a590b615ca1b0c80706c1001e3d280068f3b1e7400347a78f4e001a417c1ab2269209e31f8408904716bc83c4809884a44723efc76b20e51e1e3b487868f93018c817428180be0a023e3c1ab1ef5038e0d780e28e1b1dac38641bf835606fa0e0c1ab0381071e0d581c68ce31db433847858ed21e123c1c7690f0507460d681d083af06b40eb41cf835a073a3c4c7690f111ed61cb8f928a3b018c7fc451b8c8620ba179c0630f690bc602f9044858b16dc7da404d809a014c68e413189160fd203fc37506de0c5a027c07f1c3a0b140298df3104e013c02b8131009a349403b800b037309dc06641b789b614ea098c04f104e065486940d181a2050410740ef8272005203fc07f1c5902760ca903880ff013c03f875f0ea61d647018e371c6a14e4812408785960e02041c05904ee084a027d0d31c5a209c027908921c5013e6d28e2d02e636946f990d3009e35d40418b2a809f013c16288271c5a020c02d8827013a01da041c07f009e0b1441390e1088238542098e2d00b618a45948b25032e35d406a84ef21aa0094411881b1042218c44c887d0fbe1e743e487c7000e08b4077808319b206e40db80871a4a04c417882f51fd238da178c04f041243d409741318a2e04c40e480ca8113016c2084087809e072c8648089010e04bc28e851b05e20bcc2b983611012218204ec827005e00a48948e15013a3362894c82700fe005c0178e15085e44a2874c6430819438602782c51c5a209c02d840d00fe190c87050d5804a44a271cc63f08192cae716807f0ebe43547018b2b1c71433e02c80769117185c4454fa1852e3e7c14c4e2f877e3e82404c86f10110b16413807f0c960b14716875f0ea61d647018e371c6a065c71784510101422602c897096570f4c1a94b278aee14ea28ac46309350b4617c8380858b01fc70e8627104e2cac5938d7521a638b421187530eb238dc71a8e39219e45040ca8da521d214541e981c91a4a0d2c02a82d1058a422413d82cea11303241479089052e024c3778266a19f01fc211862705d60c246d285211062433c1ff514187a60d4289ec05521d944ee31e8740a1db01dc00580cc9ff30c4c7fc50cd8f4620a2631c5870a89209e03f8c630456380c4138047219a3872413cc6300fe08ac70182231be6209c033913a904f01fc6318e1d044637cc1158e03104e0c1403190ed041d209e03f8c631c3a109c31382231be6369489e805f1a4a38b40bb852107fe209c44c81cb0f5e43440008070a27f0c1c3228210a27b01fc63182231be608ac701913b92e238dc3a98e2ca273085410982f920011aae2dc86aaa26f209c44c87af00e144ae43388439142210a894c60321b1449632283072011434e8698e2ca2471c0c2c8912181c2139a887c2610531442613b908aa203019c7f3509f81ba1642283c507213d43e627a83e28e7719b439d50ef874a0e0210bc0630626085a876c27704f24402875c6152211438e870807ea1a7434c03f50e18ea638da86bc52107fd434e3af8e02909b15cc426889310b9433602280431be6369480cc3051fad38ce04885909c6301842084e2f8e02186c80c49718c8a443a429c66b0b2120c606a816d026917a629a85e8905f019429c840e905716c4287481d8c72) (ReplayFast.packedGroup 6 0x1dc0ca8de71e9e065c6ce8d2308263f6480883df045a342a70dc8991d02348c02a800b005a393410e8f61088e113c7928f3b0942033413f8f6a913336ac7658d2308260154178808304ee3d84323820f0c063c9417583051bce43b402881971b3a3d3c29088989b57015460d8c191c36393401689431ec20884740808304ee17bc10781ff04020a8c12b825107020f04067494380aa00b403b8d2308260f5c223844f0c263d3c7928f3b03fe080412c82af1a1612642378dab1b3a06446f385410a42250a6d5c02302ca13bc0f68da39b462082691c05500f6005c016802b005239346ce8d0b0c16348c6d58ecb1c37089c10c8f6105e23a026d5c09d1e9e379c277822d1fc20f8a691c0551a463d847a78429082e3cec8038f249b473f7c0da80f49b4300bc226807a87bf009427783df07c611a430590cb04b239326b9c44500f52cae046802900aa2cac03b8e4d04b242c405c80b51a5704141d185b91ef12cae02a821d1655348e2178f4e9657442474048bf8ebe065c765449f843a08847268ecb207e1d647b64499893215e424f41ed804a07b2141c28316551b5e02890d6800b22fc36b8d23000a013c4208d2a9a5f14846d04d2d85460b7a693c645042508e611c85fa9a231df43974d0d8a120fe266bc5f50d41289619d88e8917f001402c804f19b2389436bc00500b23f9a148c57f0a1904be7e09054809b18d430686d70cb900160028d27000a3474148804f0baa04bc691804d19ae347c6868a251a2214840b988be944b28946948d2b0dc241542f9860f1a5a1d3c89d8d2e944b335c68f87531a5e28946984d0d8c66104c0b28195032e3444686852107fe20b485f88571062159c17582f509e234bc69690090c7a34aa66bc75f0eba1d5c6948d2d1a5e40a4698412f8522111c02d8d290ea63fa469740a18a42367a002c04f0522335c0028447094637c2002c04f0946012c1488cd7089a111c209804f1c2600148398e1f025e0282002c291088e387c6d58e01009e41cc2268e13082605940ca81971b4635cc27780251c4a1b8482a85fd0c1e0f8c71380050e9e0bac7224dab8eba1d5c7138e29205238aa66bcdab19ad380e236904699af335c0278e1f00b638fa66bcdab19ae013c14883d708a2016c2528e0308221d4c321863f1c9d36ae251804e99af0a4466b84511c32016c3a98fe91c35335e148804f088238843a987591c52389c6d58e24944b0c248a047d58dc241520f6c4ef07bd04be7f18874800b072c40d881f0f8244443ea812f03da00141e38fb90185028666b846f010a387c83980a1144a00ac03b8fe380ae368c0b981cb1181289666b808508de0284011804b1c4a1b840c88da30396289440d881f0f821eec06180a304d208fc1494a2587c217f482a40a199ae008c6b98a2509de02847f183de9f8f3f0c3a54fb984d20a5a460c8c121a622ba7d1c2fb02bd38fe25284110c7e38fa7cbc2d70a1539d62d4850c9c8b1d147144e178b561252701c4a5082218fc7224291852202026f9c0231f2d36ae380913a9aeb18241f14d2186c60c7a518c61107e9248631b866091a70e747bc48ab877a073a148cda71aea348c4698d111a4e148414888ab009e175451885e51cea34aa148cda711560a44014816511a6013c4908d751a2234a46938d230c4e148402883ff105a215c2ea8e030ace348427687530ebe34b469791251a3d24866d388ab052200a40b288d3009e24840cb8d751a2234346948d1d1a4e348c31480530a4217541ff8829105a3f6442b88191c0634826bacda71156234c0278e17039641f486988ea924324846f98d1e9243369c45588d31aea24847d18dab11d6073c1e190e49f4736ac47583c1039d36ae7c98fc704423ee2490c04f20fa434c18d892111d63e4c6d58fb89aeb369c6ba804e96530a9407148ab809e2ca402788ab208a016c44d8fa29f6b016403d4cd18c6e43fa511c2a901c522ae6d3804f115640bc712499d805201ea4c6c5b903810a464c688d3009e2ca41488cd11a423444693899d1a4601442908fb51a52013c5948d2119a211bc5118d2721c2175430690a914613ed601186271f2e43c41ff499d80b6226c4ce8d289c6b14342c384968523013c14890391c4a1b8471a4e238b02177a420c05919b10a466d3804f131a2ca40b288d31c2e3ed401584a30092384c7108cd720e6388c0118f97010a072c40d881f0f821eec3ea88410186028c0f684c304d208fc1e386c505213ed602788d3131a369c70b8fb50946387a7dac4a31c26388466b8d7300463e5c7f0822c9c2f128c6d14d259082207a594cb2900b6226c7da8e17085638ea4c6c8d3131a34940278d2721aa34a430890e1a072348c02787f71a554356688802f02ca267469180510a42189c1ff882d10ae1754701c5670eb213a4701499d863a1d4c697498d931a40e402790d5032e26742f28e751c4943564c6804f005e40e4469819d20be128c70f8e010eba389a868c3f507e6186c287498d9b4e3494469804f21a2065c4ce8da521a6128c6d18a2503962632869c5cb03a1289666b81b51ae526760278d25005e128c66b9073133a388c0e085b91449267666b90731ae606d44ce50d1809e369c25190c99c42387c3af8e00a0fb24ec25190738baa387a712c4a50946389282fc5090fb1369e02d840a9a4b013c6928da72072))) (q (q (ReplayFast.packedGroup 6 0x8943058e811d960bc41798d651bce010471580710f623f6486c8f4e845b06e47b080170012002c0038cc9045a3a0410d821f1c9a3b2c01d80371e0236741168e810c2608f4792862f000e33240228f4f030612ac0388d650f621ebc7ec86c10a863db416a80cd03fa09a4143820905d60d2a11ec263000e3324022823d00e1098e0038cc903063d3a11ec7b11fb2401c79d846f03da3d3a116c2f11aca12ac17c8f248373005c004800b000e332411182291d02393401d80371e0236741168f25095606e46b2422d8c06001c6648433045239341158ecb04463a0460d8c1904c640643238d651bce44e4020816904ae0b3403881fd0f6218747ec90f91ed9030e7b580071992306c60c80c31a1608b411e8e4d04ea3d84111822b084e3a0476586611e4909d620980071992198c13a86f71e4a108479d423d800e3324209822904363d84740863b047a3c94033900484eb001c66491310a0a3c042168f3a847b001c664842108363cec78086f7216508b60038cc9045a08f47b082751c9a086c1128e811d960bcc0b78de684eb001c6648c1b1832184c10081ff074209d46f3849f1d02087c76582510cb1127e031849e8cb309d46f3816518363064160838107960c041a84275800e33240ba81691d960b4c6ce423d800e332460d8c19044608ac1148e811d96393411e806700be38fa11ec659227217bc10081ff05820944800838105fe083a116c0071992006460d8c19047a3c9413a8d65008201c43d887b9045a3d84111822b04523a047658e4d0cc3019c32391390cb3095c16681fa845b001c6648085045a393410d8e8100ce0be62528b2a845b18e40038cc90032184c0ff823f014611a417c8f0108de3cec221822c85f310fc1fa4275800e332400c82631ec20bc4740821b008a087c72680711d96184c3d882011fb20b547b691311e02150c7a7426380c2001c66482231d0209dc12ec647042508f60038cc9183630642508f3b0956359411e8f61044608ac1148e811d96393402f8277041e084c17c82ff0bde08040ff82cd04a20e0211ec0071992306c60c82f11d02086c10f8e4d1d96184c10081ff04ae0944160838104f60f2c80540c39ed6001c6648c1b183208f47268229043608947b08e811d960bc431d8d650186097413191388187001c664823d1c9a086c74082291ec20bc46b282251d960bcc6f3801d1ed6030c0b781cb11b209d40e78007199208a47b086111e020894765821b1d0222bc47081f111ca0d1c1a182991fae1964792841b11d5030e0038cc905e2359402082f31bce18ec7b5816f039623641348e29042a0bac06187af00e2104c33048d985e223648154e3f9e4a12ac6b24e2b800e05bc6644e299ed60bc446ccd6504c7019c46c423d800e33247148ecb047a3a0411182629c53001c664822b04c73d8412c834e847b306c60c826304b207fc85885ef0be20b0489c9001001e084411e82ff0701098e16682628ae713e442285729c4b18741004e1b8aea14fa6d5c10d1f0d1f0609e80e280fb015c0ca807c869f184c0ff40c380921f04888834f018535ce2d4850d1a4715fc2ef4b2ba00e3cea3e2c5312209098e13181fa893f18ec30982150426080471781fe81a3187c100404b839623b2003c04b1d0221047b580d11aca001c46c422d8dee197a09ac02f089601ea003c04b1d0221047b5805901a235940038d0b005201ec22284a51e75001e0258e811fae0bac02c822d1b3a03446b280850042127c22288a10102145c0b281491bce012406a80070269127e0688d651e76012c7408841094a3daa025c0d11aca127c7b0804b089e111c79d84a31e49027612c81fe8097012c02b807b013a00b476582191c99012e24f8f611bce1f141168d9d1e9e05b406a804b01a2359431989698a42072c444449f893e3d3a49cc0d5010a008449c495580ae065403b4939a19a1b5a460c6e31edd0ade01681fa8097104c7a7804b1ec2108c2178f251e02016c812404b9e9e230479d841301a23594025822d1b3a1bdc49c8f01082e13bc792805b0c7201ec32f802d0052183c7268d0b1eda0af415b80851286379c04e82e51229250e01280d5164a03ca49cc41301a235943088da10fee016c7b588d989563c92460c4131e9e10d420e8f61103a3c92116cf4f005608b46f388bf80ae064403b422d824600ac0688d65039608b479d88c11e4a150429088bf1ec2113c37b8fb501023a040cb8ecb06360bb44db90d309a522fe4608f250a42048c2a0822d1e7603446b281cb02e6108c31386d7111220a40008fd91272112c780860307c211a446c84d121a622fc4b448d98df23dba460c22d1e7600ac02d8d72845b00ac0688d65045a3d842518f251133016c223807a8f8b3c941efc05b0f8908b62ea80d11aca072c0b98123117e2302068c055045a3c040178da100ee3d847a780d1117e3672068c055045a3c046d08f611656342c017807b08823c942258f3b1e9e03446f385410a4203942ea81b512aa369446c40d180aa08b47808da11ec200bc03b81951d960884740827701a108b602a8d23082636ac76588991d02386c03b8197032a36747a78de707be20a44a188211fbe08b46858b2b1ec2111c79286330dad250e6d58ecb00aa386c03b81971b3a3d3c27780251a46104c40c83e31ec2182c4a18e4c87bf36ac76580551c36) (ReplayFast.packedGroup 6 0x47dc5418b35240248161148bfc81a709dc069520198222b2c90082f116b9480659a91f704362a0a8ffd1f724022a0a8fec21b16b947de60891f7159547460d781b123a130460d781b123fe2a0c9028b5d094a128c6088bbb0c7e016c206844717fa005401691fca3cb0bcc31d85850b16019c8f251ffa3fe4816902827923de128c5dd5205894a304281dd03b0402480e169850ea40310dc5f651ff96ba47ec10d8b350c2612943eac7d5182147f610e8b34a3f72d741118bfca3f334941f040d3836206b402f80d2a3b71bc4377857d0b0a178c8eac1ab035a476c8ea51f780aa3f2a8fac5a7072e1dda8f9d1c300b62e528f8c43308762e6a8f7c06704b947b63f48812a3d712942518bbea3d316142c591e780ce191c80c91e58822478e4b8853e9853129461451e1967208a460051df958e08a455951dd8b1e16142be858b15822b3c2508abca3b7476c46481e311b5476e0f481db11e147560d681ab23a94766539842314f5475e306865ea3ab44544984b95972a475420c842f17652e565ca8b9f08462e6a8ead1d5176d470e30b802f0896470a8eac41717cd1af633486bca3a706bc0d8802f002947460168014a39f248429f51cd8292067a8e5c63b0cb947266ba910315cd466e01b919aa38f0b7408f4f97835e06ac2be858b02323e5c08b51c5860e1d0a8e1c48907e947060d781b1002946fe3a78b3aa37b46f401d802f14c546f6537802d163d46ee18290c2a3730b540fe468f8d061a3c2fd51b78c2e185428547ff8ffe20428dac5b5012a02342c8836b038946ce7e480312321054e0a68153002946c626d850ca3370b748cd47258b2e457a38fc71f0e4a17ea8d7c3c10b9a05540e951ad8bee17bc39851ab88b6114c31c8410a3530f040a081cea34f17340a181d0909f12bc3d5884ea34b17340a181d2a3470f040a881ce86af186c32c83f7049f02bc0e34249849e0d5c124511591a2077447446d98db244528d0c42d08563312774cee9193e10e477f519f87561e128b2c5bb22c946462dd9190a18b431416f519d870e45a2634cc691c86088c6fc519b8c3a080a8c9c5bb232520be083882ea2cf0e8c8b3447b8b2e43d423d51998ea63aca8cbc1070a193e4e0a381a09a3f3e4c68f51958b5e3e628c9c10523230eac7bc448d87563f242468786848f1c541ca86790ee6228c45287f50fd2091a8c7c7950bc128be38a8717145d1fc63fd87f0a2f316b48bc518d899217928c5c59910bd462627180e2a30f0eec1495185805601ea8c1c39f0f1e3db28c0c39f1fb545fe1cc834707a945f602f820ea2f7027c125515ba2b6228a3d6c7ad0ec90afe1c681f1066e0afa8b3c105037d1f3e30c81fe83770e4c0dd87190f9e22a48b34e458c2a391435251798f1e3f6a3dac8910f6945de031820ea2eb16a483e424783e2091c1afc35f057145ce1ce83d4a2e316542ac85d6a2df07f48b6c61d0c321e228b5c55909f145a6117824aa2cf19f42d18778a2cb0eac7ed51638b4611ea8b0c3ab03850d6e1e4835b0575457e22f8478a2bb13542a585288f5b1eb444b515b908a13e2348c20b21211a1634886850bf522564238894a1f30ea487c515985460b8a8abc5810935455630b83f6a2a73eb43ba515185761fcc40783c890931eb4424514f8cee0f247cd8776a29b194c3b1514b8b5e1f1c7bc8031014e03dc00a5129872244a287cc5ad21f1452630d83f4a28f16bc7bc514590e620a28a1cfad21e1450626f80e2a273205c44b50f98f1643e22e3c5c70182073289ac619040144a615d87f511461dd2893c6530da944967e485bb04c23f6a891c4db0a79447622f84b0a22f388c24d5111821a0b8a884c5f32011441626785e4a1f31a547ed50f5914e211c2eb50f18b3e217a877c2d70e5d3f1e31e8fc6a1db172c7c750e58c861022871c7030e6143862cf87130ee9435e38987b4a1ab044c7bc50cd8aa63c6a863c5af11a50bde09482f6a16715fc28550a9853a035a83ec5c90bc106ee1c6859d013e03b40dd50738b521782108c63b0421417e3d488a2a08f190c40250459016229a81cc8a30f521d92817cd5703963762814c4670b214096287850b201700e47bd50098bf21a827f4c03703f534266748cff0eba34227f1c61303f93ee62d78fd09f1316bc0e24f6f80ca102a7b6c3b9068a0f527b5c3bf05a20a127b0c191212522ce45980c1115d3d3e3098f3b805a07fa792c44720713c062bb8503224506f6018811f035606f42c84ecb80ba3e22740c7310e560a8c8774e4f81b60ab26bac4f51ae9216e3d5885a8507017c1414e4d8dc21afa722c5f90e611b7e36f865e9c7f006c21890d89c5700cc0ff4cc98c3e00ec0ff48c1879a0e02061c4430599001e0038cc911823a0406182231ec1198630f86608187230474080071992030c10d8e4c8187030c30987d4893f00dc24f4e298b9a0752382c7050559379e1098e2f0429367601a83f29acb14dc2084c1b8c3e00ec1fc48c18186230406182791835342e06e84e698371afc0614b2b8bf217c439848eb84ee0a4a46cc03705ba3892330c03b07ed196601c905e826300d4098449f8c260be61698200859b019480242758c160f82131c6f70cc508f62308670845b0a8c18c41b98c7210fc86340c39ed6001c66480c3002e06e47b08275045a342c01a803300623c047268d9d0436)) (q (ReplayFast.packedGroup 6 0x163c2c2857d0b1625a457c8ab316623fe456e8b2d162e03540e585210c5222224b4c58b0afa14342c2853d16a22c7c4be8b5915fa2d3456f862701aa25a24bec1ad15962a0c10e8aa3160a13bc0e58521138924e60d781b108a2405c59a46fd810606542c2858b0a7a09740d781b10dfa24fc5ca91c3202e00145658b1f083a2c2212ec08300e624fc041819500e6015402c805b04ba00240cb857d0b1647cc5ca8b3522aa40fc28746fd96b22d345aa8309884624fa12ec5850b1614f41bd837106ee18340268921050a0c7c12e8309156a2d342558b6086130c2455e8bc5177e2ecc13582f50a4627a2184c5850b1e15f42c581ad0612308c56782f50a4a072c4db430989562b1456b852105ea284212ecab113422c02041c6fd035e06b45ae808315f2015c0ac8309167a097449c8b310ea62cb212ec6ef1681020e37e81b1035a27044be86f10dde1b6c37591db01060a2c5d1825d01922c246148b5093831bf402a805900b6015c5588afd16020874582804d134312ac585497d8dfa16142c5893901062c4c5d183090a761bf449c808316262e8c182830910ea2d7458f8bbb0102087454f8b1f0b1e06ac2c2857d035a111422084970bbe2c24551846f0baa26844e081d912f92eee5ac875316d12e8e2c2858b160a08748f18afc962706bc2c2858b035a0564582821d15fa25c47eb8544810706bc0d6815b160a087457e884116163f9c5808083041e09dc589408390822c2c5808ba301062c4a5d1cb01161606c40d6820d01922c4e2558ab0927306bc1b88377035a1834897893902b61974589863b063d2c4e1a883d316252d7601687ce9273198c2c2858b088e14ea37ec6fd005606ac2c2857d035a2d742f0893907a62b025c2c6eb0c1a1a925aec02b12722432560d04d115924e60b9816715cd24360d681ab20d91bf603b80810b0a21bc37e805b00b21f3c091837b06e2162c0d68b35009a11341428f970a7a24e45ae8ac1121a2f6a5aec37b06e20164142805b16ba128c8ee4b5d835a2af45df890d84d6243259acb3516122d442518acb16992d46563821d15692cd62c2858f0afa162c0278ff909462aca58fcbe7043a2d52584cb51043a2f4a577c6eb0cc5243645988e3024e243237ed1c3010201dc227844500b23e5c49c87cf0b1615f42868585024614f45418aa315961bf4596821d17cd2b2e5db821d16412a8e58f821d173d2a0e575821d15b91f3e12d87ce9273162c2be850d0b0a048c29e8b55169a2d2456f86fd8a4213bc0b6898084bb06548dd895480331bf400c8bd715462a0c2228bbb089e2ff43138bed082606bc0d6825d1036414436b8753161230643af8057170a0c240ca815884bb1bf400c8bd715462a0c2278bfd17da24e45d1825d166a182c0138413035e06ac1f190d909d22bbc0158119032e3042551cbed15462eec02389391746097459a80270dfa104c2c2858b15962c2429e817700e21bf40358aa31272115c5dd8ba308261ec43d78fd920a2440c4048c1519a23062565c6fd00d62a8c49c845704ba2cd410d822516ba0bcc5c24aa3a3ca097649c8ba30dfa104c00c8bd71546002400b802d006e2a0c57790071776110c5f68bfd0306206441287b3044601c45ae804104ba09dc565500797da2a8c0168a83008e00dc57780170dfa104c0c1807100322f5c55186fd005a0fec49c84570dee184c54187af20a220248978c189547401c46c8aa317fa00645eb8bed200e24e42c5857d0a1a184c1b4820105aa2e143ab8c190c6e1c0432e872b0de63f6a803c01917ae1bf45518bfd089e2a0c2218bbb12722e8c5f6861308263054881881b20a2202460c86370dee1972551cbed200e2a8c5418bed207e3042551c64b15462eec8fe91fa954724e4035864b0dfa0fec22b493980322f5c908801917ae1bf421e8bbb08962a0c023844917fa189c5f68413035e06c45518b35202e471c57791fb00be018c56589391611471e5518b35007600645eb86fd17da11245fe81af03561d6460a8509238d401e3ac8c1498231d7c5c24aa380322f5c37e844b1506112490246fd982224fc37e8acb00c2015490046fd927e304437e8b0900ae019490046fd8dfa2a0c091920f16ba48345d1801917ae06ac1b88377035a401c0408aa3039623240da8aef032e2e1418a82ed11cd48468038aa28dfb483c0918c11017e01ac034920d174600645eb91fb0c721bdc37e520f927e3044033805924032eec9008a82a41b24fc9068a8308622fb2906cc1100b62eec20b8beca4171bdc2674c1198222ff49058ba3127e10bc5f6520b835e06c400a81b1035e405c59a8c1117fa00bc1148a82a41310cc49f5007806a122c83a4c1180322f5c6088a83200e2eec49f9201884a2fb28ffc285052530462c7857d133a1bdc6d0849d099d006600c8c11159547f60d781b100ce00528fbc029016d479659a821b045208945ae8bfd23ca2e1200cc019166a3f2c02a8a8300be47f23eac27f019d1ee60308014840b163c0d5857d036202ec05a80350929006600c8aa3006606ac0d88259016900666088acb23fe00640698b5c803347dc5418045040a48046088acb043e47ec5c28613003201845dd84a10fa90066900849f15de184c8fb8a83003206bc0d89017174611bc0da817b00e21ec47ec87b91aea029460a823f2371481e31c865ca403) (ReplayFast.packedGroup 6 0xe42839154891f120c24785908a4f170c26a884f0a4d0da606d8704860b00e46864265889a20720fec05701b206440af41ed83b2078446d40eb81d622d407488cc81d703b407588ac82d310f4069c489201d010e0198264803b0064041801d0dd6010c3a480d312fa05a4486877b03730f4c3ca4169a1f6010c3a480d302d206e410d8b650e9e2da20dcd1bf167905a65aa821b1659034e87d80d30d5a1d2412d87cf00121bac1bd83711f9647fa069c04d0e92010c3068b61136e2fc4611821f04b62e248dc874f183d010e375860d2396020c0218a6114ce29ec375860d0b0a0dc41bb858b225e14fc18f8a8f05ea148c50840438106010c069897d006e1f3a069c6eb0c1a06bc2c2858b035a44bc0c980d31f2e00240ad92070a75034e041860d01a5010e04186eb0c1a010c069d12f151e41ac04181b90cc601345398449150e128453b40c980761f3a021c6eb0afa162c28680430106183432e85f70e561dec549404381061bac306912f20d62a3a00ec019010607b400e86190f9e096c01b80332372005c01d81fd055e010c0648a7f14f61d6454540c98192034c5758a9f180a2e7c0c184ef0c12368c71f40d3844647c454b8adf16ca2d24881818306d103265f3822316a9010e00c801d0c32096c0fe82af03da46e43e7803b006e005c004803303de020c18280d312e2010c0b480c9158e2b145578ad5157247c432f910282d32c145818753161d032602080c917ce2e6c5738bf523e205a482d91c88cbf3f8407940c98cbe2bd40648aa88cbf197c3a98aea8cbf03243a98a9e819301040428943173e1d645d44043802e46f453d8a5d14aa298452c80f301aa02140248b24803b07b404188e3003a29fc064804314f503260f6808311c6007453f80d314b229ec1828a6100ce29cc8ec862701921bc43e18269121503265398a59094629da021c9710ea62a3a00ec1ed0106238c1828983019200740338bb700be477c25591e10db6268200ec1ed0106238c182898301922cc400e8be702ee010c2c2858b12e2302429f865f0f5e01c4209842511422eda32fd05110123f9c5db4305835e16142c581ad00c6147418290190a76058a064c2290106238c0f6865f001233648f080c923d22c82064c4ab01922aca32fc04304522cb404188e303da197c35e8add0306006c21d858f0b0a15f42c591fd1ff2189c89b86d68d7b185c596803923fa1af48aa83f90912116235ec5090eb22cea32fc229165a10ec47185850b16479c22b893e83db020c0f686bd0cbe24e235eca6b0d7a29fa0f6c083111207bc30c87cf04b600dc0198017007607f415789c10de223ac0f691bd14d6297452a8a7f14f6061440c836989de368a0f6c9c5008227a45f38b81173e2bac218818d00e21ecc41281ed08d20da435349e9808247c41158ae116e22df40c1905b10310da61b4837705c61dec606822b17212706444800919b2034c4e04889911229fc533822114d527064e08a6313d22de41158bd294c72e241158c0093d312944e2cac704562ada4e0ca7714b21294543497d92fa298c533821914d526de5b0821b167124365a0821b16d9238e48688e314fd268632082792139260e582822915f1242e0418a7309562a1c320909c91132224485497d92fa089410f8b1692fb2d1410d8b1a92732e041148b1a8cbf08ac32f490d921a2d6410d8b30921b088c1148b1692172e041118b4491c7299c10e8a62911308ac10f8b588d7b089c1158a628cbf29fc1128b3081071af449f808304ba01648e98ffb172918a60a4819c84bb1bac31d91d681071af432f8b5d0106097457786288d7b197c5ae8083035e16142be81b10d7a0974314844f0bbe238c10c8b2d03162222471c57d0b0a177c5aa818b035e06c4444c90d0dfb01cc4db46bd8cbe16142be86bd088a47f42ef802b00ea24340c5817d15cd1af65ae865f1082016406487490d7903260d881ad04ee032235ec6bd044e2b1c5db84ab18011af62c785850afa162c7fc8ab309562ce232fc0830d7a197c44486fd127d22265c0805923a62dc42178b7c8dfb01648e98b710b0a15f437e8fe7088a47f42ef8b7d16f200ac03a85d515c246c44c146fd90822e245ba888904ee1bf2444c05910822e240d881ad01921bf62558ab68cbf210430686eb0c760bc432f8ab7089e111c8f58b788d7b020c0d881ad0d7a3e0455b46bd81062d7412e8b81168a0dec0d781ab06e206c405f888900ae1bf41308a990d7a0a145c4826b119606d400a802b15c11af630685850afa1fdc22786bd0bbe0a1c8ea46fd8dd60dec1b886fd052522260418aff03960ddc1b88315017e020c5ae825d17022d141bd8371035a239c10388e30dfb013414242658c3209940ff4629966208645ac425d84ba089c1108b1684bb2c6c10e8b44810716142c58083032a0974314897123a614fc3a486fd11422e5449f47498c761d22314c083032a16142c586291112183422391cf1e49222612e862923a2020c0cb837b06e215f42c5893912fa143444489a1088a3f2c49f8e39085e0a146008b5915d62b1c13584ef121526868e88939035e06c44d0893f136f01d400a49a1885210bc5e9497d84ba00bc4b4c44100f524e658f8b2c91132a8c5a4462984ba3f2c12e80830c522bbc37ec075238118a612e8083032a065c0b286fd082601d449c91c30f9e)))) (q (q (q (ReplayFast.packedGroup 6 0x272e0088009023d07362e2812d03991fc61d989ca85771fc415d4ce799ce06d46c151e583e223f28f1c14504160c6a8f0d0b11fd206fa522c30d2001280e30e872c93ff27fc5228a0293ff1c544ff4a6b8b6a29aa8ecc5b50389345e0568103037d0c3e18791d88197015468b80ca9acb002c6b251df832a074a8eec00b0012032a8edc02d00ed2ace5598590a3b3037c8ebc709055946ee8c880f7237646a2558c20f1562018c0cc51bd8b72040c8de51d587160c8c8788f9b9f36414a8e9c6bf1ee5473e0a3805503412b761d38adca1f743ec156484f8b6a0e9c056884ea393087465649ff8e2627fa8c3d18707a91ebe3d7827723511dce33c8772a38f0e1415d51bf8cf227028dec0af038146ee8d98aeea0af190c82b4af98b022be21b0c22f071a0d823b9c7150ee51de61c88778a373002c009811ca36b46448d9811ca33f0ea41c044d38b621274269849aa2f31864350516b8e72152c3b0514b8026004406644d387ca134a89bcfeb212e143a522c7171489430e01881168e171c2c27182ac9413282486189f694130ccc1938a0885730a7415c5125888a01e209bd1a50e8904ce009800d016d000e09b80030265440e15483188da319cc36850fb9f860a1286cc0ed0e2e0aea86ac6390bf5430e19589f298230f0460842b18e0246b43a142458562091285bc4df09ba0ab25c0d1a902822e043d750a18c260802137c26f00fd4276307865d0bee1cb2836c02b022d41ae2f7872ca0b704e4156504d81be0ab2068c03b01a1412e307872ca03f01540665015801a004403b5007888a14f25fac03300620b7a526c3a517ea0f52509ca130e7229327fdc16303352d667fc8b590171046600481189ff3003c00480b89fcf0e943938fe18b661e227e5c0291f6904561f781151fd53ebe1e18fae98df0e8c6374faf9766031c02b81ce9f5b3c0401682de84eb104c13a4c6f820a31bc8b34f978ca63e5c8704fa38bee19727cec28b0f253e5e2af871320713e0620084589ec308dc054901e848309043b9489787ca3faa351c6150d45200e40188969e030b7c62e81fe9d9f01548384e3f8c321a8a715c4db0b620f942854da38c1a19740a8c5f50d45052e0a8814b00292b163b58ac49aeb16c480a4d65801203324f5ca13040e27aa68bc00b00ed2fd65fa897c9a1b21d4014800f01693206388879e849f16e41d1824e98f31c04332872a85ef1ce417b4c7189c616422c7c9e9074606ac2dc8d2b10c61aac2c786b698df317471582de98bb0b7c30e82e2952f0a8c54b4c29872a4382611c02b0231307e2db86930f11056602e8158983300d484d4c158b9a075a608c5cd02aa075a606c6430e85302639c84d50a9604b42944b8197020c62602cc7118ba089c63c4bfd8b1215ec2864bf585ae46425f8c5bb1f9209843c44691828a1a425f6c3bd07a92f6e007820e96db18dc5b6874297af16040538098978b0a8c18a4bbf83a601740ea4bbb8742043c05681be976701dc43a802b037d2ea684581ce9747015c0ac4b41968232025cacb93181e089c5a14b919726303c1158a949703191402f821296fb01548454b75a186015c03b4b7189ce16425b6c5f30cb92da6152838096cb3aec6ef817519792d8602b815e96b300340af4b5580b2349a5a8c28d0f252d3602c821496930f0c7cf4aa38b6a2a8a5a2c009041d2d06637821d19892cf615280d905bd2cee1c587749673050c0ce4b35868618a2125c67304952cc61b782668f0f1a4c3c34b2d8aee14f2592c05500ba066a07ac237070103c60a384030a81000607a800101e12c862bb858709392c7e2398e8a963715d48ab4b178eda08d41c040ef827e03ba589c05500f52b760598adc961f04e48a04b0b83463ebc0ce4b0989b642da582c1af054a3e7a577c0c715dd093e087824e83df07bc16f4b0383aa023455c4b018e560b8a425c84b0d012bfe07e810f00292bf62d88aae935b0ec41d989ac95f3118c55c4af586ea0d9c1704aef818a0052573c2e105c62b8601b81fe95bf0a9400a4add8b72071a2c7c0fd002908162be858f040a126a56bcf791596071256ac23907010d3e019834e959700c405c4ac7838a3de40189086958b0a9c1c04a8f951e0b9a55ec381046a17ea55cc1d303aa01740664ab7806a0fe255ac01302bd2ace38385fa8113116c0448450956301641074aaf87ca1252554c3e505792a8e08981c691d716d44754a9989ba142a11ec23504792a5e1e08380952708d4338409d806602724f4c3a313d12a3e1ba82669017099c11882968fd7202c3f54a8b820a0e8c0e346b787463de235ac6b50d6e17ea543c5871e012a0e0d591b494e716548b546ab80161aaa1abc61b06ad29ae26d91968e4b12dc3924247866e091a533c3a92249298e01290d88353037c7d1408b8352022a13ac02704e9298630e91b894bb10c48814a59804a35d252ac63f1ac9284602b8f6093d316d486a49c5877a38524e0c38b1f3926de7d6904a93433b3c3a687550ea63ada431c1ab10c50da61ce81c285970b2c1b443058c360c124c1c39f22f125f62dd919e9143019c45049438076428249cc3bd23490d7e1af8244921b172c2f0490b838a46cc05c48eb9ef207140468fee909f04440e3481d8b5613242ee435787e216e41ab47c3874e452a3d7c14107820c5236dc38b21c11af628f8d168cbf) (ReplayFast.packedGroup 6 0xc211826904422d5a134c169082615ec2c492892522198481f920280074b241b980550b06015c0eb8059007e05a41be857b0ed24b2c5648b5b160e1aec13482850dca000c5c182d3068e1adc3ca85e111b5000e319816505da08243ee90bf0396000c5f546bb960e2d6c1b985830eda0de42c492cd0dca1aec14b863d068e0c7c6058545170614941778924a59b2b242558c02a597104c13152c9805a104c03d52c7974210545ea5299886a10745dc416988264a648fe8168a56b16342bd80c924ca126a94cd2b5257e4a645d085830af61db42c6837f0c3e415c605874b16b603445f592c70e9e301a963c2d5258b087c5c152b5a53210ec5ce92b50e9a4a14961d2af17ed4ad62c1857b0eda16341bf861f2537415c5fc485d8df21e4a340c7550e9a2dcc9578baa8c9f199c363868082d34afc540864f253229c430f92810c7e2a242c1857b0eda16341bf90571522188c209803b257e2a0495a8a7902d24a6c54288790cce217437f8a8d207a1d54536529ba50218fc544900f08d2332411f92bf150205a4542929b220d4a6694c8433082610bc8fe8a7ca5831d6c5bd5299a57e4a64540841323f94afe30990d4a57b1db431f86e50d714a9e95392a1a5422e3291ec45b0819380e00f8e028e971db43b5923c86271dac32283130e954aee5ab876d0b1a0dfc2c1857b0ea62dac82b861d0eb22d9a606c76b18194ae620c8a58a56f4abc54652b5886a29f2959cbab0eb22e72886c60308664432943c76d250d4abe3b58769255d4ac63b58769178e1d345e192af85aa280a956c6f3152943563b6876b21a94aae0198259210d38fe3788e3ea5531db42c6837f0b0615ec5d69057172d4a9e3af875b17ed4a963af8a7ca54710ec5da52a18eb22dfa94fc47307c14a7637c87949c7f1db43b48e3ea5371db43b486c50d8e2a1471fc25b1c7d4a662188beaa52f2fac2138a7ca52b4a5453e8bb508362e7294ad29514e210945cb5295882e10c453a52938a7a1d12948cb7f08462dda947cbe10eaa2dea46dd11511e224c40ed88daa51b2e4c3aa8c30a4f749f493d528ba516107c2158b96a5172ec420c8b98a4f749ec5bf5289a51210642118b9ca5132ed42178b96a10b177c84252878c7e1b0a942c7550ea62dfa941c5ef0e814a063b6876b0c3e17ea93fc60509da11b41ee527d8ebe1d4c5c7527b8eaa2fe293cc6030c022eaa93bc661098a306a8fcc46d0c0e47e42614b3b873e2cea888c5a92221396e02c8e5aa4eb186c4295273a4e6257c33e8946a4e719ec33c8948a4e30e740df526f858e393a936c5cb077a074a935c3530631000e29080028f43015c01587a086e30ddc1b88314a4d349a465e8185188549a60c681811b2d499e230849aa4cb0964664434f84b20d3a832c63320c9498e64481731891009e01381f6a4c3086463a49d188e6090c4e8525f873a476292ec5c92245496e91f899ca4b316c428541198022046292bc39924660f52888c50b0afe17824dbc3850cf226da59dc78f0f09214e2d48f868eeb46dc350876d10a513de1518343222111ae4488b3a86b3156438985a30ece13542de917110ca219c421889f09ee1dd43b8835908d6216292ac59b11bd494e1cf878d0f0d494619183c8a49f18e4204524d8d321c8c3c4515ba1e21c648ad4bf187522fc2604c5c51811465e2da91968d5706ac35541cd876a07325f6c39d17d92c3e07d8b0ea49716a44864a5580ca29521afc38d06bd2b7e1d18aff15be0b9a924cc97085632d2923c2e10cb20b7a3e0c0f90f81491630d83f8a127018c8495243878a0e02920c30515e948fe0078009016948f632385fa956f124c55b523b8a3a14ea91cc229043639ba11dc23b0ce12a3e54783f2a45748a464b922b196948de1d28788a46b0db40ea523386da0d8c17040b98026003405c52318b761e22551c09307010a9600682a502023c023efc3a3154507b62e781ec854f0a9c3ef522f88663b8254bc1ad152d48b657f8f78a45348a4775841b1e2548ae20c8ca2a453109c2198ed6a44f186435447c189c61f02912c5970b2a2502911c1491789488680783f1206e186c172521f8b763f24046890aa1bf185486f86a8a43b183c30982e0a43718441fb483f907e20524cfc59b0b2e16544cf4a8f80762a3a0f6c1ed115e079c46441ed83da0774456521991ee485e0f088c69487153c2ac8a42a42b0e9438f8788821f0e8c0878035037d484e1528379054e2dc2908c5b90929483e286850f0e520fd23e0c2a50f811f7e39087dea41b16642cb8948957b0e8455e52078e42143a58fcb1f1d5148167838f27084e32aa900c30505c147fe30b83f0956f185c55b50c587424312703c5631c0d24d64978713126947f602d8e5b805a01ea703c54f0ab226026fbc8ed013e23226f6c02d1625319e0cd82d30341317e0c881d2980b319c6f68c5f043a08a46024ded98ce08ac1108c0498bf317c1118dec98cf319c6fb8219044a30126fbce5b0436322a633ce071bee087c63351fba3f647f410e822918ed47f663282231be947ee71d8cb5043639c28f9c61b0e552a3e1d0803500722a3a8f8c37506ce0b9a8f5c1430a79017e02e805f1789445688a81e903c623228f4c5f70bde1caa8f3c5990b2e165451c48b9917207840f588e8917322bc0f188b898bb0b8c3808b0198ba2c0255ac00f1569)) (q (ReplayFast.packedGroup 6 0x2f8a141c0f3092a0a0c023834f17aa150c5ef86a90c5a2f6431380030d863fa416992c08d87180c319900d08e62f7c2bd87690b122b9428984f513be28e433a87110bd918b611f828301e6011c1a78bd50c06000c5ec862d17ba199c3638259153a11cc35cc84b0c6518b602380f30c5a096454e462d808e03cc5ec823f05060d3c5ea860307f6000c3b6802308e618cc40f86410f762d4c1118a7912aa2dcc56145438c06000c3b6861d0d5202745ec8a9d08e618cc40f88790c5a08fc3278bdd0c822d4c11182210a8518b630e81ff14c200b45bd822b14f1150e53c903f16f50d3e0798047092a184c2a18613008e0a0c07980030eda1dac5ec86b917ba18b433385fb0c6e18ec5f08b530d860d3c54e46c38c0e18cc40d90510f3e1cdc83246b9808e03cc35c86dd17c51ae63b69068808f1db402386c30c6a1b8435c46c385061b0c236846f01e612543548aa52556128c56646c3808e1b0c3d9906309462b223d9c6c301e612541fd8003144e011c36188db01e6125452087690d9a2d7c60e822103722e1a361c0470dc6303c3b680470c82128c3d9464184f2190436147b381e60fec56d89550fb90bc624a86a8808f03cc24a84a1008e1aa46094047808e12840798283092a000c23682f10f661bd461547b387f6115451542f1808e12842c685830af6162417887b309462b3a3d9cabb18050bc63b6876b0c26128c56985fb0cae37b2023c4a101e60a0c24a8b0d1806184c5208c1308da181c001809d154e008c319881b103e209482887bb0f662d2c544804700e2128c56982f116c6087c5c5849f02f62bc25a5c613013a2a9c2c685830af616247a7823f16962b3c5b9c08501452d2e309800305e22d8c0298bf321ee44bc6134b0d8506128407984951482304c23683fb0006192c3668a2788a2289a55dc64b01e60fec4aa46d784b21b5c0fd8f99017529063b6876922f10a0e0798b99050612845d3428385062e843098a2f8eda1dac4c0c6350bf51aa63b687690c32096c3544955805a0154228807a850703cc5cc858306e612842518ba715760a0c5a5822104462dcc538802d10de477c3ea46d784b205822a1c76d0ed2150c350463380464a7a2a1c6e717c505a63ac8b9c81e705a436b8ba10a860fec0798457000615ec3b485890096142c6038a2f0eba13b43a789f91706302c169863315d91b5e079854307f61dac2c185890eb21d4c0258a8d185a088c4498b6681e7012c2a181690af6162428586d71742301c079875d170503ce276860907f6000c2c187690b12480c5768a6310423f7c4aa853d160e148407987151481255601689548daf150c2c4857b0a1600b4001862724f226045d591c50dae2c344aa8981173a150a8e2c00310523f645318bad95e6480c5cec75f171926063ac854393022eb42a1885d8eb62dfa360c76910b918ce5d0860920ce2d6c02986330af61da42c480e509ea2964289881b0d8241445ce90650c7a145c601874505d608243588c811495419e3b5864523892e763b587410e86145c183906516b526064c0816907f6000c3b585830af616245f58b9d17f2189c957850b17ee419c9428ae905f217bc3a0907b0e854a161fd876b0b12160c4498b5700a6296427a881b0d82414483285171c5a1d145f982eb04121abc5245203805a0b4c0cb9145a02a0472833c6f917f52eb65fb804b8c3a012a4c0c543130228ee3a692c293034a142a14925a58a2d6a46dc76d20cd1f7654a822316dd0be601b82f88f7b1d340258bf68dd321c43c94697970e08ac542454397d605a60b486130af61da42c48e3f0dee415432e91cb0c4618dc2a1804b0a161ba433386970fba1ef45d68c2d17f213b452e8a470fef320440d47dd8c0e18145d547bd8b060fec2c486370a761da43de851f149d1ba660b8bef0e9e001a34bc5890af6184c025850b02d238fc37b90550cba18dc2a186230d2e199c3748bab173a2eb430288090dfe4512374c6130dee472c3b486e90f7b2fec5ab879507a6087c5bf46e98c261bdc32e863723961ef45b386e9093e087c5c647bd8ed213b451d867714951ba62c183fb0b1214ec0358769185a30bc579851f0f2a13bc0c1898107a6068a2a1c003174e2fcc6098c27003e181c40488291fb2150c5318c2111b22bc20b4c1690dbf113c13141698c264ab40b48a8d0cba18dc53e874f152105a6309804b8ed61da446c8bfd0e55000e20981690006012c80792948097012c20986df1992198c12c82688dbf1a5c02546bb8c6a1b7a34bc4950b1a15ec71f834f093912562c6857b092e010c24a42698b1a15ec1348cc9092e1ba424e42698b1a15ec34b86f70935012e025800302d22a045dc8425252d02960da817b014a00047ef87bc809705a4001804b14ea108c53e404b884e4a8a001c169005a000c85080d100964a245dc404b82d2000c068802d2142080430c81fb06e64b2402a858300ae075c2c6857b04b21274134841917fe2b245838aa108e6012a134d2891741000e964805502d2104c00182690dca1aec30987f70fba105456184ab17b91f7655d84ab174d1b9695a900e8d774a2c9634269800605a413486130c3e4a2c5dc426982d22d74001802d082616342bd81ff04b2126c807928b177238dc5e44003882602040b4800304d24b2c5dc4269a59205a402c8b4f044209a2001d2c900b2) (ReplayFast.packedGroup 6 0x1d7c5c3427f8882369a079cbbd0a3e001a020c0f3008e008c020844d04fd0a0e3ab8c0a84ff03245ff40f3808e008c94080c9150a012c5c38697043e2ffc31d8b5e8097008c25992b50096306a023c0f30966008c94086e5008e113495f863514ea128454440478966160c2bd85df004612cc95a8c1b04fe012c14192810ed21e4c023863d05e109fe0118cc9051a12cc339876d0b0615ec1a7864104fd0d3e259802319920a343399281069e18f437d83dd8b0615ec842434f804612cc95a8c1b00960a0c94086490dc60bc69468c0e8507008c25992b518361b94079861f0eda16341bf85830af6415c2208a7d009649f454040f38ce612cc01192811992160c2bd806b01e61b94146865708b218fc13fd0850df503ce01184b3256a306c02586e501e64a0430f85830af609fc95f86350bbe011a13fc06b08b21d2c49240f38966160c2bd85df00464994011857b0b1a01ac259864b0ce61da424d8c1b00961e4c5c8404b8046187c01d857b0b1240ea023c7690f2630ac2508bc8808312cc3728023808212cc011806b008e4afc025845b21b9012e0258047257e008c0358041000603cc5d08b5b003e181c23683e11036087c5c192af180e0bc460182830c5e09fa178c76d0ed618fc2fd8fc10dc6303a141cac9094a300a13fcba10c0e12cc030827f1806199c3cf86ff1816190c91e427f84fe4a1a079c0470046088c95d404b804601ac02392bf008212cc22d8047257e008c02084b3092a1aa45ff822321ba2d7a023c04109661254023804b0d522ef2025c047172e012c5dc8603008212cc011806b08aa1254001876d0ed211b47018a29103608ac1118b77169e4abc3208bc31782199c3128c808097008c0238b97003e0104001861300962ef4303846d07c2207c43c80f3047e0a0c5178bc085071b2488340f3808e2e5c020804b177a11b4011801f0006181c1f0881b0c261db43b58fe30bf618ec3dd8b4f1786087c16a8b768097011c95f80410966125452086e71791008e0118047257e29d47a7823f172e184c02084b3092a000c3b686a9013a2ef454d860708da18cc40f887900961b14364868080971db43b5910713022f02011c041008e000c0258b9714ea2ee40798bbd0d9a0a0c54d802323f217545da4283805a010425984950af61b5a079c04109660bc2025c0f3069e010425984950ed6012c1ee87590ea6305c6168a410506190c34243dd8eda16341bf85830af62fbc5fb86190e9a4a6a1a7c0f3008212cc24a86a917fd03ce02084b3092a1db43b5857b0b1203cc1a783dd1742300c236863f0bf618746038beb0a1613b45f584b30b0615ec2ef85d514690f761ee8ba70ed61db431f85fb0c3a4aca1eec05b07ba1d2c30e8cd90db90f76020846d07ba2fcc02084b3092a160c2bd85df0baa25121eec04108da1b3425984950eda1dac31f85fb0c3a0f745b3857b0b12142c5ab84ed146e1b8c5b743dd84421dac3b6863f0bf6187402084b3092a15ec2c4850b07ba150c5fb84f5093e2fea2a1c75909de30bc24fc6e3146d0f761ee875917590f765bf920315d10d3e079876d0ed62a04544863f069e17ea079c0410cce1b240798a8114e217fc312846d07ba295c6f9881b103e21e433f84a514b6127c534827723dd127e110879f14da1c4495b43dd813a0d3e30e8a8d0eb229f2079c0f3069e1874959804109660d3c30e80f30d5a19cc2c1857b0ed2127c37d83dd02d20f4c2ef879687bb16242bd850b008211b431285ff0cce12cc24a80030ed22fdc2a183dd0fee28e22a1c4f515d2480c42e449f869e18742c4857b0a16010423684b3092a03cc3648769147a28dc24f871317ed127e02084b3092a16242bd850b146e13b42778bac869f03cc01681ff04b2011c1a7802d03fe08fc2c1857b0eda16341bf90570bfe0104236864f10f640346f98aab0ea61ef2079c02d00821b2433380031742181c23680f303fe027411f86b9154103ce30e8c0700822e8423686070cce12cc24a80030af616245f5850b24fe206c079879f0c5e18ac3ae8b5b181642245c140f389da1da43888a388083011c07986c70082127c5dc85431501127e30992bf14ea113c35d86c31781010636380f30c5a011c0018041172e2ee430386130f66127c9578ae31786296440d87bb17921bcc32e47bb8c4618d431b8bc1178e199c37f879e8f67011c5bb8bb50f6618dc3ab8bc68f67184c39bc76d0ed617ea020c6c7257e2e8439b8b83043e2d6c5f592bf23de09dc56480410e9618746038b83003e000c0c6911e8e6f03cc95f86c7181e1b863b486f903711b76610875917e51b1e07986dd0dc21b1c39b822304562d1c3a5861d25411cde9528a6c8dc31b1c95786e10e6e1d645fc906716ae088c53e4737951a30b4111906716cd1b863a98a3a8dbb1b1c0238a750dba088c5a7906725611b761158b768d8f011c2a18bb50d8e1d7c5bb46c7808e40fc3ac8bc28d8700b4356800306fa0dcc72d8b13169e2afc142826b121118b6023862d1c7e2ef2340d069178118b695f862d1c7e2ffa316ce3f17de1d640258c168a8711148fe434f8d024aa2079c04717624afc5ea80f3008e2ec495f8bd50eda16341bf85830af6187482b92af251d0a0e3b68769244d03ce5ef875917a1011e0798495008e1aa43168283153a00cc0ff92ab158612ac5ee8fc10dc6))) (q (q (ReplayFast.packedGroup 6 0x1cbc30d850c84871cbc84b850c80fb089c10e8b4680a301f471b805080fb000c59983dd170601f41128a8080fb02041ee807d17aa000c5998b8306d6160c1b9857b06f2090c0c882df15da3de45f585df056617544fd8995253206d428d8aa118163f2c5ad831705de27ca121c583127e0f7403e8bd500062ccc5c1836b0af60de41218ba117d6177c0ce85d50cb20b8460382b5122d090e5ea842917d501f6001836b06f2090c02d863100fa0b7c084807a8c63016c0018b3317060acc8c28aec80fb2fac1b5857b0b1218c40c88aed1ef201f45d0850d09de2802318d1850339090e5dc800316662e0c1b5857b06f216245f5863103220b7c5768f79056601f45d0850d082e13bc4fc407d95da000c599837d06d600bc8e1807d17fe122c5508267036a090c4c8463197d62ee40018b3317060dac2c1837306f21624583853d033a24fc290802b082e3ed45d0831516b6196417682e1180e0ad44f843dd80a21b841ee44f18006088c1148b1887bb01441e983dc84bb0f4c278407d8af61624868405180062d0c3ee8bc9104a303c3fb8af700a22ebc3058bfb082e298c40d905100fa2dbc029906521ee145c42e8c3080fb09743ee8bc9104a303c5fd87f715ee000c5a18051175e182c20b8a631036414403e8a9509de16242bd850d05e6212c8448b150f0e28b203ec0031686086c4048b6f20ce30c2028c7dd17922094607825d0c22248461886310fee2bdc0018b430eda1dac5fd851f10f2014441685fb217e18ec5b7821b00a62a54017807d162a0bd4418487997f6209460787dd1792109420e8a950dbe2f8a42ec76b0c6e1d02425c5830b12212a028d06507fe2dbc02882f31629212e17990670a8920965fd885d04ba000c5a1821d04522dbc8448a948fbb2fec3ee8c310b060dcc1bc8589104a2ebc4258b150a7e148c4508b6f063e0bd4506842f0862303c7928a9490971f746188753059a303a412c7dd104a18e4425485d8ea630c2425c84b186120963ee8c31104a212e3a98c0e904b1db43b586110bf51f7649f87dd181e2fec32190e90eda1dac02d85fb152a18442188bae8fbb190c3ee880515291f760018229168509765c98003168609741128a9484bb1f745c9800316860df42c6836b0af60de43fb8b9504322bdc16f8b6f05663f2c02c825d155a04d460e8267093a27445d747dd97261f74607875f17f51f764128b9300062d0c3ee821916dd1f767e5825d0fb920965f18825175e10a45fd482597c620940178bfb083a22645e44825981e10d45fd47f780062d0c3fb8b93044a086454a8b6f00563ed23fbc00316861db43b587f7152a08a410d8c0f16de18ec2fd861104c62ebc5f1881f885a24fa3fbc19701011f7660e8be300062d0c1be858d06d615ec24d8aad04ce11c412189dc8f7b136c285437586ea0d9c16f424983e209223ddd04f187a059c62447b3801a43023cfc79f0f6633dc2368cee8f6711c42398ee08f3f3ca467f846f1dd91e1e2928c30845b0ee411647778682406a3a5c5630bad08b61a0822c8e232d0410d82291cfd1bfe2cc86e990be153c87a46e5a1ea029236ec1950a811b5e2378d028d8f3d9c7ba87531eb11b0e8d08ee8830306046b646c185463c0235dc69322c91ae61a083d48d5325f437787888b43168434bc7171f4d1a562dd83ab22ca1e1c34a890a8d0312e48af467f8f1a1a548c046678e723982327c3ab038d190638986358716454a319c391228518be2e691ea8c5b0a8c1a083b9062918ae25b847a8c4b219c2eb46198b0a1782302cec91ebe1d7c7a645ff87a617922a1c5c90a7913de1de8e2889e31da43ca449f8b9616bc2f04495878646921f0c5751ef10d3e9148425087610c476c42ff882e108c64c42f1885e3292168c343244509a61e181d2800306d40be8000826f0bfc16841318bde17d435240d38e4e13da052c3950cf216643bb4047a1da04da020c50d2292143a011c7551e35006e2d68b3a800701040018bd100464a04068804716f60b545ef87590e9e006a023c7570ebe006e5f0863717a9000e01180d10c3e006c16a80470006034c80781310d820294134866281a7008c00d804701a20b5406940038006008c068801b05aa011c438900f01a71124225928101a61d5c3af8c0b1502191410f8b5a81a72e0c536927d0c8a088c5a340a597261d7c60740478006011c438801b0046034416a8b7f201e112c2248a7d04562faa023c6c117f5006e011861f0af61da42c4804705f2143c33092771836131c00d879317f5006e01180d1199208fc023861f05f215ec2c4850f24ee19842258449183611a424584c700361da43ac8793185d006e1578aed180e2fac5408aa109e2006c05240478046011c330844900974a9c02540478046034c224804725422e0a023c02301a61124023875b02d22fda171ca9114fa147c53a4047808e301a069c02301a20dac1bc82e3021a000c80780d300960bc493d80810456008c9408645044229a2178c76917261be437440d3804603441b5837905c6043406980812502188c00192bf0c6a18dc1788a6d16ee2e1c5bf8b8b171e199c4048829171a181437f887285e30de41b986370c760c5c17885830b1214ec5348a9114ea29f4177851f14190bc631d8637043e2d5c3ab8b6a8097301c5c180478eba2faa020c0230096010402380c917de) (ReplayFast.packedGroup 6 0x408a6b6c037040125162d7894496df0e9c5b74d278892142a044c4510c86022267fc2a915dd33de5778f6095f70e5457d4c8f9fa6218c83f80a902962f62644c2a30f5d32062af87132072435a567c715159d2e061518b808f5b45f4107806311550afe32982bf066e1eb2639c3330c6531a611690930eed31961e1898103a604e45774b6f8b5e3e247bc803107822dbc0468e1498bf464443d8fc8987b4114392467f8b7619fa618d19101ee3f248d98bd9015203ba616c3e9235530ae30d83f0984308dc0a54c1d8fd645a260bc0e706723ea25f9c3bd0b9a2fcc27b4c138a463b7a0ebc5cd02a6075a607cfab14ad303631b8bfb90f219725fcc48b17a90d5e1d58bfb06ae2fe43274a83828e2a0a592c07315073f24057c0a9015e005243cc60f0c1a2a9a27ec1c306c6469207fc0ff2321137626384dc822302340cd8b250052005207fc5cd09b603fc08888791506054c00a840309f921e62e684db0b6a06ac0e881d510f2054c1b98e32980716d47c34bfb807219648aa8aa697f32adc5534bf78b9a13dc1de8fc923222fce43d81d297c716ec26d87270226143a315c5bf0c552f867cd91629653138c0a680fd16512f7e25f85d697bb20cc3124bd987862bbc0e748eb873a0ef44754bd5875616ec404864f00720c141fc8617154d07f60a581fc97a316ac26485de979311842fd4bc78b5a1e3c2f04bc38b92436a5e0cfed002a0fbc2864bbd80a216425dac409081617bc00483f497630fd41d242e98a7a190c1744945874e1f1c0538f79015a25125d7c5ad0f1617825d6c7150666168c31a4bab8be2119a5d3c02f00b601e2256c4b909592ab655683f2974342ec84a85e4973b1e3c2d6890c9733132c85d4b97815202bc02d8014972b16bc2ef4a0d8b5628325c8c5ab1fe528b633b91f489fb173489144fb8732418226fc4fb0ad213f226ec3e50b62041c8cb8a2d1c6a137c26e868f01521bf432b845a971b1a1c2fd496f86560cbc193896e96e716b43c44b6f8b96052c0e94b6b891247fa5b3c38707912d8e1d5921e96bf148c28f8db496b308dc04c4b5796ae322410d8e0496af086410f8c6496a737d41128e58969f005408b811d014e47625a5c03721412d261d381c4968f08c41424b4386da3eea5a0cdb51b7e147c6dc4b3fa2321e1259dc03b207928b65168587112d2cde0f8835e966715d40e94b2f89961792591c57f0a252c762d790ba963348cc62f82e4962b31a458a8e79043632fa58ac229043a31ea586c6f50dd6459257dc679097e16647c24af79c16323c10d8e5e8d873ba43618f39086632ca578c2191cfd2bb67628e63043a3842572ce771c82086c65e47118e222d046fe82231c952b8e2cc90f521e1190619d864095bb172485d86f90bc12b6e2d48ada95a716bc2e58ad312192b6e2e5924b15a71be42ef435b914622a43fa881706b52b3e1998634959b0f0c52c4ac99fae48ea561c5b70f111e76032841080930354024879c87c30f840e94abf8bf21a9255dc61f05f12abe21e82e8955b002420548918b321c54448885e95570ce438a90390ee52a9e1d592308f07183c306878295430d143a24a9d801a00240af4a2d8b6228b24fdc78b13f5168607685a094e306b45a442ff884a0bfa45fc57f14e11ef601588be8eef0ee43bb43a58b521ef2069c3a501a52a6e2db924c804f182c01347f78c1e4262243c4870fed08f6345823c952b000c58c4a9180062cda547c003164529960018a64951b000c5994a8980062cba543cab516b129e68ff8a8e94eb0e8c916437786ee484a3b9c38d0ee50bde19782f694e3162c5434a6985561c32531c3ab058a1a7c0598add11b2202a530c4df0a19296e154813b212129663b4919e898313048b84a5786460a748e346a9875616ec3544a41877e0c7a51ecc73043a329251dc1950a7d18662be86189473132c83c4a37843a29a2235c59f0e26152c2354a2f8e6a16a485947618aae1ce43b0464f8b76193a516c4c7155d05fe22582bc82fb05f40bf8189031630f20beca2d191205f461f4a2d830e05ec6c04a2b945628b40b7817b1ad928b65158c3f02ce3142515c17f031205cc61d4a29830e05bc6dc4a278b56445a506c4c50bb927ee2d6881d09921a4c8ab49f9898a1792411c4c5104527ce1b1831493e312e488e49df8e4e36aa49ec4bb097e24f2480c9011d661d3c76449018ea21d5c7a648ffa4e623ec47f86771201277625f88c293a30bfc64940b7801e002405b4995825a0c9c39c83b51f2926461fe90cc93030f0c70a495581b23de24a2c3c311b524968788fd522e124863078fdc921708a47284909873a16bc7c489091ef123ae0ea8bbf11d52426936887b1389236e2e58e151d96074a44cc6370e1217ea43dc08d00623b2a43cc1d506c60712425c5ad0b960eac7bc8f89236638540e9808d1d9520c6030840a8cd319a431f85fa905b17240db48258de6198a404c035156e0fe430d87888fef19ac04884668fbb10342fa84668f0f1bac88744a5894a35642518f16894b12842528d4a8c77167c8ad43dd805e0fca189cd270632083a03ec0030a2e147c2908b3f06262bea028c07d00a20f7431d872d8ed6160c2c4889324f518ee86e807d80a20f74001863b00fa2c7231dc003044e088458c4631a08e14f22eac5830b12303494942b58ed615ec3b485890e5a)) (q (ReplayFast.packedGroup 6 0x4de0f68fc90f1a1a54047800f236645941cf876907720f5403b86eb026e1c422b1c8c71226158c01f88af0b9a30f6475898b9076258c3158902915f078401f89ab115e18ac4e74563807e158c4b5898b12ce458c33e809f1879158e0f38563134e18ac4c945618ac2175a854c22f2151443e2e68bf711d6479a884c96322c6240a87bd0f708cd33861038ce0842f085c29d510791be027c48150f78cde0e02831c03920c5305e1c78c16950704f454144fb877213ea5d3c441174d43a602a8874917f162445f4761865e1d824d7c3b1076626ba47dc03f11f508d6119823508cd3f561c3905297c30cac1c58be087b71b6c7ea83da82a7054c0e8423b88ca08ea327c203006e00cc32748ed805223b2873c911018223da5a2d17d1689438e4d08f44a1af1c4c4a94c1187721ae25edc02f07f127d64fa8710968b30445ed8b44a1a321e432d5085a10a150285fd0bf0cb900f60ca8193007a15c24e3c717138d43367f681a2a18346b432e4dd382ea374a85fc4010c6e1502859c57521cd424e2bb85750a79424622c84530c224152845cc1b248119962f98664968b30445a281d6a10b13843a1506989b6413c81f8078a0cf190c3f1506584660262831cf7b0cb21e22827c02f0056143281fc05700b6448a10bc2170a79408e86e904706353efe121850e9cdf166c2ca89a28e1715042708fbe8a7f0e0438591d70a7d395e0d1830508ad37f60278b5796ae321c10d8e5696af08949304b53a0462d5c5a94af1805e4912576caed15e208841138dfc9b13013c6c482271c9708647374d899d4e087472b4c91a4d232446c48eba95e32bc4725503b859a14ea66bc5ef19ad40a62c5870aa00706bc8014d8983063622811cb5718ed403602b8bb28d63136c358470b8b121c2c1c048c180060e6c12888c09fe710ec2178c949fd7496416e8fea9fbf156450d49df8b66277a7e5c451005e11627d2c3a11f493eee31b87e294f30fc430d8a78924b1ca44924fab89b614ec03290da9f530b544054fa78c7215027cdc5b724290ba60a185cd05d242e2566c23115993e4e0178f7a98e30e2c1c488dc922b06bc63840eb805e00e40cd40e781d6235c45e80e712293d7e25f84b7128d1a263448b2b154d27be04a846692db25b44b7c96f13dd25b64b7896c9da3055c0a7801492db0cf4199896c93df25d419c89ee915f158c4574e87855a17dc10a4e0b9c1629aa70dc5771c3538ce49b89630db6254a601d1b1212e300a705d14916112efe2ac8952977715644774b518bde18dc1fc84568d3b0a8c18f468b8d3a1a2c2fd4b038b3216544a84a73a26a38ca531d0a113eb034422b465f892e197c24d492b8e2613e2350cb170d4123ce05388f286633aec6e0817719210ca6194833113e924961f6925891e702b40a948ed8056193a386c4e10e19230e00984e3205121ce1448a628ae3051c2b841f5814e07d241dc5590ac626123e0c2a914b11ac61d3857709c62d247bc80ad0239170602d9124829b119c2fc85f50e8504462e683c303aa074c0a68aee807f04440ee88df007e0a1c4954111822223da2b8c13d0029130647981e1118500fe088803f243102f645d81e111d900fe4958e03007e0d1c3e09167014e00540a38e0a807f2444495836912a624ac70186b1232203dc7e480a7002a00fc04d80e50cfe044447b85c11efa0da4912851712962474260871710ce210c5398571017913064a584c112c11ac6495836912a6044447b85c11efa1ac4414c4b712951ac64b189251239135e09e80f7033912c619b8653207112be00a86fd1f250f6e2df84b722e102f62e081a7018212dc22f917110ca219c41d8859106612c425784d7017a1acc35883db07b221cc41483fe9257044449b81bf83c623da088c1ad0b9a46bc7af83a71efa04441e1823103aa074c0628c5f02a602b45dd81bf169200dc2bd826707020a248848e4e82233d7c08885cd17ee0ef40e9814d09ee24e42e78b0316a224aa581c3bd177e0e9c0668b0300162d3c9384b518b9a0ef40e9814d177e06b45dd906f16063f44938857b058524ae5a88bec82230444489c937090f07ac46342ed853a0c8c8944111a34a0db47af8d17234e050c27e83a7235e1734088834b1652464c7cc810522ce15dc053801500c2151463c825905cd04468d381431ebe044414b91a7235e45f47af85cf234a0eb40a184fd0b9a0bb43cb8fc904b2422c37a805518090bb67be9225090e1cbc82e8ed11bd23a1c176891f12262b3c49541119652041408891669f2b2b3c4b14487835a16ec7e4916512fa121c34d90e29ebf3d7c7c3c9371f0b07a446f4f5f92723d6646f8f3983ce231a73fce7f1c892afe1658e4f154e17cc55f4ee98022002408e4ecb80564512762c78b0d2929061068a409cff12342f245ed898a0f9422943618786212a122c7e5070a0ec4117824506c107d6056801483e707cc0fa85ec8e0f1c1c8904e778d361a242fd4e638d5e27c25ebc3c304620e9c68b83e117b22bbc0778bd703a90f8609c80f707c139862d585d9098a2ef272fc05702c5396e1b18b029c830cac8294a2397b215fc07b8a229a2f0e9c68b47a7815e3f4a2f6c7a70bd938fe2dc8fd3237a234c05480f701de2f6271ac653066e1d92719c0d1093938a612882570701382e082819c9c07040c05692709bdb132c39a4dab8ed6) (ReplayFast.packedGroup 6 0x464c5814e4785c2000c7044035806a4522721cf9d0f2d22467eb889104293826151869101f2229e0d888a698c748448598c62930f03140638986810f0b6c0434dfb83aa08dc8414b4580ea067a53acfd7169a224632285408d5717bc2f88b44869f16e43558a7485ff19dc34042f1a45622441a782ff05e137e62108f129b8b073c0e9909b1635304658d803521652fde90e8ae692ef145c3a289771c0e3d6a5f9c2a3073240043164ba99de614946e24b81a10a14f208ac4db02292ca625f896083af0f0c594824f15de3d840eb4181830231425bec39918210ede0018e291e0107be1db81a711be240c0829167045e026c4b191090ece0e5433e81ee9607077446f489da42e09360f588f683df227445280d70fd20a6c0f7824c917322e46959114949b153c4ab498781f2068a4c2c34302921cfc18d86470a810c4e189862c912b194c19685d7112a1d8a0f5c1eb122125e62fb906a83d707ac48e4967a11a3ba45d441fd83fa15865be88aa840f0cb48a641eb8ac207ac1038936908f1ce44964207877a24e44ab834717021eb44968745040d199e42388371efe175a103c32d040e199a2b0cf3903d6158241dc3bd149915864bc8937077a20ec4b389e9149a26143c685950ac120ee49b897911be04dc92989e917ee20ec2c789570d7e017c3a2892d12c21abc39c8f5292f324dc4c388c6817b25e405e405f877a0d0402f91a2930f04dc4c38f7d11bd261e09b8399130e25e446f4987826e255c2a8898711be16e446980e51206258c5818953072a24ac82c90e0930f27a446f49798b72234c5f981c48ac316fc4c486530d5e12fc3698885108e15842eb89791076153c39389871c5602f22b0c5bf09761582690c739142d231619588c497c31abc52941eb83d62442462c73908d507ae48e81eb090e464c7c246b7826e231a0f5c3b11f0a0e8c5f081eb1a56070c35b920d064222ee4b183dba1ae18d20f5c8c503d627a47be88bd07b622ea5f0cd211a563e642ba8f8f17c2258a690c3b1118a16640f589e90c8222f2462c1eb11892f86481892d17c2252a35bc10522ce1adc05680a70aea03bc0e8901f0331171e1db85c684830a741c6880f04821fcc15c4803932a200c8b54bc18b622f02120c767101a203c06b889f048134761118d1c98fb04ec8814bc9893240841f68bc898d731f46358e47044637ea660cc991ce532b61b28d2081c70d940714c8d801a00240b14c7d991a08741148c7c991b39ec10d8cc098f731ec6468227043239e2646ce43044237e263dcebd1c12087472e422b991a32b4110822b18f532b673c821f197d326664c8ff3115932662148435086e3262646cebd191a088c72e4423995a48142118ca09ce749246554ce180720fd2637ccb71e82088c73949b380ca056a4d4c9a903e226ca61ec3130629045e0048116983b19cc60e4c09846a164234dc69b0e462a9a426c4d5109a3022610c1a105ae066a60ec70f1fc127ce1b289f2979f0aa407d914082a717340a941318262446a5e5c3410546487432e91cb0c6e1dda424c87920a90e3e2d08849071d01c62098070968b1a647cd48fb870e23ea327c3ab0b7645b43274aff8fe6203c7ea468d8d1a1cc23e9c3430fa52bee85f8662871f0e3c86c47d3854631ba0e6c7d3039927c61998b6693a3307423c49a58666414a07cc0f9021200524c7c5bb1f3245848b28e4512f9262e378898292ff17245e345e38b5a1e3c2f1492b89aa24aa0fcc1f90029252619d83c8928f210c2d04941a08a1dc247dd16923da3f5245bc5a90a1d22be1b3823715ad183e1d4869b0c1e1e22456cee31e4e10c465647c184620efc3e04891a4560d3c4e8486183ea1f1a3ffc7ff10c1092639c8890814b19e405290a704911b9625f86e4826f04dc4a546b987321ae20e3caff038d0dd61a08d2c84a309441ba48a7846e22c209bc1eb026d21961c3838513a921666108a96826f04dc49b447ba006047209bc13712c22164481867b1ebe079c45789570b7a15442cb85d710ce20cc23d8963116e3f2209bc8591206079c45789570aa216f40f0813712c620a423d485983ce22bc4ab85510b7a165c2e788a71ebe175c43288ad123a27a44a984d509a2117c5e78bcb10b122b64ab85bd0aa2165c7af85d710ce227c4b0885f067222b44b148a783ce22bc4ab85970cfe258c453891d13d2254c4148358914f15442de885f114e211c41485d6915b21a47e4809b0f52219c41985510ca61d943878aa70ce61c9209bcfc90b760e7456b808f01723fe45b191910ed2079c4ab81ab0f1a25f48cd8137077a22ac5f6838105f62ad209bc78d0aa2056c09b8ddf0252239a294c1290e7214a22add1b3211a464227bc129024e26ea0f3c4f712fe07ac05e84f7143102f627b897f115a13dc0f380bd11f6251c2e68bf7221e23ac4a48f5f128202942df855b21e9079e27b81e711a913de463921909ee04442e6803f115e46cc61e8912922b134479e48b781361c92458c3bf20c122b614584f6866b0cd485747ab8d5e2bea3a5d03910bd13de4a584f71221158e48a801489ef244c27b92190b9a23ac5fb803f131513de2b18913118e079c0f0898f09ee02fc4d285bf0d5e27c43d5886b096e16fc2cb874a8ac7244448985630f1a48641de8bf7235e0a3405d8b45115e22c445688b7013e3382457c1e711bd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x237c2cd8f87017616f402f891d01de1ba44b185b30f1a33ec3789180818f49540eb80c500be3e1c92985b10b7a24744b186e90d5612cc49681411f1e0d142bf8581097624fc82181a1018e1582062c0fb018a075c8b088ff06d2173c3cc86a71ebe245207dc0c524aa3d7c2de894b12c2240c077845f0cf6153c5ee847881df441c4a540c78342413c07d40c583ae03141b480e3052903162e780ef1f1e16048d480c70b3616f40eb8b2912c2153c2eb886b110203146b2891121361abc36884d281df03bc49640c7852603bc0eb899b018b05047c791a9179e15fc06380c5178103be077859b05d62252077c0ef027e1aac4d3413f80be2332077c29300be145c17580ef1f0e0e7c4cb82cf077a075c3a285b10b9e45bc09f88ab03a6031c062857f0b022f0400680b509a61dec72981f1132504fe02f82eb01de3e1c1cf83bd0ed2075c0d6813904921c140058381027e09c40ea413f827204fc2bf8bc081df1da428b82eb0e8a075c2d881ad00be06640778f87077a0e7c45582cf03a61e248a5857f0d0e17ac1c082ad0bee38c428583e5091224f46ea8f2f0a423c3a077c1990ed20bac28b87450b6206b47c383bd073e2a6c3c4824f040603bc16782ed0afe42dc55181d485db16c441581910326142c1f28489127a32c402782251d5d0b3e17585b6849f16c4005810b07de2c8c55c41998b62173c1e1824f03a6073c2bf80c7018a3fb4554851307de2bbc58783650f0a1e6c58983d30331093e1e1876905d606b409f81391f0e0e7c1278aef01de08dc1c08e8721f5093e1e185b1035a042c1f785130afe42dc16781d481f72f6407d819c84930f0c0d6813901de2bbc3828dfa83db494c14941d783ae254a071d1bd01c604e467b80ee81c70f0c5ec81d301ee0f842bf80e283af092412781ed03ae255c2de854705da07ac1c7882906450e3e0eb81ed12ae464407282ed03d6151c1a7c5bd0b2a20a4125c24b0bad0bce392894a85db13542a385bd0b2a017c41485d710ce210c17682f306472b8c4b142f380be27544fe862b140d0bb61e181ad0ed246442dd91bb0756039456b84f9046e1c3c1c0897d154e1bbc55f424983da075c1768957234e12548d78b6303d609244b142ed878e07b42ca81d70b7a151c17988290bae219c44f8e330a8e16542de88290bae219c421919101ca1a5a124c91123aa24b20f6c1ed0492093e49c8936849307b40eb85b912ae16fc52184d5064607ac1248963069e24da124c32303d646440728595126e494c34b8961108612fc31241ed83ae16e42ca81ed234a12548d7836303d63de40e280e5013609244b1892d0e320bb2124c9031222092449641ed83ae16544ab81ed03d6093c072919112220ec47ca424f849e0ec4488424f80be21942ca83330d2e20fc1e441ed83ae290c4ab91bd1862093c179896303da24b21a7c8d301ca18ea191ce3f126d0bce02f891c849f3e3c0a08a22849744ac34b4249845e0e141918aff1faa295c407870f0fca092c55341ef8e2e09220ebc953069e267c02f88df1f0e07bc1278f871272255c0f582f30b7a12dc0eb42f381fa248a0f7c8df069e267c7c3838f00be07bc179858e83df0d3c4cf8f87071e0a2c0f742f39f1e0a2c2ba8f5f05e5093e8d483450282093a355c54f03d9075e2a381d68b6f1ce44cd434f9cde237c0f4834f071e24bc49c8a4c871f151c4ab89391f0d0d3e4a9834f11be017c1c78f870b1f24e44ab84d5123a03b431d8962871f494c7c3434f92a60d3c7c3893912ae16f435c434f91be06b402f87690b6e3e1c1de839f069e46a40a082f3096622e434386990e760e0414982a9127a05041a2839f018a09dc8b786fd0636226460242f39272255c2de805f0bae219c435884311020bcc1cf8141068a46a449c89570f5e09dc155831b0e8246b43c486730b42449c48c434f83de3e1a179c5a103d507be49c81ef12ad093e6b2914b023e0672124c32722d507b6193824883af175c4a38866821f151c57140fd853a0c9c1c7405f821e166c2ca859705e603f402f81d713d222f40f088ee83af043c2cd85950b2e0bcc07e805f03d903f609b896513d225ea02fc2f300be27a47ac405f85e6043c2e885950b32164c73783a31ef2244c4a8834f055e227407e824f17b2018c02f81d716c21aac41d42f3821e164c7cc9254821f163c0878912847308e433841c9821201d40d1410f8dca3e642ba8d2b22ce464c2c782af039207ac1e191a51666075484390cb021e00cc4a48a4d0b9e1e5c17988291e610bce2e78797099a2b9480c82f308ad252637282af039207ac69591671f3215d41e181d52196261a45cc1d31822371242cc38712911b967c3858f855e22e444e828b0b1d1ae648189610dca258a2c7cc89039222e41cc80bd12ae0abc44e8faf13d2173c70388590f261ae45f68977197a04dc0bd816f0b1e365c6ef806305a62b9242cc9e9073202f470382af113a3ebc3b4883b232246cc7e480fd17b221640af8a8700c61aae3558ae107a62d4a644cf5911730d1c15781c9077a07ac8d2895719120a2c44ac54f03df25842de892d16521ce444a41c991ee2c0c72e81ef13d2072445c81e31442276c50c8fdf0c5507be72e8b03039207bc90c46b98776390c35c41ef8b9e39cc4888d2b068e0e640ee81ef129539ce1a383990516390c8c34e5da42e) (ReplayFast.packedGroup 6 0x24cc2d7885f037e229407287e91b4a3de404d83a711f208bc43b40a5814a017a0dfc4d50a9618ea0d4c03f10be43c42d18a34814b00fc38a893112b20da44a690f10a9612c202fc91112c603140d480a5025a1e2c87c91611f9246448b2809b01ca19cc4a5890312a646742ce805e8353258c48880a5018a04de4b0916112a6464407b80e5066612dc38b854b101e204442187a90d2e137c3b2859d07ae192c328894b10e224fc592845a825b1e2c35d410f9c9e490a052c0a5021e258c7be81ec821f288401f80a5075628747c48f7d01523b1414a40a5807e170c0678937073a0da408780a514a2273c51f8a4b21ce1e440d3845f0b3a135456c8f6d0f4a073450b40a586d2033c2e189cf13da28fc5298a4b21ce1afc0d38be10149043e1ce80cf055e145c7e49191236603dc087878d0cfe3db40fd8ff902c6439c6988d1b026e04b42ac413783e2275a087c369018a1e3c4c1801b14ce3912062c03f12b902f601f8a1c814b13542ce845f1cc62b4442d405f8fce211434b403f80be121c01f8f8500bd00fe01f805f018a078c5eb88f6807f02f405281eb00be031401f895703d2237c7f88f7d12a620a408740bd814a07ac02f80c5007e255c0f4896311be46447f88f7d01ca2efc1a78952814b06fc02fc05f03663d6405280c5051a03140d480bd018a02941cd81eb007e255c09b876f0b9e1e4c7b685b10b9902f605e805e826f017c79c805f018a04dc0d481dd049906a614380a4833301d40d0413780be0314052828d018a0e6c4b189611652194c062803f12ae153c2de859b0bae219c4358869108622043d485a10daa38d460e8952817b077447b40a580be06cc7c3405f84963d64125819903ce24dc14580bd026e3df402f891d026e3f4c04d8f7d120602944b040bd817a3df402f8973017a3f4c04d8f7d131202944b540bd817a0a1c31540bd83c2173c26889dd017a255c1ce8faf077606ac157810f050e478402788bd0b6a497c47588af15ae2b1c7fc858311560e0455a81a906162d5a0f0c4c1118e04dc0f08f7d1fa6238402f809b014a23920f3c9370332092c90c88c7026e3f4c05485b911a60ec43488fef03ce0ef457c839d10c602f40fe85510ad212cc25d893f15fa0f9437584548ad324dc0cc824b243202f44ab85bf0dfe07aa2a8c8c7026e3df448889030f562582125c24b11bd0d66151839b1eda0d14696819d034623040a291d08497092c49b80c5051a03147be8f5e849703147be894b018a3fc44a98199018a00fc1ac895683cf018403288aa833306644b188df126e19fc92980c50d6d06660f385bd0b2a24b44b188df126e2584594824b118e154442385d1033215a427c8207907a223410345d18aa221a42cbc7a9040d092e8c880e50a2e0da48c98a4312a6092c48e45958b2a258c46f89370f1a0eac9298f6d0d6d16560f385bd0da216542e885970ba6258c92a893712c2252c4a98fc907561a1c83f88c7015e078447b86ab2346244405f86af0cce22147d941e791be24dc4ab80bd03ce23dc34392168da3258c46f893716521b4448e805f23260a1c1d846d18a9e464407289610b7a175c125886b12a622048b088c7026e078447b86ab12221abc7d946b98786052c1068fbd19fe0c7a355c39d191d1a561438872820b06ac08283431a5a000c45840bd927202f2348c3bd0b720e747e988d310c6259a0fcc3a10686229c27e82a31a5a1a440fc410f8b7a043a343cf7d0189079e0f3803f018918ae02f88b48c4b030447245b18a9e16c22e6c95f0d5624a22d8d18b0e2a12c2263c68f098e126a2ccd1fb0a4631146d482231b3d163e6aa8d510a3e35222b9c05702b507068588fe9038115660f889aa8a8f1ce450541cf88163dbc03081ce8a531d9c38c85728a27050c0cd438b8716453a071c0e3178113f61a18e0889f3155c29444dd87322f2a269c59f12550ab61c282ac817b0e7405e44bf800638a225bc38513490f860d787c0876b06b456643b1855e227209bc165026d0e3e2da8c02871b06bc461435b8c862d42124c76b167d080e1c2835a818b09240ee8203018a0da446f43258dfa3e3400a424f9202001a062c90312a6080c062805f0e5e2474192871921e2228c3fa8559049e0d1419b8eb6849f093c4964325818a258a107c1a712220c9449640c58406017c1cf838d0f1a494c062864f1f920a2c7b68ff9041e1da40d58fc90f1a1a54047839f12fa46447b682cb07020f2c3c68b0d15d90316581838d0406494c05d878d018a37dc5dd8d00871b258402f838d123a15648c880e50e2e0afa125c5950b7a092a1c6c0c5160623da1aecfe9056e068a192c3b521510c8e52582e9142d0bce19b81f10ca638347f18ec085db0cdc59b42e98e2e0c9c401424f871a07c412742cf981e0ab215cc35d13e10ab61d79250849f0c9415c4203840624da124c0c511ed080e06281be83af3ccc771847319f1075609d8bce81c706c407141998b7e2f7a09fc11f035e427a07dc14120b5038e2d8859108c62f02063c4db0b9a050c29e90db0c8606b43b48d7508c24104715925905d2123c60a8363158503160eb80c512ae24e427e8f86818b031406381d7105e026c8b08903129644244b188a50cfa20d417940c583ae031c8b080c501c613740f585bd12c624fc2cc84bb0dd1031e07d80c7105103ee06380c503ae)) (q (ReplayFast.packedGroup 6 0x1a40578b6309c242e4327820f0322035c6e08d411c22072c0e6420380be255c8c880f722c23f243cd8245032e080c20180af17aa1be422d4245807e1e6c7e4809b232203dc8d980690c9e017c4ab84af011a469c107819101ae09043f886a9037f035c387803f11fa06fc4078858848300fc4de81dd1a3d083e7e491b3232203dc257809122c216ec3b481ab03421f14101c45917f2115a0fed16512fa0eac2dd806900be255c4458a6b235a2cac86881f382421aec2a08ff9081907be361893a83db00fc4e989e50c6627820f5c48b1b3907a68688fc51f4d079e6608c9903ce22b42168eea83cf10e491741e3a35a1cc438088050a81078632b8447089a150453587e30e7a1cc20eec03f13b207c44fb41cd807e26a20dfc03f0fe61f9448b8b3711f904166608c991d6210cc74640d7807e0cec19b89f6814b00fc5194069814a0a1c0528e031efa017c4ab8939018a17242d790bb0f8617843c884cf00be255c0a38011001e03c42018073095e033c89f8068817b2a4c2fd40b98bc22e643ca40a5818a16bc02f895715ba031405285af00be255c2e4918e814b017c4ab80c50f860e9c2d78d171efa070c3e390bb0b9243e440486890ed2003c02f89570356133c23380f1080601cc1ad845710f22aca02fc0b900be029414583bb22fe464c8ca8792814b02e48ca81bf01ae02f43e980a4817b06fc05c91950746017c118810501ae029601f8931014a02f20dfd193017104de2a58137185102e605c891c825b172c63240b981720da402f80c5039a431c0728909025a07741c88715037e283c4e4829d064e0aec4ca41dd8646273a0e6c36905161e3c4c1801b050e39fa096d0c701ca0da41459183050e0d14397812d0e2a06fc52482f313c504b65298a4b03ba279a05cc0b9025a017c0628937039a078419985170e8a211c47b846b0b960f0c4a98ded039e264449f41e1818a017c0f0916115a6273a0f0c1e1142e079c52541e186c207ba0e6c937025a07844b1871507660ccc49681eb1fe2073448141e183da04b649b805f018a02e41df812d21da078c0f481e111ee0ecc0f941e1820e16bc0f041f3975a252a0f4c1e3018a07a438a90ed0b5e27240df86db01ca228c4528da51ef21fd43f4809b074e0bb44d541e9818a078c1d985af12a606fc36d80e511523de440b83a710b2240a0f1c05f018a0efc096896283c32f440f1857f226d04b62d781ab0756458487c812d0f1622bc124897d0d1a459205cc0c503e61dbc3ca849f03fa078405c8739137628541d981e9237e283c7f889d683fb07842a380b9818a145c0f0874503e61dbc3ca85af0e2a3dd439781071fe220bc92590a50bc23d6c2bf85530a1a24fc245844b01723fe47fd41f3926e0784062896300be0d848b081ed03df26ec0f389c883db45840f5c92d05d2254a0f4c3b318e5079e0f79139055907860f680c503d2078487681e7139a272436d905f03d5079e4b081e903c21c540f683b30666079c4db890283db03140f481e1143e16bc0f6824713b507b61d38f7901ca06fc50d41e99fe20a620f0c0c521da07a44e681e903c2031487681ed139e464407289ab03ba27220f6c05f077e43b42d781ab074e08c47be8f7901ca2724199871703d6223c3f98843238e1a5c14d859d14b2270a0f5c54b0e2e38d20f4c1e10532079e02f83bf018a16bc0d583a704623de407289530e2e079c14d8a5907021e543978c2e83cf0ecc19983850e2e45420f0c1e122c228820f0c299018a16bc02f87c30f8e0e9c7bc8a1b0a96288428b820b03560efc1d382311b5609645f891ad0e822fec8f1819723f5077638b854b057d07361c883c90c6a15b412041a98ffe0ab202fc0c5232a017c48e41418a9604de82c84d281af00fc4ad40bd807e27a44a640a5807e2314493408b807e245a02fc1410116017c05280bd21da04dc072810701ad050602f80bd014a073409bc5af0b96369472d8f7881af0e4438a82cf141d02f601f80a50ede017c1578517017a0f1c3cb80d70e8a0774504834b1da5035e1e380d71fe20a3a06bc03f1f1e15d41e3876f055e27fc14783a71ef20cec07282031efa3fc40d440bd807e02943b7805f055e145c05e83690e5e27fc06b874503ba1eb44f58e8481af05041a28f8f0aea035c7e8412b9efa0a5206bc56103410296488805f018a172c0528baf12c5029604580c5026e258a045c05f018a242449b405f91ee2444045805f014a26bc06b8ff10256033c417809b020e0ccc38a81a707221dbc3b382af159e27041e4890321ce168c339880d101e09144a5820f1a1e13245e890b3212e078a095c9c112c219e448140d7866618cc4a9408b807e23c401f805f014a26b40f081a707221d9c4878715066603047f8882f11fa026c1178fd5159e2704406880f0ad619d43e887ef01ae1f943f9808b0b8e09b4150829f06be04ac35981f283c300fc4d68c731299029606281e1073a02943c88f6d06d2017c28b8745055e1dbc397884712a6033c38c90e71ad107860f089be83c720bc0e1810703aa02bc0a2819b00b232b20f0c28f1fe2286c02f80c50b3e13542d783a71ef203947be85c5034e28642a5845f0a51077601f8a12839b03940df40a59222029402f81cd218e03941b481bf12a50736052805f072224cc0e6892f1fe220bc47c809b045e428c3b941cd8b3e) (ReplayFast.packedGroup 6 0x231a0b5c7bb02d60602257c19b095d0c7e2c585870bd214c418f452b8a5606240b98c568a57376c0b78cb88a53194449f45118e3a2a6222dc511031a374a0f3c1e708b624fa0bac93f0cc6079a0b5c16b02f205d461f447188e22c7a288ccab02f2313a158cf7b05620fd2286c5ad018913e6001900f0cc211f46ba43fd87fa24fa26fc84712ad116619f833b065a25d2037c06f127d0c9e22c8327127d135e15d8ce308da3392178c2f1127d0f661ec893e89ab14b42b7852a812b02543dc44d39fa200d20e3c3a3038d13462b2893e8067000c0198259016a06c404784fa899b04cc86144c38f1e12342f144c1867e3e5a25dc8a7237112de36384b70e9a1d647ad44b79ed21d3c7a444b198fe148c62344af9456231a243c5810bc111be330924688d7170c27c445583be079446443918722237a211c3f524ea0fca1bac0770102016c228431385460ee4189435b87320dd21a7c791165d0aae2118a04820f052439e82ab21b6041a199c09707010c9e193834f06660d6c65144338be64a0a216c97921fd108e38a8717148d0ece39b8ad483bb11bc6f98d2503b90ec61d88bb082f705ec0b78d6e82cf310c0b38c5a87630e9401c88528723079449b416d98a605b4620438f964e17820bbc1771b9a3a640ba8ca282ef0e3c6da817719090e3e0bc818d18990e16416830f22450dee047801483c313bc0f043698d322e321b1cdb7190e05dc752435f86be30e4699821b1a510d7e1af8c35043a30ca1afc2291a390d761ae8e6d043638821aec229044637c21adc34f083e32d21abc04f2472472463a434f864e0ccc21a841d19490cce21c84371bf10c9e2119205087610947844171864e062c0b88dda864f3ad40b98dbc864715dc69142e785ce0a8c1a8430b96be3a8a179cd7b036a337a176c51f0a42378a174c2c50f290b3e1b18b30857f16b430742bb9d223aa42378ce8857344c403291aa856f167c32042b18c362dca156c3432399097e12f86a085430dec604429fa2aa0fcc3ec8ac2853b15e4711429b9c3642ea14ac4db09c60472136c445100909967338eef04d63512126ccb918ee09ac61b424b8bca42542ef414d8a6605342c84249835a2a5c2c882710cde17aa122c2a31c8e4562120c3790ed21db45c386a305c1083e27e8d2c830b06b41388b6915dd060e3298f8323e905462f781508303060c0c0818d030a30ea0c1cc491b72060c6b5420791fe080e4c180c4824f049c09489b883fb14447d641f386f2000c16f41f1921203120f7d0390ee107b6015802924e1070616981c083d3113c90541e3889a00bc1fb41e1885e20647e6803f807e159a0eec03f0985070e08687270a1d048609081bf038608746dd85211d3507365838beb0a422ee20e1ce550a4236ba0dfceb1043a3962090ce051a5e3802083c72f0e19041649b80f783be23da078c5af1f3200d206bc5c9172102e639c854b040e4572052c3870b4a12e404f867b08be11e441c88170fda0ae2045c08b13621c4c4da408b8e2a271a01ac05f12ae00d4052808b0b9216bc2f08bd10f29029601a805f12ae16bc56e80350172017c4ab85af014902e6045803500be255c2e485af017102a605490e313423b043ab8f6481531c3c43689a11e8e1d7476140a5899e42ea045c03500be255c2e48069175e0a6201ac06900be255c01a808b0152029406b8b0914d61fdc22682650dba07ca06bc03f1e9e1cbc4ff81048153017c4ab91911f9221e48b08191015225f40fe81e1217d02a643c80a90dce2a9c0f081e2815321e485f81e88117017c4ab808b020e083c0d1408b80be255c04591af02860d2c0d0408b807e02a44ff872f014a00d403480d71fc639440e681dd076607b40f8808a815300d48b080a901e225f48d68b0d21a103c601a80f1154e1b9c3cd40f1806a02a48b091ad0dea4342054d19101ee458401a80691f920eac2dd805f12ae02944be9165235a2cac09080f1015e2e12052c0350dea1e6a01ac05f12ae02940f78241006a06540cb81bf0b6a2c2426d81c3105e29ac82783650c36425c1fa9189172e150201ac24100be255c1018107161220bc5358035237a066c4c680a90ae109060f780a500be255c0df810714d60e3c10784410db9083e0cd8149069506fe01f81bf014a01a439789ff04060adc082c1051ca1080e01f80a513fe1cbc0df805f12ae07bc0348f67007e27fc397834b199a05240cd8fe9121507ce2da810709b620bc8278e0b09ae06740a380ae83df00fc034835d01ae06fc0828e10837f02943cb4105a3ca022a052c06900be255c2dd83ab23223f248b08203020a064c0cb80a512fa46b459581f303dd02963cd9191020a065c8b0820306ae029437c81e6820b080c8b0919100be255c0df897d22ca1854082819103c507be01f916106ae263c24681ee837f45841018357232203dc0348fc90756017c4ab81bf235e469c0a1879b16c61a4c60f80af0562018437c8c62837f00fc1018fc9013646448d980690c9e0eac08281910f36035c03d8b1304823fe43f881bf183d041601f916104060d5c02f8957034205245418a09127e133408242039f92464407b916100d20eac2dd805f12ae080c4be9165235a2cac55b812101e202bc4c7820f032e1bc422d420f840616ec8b0897d22ca185439883ab1f92464407b805f12ae46b4595812101e2))) (q (q (ReplayFast.packedGroup 6 0x3dbc0cd46ff8aa647ea378c5e50dea4292375cda918a6086c6d846e99c5a0a12372cf6f05e11b6e3bd90248d8f15744e444278d8e1b6c1848427196d1b6e653843b1e291b462e48fd71592150a363ccbf1e82109478f417583ce1bd40ba46c38d7a32dc64d842f197d1af635e8eed08763bda35ed20908623d02199c3330b211aee40f84371dd91ade0c0903703cd17fe34b8ef68a371bd419344d78b8a146c05444718bfe293a15dc2bb08e2135a2a7c5f107da119a22ac6a10d5e231c2a791af08a9153e06285ab0d5e231c2d486a1235e153c1dc83990682488404083d50bb6079c359c22f0cc51abe06281490686173c0d046ab87b23bd2354c34305460e643168c5d034204247da46a38c5a146c3bb46998aea15dc34c46a18b5e031234cd07b0a751a5e21784171e3d11ee11883bf1c5e11ea349ccf1082e33f2251c4a1094634ea265c4cb018902f634280bc8d2313fc8f9468d8aaa0ff4651467f8cfe1a3429185251a951a3635e8d148d0f1474448467f9a9e35742908d188ceb05640b5466f998a10bc64f46678cce35146a584191aad199e3338d43085e3532333c4170612351a32bc19500522c2a32ac6550eae1d3c69e46559ad21d7469f46518ca233f467a841719e119463288cef083233ca328c309085e33b2327d1e90151190602f895688f3024423c463b8c760c2420b8efc8c773d1c20c8ef2812b16a426d9123012a164231ac7951952333c28f8cbc8bff1ce450a44798902119a046c08d20e204440664395836a0cb446743938b9235d2185c0cf019a0174936430180120fda161c3010585050619f8663062601bc64540e981d20502146c3cb20910a2e5a0828b1d32149475c428b8a420c2a0b7c28b1bba05bc65d428b831205cc62c422f85160a341178910851b18cc062828b12c6260c5ce92530dd61bc406790e712960c4c25a8d52845f18cc1468903045e252c2ff80c4845f08bc1ca80c50b4612d422f867d0726237c7dc809b13a10e4e33e85a307261fac23c437586ea079a319c34f018917fe3c8918c8acf16bc02f907d12ad0e4e1c9917a8283050487042f385e608646734479813e19f423c429187363db20e9c541088a0a6a0cac0c503a601040ca829085db1794839844b0afe39d2121c5a90f1e090a148c34f12c1065606281d30082194c0ca8291154217fc222844f05d90a4606281d3008206541e985cc84870e7c14885e481db11142208d728083074c1a38197018a431c0ca926d0082198c319897f055614a412180ed132e159c2ae8a008acf1cbc6ca8f45036a022c67e902f00522c4a076c0c503a601043318633055614a44bf8347032e0654121872f218e03b44d187170aba3d12076c0c503a601043318633055614a44bf8347032e0654121895301da15746ca42438b52214c26d824317850aae0ca80c503a60d1c0208633055617242b381d3018a18cc2bb83d320f90aae4bf85c90cc6448c39782ab06263d142ae894e8c670c4c0e98aa1008206543318da705db0bb44ab41e98a522582020c1d3068e065c06281950f22179426485d10c661784550857f008239d44c587910bca132439781e88c67074c06287910bca13241a385ad0b521cbc31981e983d21e4425b4633832a074c06287910ba22a82318ce1b20f918ae0d881af0df917ae219912e8bc7202c14c45d78742202a174c2e90531174e1d48e771015174683e85cf8aee386c82385428b9b17242f285e1088a2cb21c5c5a3071515ae2e4813508820c8c29e43f38ad623ba020c02f00820fca2e3c5c703b624d22e3c56b0e2623722e2c5c50b8e3b9c20b8f2c8b8f107420a8ef08b8b3c6476e84291e1901062d480408b7f38ec71084171c3116f677d8f45082e3c822bcc5c9064618c414d44878af2121a0e9c1d30b7723dc19085688b272ea476b432181e203120e9c0c5032a434c2e581d3075a0f0c2dd8b13126e0c842e5829715b62ebc51c8593117516ee0ca80c50b96074c1e18d6521a5159e8238a3a88273adc74984171d4100fe209803e87c7104c1f143ff88260ffa218c431127d10be217893e80db01b449f44bd897a24fa25ac4b5127d15762ae893e885710ac49f4437886e24fa2aac555127d154e2a9893e8a93152449f4427884e24fa212c425127d1086210893e883f107c49f441d883a24fa20dc41b127d106620c893e882f105c49f4415882a24fa21dc43b127d10e621c893e886b10d449f43138caa24fa0d3c5c5034d0bb6176856682f70d04189416782f6059a150c37d0541081e3398206841f0d0c10745b3846222ba269ca8b09a50e162e4838483bb10ac0ee42ff8b460bfa19ac165066909161a18244838716cc0e145b9878e00d2288c5b30a2116d6299870683e70dac0f941e38c22078a2d8c50d246d069e0d3884c8b430024616459b8e6e2af22cacda7249e079a22dc323112d045e0088116885310a449f436388b60d8a2b7d0db09b640ea16fcb3d05be34b491a81628adb136c7d590db027a038a2b5c8d703b624ba2b4c8df03b624da176c2ed1bb214947a345679b9e3c4c2918f228a8f151c4b04565a1ee16422b0c457064e1314182438f8b920e3a2acc5e7217514de2988537091d154632380670b9210422a7c8e903b223422a3c6af122114b63a280a882b7015c5b08e1d02b50a467ed85e123860a420c0c1a302fa) (ReplayFast.packedGroup 6 0xa7e2e880c4850310ec2188efe84df19bc65e417582ea09262f280c482eb05240ba824903421a64136d0bb0189097e21b841d0852324a124c14903ab15e406241bb9d36078c7444175829205d40ca902282eb052486e81bb06360d146568e1b0536066c0ba80f10f2e1e6c60f9062837701440a4873f0a6a14bc206800f001238dc0f381bb03360754247849103fb289c06241d5a06e0fd42a78506837706ec0ea8bd3087629da0eac437086a29fa0ddc71914f503c606280f1230606bc0dd40f1818a17240fe80f103764a7439a41bb818a01440a482490e5d03c606280f10b9207f40a485ad0f161dec3be85df099e06ec0ea826f04be09b48d688050a8509be017829e84db138c12f8b210052047c32b41d583fa05240cd8c21104a19644e591ad081a0bc20ddc0c503fa1e2c2e485ad0bbe133c028814903aa136c5e181bb22461c7439180e30e7e411c86e85fb0cb60024230820111c635d212fc0c500a20524124cc2104922cd20fec0c522ea097c1a181fd0e5d097e89681490ba106ce22a907d02920d0c81184552176150439e89850366133c12f86a90f29097e1b485b084a30f647784249829217241a190230a7a161c2a084550ba2261416d90eb09fa2b741a186bf16aa2f14316836f0f2a19c438f41bb8b920d0c0a4810d2246408c15641b388aa2b7204fc961129619dc0d98249120602ec353809f12a606ec48e8033068e24b41968ce8849325844a58a2d114a220433b82870ca6151c3674241918e08bc4b083970982254a119c3390e75085e8ca85b8812b0f1c4b180c50b9203c446f85a7042e23dc0d691a5028643b424a91a706e60eb4496914b1aca025419583da842f0f1c06280f103b7076c46f41fd8b5a41f20d7d0bd0b9205241a2925d21b60684321826c81830304482407980ae01e20abc0c11196076c483414f8f1e03c2077d19500d1022610386a7000d00ce1cc80c516fa0ee4151822f0f1e02242e48033034e000c60d80ef0b52136c35388ff0032084a077c2a307720d041cc828701de04945e2814f02ae23040d89016834f0a8c1a0839924020d6a092d1ef042d03be2c385890b1613841c084bf0d222bd2019c0c5011217245be878f045e0a8c1a083990066049414384dd034e47bc10b845709b6138402c80ef1601069e1dc834107322f143bb82d102ae14e422b87bd23b634b2092c22f09ba08bc0628b7d0f1e1a9c47f8019011200cc1518341073204940d3900100062fbc120875f17fd069e15183b906820e645e2877705a2055c29c81fd08ad049635f85471eba3b1c3af8f4a806703145be878f045e0a8c1cc80510d6600cc35388ff04920064351900123dd00ce3598051011246bc0898033045e258415183b906820e641438529024a069c1198381162e09542ff81af178a08d63d082f0835f0a047ab81af1df23b642558d46835f06bc6828cf50956334a0d7c4731295069e8f786a2824b044c5be803305460d041cc8d2d04b6230411a801881130a8c1a08399011204940d3408981120d045be818106820e6469681f3054600b47d6825111822a5c0d7862b0ae6433c31641a7818a2df404481a706820e646968113006608bc4b0878f054602dc124825b118214a42ff823595d62e7c54f8473036a2352044c2a306820e6404481250469092635388ff0bfd08d605b86b305e246143d080590c5908ce5db8b9f082e2f9a092d00f248d02de45086a2811303140898b7d00661e3c11782a307720d041cc80b7011215f42d485db0702422c26e822f03ce114402d80ef05261ef45f940ef850e1ef40bd4089818a2df411780ef09ba0a1c1cc811306820ee4151878f006602dc4b086bf0a8e02243298c0081132df411784dd050e0a8c1dc834107320e0425f8233046a2bd418583051c2a02242c887030a06342a044c5d903ce0224508822c81df0e64089834107720a8c11780c516fa1e3c01980b70d4e23fc00c838101de0494573421386661592092c433024903be151839907720e041a08305034e03bc2f78433045a0c5c13780630425069e11784dc81df0a8c1cc83b907022df43c7822f068203bc092c26f052503be87f8fdd0c8a190c08681010a062f1422b84511422056c2ec8248816f0dfc1be800305c202dc35388ff01de2a9205bc2670c2a097a019c22f05460ee41a08399016e02ec0998bf500660054837828720ea0d6c170809109f613740bd8b17060a15ec2c180510f7a115c8f787770a7210cc82b4113818a3ee404d90c70226252c4a9859d024a1e443c7896112c60bfc33b8713128104960629195118e252c863811312a6167422f81f111ee16bc5be892d024a41f44ab815d0e8a137c58881a68cff439c33f476783be24da3b2c71311e90ca6194896e8daf1b5c06281f115a60a6236bc0c503e22514569829680f316a403c906915391a5e77b86d71e6517fe3b286970bfe0c2476d47659dda3d0420c8f148ea335743a88d5a8e9f2bd427d474d89a222ca20dc41b1dc232542128ed488371d34218841b1e0d1d36650841719551d2e2f490e48e83176c5de473b89a21c543a5473199c2141c2f7854f001e1032392d1991d790b9e17383528e332f3421c8be68e2f1c6438b881f0856322a38cce8b190e48247534717990610e474747078e0e32da386c11900ca28aa383c4211e291c162528f2a8e03)) (q (ReplayFast.packedGroup 6 0xf4c72b804a81e7031407387690b0615ec2f0837f0b1a16243a084cb0f2a39841e980f3089605345f5814d17061dac2c183730ed20de42c4875d0eae301c6058893023505361b9876906f24a9c93d872d0237046c18a8149032207cc216411b8ed231e43328bfd021a4262079ce5714fa05a454040e7818a160c1bf858d0b1215ec2f087410996111412e81a1206649ec5f58283170502b68258d2680ef13b41f94067818a160c1bf858d0b1215ec2f0874100ce02b4222844f00ee07cc015858306e616243de90cf0a7a2f144ab874524f6073203bc0c50b060dfc2c685890af601dc2f040ad818a16341bf85890b0615ec2f088c70e82132c3b480ad037205ea056c0c50b1a0dfc2c485830af617844638741099606240c3825d16fd01de3a084cb04b9019e062858306fe16342c4857b0bc21d042658e6100060df43b4879500ee11142258067015a133408d906d0eea142c06c80f104ce10b44ab820701e62fba056c769056a2ff482e8af280ef231c2bd858900ee0ad4056850f01cd02b6574818914bd01de463800306fa0dfc2c1857b0ed21624266811b0eea099c47f8bef03122a12033c0e517fa039a031c0c50b5e0e9c7bc80c500ce018c1d3823100ee0efc801886080ef019c03183a700ee06ac10a85f71c9e4002033c0c501de0a1c1d381ab06f20dcc0a64063818a03bc1438077041625b41a4806700c625140b54063818a0e9c2d78f79018a01dc07780ad0012019c03182950a8502b606280ad10c105361a9823114b20e041448795118e0cd45c940ad818a01dc14380ef0022405427180db01b202b410a83bf07c249ac18382890f2a05e446340ad818a172432286470a8901de06280ef118e031407780ad050e0d340a6894500ee32440bc8ff502ba45d4774407785120a1c03b879482f32d94198818d02f2316a0a7d1470189053606280ad01de0e9c0a6814f05122ecc02a805b018a03bc14380ad0692255c4a288c703ea3f1c0b8832909ee344c2558db483eb0d24194828a829f0314056814d01de16bc2e4814f00560a5429e85c12175053e06283a7228d053606280ef074e25142d78955174501de056814d018a25140a780c511da03bc5ba807700b61ac42a1414f818a23b40778287069a25b44a2807700b605aa0a6c0c5029e03bc0568287069a25b434a8945029a05ae4ab815d0e8a0a2a0a6c0c521f203bc2d7814d0c1e2db457d882d0ab5053606285c90ed203bc2d781ab056e2f54416925d029a003c7fe414f818a03bc0568287069a43e40a787cb01a230120a7c0c503ea03bc0568287069a231c4a2814f0bde18e4200815d02d635b4602414f818a07d407780ad050e0d344b68695118e1da44a285af029e172420182b10d120e348da42b1818a17243b485af03561a6c26d8511236216442fd84651fdd053e06280ef02ba053a0fac0c501de02b4143834d12da1a5487c81f505d2434415842e9818a07d4077834d12da43e431c82b1899e1c5a0fac0c5074e2f5442782b0815b02b48c880c5077e08c405681f521f20ba44248c5f05090ba606281f50f7a03bc05683e1074e0ba44278b4f17e2019428482b685d30314077855a83eb02b48d980c5015a43e4077828706a60c6c60683a70ed206ac11883bf1b560ba423d869b040207d42e9863d050a21bc60241f5818a06ac056876901de0e9c174847b21f20a1c1a9831b181a231c19a83e1077e08c40fa8a6717e214241ba814f0bb221bc81f86e885d34644056c0c5074e16bc0568f78856f115c17842ad9f9e0f8a154c7c70189094e0908227043236c20d7ca65146e2a02056c0c5035e02b43e341b38bda03120d7c0c501de231c11883bf074e25142d781c5014e0a240d7900d01b23b4443d895713660a1471680c5050e03bc46383530f2a0cd431a81891d7506be0628287066a03bc1a981ab04620efc1d38dab06360c541bc82a908f62d3c0d98b43029e016c0d741b3818a0e9c2d781c5050e0cd4077835321d2053e0a79262835f0e1489d419999ae446a0bdca7d031629b20bac191200d022e39785c907a60f343a0803503d640a40478571002a06848e7805b0dbe022a0abc0611ffd053e0c48a28820f185c5ed40f189c6150a05ec0350292132c14d4087829200d4265878b020e06641a78b1d06361cfc39e837121da035c5cc81a10c520a74067857b00e615ac1478685017a03c412c82530266188408f8087075a132c58e834f07e604fc47482b711e904fe1a784cb163a15a2078c03502920684039862906361cfc39e868520ca0c9407c82a901e20b3c18a41078dc601a2078c0690f2e172408380350292280c0788037168903c6068803509962c74876913503f6428406782590932358c4a58157144a0aea034c0f1027e053c3ca803502920ee40d08629035e01cc03a817b187a0aa41498069023d053e1a28794827f1e4c078c0350292031414b83450b9a068201ac2ad006a40b40ba4035855a01440ba80f1029243b42e485db05d2065481186292246150c01581b30b0e138c09f814f006a134c11781eb099e198c05791cf01170c4c19c85bd01161d748174339882636ec69c81cb01150ba61568175067205d426482ad029206841a280f105d10ce637c84ce855b0ab4195d17501890ab60a482ad018a159c83e86310336068434c86af0e7e272c20642ad8292) (ReplayFast.packedGroup 6 0x3a6c07886fd0a8613842c485870b82150431581bb043239b453a8b5506220c3413b8a4507a20c8431a4545888a03c437e854309c216242a081bb089e18ac0ba81950a8a19c47898e9b043239b453a8b55062208dc74086898eba3c82338c445032a19c4342c2270d0919c622280f10dfa150c27085890a8206ec3158175032a29d45aa8311046e3a042b586911d3115ae3af86708a8b11142278195219105d610f82150586136c81f904f0b5e05d403d41bb843e06ec161903f026906ee01781bb0c3e0dec2a241bb83c619bc017819503763884700856b00f601641108df08ad7087c33781e30376388470f846515e21d6471341bb843e19bc1eb81950ad63a640dd868908ca2bc4348c7591d411a261eb866f032a06ec017807b00b21a1610e8e548ad7078c337802f0d0a15ac03d80590d1115ae34281e3043e19bc039844b0ad60c8c0a48ac90d13086473646858ebe078c337802f1e261a146c781910a860c8c22587d90ce11a1610f866f03c63c4c017819501ca2c2c2328af10ce31d6c78c466f805e016c4b442098f461f6c104465ba11e1b2c3648f408c6b2d6487980bb053205ec34785a8816b02d405d80910b5118c62a08637043e2e02214c429086a18c2214c635083a10a476c46358c6a3b8a32ac00b001e01ea327c64f082e10bc6c8464f9b1a0c246c546459d1a0c24744463d9d4e10bc7524635882e3c22318c0c5061210bc76a462d843e1854125461989de0fca30ac6f5049117fe30885448bdb19543a88d36897b12f44b045e581e606c47db419789b616ba083c24904da143407985ed04da0b0c08385e5049215940f3819703220a6c87585ff04a22d74088460f8eba1d6c77545ff8646087c08381910a7a0a6c321826d01e6143411786a7050e01a433290090e85094613680f30a1a0b0c2b2894b07e6171c26b85df04a1135e13680f312963ab425c8961027f04fc47b44c592c212e44a541118322065c10f802b0222074458c914b023d041e083861509ae13140ca826d01e6143416185ff218a437a2ffcb5d098917162b488f6820f13140ca819d04da03cc16181070a1a09242f685e708a2171226bc26d01e6092428685ed09ad171607380c50eba17122f6c6e70331135e136850d05861cbc2628195033a03cc08384d708a2179e29c80a889af1434397905d09ad13160d182490dde09241e984c48bcb00e480945c78b8e1d941f945e1849214bc22190928bbf15741f945dd88e6419c1c645db843e13fa2e7c0350695039e2e785db083a039a2edce8b082e3a5a2ecc7d90151174e2a983fd06263c4a207c6430c9d0c7618e864f081d17467a08ef708523cca2e7ce991d4a105474640c5818a3b8476b841f1dd503160628f0708323c9a062c41508563c4a045c08b018903c607880c4817b02f40624087810e031209fc13f0189085e10b80c4857f0afc06240ef81de03122e6c741018901e603c80c48b971bc406245c98da203122e0c5cd018915ae2b580c481db03b406242ed85da0312121c243018916f62e780c48acf159c06245b9a4ba03120e9c1d3018916c631880c48a87150c06245af9cea03121c9c39301890c2e18580c48b5b2dbc06244c3898603122a8c5510189116e22d80c48ac3158406240d781ae03120adc15b018916ae3fc80c48b53385c062459d916e0312243c4870189163630c80c48af32834062438f871e0312211c4230189159658e80c487630ec4062455b973a031214dc29b018915664bf80c48a9f2e5406245458ab20312191c32301890a7614e80c48a6b41cc062424b84960312297d07d0189142659780c4825b04b40624503928a03121b0c361018913ee73080c489c72f4406244cd975e0312264cbc7018913165d080c4893f2dcc062447397860312232cb910189115e51780c488ab24340624433905a0312216c9fb0189104e42580c487c3236c06243db93f203121ecc98101890eb641180c4874b127c062438d874a0312023c04701890e1642980c486ff431c062437da4da031200dc01b01890dee93b80c486f344440624373938a03121b8c81d01890da692580c4869f46540624339a306031219acf8901890cc67dc80c4865344140624315a14a0312178d0ed01890ba686980c485c7369406242c3a17a031215ad0b501890ac62f380c4851742ac0624283a0f2031212ec735018908967f280c4843f172406242158b520312105c78b018907d62e580c4839b1e4406241b98f1e03120c6c4c9018905ee26280c482f31784062416b8bbe03120b4c5dd018905362ed80c48237176406240f38b560312073c4291d1101f606283a10b6243e47d4406781b20b0c018837a809703142bd858d06fe16242c185e10e82132c3b48795018a15ec2c185e107a60314025858306fe16342c4857b0bc21d04265807d01de231c03386bf0a8e0cfc5c5406780fa0a1c033407d818a15ec2c1837f0b1a16242f08741099639843b486a711fe2a445c38227044a2ffc2278a8480cf03143b485830af617841bf858d0b121d042658794809703142c1837f0b1a16242bd85e10e82132c033804b089e110c37081a101ce05244ab885d00f9039e2c1858916da14ec4ab807d85c6039c112821f151e2a2403e8a9481cf2dfc5bb851f171d012e06287690b0615ec2f0837f0b1a16243a084cb0f2a398407380f300d6)))) (q (q (q (ReplayFast.packedGroup 6 0x1ab408883f312c2177c2948be517d23bac09281911b2a13ac27987d5097a0fec33384a709521e9443f86d2824b1c2c2a14111843e050c23a40cd817a010400083210caa044424a91a7239e0332088c3fb0bbe3ec41898f430956199a073c21f0ae214cc2f240bd805e0fdc3ec81e3006a00041fd86650dba02a205ac2c30656136c267847d09f5023e2cf8770804b009474d40879cf2357c1358f5c80ef39c47a1826b1aad013e4a583f30bbe1aaa011c52f01e6133a000c195037606d400080230c9601dc043807b085600b431e8227009d021e043864b08a2087c0b5850d0af609240ba81951e6e3ab429c872f1fba067430e84e1037e3622043c64b08a2100403a8249043e05ac286857d0af60a7408385a9064615940ba819502ca194c4b0822f1296077423680b50b8e039c8fb808f0222052431480bd09ae2364270910b010d044628b85c902223acc7a687550fc6001a088c64b03c21d7c6c28ec911b231ea05ac075043e3e3c85c91a718f202346844077804606d400081bb00ee06540e581110c96114420080750c96087c0b5850d0afa15ec14e81070b5209242b28175032a252c09282bb1d1a3a4405a86cd12c208bc2e387531d263a547ee872f0fc614e430e8de7010e18a2092c1250ebe08847334125843e05ac2bd829d020e16a4191856502ea06545a681250c52074c09981bd03f202d20e9c94b0ebe1e7a088c075053a041c2d48195234e023408841cb9d161d7c77041119296039e3cf875f057501de1898023836a00040dd802300ee3b640738e19032a3a3c10f816b0a1a15ec1248175022214e40ce860f1df61cbc27081bf043239a20dfc195033a29d427e8b5482233bac0ca81111d1d039e77581951d1e039c29c81118eae3bf2073c1951d1e067446c860f1df501de0da80010646087c03b802d07be01ec073853a80ef0f7c10f81b500020c8c0dd81950a7614f47448e130a3a08647324023843e06d4000816b0a1a06ec191856502ea06540118077088e14ec317853d124206440a480e705ca2db411783f320ba364c2778f1881cf184c3168633225d01de03a829d020e16a408881bf045e01dc8d3808d1296075c236869680ef0a7408385a91296087c0ca81750aca05ac2868077020e072c073407780ee18747ee8f368397065446c8250837f04442288075043e05ac286857d0af609240ba8195037e2ce40ce85710a72072c054861d1c4a1ccc79d8f8b1f3d072e14e80cf0526096483241bf822206fc2288401043e05ac2be82490322074c0e582970e86199438488c11e75072e0888075053a041c2d4856502ea072c08f8133041d01de79380771e69083e4b0894b0972075a0e5c21f02d614342be857b049203e416c82c7046e444a0dfc075043e05ac286857b032a18a4034824b050e07ec16c84fc822311442008075043e05ac286857d0af6041c2b28175032a04440df81490c5201a40e983bf0e7a092c0e5830d041e1d3c16d84fc841f0924397862107a20eca0e5c3bf14b60b4408f41bf820e0a742d48323032a17246c481bf18f50446228807502ea06540e5820f1e6e087c0b5850d0aca14e463c819d0222135a107c249032a087c0b5850d0af615940a48629017a021c5aa820f1d59072e1248195045e11442008075043e05ac286857b053a041c2d4856502ea072c0c881d305de1cf40438b5504721884107c4e1041e1cba11cc5fb0d6a08e2043c9f3010e083c52d811e85df0654117821f02d614342b2817518f2044412841cb832a2ce44a580e788da366430c8f40804706d4000829d0376041c2d483230aca05d40ca80350caa01ec8c285c923ee00b401183df0ba2039c0dfc46d1295039e0278e4b1d4d008e191821f0a76039c3f08022836b06ec0ba819500ae473c02d807300b2469c01a81b50c62199c6e78f1303961b1a0dac0250b1210bc1108e64804b3a242178e98800306ec0ba81950a2e05940008075005200b401580351672067401282ef036a06fc6ff81e11c090bbe6bf8d7d1b020f7c2178d82837f145c0da864b0a8a3f5c29c81bf1d1a1d4c74a41bf8c9607840df41b585c606d429c8e891d320c4474d41b5836a3a241ef8e8e836b06d41ef8825071d06d61718eb109de339c4d14025832a0004015819d005201d401a802d037605d40128fd70a720f7c0da8219203906d617183e3036a35c46bc842f1aed06d680e81b505dd0f8e66d8cdd085e3352177c3e305de088470c42ef885e13bc72482ef13310f8e1108e3a862313bc35983f2804b1b7c015802905c601d401a802d037605d4011875f044e387a011ced91e26364467a84ef036a0cb44cc40018376065428b816500f611142278311032215140118ed91e2636442778025007e21547ec901107c6182c2b586071c42389478f82af0086000467a402382ca145c0ca81bb032215143af80230b13088473540238322059428b8195037615143af851d004515167448e991d3607846bf431180f6113c2228195033a0c4446c85451d321a4474d456b8ad63b643048f208ad7180c3008edc8a8b15ac3448f12862301ec2278445032a43240dd807b0a8a162422281950d0a0c422c4c44501e21bf42a185890b8215040ca819d0996087c232844f0c5605d453a8b55046e442c27086210efe1a9c143879489c30b6c68843118bde01ec2228195089e) (ReplayFast.packedGroup 6 0x154c1fe8f070dc601d20ead0b302d5050e02780eb8c2a0c9a03ac5530949013e00c8641009e48fc205404f803222844ab924f1b4e096437f4019843e138c03a804f01d60fc46159031006a199425b80a9039a006453c834a8033013c03a80eb185640c401a83f10cca12dc10583dd23fe00644a589030cfa258a075c32b0df20b0a027c23503aa01d402786f904a1013e0ea86f900ea07540c680eb0ace0a7c0a1822f009d08d637b81d580ea04fc0ea80c1059a01d401a87e10535075603a813f07be075209fc1e7027e0312075c21509b6142c03a8035043e03ac7dd856e81d701d410f8235099a03aa11ac197046a16e2075c197021a085426d850b12f201d401a821f100a103414081e7001e051c7d5818d0baa42645d585e8815f0cec196891e80eb132c16180d701d601d40d181a1015e14e417181e70072491405442e389961852057c32708a600e42ff407589960c8c124807500020fec2a181490dea02ba09fc3fb000103ae06b84cb05860654177829b027e0bc4171866503ce03ac1fc42ef899615940a186330b890b8e26586330c590b6e37781fc85b31bd40b442c783720922146c5650c8109d651e8c60846f0ff4293411781b200dc00a411598a2312c2178c528203079c0bd8281056e065c080818d071a136c10a821f046e1184231847f0902045408b840720820cc40f3818d0f2a0caa08ac197071a0adc2068fef0c8625e42398203215a00dc195877d0bc504061c6872109b60854080810d124a045410f817b031a41a433182b704ea08dc140c281051a2f9c2188b9e851b10ec9048b9a850329fc53d842f14dd09d623084630bf6101c00a4255842a0404530401b850e393412486df045e198c1cd84490036141412a827512ae0a041464125a13a409c1a38124851b3d5404f855706f2231c84e83471f21027e2a58557118e254404f88d685030e6c143822f0cc60924224801b1c9a141412a827512ae03bc08988c7213a155c1bc905d1ea109d6117854684ab087c1c7817916da0ee434c83d4803708bc33182490b1a112436f839b00960a1c726850d09921e0c00d82030afe087c32e8cd104aa17dc14083cb051a296413a85af1c9e3db417d88c70a8e14aa140c3d50772151c26f8f7284eb446c66b91ad003508ae14380ce841309d47e7802681ab0a645a38296810f09dc1ec406d91be076447b4019810e01b400c8421084a3ca200cc087003201b478584370e0d021e00c806d194e32bc20e870680db00641318426803300641eb80f10d85006616382d921ba0a0400c8e79008a01b458a822b0cc22cec55d9265070a366468184091ede20c441390e50c4637846af8087000e0bd406a80850411006614082db058e0b8c00c924f200a002490d839308fa0b0a140c2c71dee0b6c14082f305b10b6e16382e305b2006416d8ef705de0bce35d8ee485df133c3798f0285b72ed410f82db0846002c004840d0fba17bc1f884ff07610b8e5ff8ba50c22435216cc2c7193644c465f42c78032192c1638c9b150a32dc21a8caf05b2331c17782e521ba001c171821f09f22c52177c61b18560fd40058009176a1f742ed42e581e611f43a542e392ae3dbc2918c5485b31d6465b42c785b20b1a16dc731206d0b6621d864b05b2228463742d9887610e47948019043e13e41148e3c85a3102c20485ef06010b1e32586bc857718ec78d42b1886a10dc6614281831a198a137c3530d3a0d420b6c435086e05b2135c26b04de32a420e8cb284df10dc2128f1084d73cc465e84211e39097e10a80f31b39094613782811e92482477a42378b9a05e2107c64109be0bc42e241f98a523d0a0eec6ef0cc607e40ee820f0102079a107c6ef099d07e637781dd099e0314083859483bb3e4c0fc81dd07a6133c7c981dd23fe085418a83230db5077637686e703b907e68058f93030104462a98f46804b044401241ed8b7e07b431d8f2283db0bcc2db41e38b26078c28f85211b91078e6098dc283c3079446f41dd864e079c0dd91fe83af074c4ab83fd0aa63c1a0eac0c50182087c12e86150045074e25a894a8397087c10a9068818b10a406241bf81e6126424b86e70b0205a2060c41b04be106c0608c97082a328a0ddc2c3176a16520dac3a50782104c3ca4175820a2b0209ed21b03c600e40d141338c821712092cf9123d103c633180cd8dea1bdc12440c18836108440f8ed6817b00041fd821f01e6119401184db209e16e4219805101cd01a63198041043e18cc2648069127206544b080cf0d7e151c3298ebf1ac20cb406088e6806702f422581750c66010410f84c908ca065403982870d4e258410380cd0066194c0788ebd1e821d5c04440f18d0e199479d8c7a819b1cbc82e8604817b18cc020807500020fec10f83230a7a0524057c21f02d60c8c22882b10cca14ea020c00107f6087c22783230a7a14ec0a48b6c8047000401a80bd0082008c0c880af07f6198c32b811106261a4c1ca808b8c9e3652011c023019a00d410f84c900020fec2a181d5099e2e043318939017a022c0a8925b1641022e14380cf21ce199a011c023019a087c264800107f6150c2c5858703aa03c42de8939069e134c1ce81ed011504460888eb1082e3a3a088c3fb08321912057c13d00ae06442b282e3015e133a011c023049103363318321017a00d400083fb019a)) (q (ReplayFast.packedGroup 6 0x3c1400f80710f623f6452e8f71213a06e400d404f8262080c0444041801600642f540338066002c32040338c72002c019879d034100de00c8068806707a4221800b057207a421f801908860b1c09284570c720d1c005819d0047272c208400b8032008c33180230032035c0398033068e002c85083d3079e0f2c2c685e1009e006c020830f01ea0a4a005c02300660d1c00580371fc60f4c020c0d70ace09242f080bb089200f201bc0230066035c1e9801a8067008c01986370032156406b81990082049401b8069840e093a01bc023006618dc00c85590082049449c828704560a7a019c0190ab2008c02081250342052449c865d0be600cc143822b0e860a7a019c023003219742f98041034205242ac80d7033204941038743049d008e01b8559004600041fd821f042a008426d81b70b7206447df4023806e008c0198068804700dc00c8022806f156401b8347068a034c06883d30a5e0cac2bb872f20ba172463540d381ce037c0cd80370ab20adc1a283470bba43bc7eb80d30cca0be463540e7806e0adc1a2834701be17742ac905c81bf00dc15b83470ab2064c29c819701a71cbc1e984b681870f4c297409f843e065c1f7825e806f01cc10f81a30342051c01b8021073203e406180f301ae17942978531013e0adc1b6846e8187030c00c80370042034c0d18561056e306c919809f24ad030e01b81a10a7214c40a481a3043e02a416e8ac9180900de01b81a1034603640398559043e1cbc0618331051a03bc0819035037a16d405440c38e5e036408f80390bce0ada01bc0c30342051c0d180d900e6087c3d380d7006e042c12f4037823e00e401b82b721ba3012069c4cf0d6d027e0d181a1028e03e40848399029201cc069809f01ae039c2ec40d38362087c15b81e70a6214e40a680a905960cca061c1a10292068c04f82b70a7202a41658531028e01cc10f8215065643340d880c3079a0caa04fc1a10292068c1828039015214cc04f8215021a0cac18783cd034215c40d88073043e030e1e88332813f00e433283f880e715ec025826c808f00642a386bf073200841a7895700e606b40fa82f10ab60df41b983bd02722ae4049804709be2b147a98c2709ce179404f407392ae439c00c8547019e1afc6ac802100af152c4a9404f84920e3c06185b080430d3c157801909d2043402b82ad033a034c1cc83471f2207cc0e484c500e618ac0768243009e04d40bf844f04aa065c390872912ae1bf406f823f050e0d6483786bf15621d1472f864906e60ef42fd9077070208ec1648673004211c42db81831a4100860a1887d0442361c6758e950042083a0a1cd9b1a0e3bf472480218042050a06fc347073200643608e5f025a0a4a027c05701a60d1c0e48f91073204340ce8215050609b402786c1054a397a027c05701a60d1c7c88073021a0c8c2d78da1042a143c394804f04da0a0c076862b05da067400c828706b21afc55887451cbe19241e680df0b35034e00c829900ae043410a819d0386034c3a282a7069e00642e2836905061e547f387271cee0af41f5843d089204b435f91770c91067625781950339070e10a80190a5e277c3ca40d380ae043400c80d306861e541768f9080af070c02b810d03da065403a41c380ae0ac47f381c309120c8a0f6c10d03460d1c0f680190f29097e073856c83db07a40868215003214bc4ab81ed032a1c040cf41ed80ae043403a41e98032198a02bc10d0b5e0c8c15d86df00ad067e0f4825e80af04340cb82bb1b4e16bc2bf8195033a015c4ab834f00322c2c4ce8655005a0b0c1cc835b05be1d14185819f04ee11c429481ec8587043415e8727003208542d7857f057f1e540bc42bb842a04342d7857f02f20c8c0cb819b104a1b92158c019099e006410a832903ba3f9c086831506460d1c90785af005e3e42156c17b08b502360f288c680ab0154046418b9b7e062c6ee42aba1ce163a14fd0e70bd90a6e2678275899609d400c806f118d09d626580190102132c00c88c709a21be465e404b86d6012a135c019118e23dc11787668203198c08040619fae01845a14239857e4304162420f9c0a383c28f8e0083a7006446341bb894212ac69a418d8d1e08e20a1c60b055a009a00cc0190375013e10a810d240d00660a18963031a013c26586330032074c47b81f505e2097449681d7918a254a0e9c6410ad106360278633126d050e027820b0a11013e02786f703760064027814321ca06345da8da7045e083c2a98f471de6482465d41bb8032255a0cfc63b05763b7c2178f22828700642e98956822b47ec08a843b0dd504f61ae8274818b10dc15884350a46314a027c0c50d8a092402782ab0a35013e00c924f1b4e0064124804f03ce0b6c0dd8aac819b083c78d40c5803203342ca80c5019b04f40e98143027a00640cf80cd005e01ec02c895703ae097e2a9823587fa3c4a0ebc41f086a39ac1108e98819b067c01780cc833f013c0a1832704d61b9c0fe414380322284898866f180a1984068810d1ede067a09ec019009e0924191829d041604f42d5814303ae06742d78057018a3c9418e40c584921bd406241d7a30a016c0eb41438182079c0d08065113504f603a865900723ab4066c29d0492013c09e8a310dce408203ac1a3005e2c2a027c019009e050c06680c504be0a0c4ab8ecf0492) (ReplayFast.packedGroup 6 0x10bc21d8c9c8073098c927821f01e60b64331401da26219bc86e801d0c7e209c71c8069001200e401d88e300e60fdc7e090dd0dc61c42039c21f07da2f2426d8737092100ee30f8661013a2f2201cce390012209c10f866f21ba00e41bd84f9111240f455d83848073122c95e82751c720194413821f0cde437407988e3180a0b94048808910160e84656834a803b19bc86e801d007647ec01c90e51ede255c020843b096208742cc8c6c8073437433788e323f63014245848908fa09d4079821f01220b3c04480d510160d9455785ef06d60e4c2c883f7063e301401c807323ba144c1a44091853202261e9817880e73e941d082311016359400583730e9a0d7a01dc01d08fa000c1bd861f007603440ff823d0bf6190c039821f07263eac8e0407384ea19bc4188f6f12ae01cc0058373016e231c0378555196a3144294812680e720c424587df04ea437414b80d5078600840ba401d803a01cc30f807f813a07f2039c66f21ba0d5c8fd807300e303cc136401d8cde437406483570ce600748fd8435086e2a04044807f21ca01c203fc4370cde10d454080891116120c07985e900fd022629b8f6e80ff10dc21a8a8101e603144ab821f020e197c0b688c680e743947b78071818a255a034c6170cd1015e22980c0809f0a542a1404b81e61cdc20885fb002211845b84047889e133a011c1910045011600c804512ae3dbc0cf4045808e0064005805112c214a405e8035008a02bc1f98eb103260d2c6ca804b056e3bac80c84f523f60b547a2404b801600643308b6b03d6175c14c4047801601442a985df12ae011604f810b043e097a020d1fb0dd6148c6618e7d04363922011c00b004616ea01bc00b0b89008e0fa82690016006414b401b81e605aa005c00b0036008c26f87450032065401b81b9073e461c143854723a500de00d80410032002c4ab802309be1d140ca8037004224b419680571d710106005801b0046137c3a2819500320a1c2a386bf008e3b347a9875d0ebe3dc484e8f6280470ce400c802305222df401b402380360f4419c83b90016065400c8023050e00dc0108245054647a487f8fad03220c6201bc903123a258412389628047244400c801b12c2002c19c804705e21afc06786530a8e065401190e71a7635843ae909d1acd008e75a8d59066e189200fc5290221006e00d801f00460f4c12880230032007c1e98249099e0d1c00d848901a2080c01b865912f2066c3e48710806f008c1e9800b1542006c25b4023803e002c320801b0032068c0d080d91ede0c9c15b84cf08fa122c32c803901e6008c01b811f073211bc92b811b06ed00de00d800b003e06847b782b70346140400c8327099e012c06c8041023600dc0714041803e006c00589570aa60c4c7a44037803e006c00581a11ede0adc0d18659028a14b2011c0f30cc20084539401f8036007c19382b702f6008c1e983d10236053472b81a3034200e406c803714c6006c00f82b700460f4c0d1800b0c82068406c8039064e05ec1e8811b029a395c01b811f0a020f340dc804b003214b419281b10a0e084c3ba8091012e0c3c1278267040d00de005802118360fe417081a70be20ddc4f7846706e6003c0b140238036007c193817b056e008c010834722fe306c72b92328047006c005802305e2156c1b4872f0e8a12da011c4870036007c193817b056e002c3208023068a0a447b681a3034202ec4a18367007204ec1928099019e09dc602402380161d142c6801b003e0c9c0bd804b056e002c00c80230346066c1e783cb191a12dc922803704061c7482683810cda1e0201bc4b712f21f244fa40238036158425b401f8016190400d8019003e09241ed843d006e0d1c1a28041033a013c0228e4f059617dc1bc8022809f002c5504045a2020114208800913960de481e8710808b0f2c124804b0b1a17d4022837912f21e04101404187960f3c1a283470492012c2c6800b0036064c0329033082217dc826838100820dcc0b180e10b5e01168d684b68083024c138830a806f007c00591010036068c0d080d900ca40cc208803702c6156c1b4840e806f0ee418b83651ed9007e00591010c82006c1e981a3034203640329033003e03cc0bd828303ce16840b183e50eee047a00fc00b07a6068403284110bea17dc81981a301b20f441e681b92202006c00f81e70096046c0a6803702c606b41b989ef0b22139c0108fed1c9e2a8a01bc01b0eee25e4054401f80320f4c0d084c52066006c21e8f368037007c2bb857f02f20f4c0d0800b034622fc06c83d109920064331803308ca0104273819900422d2c00d82f1028a00dc1439081053d00ce2f98fa2803f00cc020801b068a068c0f4801909ba002c32083b918fa007c0bd81b30b42047a00fc01b068a00cc0208019067206840058641028a068c0f4801f024a011403f8a6909ba2d2c1e88957077231f41788199098a093c10382870456099c018811f042a02b41554045a0561d2487e82870c22114c0bd8068803f010400d834503d20ce400c829107b61a9c0928068803700cc005864103d2006c232817b03660f6c0fa84530b420f4c1e886110346068487e80d902c6047c0d0805d058e010400c9091024a0a7c1438b4317ed006e0f48041001600640b2812f098a137c02782870422011c2a38f531d06332c79f80450892))) (q (q (ReplayFast.packedGroup 6 0x64079860d03a9004e10f800d0032006a002c00d003203cc1368005001a00640798282800b0034065800d010200640098017000a00740df84990b560a6434f858100950076079878703a900160068017000a020400c822f050e0eec14e82250b5200a4686860d01060134867839d22e62d0c1d981b902a1004e0048005001a40542b98019010211447e590cf07ce255c0098b5d00fd0016006901501020064004805b003a001414c86f504161b8c2288fcb06a20d4c1f283e71992433c43783bf0e560a148f88c23075a24dc012c0f7118d0016006801901e60a0c00680cb000a00640384005801a40542b9801900b60024002827d108244ec13740058032016c4ab8289047e0204234823d004a005c008835106a600141df82af0412035484481e2804b006402d808108a23f2c1f390cf0bf6035432483bf0e89007600680190491000e00180d1160a332200cc17b0101005e2268080801b0024006801702f60064228805700223d3a00cc01702f6003400c80c903f90066932800c802f003400b80d10042198200bc009001a006433182b7005a06540118b0a802b0a742d5400d801a03cc141828d006d0036006801902f6198a006c009001a0054193848b056d0056006800b003203cc05e80230c82195c0bd8016802704840128014801b00640048013017a190400e800c804b089c1108df5014237c200ec00b02f603cc00bc2830b89005600a8253043239c42908e6c802b38ec71085211b51003600480130046065400c80bd001611a44b08529003a016403d800d002e00bc3288025011616fc15982970532005466c8277047e08f4333808501461edc3df80490fae07dc01385fd1b8e17ec1068e5e803b00240098023032a01d4012801d044e08846f884191bdd00762df82191ce239b420b8e688027004c00585ba8027004c00ac00b0032021c14b4013864e05ec15b84890016006409e829910160e841fe800b064e05ec60285cf12ad0026079800902f6007401d8013002a002c14180390c7e191c14c803509360b3c0ab80d4806b00240bd80150026002c14c869f006900e600a800b0012010c1f3803b002605ec01c8298802b002402183e707ca19bc01d801302f6005401c82990662119410f84110e1a231a00ac009008619bc01d8013008a00740bd8647180a005402dc3d30491005600480430076004c022866f003a191c20283e90c8618fc02d80150d3e0a6200ac17b01e62c6c28a854f002a018414c405b801200ec009817b00b62c6c0254061980a00f4167829702ea1ae4582834880b700ec00980f302a22d24009800902ea07d4025c7950af1011631c843f22360a2a009c03b001205ec009843f037d004e01d800900860f9c02284010c8e004a022c0f30bf6118426340138032002411780430cde0074602835306a2238c1f283e7007610b439583e902f603cc0098b1b0a2a012c321840515be05d41e0814b04dd004e004822f0032010c337801d180a0d441a982a3007a238c1f283e7007610b439583e909061a3c3218405008a004c273848f03ea26cc1378a4106de033c04c4045803230141a9803d11c6005456f8045091e07d40ba404586a2038406e8cad05cd010e004803b044a05ec14e403b80c2006402d800900c200640228043007600740bd828f03ce0f941f3848509261ad40c682050df6190c32384050416301401e872b06a20d4c1df826f00ce0b9c8f883a318320a12030c04500760a62022c00b008a016e02d8874808b010c00e800907b611942a883d31809010e004843f0c7205ec07980430bf63ddc341865c808710fc0bd860d008500ee01d800902f60984021d0b308c900f60d784f1151a086c5ad403b8cde0074004843f01e605ec05880ab07ce121401d910123f6255c059803d0086002c2ab88c6808707d42e2403d88ca002201dc21f1f02100c39b8562807303cc2fd868b24cd00d60058314803b002400e817b01e618e421f86130bf611847bb80430b55007600483fb003a016c220802d23b6000420885ef002207fa00ec00902f6079c1f383e9013a1f3c0fe401184b609641454009807647f400480110016231c1178140801300ec008803500ca002c8fe80090812231c2f782f914550026008803b23fa00d4004806507a6002c195803903f60b4c00e40399efa231c08c8166806b03cc061840a803b059c4634011803a00e401d80350022087c8fe80f303ce01a413a829904b6096412b849d08c6071401e8065022e060201ec1a104d205d2008d0dd23fa000c079840b21ca209c2048f6f002200242f7831b00d21f3c04e81ff040201845908feb14e2068444185c4806b00ec8fe8039003a00d42058409001217bc2ca820103fe09d412d825900fa1e541284035807647f401c801d007a00d409f832106960b4c289804518cd00f601d835305820d448fe80030072007414081e700d209d41df8fa08077007401c803b043e43741fd80f300e63014044803c80e70004040403d803a00e401d821f21ba03cc4718c0503ce47ec0288069012201cc03285310bca1644240803d06a20d4c0aa81c702e902460f3827500a203cc32185e908c211fc2fd86210fc600d418182fd1f420d4a039c21f21b601cc1a58351069e09a42ef4073806a0efc137406983ce09d414b403ba1ba369c8728f6f12ae04548fd80410a46) (ReplayFast.packedGroup 6 0x198c2ae81f8802b00041e388f70b8a000410b801480230004008895711ee0f1c0ef856900be231a008c0290032004c35f854712ae254c488854907fa3c5c92788a11062369c1688010803300a41e181cf0056004c001895707fa12f44a9854900020f1c02881ad01e609a41ec8123017e079400c88c708ba16442da80cc8057000c0098001078e03cc0bc88df06c21e52014c00308c900560ef88c68003000400a8936804f004c29484d10cc63ac200ac003001603cc463801502f20cfc014401580060054011c4c912c500564ab800b118e008c4a9801511be0dfc7be80e5026e240a011c0130006258400588c712ae155c15a85290046237c2d38233123a02dc35982348047000c0098961056a14a47be89e912062aac48e4001926e002c49688c7065e00041b9837d0ab60ef40f8805d12c6237c011895709be2a7455a815f0aae00543da83e101c2254c387859c804700042ad896306fa06b400588c7125a0cbc06b8023004e254a000c0030016231c496832f000200a406b832b12a6009c4b184c300d900a6009800b118e035c26889610a5206e44b1802712a6072c078810117ce02d2013c0130016231c26889610a521c4c2cf8c8103de237c33c8f7d1205008e001801300f202d4080401d816a072c080400189be0002006c837001900662a48236802b0e5c0744009842a46da002c013052d000e00e800903ea01b4015801d0012155c01389610032002c1bf8331006200542a38653000a06e408d80031e4e0dd432d84930989000e013801d00660a1c0018da3098a081c7944005804e2584015801d0012155c00a86530a8e00a42ba857f16fa001412480231e9200cc05686628047007414383b922e60e7401380190b0a160c2ba848d16c616cc7b540058056007401483b922e615d41bf8027002a151c14381c116fa0e741988031001616142c18ecb023a001406d8003200200cc3884015803a00ac0048557002a009c00c8f54802b00741e980270032087c00e8009001607d40b88eb5002a061c65c4019803a00240fa806d003a0dfc1988031073a1afc1dd8fc10056002c10f85850b0638b4014802320aa0804031827304f20e04016824922e60bec017801902c100be7e09055043e38b47e1802b003a00240b78003008216648fd82070db208a40b98c54805b0074005821f03ea046c1e9831b14aa0054193402b843e255a014c01d043e07d44238000804f08bc00e4023803a0ee4005821f03ea16141168c6905460e641a087b3076e34b2006c1a50b4a117c0068519100d00760fa821f026600743b388c6803b07d447b401783c2231a000c001001213dc4ab4001801605743a2800100120f4c0c54015a02a15ca009c22f04d6074c36b8390802301dc13292090499003622f84ac8013002c4634001800237940088dd7001205ec13140019bbe00446eb800902f610bc184843b1b96374462d827f00022e9a004c0091bca377c00a80171ade003462d80091bca377c0088dd70026112c6e5875f1b8206544638819103641442228dd10c4e155c3a983ff1bd6014c8448db2802f004c0088dd7001a316c2228ddf001237940158023118e155c3af89571b820b5c027400d80d612bc0048de50022375c035800d056e377c18280158eb237a2009c0110536375a004c0111bae09d40238c5b0022375c13a84cf1bbe06240088dd70892372c6ef844304ea002431b91331bd2297427688210eba215c019865d1b8200fc30985171b5a1d1c10d83071b6500266e88deb0a8200244ab401189660922006cc5b0026316c0088ddf1bd6190c00a85750d420854006800b0342005c28b8e3103a2152c1f9401792ae100c11189711b65005629780111bd6190c6ef875921fe37a2009c43b1bbd00462218de50ea6377a006c445118e062462d40098a4a147c6ef4005806212ec23d8aca80070014006800300260016002800904ea03aa006c0f3002a05ec141800d039a0f6a006c00d002e0054002800902f6015c1f480110366231c848801d00b614ac0bb84a106c50076463815d09ba423402d817c802f035c00ac011002a087c33181cd06e10056002800d0012231c037868d12ad004e3318011801a231c0028009064e05ec0378313064e05ec2688cb480070034001835106a605ec0798011001a06b40d5817480230a5c14c8231077e0a8c7d08a590b061e540b44003800a00240d9817b00060a5c14c801100260f9c00b88890029005e14b83bf0532197431b901b0472172a00acc05007a38bc0684013800a00240bd8056802305ec002800904f2083411e85fb07ce015a001c003001200140bd909080070a64006845902f600140048003190a3a5c74f89610d961b2474d8e9d04b61d24700821b1ca9000e00688c7001a11640bd80131d56128c006845917122e2c14c8297000a09dc13d8af704ae004425f83e901a2000c937818502b228aa009c299052e003422c800502f612845bd8b79037609dc13d8dfd04ae004425f83e901a2000c93781850ce90016079800d0032004c80a8005227a09b40ad82e8802700340098005045e0a3c7be81748027003400980050012005489e8081003211441f286bf002e3df4149401792ae231c00b85470e09005e2a689c903b2235a00ac00d002e006400a8009001a001400990e9003a44bc80a89570ae619fa00ec00d002e)) (q (ReplayFast.packedGroup 5 0x14463800d12ae006400b8011000e002407f81e08013004c4b0852909a2198c00d8f48800f0f1c0068957002e004400382eb000a00745f18063078a06ac1d484db0ed2143400080090bf21c7428884e5000616441508467042614fc0078ff6803b076c47b401b802600044b0852909a207743318f408013136c5f1800300c606ac1d487690a1a0004150810f2321001e00180131206258400083af000a231c19e8b67102622040f283c7001a255c00884db002e1da4286801905d6237c0d58be30b220d3426286d50c96001c33580090d49001e1d58725093e001c75487e30bea11e47e44011802e1dbc0084017875e005c4b140118022254a00cc0130002252c4b0867700220f1c006895705d60014463833d00320d3400d895303ca237c01380ff01ed006e00980011296258433b89628033004c000894b12c219dc008867312c63f9c4a940178026000400288c7067a25841c5894a801b004c0008005118e04a439c83af067a25844a581a90716004c00288c70e72155c1d7833d12c200341e48597102100360018011000a231c39c8557075e0cf41e3835507060e1c17b89030ffa20043fd883310a21f3444687610ec60034387895304ba12cc00b8673093e31c44f4891a802f004c4b0864d0252155c39c84d50002252c23b80171042221c38d84d908d5005e88692b9031d00460028010801b026c1548390800b0074178892d002600741e380050ede1e5404a836903ae255a002c3c7003a00344ab849500090036009801d002e0e2417889610002252c28b88470e8a006c4888e41102a1afc2a380190b863094006401b92c60074178801f123a008400d401f8026000c1e3801d0496000414d812d04d2005c4a58961055e03f4052895312060fac1da851101f500761e385ba8037004c001896104d2125409189570b8624b405c8952802f0f1c19088de802b12cc36a4011804a005c463855f0022240c28185ad002a137c3a280198026151c35f8f52802b004c1d38335014e053c018850311e6054c2a386bf00aa14aa008c01712c6004c000894b12c219ec463833d1f920d8404d88fb122100060148001002a004400c855309a2255c06388c68033004c0148001002a00444b08019118e0bc406384df0e8a255c331801e8033000c0798179002605940148015035a004400e8003005200544ab801910623dbc0e84019802600a41fe801912c214a44128f128033000c00d40018006004c00083c701e60afa008c01300020f1c079801500221e5422a4011802a254c0088019118e0004015836103c100ae0098001078e079409588de8033004c0798961092a0a0c2a386bf02f6) (q (ReplayFast.packedGroup 3 0x20d400488df0662026c34040098026001400381b912c6000c48e87150002252c2d189610cee1de445187a90fea002c46381d9182e23dc49691af12ae155c71a40038006004c00480011296258400280070372258c33b811311be28b445288810ca6005412e4009800a001c0dc89630016000400481130482237a004c013000a001c0dc89630002252c4b0867712a61c4c04788a30f52002c463855f1c6a2472003c003000a008c00980011296258433b800712a61c4c04788a5106a001400588c705fe026c19888df072e1302003c0030a69001649b8013000e001446383c70012237c0da8104801300140464007925a) (ReplayFast.packedGroup 0 0x980011296001400381b912c6168c4b086770006247438a8779114a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29627 : (runProg 6 (evenMask 217) (s29627,get4 s29627 0) p29627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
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
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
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
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h63 h64 h72 h80 h84 h88 h103 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4045 u8 8) u63 63) u72 72) u127 127)
  have u81 := (R (R (R (R Z4046 u8 8) u63 63) u72 72) u127 127)
  have u33 := (R (R (R (R Z4047 u8 8) u63 63) u72 72) u127 127)
  have u97 := (R (R (R (R Z4048 u8 8) u63 63) u72 72) u127 127)
  have u20 := (R (R (R (R (R Z4798 u8 8) u63 63) u72 72) u84 84) u127 127)
  have u39 := (R (R (R (R (R Z4882 u8 8) u63 63) u72 72) u103 103) u127 127)
  have good : Claims4 f s29627 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5637 u63 63) u127 127),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1799,Z6658,Z1799,Z1799⟩,⟨(R u49 Z2524 49),Z7513,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3829,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1186,Z6008,Z1186,Z1186⟩,⟨Z1954,(R Z6817 u64 64),Z1954,Z1954⟩,⟨Z2757,Z7625,Z2757,Z2757⟩⟩,⟨⟨Z495,(R (R Z4811 u8 8) u72 72),Z495,Z495⟩,⟨Z1392,Z6258,Z1392,Z1392⟩,⟨Z2171,(R (R Z7021 u64 64) u108 108),Z2171,Z2171⟩,⟨(R u113 Z2921 113),Z7761,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z579,Z5036,Z579,Z579⟩,⟨(R u93 Z1499 93),Z6510,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),(R Z7241 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z998 20),(R (R Z5752 u63 63) u127 127),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1825,Z6692,Z1825,Z1825⟩,⟨Z2574,Z7533,Z2574,Z2574⟩⟩,⟨⟨(R Z269 u8 8),Z3875,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1261 29),Z6080,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z1983 39),Z6848,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2781,Z7702,Z2781,Z2781⟩⟩,⟨⟨Z511,(R (R Z4839 u8 8) u72 72),Z511,Z511⟩,⟨Z1413,Z6366,Z1413,Z1413⟩,⟨Z2198,Z7085,Z2198,Z2198⟩,⟨Z2982,Z7784,Z2982,Z2982⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5160,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),Z6548,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),Z7309,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1102,Z5841,Z1102,Z1102⟩,⟨Z1848,Z6758,Z1848,Z1848⟩,⟨(R u113 Z2614 113),(R (R Z7551 u64 64) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4746 u8 8) u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1335,Z6138,Z1335,Z1335⟩,⟨Z2044,Z6871,Z2044,Z2044⟩,⟨(R (R Z2838 u103 103) u127 127),Z7720,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z544,(R (R Z4869 u8 8) u72 72),Z544,Z544⟩,⟨Z1440,(R Z6398 u64 64),Z1440,Z1440⟩,⟨(R Z2239 u108 108),(R Z7127 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7818 u108 108),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z719 u80 80),Z5280,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1591 93),Z6588,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2386 45),(R Z7352 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1137 88),Z5966,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1905 109),Z6797,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7586,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4769 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,Z6190,Z1355,Z1355⟩,⟨(R u109 Z2121 109),(R Z6970 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2873 88),(R Z7741 u108 108),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z563,(R (R (R (R Z4900 u8 8) u63 63) u72 72) u127 127),Z563,Z563⟩,⟨(R u29 Z1483 29),Z6434,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2259 60),Z7159,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7835,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z784 16),Z5489,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1735 u33 33),Z6624,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7383,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z962 u17 17),Z5658,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6666,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2530 49),Z7517,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3854,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1231 88),Z6016,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1962,(R Z6832 u108 108),Z1962,Z1962⟩,⟨Z2769,Z7688,Z2769,Z2769⟩⟩,⟨⟨Z499,(R (R Z4816 u8 8) u72 72),Z499,Z499⟩,⟨Z1396,Z6274,Z1396,Z1396⟩,⟨Z2182,Z7028,Z2182,Z2182⟩,⟨(R u113 Z2934 113),Z7770,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z5053 u63 63) u127 127),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1503 29),Z6518,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2323 109),(R Z7247 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1005 20),Z5759,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1829,(R Z6698 u64 64),Z1829,Z1829⟩,⟨(R u49 Z2579 49),Z7537,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z282,Z3879,Z282,Z282⟩,⟨(R u93 Z1292 93),Z6094,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1995 39),(R Z6855 u64 64),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2785,Z7707,Z2785,Z2785⟩⟩,⟨⟨Z522,(R (R Z4845 u8 8) u72 72),Z522,Z522⟩,⟨Z1419,Z6371,Z1419,Z1419⟩,⟨Z2212,Z7089,Z2212,Z2212⟩,⟨Z2992,(R Z7798 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5217,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1535 93),Z6558,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),Z7314,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3715,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1118 u24 24),(R (R Z5849 u63 63) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1856,Z6768,Z1856,Z1856⟩,⟨Z2626,Z7555,Z2626,Z2626⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4751 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1342,Z6148,Z1342,Z1342⟩,⟨Z2070,Z6876,Z2070,Z2070⟩,⟨Z2843,Z7724,Z2843,Z2843⟩⟩,⟨⟨Z548,(R (R Z4874 u8 8) u72 72),Z548,Z548⟩,⟨(R Z1460 u84 84),Z6410,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2244,Z7137,Z2244,Z2244⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7822 u64 64) u108 108),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z724,(R (R Z5297 u63 63) u127 127),Z724,Z724⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6600 u64 64),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2409 109),Z7360,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3422⟩⟩,⟨⟨⟨Z139,Z3760,Z139,Z139⟩,⟨Z1148,Z5980,Z1148,Z1148⟩,⟨Z1924,Z6801,Z1924,Z1924⟩,⟨(R u113 Z2708 113),Z7591,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z472,(R (R Z4773 u8 8) u72 72),Z472,Z472⟩,⟨Z1359,(R Z6208 u108 108),Z1359,Z1359⟩,⟨Z2136,Z6987,Z2136,Z2136⟩,⟨Z2878,(R Z7747 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z567,Z4931,Z567,Z567⟩,⟨(R u93 Z1487 93),Z6442,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2298 45),Z7170,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7842 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z793 16),Z5526,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1751,(R Z6631 u108 108),Z1751,Z1751⟩,⟨(R u49 Z2490 49),(R Z7396 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5697 u63 63) u127 127),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6674,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2551 113),(R Z7521 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R Z1249 u84 84) 88),Z6024,(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨Z1968,(R Z6838 u64 64),Z1968,Z1968⟩,⟨Z2773,Z7692,Z2773,Z2773⟩⟩,⟨⟨Z503,(R (R (R (R Z4825 u8 8) u63 63) u72 72) u127 127),Z503,Z503⟩,⟨Z1404,Z6287,Z1404,Z1404⟩,⟨(R Z2186 u108 108),Z7054,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u60 Z2947 60),(R Z7775 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z593,Z5089,Z593,Z593⟩,⟨(R u29 Z1507 29),(R Z6530 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),Z7259,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),Z5774,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,(R Z6712 u64 64),Z1833,Z1833⟩,⟨(R u49 Z2589 49),Z7541,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z292,(R (R Z4736 u8 8) u72 72),Z292,Z292⟩,⟨Z1315,Z6106,Z1315,Z1315⟩,⟨(R u39 Z2001 39),Z6861,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u39 Z2803 39),(R Z7712 u108 108),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z534,(R (R Z4854 u8 8) u72 72),Z534,Z534⟩,⟨Z1425,Z6378,Z1425,Z1425⟩,⟨Z2230,(R Z7094 u64 64),Z2230,Z2230⟩,⟨(R Z2996 u124 124),(R (R Z7802 u64 64) u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5240,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),Z6572,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),Z7326,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1122 88),(R (R Z5868 u63 63) u127 127),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1865 u108 108),(R Z6772 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u60 Z2645 60),(R Z7565 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4757 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1346,Z6155,Z1346,Z1346⟩,⟨(R (R Z2080 u72 72) u103 103),Z6887,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7731 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z555,(R (R Z4887 u8 8) u72 72),Z555,Z555⟩,⟨(R (R Z1464 u84 84) u124 124),Z6418,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2249,(R Z7145 u108 108),Z2249,Z2249⟩,⟨(R u60 Z3056 60),(R Z7827 u108 108),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z772 u80 80),Z5434,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u88 Z1647 88),(R Z6604 u108 108),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u16 Z2448 16),(R Z7369 u64 64),(R u16 Z2448 16),(R u16 Z2448 16)⟩,Z3460⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3765,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u88 Z1177 88),Z5992,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1940,Z6807,Z1940,Z1940⟩,⟨Z2731,(R Z7612 u108 108),Z2731,Z2731⟩⟩,⟨⟨Z482,(R (R Z4779 u8 8) u72 72),Z482,Z482⟩,⟨Z1374,Z6220,Z1374,Z1374⟩,⟨Z2152,Z6995,Z2152,Z2152⟩,⟨(R u88 Z2882 88),(R Z7751 u108 108),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u16 Z571 16),Z4985,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1491 93),Z6494,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2307 45),Z7205,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3179 u64 64),Z7849,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u20 Z894 20),Z5592,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1759 u97 97),(R Z6638 u108 108),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2507 113),Z7492,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z991 20),(R (R Z5724 u63 63) u127 127),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1821,Z6682,Z1821,Z1821⟩,⟨(R u113 Z2555 113),Z7525,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,Z3866,Z244,Z244⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),Z6058,(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z1973,Z6842,Z1973,Z1973⟩,⟨Z2777,(R Z7698 u108 108),Z2777,Z2777⟩⟩,⟨⟨Z507,(R (R Z4834 u8 8) u72 72),Z507,Z507⟩,⟨Z1409,Z6352,Z1409,Z1409⟩,⟨Z2191,Z7066,Z2191,Z2191⟩,⟨Z2965,(R Z7779 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R Z612 u80 80),Z5131,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1527 93),Z6540,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2332 45),Z7278,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3679,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),Z5800,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,Z6742,Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R Z7545 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4740 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1329,Z6130,Z1329,Z1329⟩,⟨(R u39 Z2033 39),(R Z6865 u108 108),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7716 u108 108),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z539,(R (R Z4862 u8 8) u72 72),Z539,Z539⟩,⟨(R u60 Z1429 60),Z6386,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2235,Z7122,Z2235,Z2235⟩,⟨(R u60 Z3009 60),(R Z7807 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z684 16),Z5254,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1580 93),Z6580,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2364 109),(R Z7346 u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1133 88),Z5958,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1869 u108 108),Z6777,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2666,(R Z7581 u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4762 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,(R Z6167 u64 64),Z1350,Z1350⟩,⟨(R u45 Z2095 45),Z6951,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2869,Z7735,Z2869,Z2869⟩⟩,⟨⟨Z559,(R (R Z4894 u8 8) u72 72),Z559,Z559⟩,⟨(R u29 Z1471 29),Z6426,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2254 60),(R Z7154 u108 108),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3066 60),(R (R Z7831 u64 64) u108 108),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 Z778 16),Z5459,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1723,Z6612,Z1723,Z1723⟩,⟨Z2469,(R Z7377 u108 108),Z2469,Z2469⟩,Z3498⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3813,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1181 88),Z6000,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1948,Z6812,Z1948,Z1948⟩,⟨Z2749,Z7618,Z2749,Z2749⟩⟩,⟨⟨Z488,(R (R Z4802 u8 8) u72 72),Z488,Z488⟩,⟨Z1388,Z6238,Z1388,Z1388⟩,⟨Z2159,Z7010,Z2159,Z2159⟩,⟨(R u88 Z2886 88),Z7755,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z575,(R (R Z5020 u63 63) u127 127),Z575,Z575⟩,⟨(R u93 Z1495 93),Z6502,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),Z7209,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3183⟩,⟨⟨Z926,Z5610,Z926,Z926⟩,⟨(R Z1763 u97 97),(R Z6648 u108 108),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2515 113),Z7496,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z934 u81 81),Z5645,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1800,Z6660,Z1800,Z1800⟩,⟨(R u49 Z2525 49),Z7514,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z194,Z3830,Z194,Z194⟩,⟨Z1193,Z6010,Z1193,Z1193⟩,⟨Z1956,Z6829,Z1956,Z1956⟩,⟨Z2763,Z7628,Z2763,Z2763⟩⟩,⟨⟨Z496,(R (R (R (R Z4812 u8 8) u63 63) u72 72) u127 127),Z496,Z496⟩,⟨Z1393,(R Z6266 u108 108),Z1393,Z1393⟩,⟨Z2172,Z7022,Z2172,Z2172⟩,⟨(R u113 Z2927 113),(R Z7762 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z580,Z5037,Z580,Z580⟩,⟨Z1500,Z6512,Z1500,Z1500⟩,⟨(R u109 Z2320 109),Z7242,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3205⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z999 20),Z5755,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1826,Z6694,Z1826,Z1826⟩,⟨Z2575,Z7534,Z2575,Z2575⟩⟩,⟨⟨(R Z270 u8 8),Z3876,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1281 93),Z6082,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1984 39),(R Z6849 u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2782,Z7703,Z2782,Z2782⟩⟩,⟨⟨Z512,(R (R Z4840 u8 8) u72 72),Z512,Z512⟩,⟨Z1414,Z6368,Z1414,Z1414⟩,⟨Z2199,Z7086,Z2199,Z2199⟩,⟨Z2989,Z7785,Z2989,Z2989⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5177 u63 63) u127 127),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1532 93),Z6550,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2337 45),Z7311,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1114,(R (R Z5842 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1850,(R Z6763 u64 64),Z1850,Z1850⟩,⟨(R u113 Z2615 113),Z7552,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4747 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1336,Z6140,Z1336,Z1336⟩,⟨(R Z2056 u8 8),Z6872,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7721,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z545,(R (R Z4870 u8 8) u72 72),Z545,Z545⟩,⟨Z1442,(R Z6400 u64 64),Z1442,Z1442⟩,⟨(R Z2240 u108 108),Z7128,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7819 u108 108),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z720 u80 80),Z5283,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1593 93),Z6592,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7353,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1138,Z5974,Z1138,Z1138⟩,⟨(R u109 Z1906 109),Z6798,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7587 u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z455,(R (R Z4770 u8 8) u72 72),Z455,Z455⟩,⟨Z1356,Z6200,Z1356,Z1356⟩,⟨(R u109 Z2122 109),Z6982,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u88 Z2875 88),Z7742,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z564,(R (R (R (R Z4903 u8 8) u63 63) u72 72) u127 127),Z564,Z564⟩,⟨(R u93 Z1484 93),Z6436,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2261 60),Z7160,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7838,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z5493 u63 63) u127 127),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1736 u33 33),(R Z6628 u64 64),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R Z2485 u80 80),Z7386,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,(R (R Z5662 u63 63) u127 127),Z979,Z979⟩,⟨(R (R Z1813 u97 97) u103 103),Z6668,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2532 49),Z7518,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z218,Z3856,Z218,Z218⟩,⟨(R u88 Z1236 88),Z6018,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1963,Z6833,Z1963,Z1963⟩,⟨Z2770,Z7689,Z2770,Z2770⟩⟩,⟨⟨Z500,(R (R Z4819 u8 8) u72 72),Z500,Z500⟩,⟨Z1400,Z6278,Z1400,Z1400⟩,⟨(R Z2183 u108 108),Z7029,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2939 113),Z7771,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z5056 u63 63) u127 127),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1504 29),Z6520,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2324 109),Z7248,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1009 20),(R (R Z5760 u63 63) u127 127),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1830,(R Z6700 u64 64),Z1830,Z1830⟩,⟨(R u49 Z2586 49),(R Z7538 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z283,Z3881,Z283,Z283⟩,⟨(R u93 Z1293 93),Z6096,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1996 39),(R Z6856 u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2786,Z7708,Z2786,Z2786⟩⟩,⟨⟨Z530,(R (R Z4847 u8 8) u72 72),Z530,Z530⟩,⟨(R u60 Z1420 60),Z6372,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2213,Z7091,Z2213,Z2213⟩,⟨(R Z2993 u124 124),(R Z7799 u108 108),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5221 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1536 93),Z6560,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2357 109),Z7318,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1119 u24 24),(R (R Z5852 u63 63) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1857,Z6769,Z1857,Z1857⟩,⟨Z2628,(R Z7556 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4754 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1343,Z6150,Z1343,Z1343⟩,⟨Z2073,Z6879,Z2073,Z2073⟩,⟨Z2846,Z7725,Z2846,Z2846⟩⟩,⟨⟨Z550,(R (R (R (R Z4875 u8 8) u63 63) u72 72) u127 127),Z550,Z550⟩,⟨(R (R Z1461 u84 84) u124 124),Z6412,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 Z2245 60),(R Z7138 u108 108),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3051 u127 127),(R Z7823 u108 108),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z5306 u63 63) u127 127),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u88 Z1637 88),(R Z6601 u108 108),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2412 109),(R Z7361 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3427⟩⟩,⟨⟨⟨Z141,Z3761,Z141,Z141⟩,⟨Z1167,Z5986,Z1167,Z1167⟩,⟨Z1930,Z6803,Z1930,Z1930⟩,⟨(R u113 Z2713 113),(R Z7598 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z475,(R (R Z4774 u8 8) u72 72),Z475,Z475⟩,⟨Z1360,Z6210,Z1360,Z1360⟩,⟨Z2145,Z6990,Z2145,Z2145⟩,⟨(R u88 Z2879 88),(R Z7748 u108 108),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z568,(R (R Z4965 u63 63) u127 127),Z568,Z568⟩,⟨(R u93 Z1488 93),Z6444,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),Z7177,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7844,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z5580 u63 63) u127 127),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1753,(R Z6632 u108 108),Z1753,Z1753⟩,⟨(R u49 Z2492 49),(R Z7397 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5701 u63 63) u127 127),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1818,Z6676,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z7522,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R Z6026 u64 64),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1969,Z6839,Z1969,Z1969⟩,⟨Z2774,Z7694,Z2774,Z2774⟩⟩,⟨⟨Z504,(R (R Z4826 u8 8) u72 72),Z504,Z504⟩,⟨Z1406,(R Z6290 u64 64),Z1406,Z1406⟩,⟨Z2187,Z7057,Z2187,Z2187⟩,⟨(R u60 Z2958 60),(R Z7776 u108 108),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z594,(R (R Z5101 u63 63) u127 127),Z594,Z594⟩,⟨(R u29 Z1508 29),(R Z6532 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,Z7262,Z2329,Z2329⟩,(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),(R (R Z5782 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z6734,Z1834,Z1834⟩,⟨(R u49 Z2591 49),Z7542,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z293,(R (R Z4737 u8 8) u72 72),Z293,Z293⟩,⟨Z1321,Z6114,Z1321,Z1321⟩,⟨Z2030,(R Z6862 u64 64),Z2030,Z2030⟩,⟨(R u39 Z2806 39),(R Z7713 u108 108),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z535,(R (R Z4855 u8 8) u72 72),Z535,Z535⟩,⟨(R u60 Z1426 60),Z6380,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2231,Z7101,Z2231,Z2231⟩,⟨Z2997,Z7803,Z2997,Z2997⟩⟩,⟨⟨Z671,Z5242,Z671,Z671⟩,⟨(R u29 Z1556 29),(R Z6574 u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2361 109),(R Z7331 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3725,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1124 88),(R (R Z5871 u63 63) u127 127),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1866 u108 108),Z6773,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z7566 u64 64),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4758 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1347,Z6156,Z1347,Z1347⟩,⟨(R (R Z2081 u72 72) u103 103),Z6895,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7732 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z556,(R (R (R (R Z4888 u8 8) u63 63) u72 72) u127 127),Z556,Z556⟩,⟨(R (R Z1465 u84 84) u124 124),Z6420,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u60 Z2250 60),Z7146,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3060 60),(R Z7828 u108 108),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z773 u80 80),Z5438,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u88 Z1650 88),Z6606,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u16 Z2450 16),(R Z7370 u108 108),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3462⟩⟩,⟨⟨⟨Z176,Z3767,Z176,Z176⟩,⟨(R u88 Z1178 88),Z5994,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1943,Z6809,Z1943,Z1943⟩,⟨Z2734,(R Z7613 u108 108),Z2734,Z2734⟩⟩,⟨⟨Z483,(R (R Z4780 u8 8) u72 72),Z483,Z483⟩,⟨Z1377,Z6224,Z1377,Z1377⟩,⟨Z2154,(R Z7002 u108 108),Z2154,Z2154⟩,⟨Z2883,(R Z7752 u108 108),Z2883,Z2883⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4990 u63 63) u127 127),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1492 93),Z6496,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2312 45),Z7206,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3180 u64 64),(R Z7851 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z900,Z5593,Z900,Z900⟩,⟨(R Z1760 u97 97),(R Z6640 u108 108),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2508 113),Z7493,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z992 20),(R (R Z5737 u63 63) u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1822,Z6684,Z1822,Z1822⟩,⟨(R u113 Z2556 113),Z7529,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨Z1254,Z6068,Z1254,Z1254⟩,⟨Z1974,Z6843,Z1974,Z1974⟩,⟨Z2778,Z7699,Z2778,Z2778⟩⟩,⟨⟨Z508,(R (R Z4836 u8 8) u72 72),Z508,Z508⟩,⟨Z1410,Z6358,Z1410,Z1410⟩,⟨Z2193,(R Z7067 u64 64),Z2193,Z2193⟩,⟨Z2971,(R Z7780 u108 108),Z2971,Z2971⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5137 u63 63) u127 127),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1528 93),(R Z6542 u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2333 45),Z7281,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1088 93),(R (R Z5801 u63 63) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1838,Z6748,Z1838,Z1838⟩,⟨(R u113 Z2605 113),(R Z7546 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4742 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1330,Z6132,Z1330,Z1330⟩,⟨(R u39 Z2035 39),(R Z6867 u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2835 u127 127),(R (R Z7717 u64 64) u108 108),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z541,(R (R Z4863 u8 8) u72 72),Z541,Z541⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6390,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R Z2236 u108 108),Z7124,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3025 u63 63),Z7810,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z696,(R (R Z5257 u63 63) u127 127),Z696,Z696⟩,⟨(R u93 Z1581 93),Z6582,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2365 109),Z7347,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1134 88),Z5960,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1870 u108 108),(R Z6778 u64 64),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2675 u124 124),Z7582,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4763 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1352,(R Z6168 u64 64),Z1352,Z1352⟩,⟨(R u109 Z2110 109),(R Z6952 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u88 Z2870 88),Z7736,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z560,(R (R Z4896 u8 8) u72 72),Z560,Z560⟩,⟨(R u29 Z1473 29),Z6428,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2255,(R Z7155 u108 108),Z2255,Z2255⟩,⟨(R u60 Z3067 60),(R (R Z7832 u64 64) u108 108),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z5463 u63 63) u127 127),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1729,Z6614,Z1729,Z1729⟩,⟨Z2475,(R Z7379 u108 108),Z2475,Z2475⟩,Z3500⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3816,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 Z1182 88),(R Z6002 u108 108),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1950,Z6813,Z1950,Z1950⟩,⟨Z2750,Z7620,Z2750,Z2750⟩⟩,⟨⟨Z489,(R (R Z4804 u8 8) u72 72),Z489,Z489⟩,⟨Z1389,Z6240,Z1389,Z1389⟩,⟨Z2160,(R Z7015 u64 64),Z2160,Z2160⟩,⟨Z2887,Z7756,Z2887,Z2887⟩⟩,⟨⟨(R u16 Z576 16),Z5022,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1496 93),Z6504,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2316 109),Z7221,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3195⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5612,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1765,(R (R Z6652 u64 64) u108 108),Z1765,Z1765⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7498,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z936,(R (R Z5649 u63 63) u127 127),Z936,Z936⟩,⟨Z1801,Z6662,Z1801,Z1801⟩,⟨(R u49 Z2527 49),(R Z7515 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3831,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1200,Z6012,Z1200,Z1200⟩,⟨Z1957,Z6830,Z1957,Z1957⟩,⟨Z2764,Z7630,Z2764,Z2764⟩⟩,⟨⟨Z497,(R (R Z4814 u8 8) u72 72),Z497,Z497⟩,⟨Z1394,Z6270,Z1394,Z1394⟩,⟨Z2179,Z7023,Z2179,Z2179⟩,⟨(R u113 Z2928 113),Z7764,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z581,(R (R Z5041 u63 63) u127 127),Z581,Z581⟩,⟨(R u29 Z1501 29),Z6514,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),Z7243,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3207⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1003 20),Z5756,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1827,Z6695,Z1827,Z1827⟩,⟨(R u49 Z2576 49),Z7535,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3877,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u93 Z1286 93),Z6084,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1987 39),Z6850,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2783,(R Z7705 u108 108),Z2783,Z2783⟩⟩,⟨⟨Z518,(R (R Z4843 u8 8) u72 72),Z518,Z518⟩,⟨(R u20 Z1415 20),Z6369,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2209,Z7087,Z2209,Z2209⟩,⟨Z2990,Z7789,Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5189 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),Z6552,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),Z7312,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1116 u24 24),Z5845,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1851,Z6765,Z1851,Z1851⟩,⟨(R u113 Z2616 113),Z7553,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z340,(R (R Z4749 u8 8) u72 72),Z340,Z340⟩,⟨Z1337,(R Z6142 u108 108),Z1337,Z1337⟩,⟨Z2067,(R Z6873 u64 64),Z2067,Z2067⟩,⟨Z2840,(R Z7722 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z546,(R (R Z4871 u8 8) u72 72),Z546,Z546⟩,⟨Z1445,Z6406,Z1445,Z1445⟩,⟨Z2241,(R Z7130 u108 108),Z2241,Z2241⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7820 u108 108),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z721 u80 80),Z5292,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1604 u127 127),Z6594,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 Z2395 45),(R Z7355 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,Z5976,Z1140,Z1140⟩,⟨(R u109 Z1917 109),(R Z6799 u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7588,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z459,(R (R Z4771 u8 8) u72 72),Z459,Z459⟩,⟨Z1357,Z6204,Z1357,Z1357⟩,⟨(R u109 Z2128 109),Z6984,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u88 Z2876 88),Z7743,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z565,Z4912,Z565,Z565⟩,⟨(R u93 Z1485 93),Z6438,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2262 60),Z7165,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7840,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z789 16),Z5501,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1749,(R Z6629 u108 108),Z1749,Z1749⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7387 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,Z5666,Z980,Z980⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6670 u64 64),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2549 113),Z7519,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3858,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1242 88),Z6020,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1966,Z6834,Z1966,Z1966⟩,⟨Z2771,(R Z7690 u108 108),Z2771,Z2771⟩⟩,⟨⟨Z501,(R (R Z4820 u8 8) u72 72),Z501,Z501⟩,⟨Z1401,Z6284,Z1401,Z1401⟩,⟨(R Z2184 u108 108),Z7039,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2942,Z7773,Z2942,Z2942⟩⟩,⟨⟨Z585,Z5063,Z585,Z585⟩,⟨(R u29 Z1505 29),Z6524,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z7251,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1013 20),Z5768,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1831,Z6704,Z1831,Z1831⟩,⟨(R u49 Z2587 49),(R Z7539 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z290,(R (R Z4733 u8 8) u72 72),Z290,Z290⟩,⟨(R Z1304 u81 81),(R Z6100 u64 64),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u39 Z1998 39),Z6857,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2787,Z7709,Z2787,Z2787⟩⟩,⟨⟨Z531,(R (R (R (R Z4848 u8 8) u63 63) u72 72) u127 127),Z531,Z531⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z6374 u108 108),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2214,Z7092,Z2214,Z2214⟩,⟨(R Z2994 u124 124),(R Z7800 u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5230,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,Z6564,Z1553,Z1553⟩,⟨(R u109 Z2358 109),(R Z7319 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3719,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1120,(R (R Z5856 u63 63) u127 127),Z1120,Z1120⟩,⟨Z1860,Z6770,Z1860,Z1860⟩,⟨(R u60 Z2639 60),Z7559,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4755 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1344,Z6152,Z1344,Z1344⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6882 u64 64),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2852,Z7728,Z2852,Z2852⟩⟩,⟨⟨Z551,(R (R Z4884 u8 8) u72 72),Z551,Z551⟩,⟨(R Z1462 u124 124),Z6414,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2246,Z7139,Z2246,Z2246⟩,⟨(R u60 Z3054 60),(R Z7824 u108 108),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z750,(R (R Z5309 u63 63) u127 127),Z750,Z750⟩,⟨(R u88 Z1641 88),(R Z6602 u108 108),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u109 Z2421 109),(R Z7363 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3437⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3762,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R Z1172 u24 24),Z5988,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1936,Z6804,Z1936,Z1936⟩,⟨(R u113 Z2714 113),Z7599,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z478,(R (R Z4775 u8 8) u72 72),Z478,Z478⟩,⟨Z1368,Z6212,Z1368,Z1368⟩,⟨Z2150,Z6992,Z2150,Z2150⟩,⟨Z2880,(R Z7749 u108 108),Z2880,Z2880⟩⟩,⟨⟨Z569,Z4979,Z569,Z569⟩,⟨(R u93 Z1489 93),(R Z6446 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2301 45),(R Z7181 u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7846,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z5586 u63 63) u127 127),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1755,(R Z6634 u108 108),Z1755,Z1755⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7490,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3618,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5704 u63 63) u127 127),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1819,Z6678,Z1819,Z1819⟩,⟨(R u113 Z2553 113),Z7523,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z6028 u64 64),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1971,Z6840,Z1971,Z1971⟩,⟨Z2775,Z7695,Z2775,Z2775⟩⟩,⟨⟨Z505,(R (R Z4831 u8 8) u72 72),Z505,Z505⟩,⟨Z1407,(R Z6292 u64 64),Z1407,Z1407⟩,⟨(R Z2188 u108 108),Z7059,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u60 Z2959 60),(R Z7777 u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z599,Z5122,Z599,Z599⟩,⟨(R u29 Z1509 29),Z6534,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),(R Z7272 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z5797,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1835,Z6735,Z1835,Z1835⟩,⟨(R u113 Z2602 113),Z7543,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4738 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1322,Z6118,Z1322,Z1322⟩,⟨(R u39 Z2031 39),(R Z6863 u108 108),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2817,(R Z7714 u108 108),Z2817,Z2817⟩⟩,⟨⟨Z536,(R (R Z4857 u8 8) u72 72),Z536,Z536⟩,⟨(R u20 Z1427 20),Z6382,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2232,Z7120,Z2232,Z2232⟩,⟨(R Z2998 u124 124),Z7805,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z682 16),Z5245,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1565 29),(R Z6576 u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2362 109),Z7344,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3363⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3726,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1125 88),Z5954,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1867,Z6774,Z1867,Z1867⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7579,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4759 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1348,Z6158,Z1348,Z1348⟩,⟨(R u45 Z2084 45),Z6949,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7733,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z557,(R (R Z4889 u8 8) u72 72),Z557,Z557⟩,⟨(R u29 Z1469 29),(R Z6422 u108 108),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2251,Z7150,Z2251,Z2251⟩,⟨(R u60 Z3061 60),(R (R Z7829 u64 64) u108 108),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5442 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1655 u80 80),Z6608,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u16 Z2453 16),Z7375,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3471⟩⟩,⟨⟨⟨Z182,Z3769,Z182,Z182⟩,⟨(R u88 Z1179 88),Z5996,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1946,Z6810,Z1946,Z1946⟩,⟨Z2743,(R Z7616 u108 108),Z2743,Z2743⟩⟩,⟨⟨Z485,(R (R Z4782 u8 8) u72 72),Z485,Z485⟩,⟨Z1380,Z6226,Z1380,Z1380⟩,⟨Z2156,Z7003,Z2156,Z2156⟩,⟨(R u88 Z2884 88),(R (R Z7753 u64 64) u108 108),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z573,Z4991,Z573,Z573⟩,⟨(R u93 Z1493 93),Z6498,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z7207,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3181 u64 64),(R Z7852 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z901,(R (R Z5597 u63 63) u127 127),Z901,Z901⟩,⟨(R Z1761 u97 97),(R Z6642 u108 108),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2511 113),(R Z7494 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z993 20),(R (R Z5746 u63 63) u127 127),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1823,(R Z6688 u64 64),Z1823,Z1823⟩,⟨(R u113 Z2557 113),Z7531,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z256,Z3873,Z256,Z256⟩,⟨(R u29 Z1255 29),Z6072,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,Z6846,Z1975,Z1975⟩,⟨Z2779,Z7700,Z2779,Z2779⟩⟩,⟨⟨Z509,(R (R (R (R Z4837 u8 8) u63 63) u72 72) u127 127),Z509,Z509⟩,⟨Z1411,Z6360,Z1411,Z1411⟩,⟨Z2196,Z7082,Z2196,Z2196⟩,⟨Z2978,(R (R Z7781 u64 64) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5152,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1529 93),(R Z6544 u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2334 45),Z7285,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3317⟩⟩,⟨⟨⟨Z87,Z3684,Z87,Z87⟩,⟨(R Z1091 u81 81),Z5812,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1845,Z6753,Z1845,Z1845⟩,⟨(R u113 Z2612 113),(R Z7547 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4744 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1331,Z6134,Z1331,Z1331⟩,⟨(R u39 Z2036 39),(R (R Z6868 u64 64) u108 108),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R Z2836 u103 103),Z7718,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z542,(R (R Z4864 u8 8) u72 72),Z542,Z542⟩,⟨(R u60 Z1432 60),Z6394,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2237 u108 108),Z7125,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3041,(R Z7811 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z715,Z5263,Z715,Z715⟩,⟨(R u93 Z1582 93),Z6584,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2383 45),Z7349,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1135 88),Z5962,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1871,Z6793,Z1871,Z1871⟩,⟨(R (R Z2676 u84 84) u124 124),Z7583,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4766 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,Z6178,Z1353,Z1353⟩,⟨(R u109 Z2115 109),Z6953,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2871,Z7738,Z2871,Z2871⟩⟩,⟨⟨Z561,(R (R (R (R Z4897 u8 8) u63 63) u72 72) u127 127),Z561,Z561⟩,⟨(R u29 Z1474 29),Z6430,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2256 60),(R Z7156 u108 108),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3068 60),Z7833,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z781 16),Z5464,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1733 u33 33),Z6616,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R Z2482 u108 108),(R Z7381 u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3503⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3823,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1183 88),(R Z6004 u108 108),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1951,Z6815,Z1951,Z1951⟩,⟨Z2754,Z7621,Z2754,Z2754⟩⟩,⟨⟨Z491,(R (R Z4808 u8 8) u72 72),Z491,Z491⟩,⟨Z1390,Z6242,Z1390,Z1390⟩,⟨Z2162,(R Z7016 u108 108),Z2162,Z2162⟩,⟨Z2893,Z7757,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z577 16),Z5024,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1497 93),(R Z6506 u108 108),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),Z7238,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3197⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5624 u63 63) u127 127),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u39 Z1770 39),Z6654,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2522,(R Z7500 u64 64),Z2522,Z2522⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3591,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z941 20),(R (R Z5652 u63 63) u127 127),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1811,Z6664,Z1811,Z1811⟩,⟨(R u49 Z2528 49),Z7516,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3847,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1229 88),Z6014,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1960,Z6831,Z1960,Z1960⟩,⟨Z2768,(R Z7631 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z498,(R (R Z4815 u8 8) u72 72),Z498,Z498⟩,⟨Z1395,Z6272,Z1395,Z1395⟩,⟨Z2180,Z7025,Z2180,Z2180⟩,⟨(R u113 Z2933 113),(R Z7769 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z5046 u63 63) u127 127),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1502 29),Z6516,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z7246,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1004 20),Z5757,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1828,Z6696,Z1828,Z1828⟩,⟨(R u49 Z2578 49),Z7536,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z281,Z3878,Z281,Z281⟩,⟨(R u93 Z1287 93),Z6088,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1990 39),Z6851,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2784,Z7706,Z2784,Z2784⟩⟩,⟨⟨Z519,(R (R Z4844 u8 8) u72 72),Z519,Z519⟩,⟨(R u60 Z1417 60),Z6370,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2211,(R Z7088 u108 108),Z2211,Z2211⟩,⟨Z2991,(R Z7797 u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5192 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),Z6556,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2339 45),(R Z7313 u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3713,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1117 u24 24),Z5848,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1854,Z6766,Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z7554,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z343,(R (R (R (R Z4750 u8 8) u63 63) u72 72) u127 127),Z343,Z343⟩,⟨Z1341,Z6146,Z1341,Z1341⟩,⟨Z2068,Z6875,Z2068,Z2068⟩,⟨Z2841,Z7723,Z2841,Z2841⟩⟩,⟨⟨Z547,(R (R Z4872 u8 8) u72 72),Z547,Z547⟩,⟨Z1451,Z6408,Z1451,Z1451⟩,⟨Z2243,Z7131,Z2243,Z2243⟩,⟨(R Z3049 u124 124),(R Z7821 u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z722,Z5296,Z722,Z722⟩,⟨Z1606,Z6596,Z1606,Z1606⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7356,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1146,Z5978,Z1146,Z1146⟩,⟨(R (R Z1920 u97 97) u103 103),Z6800,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u49 Z2682 49),(R Z7590 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z471,(R (R Z4772 u8 8) u72 72),Z471,Z471⟩,⟨Z1358,(R Z6206 u108 108),Z1358,Z1358⟩,⟨(R Z2133 u97 97),Z6986,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2877,Z7745,Z2877,Z2877⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4920 u63 63) u127 127),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1486 93),Z6440,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2264,Z7167,Z2264,Z2264⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7841 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z5508 u63 63) u127 127),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1750,(R Z6630 u108 108),Z1750,Z1750⟩,⟨(R (R Z2487 u80 80) u108 108),Z7390,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5692 u63 63) u127 127),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1815 u97 97),(R Z6672 u64 64),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2550 113),Z7520,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z6022,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1967,Z6835,Z1967,Z1967⟩,⟨Z2772,Z7691,Z2772,Z2772⟩⟩,⟨⟨Z502,(R (R Z4821 u8 8) u72 72),Z502,Z502⟩,⟨Z1402,Z6286,Z1402,Z1402⟩,⟨(R Z2185 u108 108),Z7050,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2946,Z7774,Z2946,Z2946⟩⟩,⟨⟨Z589,(R (R Z5072 u63 63) u127 127),Z589,Z589⟩,⟨(R u29 Z1506 29),Z6528,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),(R Z7258 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),Z5772,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,(R Z6708 u64 64),Z1832,Z1832⟩,⟨(R u49 Z2588 49),Z7540,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z291,(R (R Z4734 u8 8) u72 72),Z291,Z291⟩,⟨Z1307,Z6102,Z1307,Z1307⟩,⟨(R u39 Z1999 39),Z6858,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u39 Z2797 39),Z7710,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z533,(R (R Z4852 u8 8) u72 72),Z533,Z533⟩,⟨(R u60 Z1423 60),(R Z6376 u108 108),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2229,Z7093,Z2229,Z2229⟩,⟨(R Z2995 u124 124),(R Z7801 u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5234 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),(R Z6568 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2359 109),Z7321,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3721,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1121 u24 24),(R (R Z5859 u63 63) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1863,Z6771,Z1863,Z1863⟩,⟨(R u60 Z2642 60),Z7562,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4756 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1345,Z6154,Z1345,Z1345⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z6883 u64 64),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7730,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z554,(R (R Z4885 u8 8) u72 72),Z554,Z554⟩,⟨(R (R Z1463 u84 84) u124 124),Z6416,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u60 Z2248 60),Z7143,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3055 60),(R Z7825 u108 108),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5312 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u88 Z1643 88),(R Z6603 u108 108),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2435,Z7364,Z2435,Z2435⟩,Z3458⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3763,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u88 Z1175 88),Z5990,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1937,(R Z6805 u64 64),Z1937,Z1937⟩,⟨(R u113 Z2726 113),Z7606,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z481,(R (R Z4777 u8 8) u72 72),Z481,Z481⟩,⟨Z1369,Z6214,Z1369,Z1369⟩,⟨Z2151,(R Z6994 u108 108),Z2151,Z2151⟩,⟨(R u88 Z2881 88),(R Z7750 u108 108),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u16 Z570 16),Z4980,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1490 93),(R Z6448 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),(R Z7187 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3158,(R Z7848 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z883,Z5587,Z883,Z883⟩,⟨Z1756,(R Z6636 u108 108),Z1756,Z1756⟩,⟨(R u113 Z2506 113),Z7491,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨Z35,Z3619,Z35,Z35⟩,⟨(R Z988 u81 81),(R (R Z5707 u63 63) u127 127),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1820,Z6680,Z1820,Z1820⟩,⟨(R u113 Z2554 113),(R Z7524 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3864,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),Z6050,(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1972,(R Z6841 u108 108),Z1972,Z1972⟩,⟨Z2776,Z7697,Z2776,Z2776⟩⟩,⟨⟨Z506,(R (R Z4833 u8 8) u72 72),Z506,Z506⟩,⟨Z1408,Z6350,Z1408,Z1408⟩,⟨Z2189,(R Z7061 u108 108),Z2189,Z2189⟩,⟨(R u60 Z2962 60),(R Z7778 u108 108),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z605,(R (R Z5126 u63 63) u127 127),Z605,Z605⟩,⟨(R u29 Z1510 29),Z6536,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),(R (R Z7277 u64 64) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),Z5798,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1836,(R Z6741 u108 108),Z1836,Z1836⟩,⟨(R u113 Z2603 113),Z7544,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4739 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1327,Z6126,Z1327,Z1327⟩,⟨(R u39 Z2032 39),(R Z6864 u108 108),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2820,(R Z7715 u108 108),Z2820,Z2820⟩⟩,⟨⟨Z537,(R (R (R (R Z4858 u8 8) u63 63) u72 72) u127 127),Z537,Z537⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6384,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2233,(R Z7121 u108 108),Z2233,Z2233⟩,⟨(R u60 Z3002 60),Z7806,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u16 Z683 16),Z5252,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u29 Z1567 29),Z6578,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2363 109),Z7345,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1132 88),Z5956,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1868 u108 108),Z6775,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2660,Z7580,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4761 u8 8) u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1349,Z6162,Z1349,Z1349⟩,⟨(R u45 Z2089 45),Z6950,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2867,(R Z7734 u108 108),Z2867,Z2867⟩⟩,⟨⟨Z558,(R (R (R (R Z4893 u8 8) u63 63) u72 72) u127 127),Z558,Z558⟩,⟨(R u29 Z1470 29),(R Z6424 u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2252 60),(R Z7152 u108 108),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3062 60),(R Z7830 u108 108),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z776,(R (R Z5453 u63 63) u127 127),Z776,Z776⟩,⟨Z1712,Z6610,Z1712,Z1712⟩,⟨(R Z2456 u64 64),(R Z7376 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3495⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3773,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u88 Z1180 88),Z5998,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1947,(R Z6811 u108 108),Z1947,Z1947⟩,⟨Z2748,(R (R Z7617 u64 64) u108 108),Z2748,Z2748⟩⟩,⟨⟨Z486,(R (R (R (R Z4783 u8 8) u63 63) u72 72) u127 127),Z486,Z486⟩,⟨Z1383,(R Z6232 u64 64),Z1383,Z1383⟩,⟨Z2157,(R Z7009 u108 108),Z2157,Z2157⟩,⟨(R u88 Z2885 88),Z7754,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z574,(R (R Z5001 u63 63) u127 127),Z574,Z574⟩,⟨(R u93 Z1494 93),Z6500,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),(R Z7208 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z908 u17 17),Z5603,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1762 u97 97),(R Z6644 u108 108),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2512 113),Z7495,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z997 20),(R (R Z5749 u63 63) u127 127),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1824,Z6690,Z1824,Z1824⟩,⟨(R u113 Z2558 113),(R Z7532 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z267,Z3874,Z267,Z267⟩,⟨(R u29 Z1260 29),Z6078,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1976,(R Z6847 u64 64),Z1976,Z1976⟩,⟨Z2780,Z7701,Z2780,Z2780⟩⟩,⟨⟨Z510,(R (R Z4838 u8 8) u72 72),Z510,Z510⟩,⟨Z1412,Z6362,Z1412,Z1412⟩,⟨Z2197,Z7084,Z2197,Z2197⟩,⟨Z2979,Z7782,Z2979,Z2979⟩⟩,⟨⟨(R Z615 u108 108),Z5158,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1530 93),Z6546,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2335 45),Z7307,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3318⟩⟩,⟨⟨⟨Z88,Z3686,Z88,Z88⟩,⟨Z1095,(R (R Z5816 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1847,(R Z6757 u108 108),Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R Z7548 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,(R (R Z4745 u8 8) u72 72),Z300,Z300⟩,⟨Z1333,Z6136,Z1333,Z1333⟩,⟨(R u39 Z2038 39),Z6869,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7719,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z543,(R (R (R (R Z4867 u8 8) u63 63) u72 72) u127 127),Z543,Z543⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6396,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R Z2238 u108 108),Z7126,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3045,Z7813,Z3045,Z3045⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5267 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1590 93),Z6586,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7351,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1136 88),Z5964,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6795,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2677 u84 84),Z7584,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z4767 u8 8) u63 63) u72 72) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1354,Z6182,Z1354,Z1354⟩,⟨(R u109 Z2116 109),Z6965,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2872,Z7739,Z2872,Z2872⟩⟩,⟨⟨Z562,(R (R Z4899 u8 8) u72 72),Z562,Z562⟩,⟨(R u29 Z1477 29),Z6432,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2258 60),Z7158,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3072 60),Z7834,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 Z783 16),Z5474,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1734 u33 33),Z6620,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7382 u64 64) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z3827,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u88 Z1184 88),Z6006,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1953,Z6816,Z1953,Z1953⟩,⟨Z2755,(R Z7622 u64 64),Z2755,Z2755⟩⟩,⟨⟨Z492,(R (R Z4809 u8 8) u72 72),Z492,Z492⟩,⟨Z1391,Z6250,Z1391,Z1391⟩,⟨Z2170,(R Z7017 u108 108),Z2170,Z2170⟩,⟨(R u49 Z2895 49),(R Z7758 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z5028 u63 63) u127 127),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1498 93),(R Z6508 u108 108),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2318 109),Z7239,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3199⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5633,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1789 u33 33),Z6656,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2523 49),Z7512,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29627 ok29627)
