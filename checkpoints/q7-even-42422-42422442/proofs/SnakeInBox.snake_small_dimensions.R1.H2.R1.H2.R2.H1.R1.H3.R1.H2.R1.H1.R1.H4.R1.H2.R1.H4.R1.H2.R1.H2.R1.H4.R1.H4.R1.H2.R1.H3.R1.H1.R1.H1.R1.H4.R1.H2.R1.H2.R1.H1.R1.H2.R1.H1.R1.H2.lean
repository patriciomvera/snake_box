import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s32089 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 7527082313574408159256) (lf 1368103) (lf 1368103)) (node (lf 4362592315) (lf 8265069192104676802624) (lf 4362592315) (lf 4362592315)) (node (lf 15638241445) (lf 765702100633337892) (lf 15638241445) (lf 15638241445))) (node (node (lf 684626317392527492) (lf 864780749256523806) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 33538124898341) (lf 927840484519739420) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535120437257) (lf 90169080578056) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315529777) (lf 8707718980185845383210) (lf 7315529777) (lf 7315529777))) (node (node (lf 97316511015049) (lf 1135014321366990912) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751733905) (lf 1008893184392626206) (lf 106114751733905) (lf 106114751733905)) (node (lf 53331750412361) (lf 101164465487884) (lf 53331750412361) (lf 53331750412361)) (node (lf 25636585534) (lf 1071971073274806334) (lf 25636585534) (lf 25636585534))) (node (node (lf 828746454143238280) (lf 6863008529720864587792) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015642742935) (lf 7527136367765052981292) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007691) (lf 12349390886) (lf 1007691) (lf 1007691)) (lf 3375425))) (node (node (node (lf 1409359877) (lf 774708755769425936) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 7527136356769936703512) (lf 26940786663433) (lf 26940786663433)) (node (lf 516151) (lf 1004399483322499084) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 1044936279626416164) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 1008898686447255592) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 918839882200645660) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772246155) (lf 8560054936911655288840) (lf 15772246155) (lf 15772246155)) (node (lf 8389566517) (lf 936845484885508144) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013707411) (lf 7526956208386795044880) (lf 12013707411) (lf 12013707411)) (node (lf 133603213615283) (lf 6862999535715749363752) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858316945) (lf 9529950222) (lf 114912858316945) (lf 114912858316945)) (lf 3178761)) (node (node (lf 837756402512576650) (lf 1134986279256653840) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 101716973658265) (lf 7527091336166825705524) (lf 101716973658265) (lf 101716973658265)) (node (lf 8389402717) (lf 134151828045866) (lf 8389402717) (lf 8389402717)) (lf 3391821))) (node (node (node (lf 1105927) (lf 810737553325326360) (lf 1105927) (lf 1105927)) (node (lf 128104447402121) (lf 819741997224149020) (lf 128104447402121) (lf 128104447402121)) (node (lf 175926223028272) (lf 1949919) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638233256) (lf 792724797909237798) (lf 15638233256) (lf 15638233256))) (node (node (lf 918828891648401540) (lf 878301994975412276) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288686631) (lf 7600815249972386922526) (lf 3288686631) (lf 3288686631)) (node (lf 130306960662733) (lf 666609714691473420) (lf 130306960662733) (lf 130306960662733)) (node (lf 206715971502168) (lf 855781789896507442) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 810731505810817156) (lf 6641539514444890226704) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661720085) (lf 8264979106917989695528) (lf 33538661720085) (lf 33538661720085)) (node (lf 729159) (lf 6567779561946705330196) (lf 729159) (lf 729159)) (lf 3375389)) (node (node (lf 105014031999119) (lf 1134990677302804504) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911276699) (lf 7600977391653600460852) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401323098192) (lf 12752191550) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3408225))) (node (node (node (lf 13745036271623) (lf 102265520603164) (lf 13745036271623) (lf 13745036271623)) (node (lf 1400875) (lf 1008898681950502940) (lf 1400875) (lf 1400875)) (node (lf 15369609413) (lf 14966784060) (lf 15369609413) (lf 15369609413)) (node (lf 139104127590605) (lf 8560226090190170095654) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 927828394321764490) (lf 864793393975787578) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4362477609) (lf 8264952079822667284510) (lf 4362477609) (lf 4362477609)) (node (lf 1504246261309030414) (lf 7674584201973245181964) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 2072701) (lf 1099005864776204392) (lf 2072701) (lf 2072701))) (node (node (lf 6715326495144419672198) (lf 6641602564839673528336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 828761849185206420) (lf 810742495758942252) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1108007568620961942) (lf 1098959680723976212) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3227943)) (node (node (lf 88253503491431971867082756) (lf 7527028270378879615000) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33539064504349) (lf 9298086854736732602422) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892515) (lf 129755123646526) (lf 1892515) (lf 1892515)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 6863008534118911098904) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356211743) (lf 1135019264605519944) (lf 35738356211743) (lf 35738356211743)) (node (lf 16443547845) (lf 828759099465662500) (lf 16443547845) (lf 16443547845))) (node (node (lf 756688309946753156) (lf 1008895937332641822) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 59927477723179) (lf 864791188308672540) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135164195684672269221896) (lf 9127297032) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 202317387923504) (lf 1071971071932629034) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 114908697043081) (lf 1008919579315667022) (lf 114908697043081) (lf 114908697043081)) (node (lf 105564995944592) (lf 9298086841542593069086) (lf 105564995944592) (lf 105564995944592)) (node (lf 53331750412305) (lf 1044912086343712780) (lf 53331750412305) (lf 53331750412305)) (node (lf 16913268928) (lf 1071986467645784144) (lf 16913268928) (lf 16913268928))) (node (node (lf 972878684850667656) (lf 9297978747454954586128) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651925142) (lf 918828887084433452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 127554489745446) (lf 1827037) (lf 1827037)) (lf 3522881))) (node (node (node (lf 4630683653) (lf 819744752043212816) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128485) (lf 918817891968155672) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691405471) (lf 122607895691278) (lf 106115691405471) (lf 106115691405471)) (node (lf 9076870068535266164902) (lf 855774093315112996) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217805837) (lf 878300894926897196) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125925) (lf 123151745351708) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 101164197052424) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443662517) (lf 1098975073886765104) (lf 16443662517) (lf 16443662517))) (node (node (lf 1220629) (lf 711647907975233552) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 7600869298665473605672) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912791199888) (lf 1044936278150021134) (lf 114912791199888) (lf 114912791199888)) (lf 3408145)) (node (node (lf 10478164980977407000588) (lf 9298167898639304491024) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 833265998702641304) (lf 837768491569725492) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389369885) (lf 104465416306736) (lf 8389369885) (lf 8389369885)) (lf 3440975))) (node (node (node (lf 4765048839) (lf 878301993096364056) (lf 4765048839) (lf 4765048839)) (node (lf 101716168319113) (lf 918821190502694940) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953526449) (lf 1004407181514620964) (lf 12953526449) (lf 12953526449)) (node (lf 15906726091) (lf 828760199111524390) (lf 15906726091) (lf 15906726091))) (node (node (lf 43432789811215) (lf 864790095440904244) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288653839) (lf 6715389548831227346974) (lf 3288653839) (lf 3288653839)) (node (lf 130305886822541) (lf 96766418878476) (lf 130305886822541) (lf 130305886822541)) (node (lf 1024123) (lf 104465953177660) (lf 1024123) (lf 1024123))) (node (node (lf 1677910023) (lf 711647910793822224) (lf 1677910023) (lf 1677910023)) (node (lf 11363464594523139899412) (lf 7600923341861002149928) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 581655) (lf 6494019607249497178132) (lf 581655) (lf 581655)) (lf 3490077)) (node (node (lf 999903581552427150) (lf 6715326495137909162008) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 138001260109995) (lf 9298086853637220974644) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101305041) (lf 15839199340) (lf 15101305041) (lf 15101305041)) (lf 3514795))) (node (node (node (lf 40134926016521) (lf 13086818332) (lf 40134926016521) (lf 40134926016521)) (node (lf 129205167038635) (lf 837764092583575580) (lf 129205167038635) (lf 129205167038635)) (node (lf 1630279) (lf 122608700391484) (lf 1630279) (lf 1630279)) (node (lf 1135037413930598572) (lf 7674638261661448142890) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9346855575561) (lf 1008908582051905594) (lf 9346855575561) (lf 9346855575561)) (node (lf 532529) (lf 7527091324072197799966) (lf 532529) (lf 532529)) (node (lf 114912858267791) (lf 6494019602851450667020) (lf 114912858267791) (lf 114912858267791)) (node (lf 14020088513050138345532) (lf 1062953972912341052) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10330573011789929414664) (lf 774698305577123856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1098979476296204436) (lf 9297969755648862617644) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510288921) (lf 96768029491236) (lf 6510288921) (lf 6510288921)) (lf 3277107)) (node (node (lf 99517413531813) (lf 6641602569237720039448) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738221977645) (lf 7600923351756606799930) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990851) (lf 129756331606096) (lf 1990851) (lf 1990851)) (lf 3277173)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 1035927981128999074) (lf 8264961083723387158552) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 4362592287) (lf 8265069198701746569292) (lf 4362592287) (lf 4362592287)) (node (lf 7047274567) (lf 8707655926492527198244) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 810740302842593320) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416805) (lf 1135007169977434140) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 15973023752) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 882806693846089776) (lf 16846332147) (lf 16846332147))) (node (node (lf 936828446616682632) (lf 5829855753602429288464) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 32439284441139) (lf 6862963506918730334248) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510223437) (lf 7231979437793722482700) (lf 6510223437) (lf 6510223437)) (lf 3252619)) (node (node (lf 1946378251) (lf 9297996761853464100880) (lf 1946378251) (lf 1946378251)) (node (lf 106115288719541) (lf 8265060173910305767468) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 12349423658) (lf 2056415) (lf 2056415)) (lf 3342661))) (node (node (node (lf 11074084997) (lf 864780748316999696) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824421) (lf 7600977376260437671960) (lf 97318121824421) (lf 97318121824421)) (node (lf 105565935583414) (lf 14966718512) (lf 105565935583414) (lf 105565935583414)) (node (lf 860261) (lf 130852890050596) (lf 860261) (lf 860261))) (node (node (lf 95117487743109) (lf 878307491996762156) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577741) (lf 1135030259721961500) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 882780298319200264) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443547829) (lf 1071971072335282224) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182836931262867980292) (lf 819734300642738192) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8929061901273685835922) (lf 819747495990444072) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443449541) (lf 91269397528596) (lf 16443449541) (lf 16443449541)) (lf 3522833)) (node (node (lf 10478164998020038557708) (lf 810731499300290584) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 34638710399027) (lf 7527136372163099492404) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810637) (lf 15973351472) (lf 1810637) (lf 1810637)) (lf 3424599))) (node (node (node (lf 13355786375) (lf 1008895936929988632) (lf 13355786375) (lf 13355786375)) (node (lf 128105521225897) (lf 774711497837576220) (lf 128105521225897) (lf 128105521225897)) (node (lf 581699) (lf 1004399485335765034) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 101166210318374) (lf 15772246187) (lf 15772246187))) (node (node (lf 113809185431691) (lf 1008905279020490804) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228177935) (lf 8264916051025648255006) (lf 4228177935) (lf 4228177935)) (node (lf 8707800064226900869260) (lf 114358605185036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007675) (lf 15973417020) (lf 1007675) (lf 1007675))) (node (node (lf 10671562903) (lf 6641584550441164013584) (lf 10671562903) (lf 10671562903)) (node (lf 134702591025331) (lf 1008898681950765096) (lf 134702591025331) (lf 134702591025331)) (node (lf 2023641) (lf 828760197903564820) (lf 2023641) (lf 2023641)) (lf 3440927)) (node (node (lf 352291) (lf 8264852997332330070040) (lf 352291) (lf 352291)) (node (lf 1126004372998013082) (lf 8264979114614571089974) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892581) (lf 13153894460) (lf 1892581) (lf 1892581)) (lf 3309923))) (node (node (node (lf 84122371432583) (lf 756691603313459230) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053936882281627786) (lf 927836086473162780) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893165191) (lf 129757338239036) (lf 13893165191) (lf 13893165191)) (node (lf 1135037413527748780) (lf 101166478753834) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 44533509398537) (lf 105564055601216) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362477613) (lf 837756396941819934) (lf 4362477613) (lf 4362477613)) (node (lf 8191291231262545068174) (lf 7674611223571009454092) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980549869) (lf 1062957271447273532) (lf 16980549869) (lf 16980549869))) (node (node (lf 1261056275853246472) (lf 6715425569931664982032) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1396149973036711958) (lf 8264961094718503436332) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1843417) (lf 104464611000356) (lf 1843417) (lf 1843417)) (lf 3506487)) (node (node (lf 125906229469349) (lf 774702703623634968) (lf 125906229469349) (lf 125906229469349)) (node (lf 33538661785629) (lf 9298086856935755857978) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047258181) (lf 15973843052) (lf 7047258181) (lf 7047258181)) (lf 3424633)))) (node (node (node (node (lf 1597579) (lf 3539327) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 7600896311467144855576) (lf 1384489) (lf 1384489)) (node (lf 4228341791) (lf 9395920908) (lf 4228341791) (lf 4228341791)) (node (lf 16577798375) (lf 9002812838871671652388) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 918826693899681832) (lf 13624270987) (lf 13624270987)) (node (lf 33538124849165) (lf 927843783054671900) (lf 33538124849165) (lf 33538124849165)) (node (lf 15772262603) (lf 6494001586253917896712) (lf 15772262603) (lf 15772262603)) (node (lf 1126035163149394098) (lf 130854233178160) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 3422724115) (lf 6715299469142098378768) (lf 3422724115) (lf 3422724115)) (node (lf 102816619602099) (lf 7600833269868454576168) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750363153) (lf 8707800028486463782924) (lf 53331750363153) (lf 53331750363153)) (lf 3350935)) (node (node (lf 10671579275) (lf 8265006115321614434320) (lf 10671579275) (lf 10671579275)) (node (lf 106115288719513) (lf 9298167914032467279916) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056347) (lf 114360618450986) (lf 2056347) (lf 2056347)) (lf 3408201))) (node (node (node (lf 13221601413) (lf 1008913528579162128) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824393) (lf 9298167903037351002136) (lf 97318121824393) (lf 97318121824393)) (node (lf 105015844192414) (lf 12751364158) (lf 105015844192414) (lf 105015844192414)) (node (lf 7047028777) (lf 8707908128071660404772) (lf 7047028777) (lf 7047028777))) (node (node (lf 774698310208405636) (lf 1135001675037114412) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 6862945487022662680606) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 1071961174046130184) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805928259766) (lf 101167015624754) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 99516071190661) (lf 1008885487810871312) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325524299827) (lf 9297978760649094119464) (lf 64325524299827) (lf 64325524299827)) (node (lf 120960776175764) (lf 9932603412) (lf 120960776175764) (lf 120960776175764)) (lf 3424537)) (node (node (lf 1288063580369010702) (lf 83567715778584) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 94905178124558541550665754) (lf 918833285130944564) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 127555295051826) (lf 1827023) (lf 1827023)) (lf 3391835))) (node (node (node (lf 11208417415) (lf 1135014318682636312) (lf 11208417415) (lf 11208417415)) (node (lf 8560081976655523119240) (lf 864783491727163420) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1613893) (lf 122607358148656) (lf 1613893) (lf 1613893)) (node (lf 7315497005) (lf 855775192826740774) (lf 7315497005) (lf 7315497005))) (node (node (lf 113810124955787) (lf 918841538581725238) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288703017) (lf 7084360459103108497438) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 6272631652368769122316) (lf 1695823) (lf 1695823)) (node (lf 16980598971) (lf 1044949475108126800) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 756683907067609104) (lf 12282159251) (lf 12282159251)) (node (lf 101716973625493) (lf 9298167911833444024360) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826967) (lf 936849887495585812) (lf 1826967) (lf 1826967)) (lf 3227941)) (node (node (lf 1400995) (lf 6715371531134182948888) (lf 1400995) (lf 1400995)) (node (lf 35738222026797) (lf 7600923349557583544374) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876131) (lf 1949756) (lf 1876131) (lf 1876131)) (lf 3285391))) (node (node (node (lf 92918464454789) (lf 810734798842003486) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941055131685) (lf 837768490630152220) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874311) (lf 76974940848136) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040935630) (lf 130853292703786) (lf 16040935630) (lf 16040935630))) (node (node (lf 10035389090457605734408) (lf 927847087293972544) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362477585) (lf 7527136360068471586846) (lf 4362477585) (lf 4362477585)) (node (lf 1712209) (lf 8560081960708442816524) (lf 1712209) (lf 1712209)) (node (lf 3129466) (lf 1062977062656868412) (lf 3129466) (lf 3129466))) (node (node (lf 101715094446217) (lf 7527082309176361648144) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107957911) (lf 7527109346167288709164) (lf 101717107957911) (lf 101717107957911)) (node (lf 761931) (lf 134151425392676) (lf 761931) (lf 761931)) (lf 3522875)) (node (node (lf 8412526040113757855906) (lf 6715425574329711493144) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 95507501207548606221221916) (lf 1008911876090298432) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6778560549) (lf 8560036937906308562980) (lf 6778560549) (lf 6778560549)) (lf 3539321))))) (node (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 3691323431) (lf 7600869289869380583448) (lf 3691323431) (lf 3691323431)) (node (lf 35738356244511) (lf 9298167925027583557696) (lf 35738356244511) (lf 35738356244511)) (node (lf 16443613413) (lf 7674611236765148987428) (lf 16443613413) (lf 16443613413))) (node (node (lf 756683911430455428) (lf 878307491057238046) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 24741897609229) (lf 1008905279020367900) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 93467615510536) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047094321) (lf 1071961176327831594) (lf 7047094321) (lf 7047094321))) (node (node (lf 114908697059465) (lf 113262784528456) (lf 114908697059465) (lf 114908697059465)) (node (lf 864788446778294416) (lf 1134993975838048286) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5436465225) (lf 1044936278015803404) (lf 5436465225) (lf 5436465225)) (node (lf 16980385985) (lf 1071984267414536254) (lf 16980385985) (lf 16980385985))) (node (node (lf 972861642219094152) (lf 7084369458605781860368) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802505322663) (lf 7600923344060025405484) (lf 135802505322663) (lf 135802505322663)) (node (lf 614427) (lf 11140562982) (lf 614427) (lf 614427)) (lf 3408193))) (node (node (node (lf 2483101701) (lf 878296495001272336) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 7600923333064909127704) (lf 57727649128487) (lf 57727649128487)) (node (lf 4228309023) (lf 122604942229516) (lf 4228309023) (lf 4228309023)) (node (lf 16040911015) (lf 1062950678135930916) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957921293) (lf 1008898681950724136) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292621) (lf 927847081589604380) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634004080183119200394) (lf 828759097586614280) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13724936101522781798452) (lf 1044931877553012784) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12013723795) (lf 7600743184681767469072) (lf 12013723795) (lf 12013723795)) (node (lf 102816619585683) (lf 7084360464600666636328) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573265) (lf 104463134605326) (lf 123709085573265) (lf 123709085573265)) (lf 3211529)) (node (node (lf 33537051025429) (lf 8265060158517142978576) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115288604825) (lf 8264961099116549947444) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510321693) (lf 97868346441776) (lf 6510321693) (lf 6510321693)) (lf 3457357))) (node (node (node (lf 2617319431) (lf 878300893584719896) (lf 2617319431) (lf 2617319431)) (node (lf 101716705222821) (lf 837756396002066460) (lf 101716705222821) (lf 101716705222821)) (node (lf 175926223011888) (lf 1004399484933111844) (lf 175926223011888) (lf 175926223011888)) (node (lf 7315742763) (lf 7010555472807673069606) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 837768490630152227) (lf 1171471) (lf 1171471)) (node (lf 4228259883) (lf 8264898036627138740254) (lf 4228259883) (lf 4228259883)) (node (lf 121510062301325) (lf 90169349013516) (lf 121510062301325) (lf 121510062301325)) (node (lf 25233784920) (lf 1062947375842558002) (lf 25233784920) (lf 25233784920))) (node (node (lf 1237015) (lf 6715326490739862650896) (lf 1237015) (lf 1237015)) (node (lf 64325524299813) (lf 9297996775047603634216) (lf 64325524299813) (lf 64325524299813)) (node (lf 729111) (lf 828752501322055700) (lf 729111) (lf 729111)) (lf 3391773)) (node (node (lf 999886538786652302) (lf 6198817661073102192664) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 105015911211163) (lf 8265060178308352278580) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556802136) (lf 13154844740) (lf 193520556802136) (lf 193520556802136)) (lf 3440993))) (node (node (node (lf 13745036271621) (lf 107214866432028) (lf 13745036271621) (lf 13745036271621)) (node (lf 3959791659) (lf 1134999473395925020) (lf 3959791659) (lf 3959791659)) (node (lf 13758931077) (lf 122608298688574) (lf 13758931077) (lf 13758931077)) (node (lf 139104127590573) (lf 1071971071664193574) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 927828394321764486) (lf 878307492936286266) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288670225) (lf 9297969747952281223198) (lf 3288670225) (lf 3288670225)) (node (lf 1504245711217672206) (lf 8560027917512914272268) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 68727329366077) (lf 130857722904684) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1253401) (lf 6715389541134645952528) (lf 1253401) (lf 1253401)) (node (lf 1098979476296319140) (lf 7527082324569524437036) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777753) (lf 8560226080294565445652) (lf 1777753) (lf 1777753)) (lf 3457321)) (node (node (lf 88255274414894044227608610) (lf 7600815246673852039192) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 68723570860085) (lf 9298167919530025418806) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 15973466174) (lf 1990891) (lf 1990891)) (lf 3506545)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 127004935774343) (lf 7084369463003828371480) (lf 127004935774343) (lf 127004935774343)) (node (lf 4362592311) (lf 1008919572671742024) (lf 4362592311) (lf 4362592311)) (node (lf 16443547813) (lf 792723698397610020) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885787659) (lf 1008913529518686238) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964941) (lf 100060390408220) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527523827993837576) (lf 104462731952136) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 202317119488048) (lf 801737494722134064) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 114910844559501) (lf 1135020368882270286) (lf 114910844559501) (lf 114910844559501)) (node (lf 105564995911824) (lf 9298167906335885885470) (lf 105564995911824) (lf 105564995911824)) (node (lf 5436465169) (lf 1062926485121630220) (lf 5436465169) (lf 5436465169)) (node (lf 1835200) (lf 1071986469256396904) (lf 1835200) (lf 1835200))) (node (node (lf 972878684850651272) (lf 7084387473004291375120) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076626847213796245654) (lf 927836086473392172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 15973269542) (lf 1810635) (lf 1810635)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 878301992559493136) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 927825091357114392) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691372703) (lf 9932791828) (lf 106115691372703) (lf 106115691372703)) (node (lf 1908841) (lf 936838887815741476) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 837764099630121004) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125901) (lf 138546787188764) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344237589254090412032012) (lf 855785093397463048) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980549861) (lf 8560145030894435418160) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944596496403) (lf 756683904920027152) (lf 15944596496403) (lf 15944596496403)) (node (lf 8929061901273753084066) (lf 8264952085320225423400) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1008921229322190992) (lf 130851413655566) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3440913)) (node (node (lf 10478164998020038606868) (lf 711652306021744664) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864792845495894168) (lf 8264979113515059462196) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1843421) (lf 114361021104176) (lf 1843421) (lf 1843421)) (lf 3457359))) (node (node (node (lf 9597689991) (lf 878304192119652376) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160357) (lf 927828389891653660) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115624272048) (lf 1062972118612672548) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906726059) (lf 801731997163995174) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301739535) (lf 878307492533633076) (lf 5301739535) (lf 5301739535)) (node (lf 4228210727) (lf 6862963501421172195358) (lf 4228210727) (lf 4228210727)) (node (lf 130306960629901) (lf 12349177868) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389615675) (lf 114361557975100) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691192343) (lf 8264852992934283558928) (lf 3691192343) (lf 3691192343)) (node (lf 11363716799950764670996) (lf 8265006128515753967656) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1540279456575832086) (lf 792714902304587796) (lf 1540279456575832086) (lf 1540279456575832086)) (lf 3522845)) (node (node (lf 8191210140077751713934) (lf 6862900447727854010392) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 855786745484361882) (lf 9298167918430513791028) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272273) (lf 1949880) (lf 15101272273) (lf 15101272273)) (lf 3539297))) (node (node (node (lf 40134926082057) (lf 113262784528412) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167022219) (lf 864785690750451740) (lf 129205167022219) (lf 129205167022219)) (node (lf 5302198343) (lf 122609505796156) (lf 5302198343) (lf 5302198343)) (node (lf 1067481769849749676) (lf 8707655929791062081578) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 26939175854093) (lf 1008913531397734458) (lf 26939175854093) (lf 26939175854093)) (node (lf 401425) (lf 8264961087021922041886) (lf 401425) (lf 401425)) (node (lf 131405666967695) (lf 6567806579146423091212) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980599029) (lf 130854634897468) (lf 16980599029) (lf 16980599029))) (node (node (lf 1261056275853262868) (lf 7600833256674315042832) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1499191) (lf 6863008545114027376684) (lf 1499191) (lf 1499191)) (node (lf 729161) (lf 97867541135396) (lf 729161) (lf 729161)) (lf 3391797)) (node (node (lf 95119098552453) (lf 6715389545532692463640) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738221977629) (lf 9298023806540972556346) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990819) (lf 15973613648) (lf 1990819) (lf 1990819)) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (node (lf 1035920284480454790) (lf 9297978751853001097240) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4228341815) (lf 9298086866831360507980) (lf 4228341815) (lf 4228341815)) (node (lf 7047274535) (lf 9002803831672416895012) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 819747502097350696) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350157) (lf 864793387331960860) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302231115) (lf 6125057697579801018376) (lf 5302231115) (lf 5302231115)) (node (lf 16443662515) (lf 936849889374634032) (lf 16443662515) (lf 16443662515))) (node (node (lf 936845489248256140) (lf 6198790635077291409424) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 32439284424723) (lf 7084324435803647606824) (lf 32439284424723) (lf 32439284424723)) (node (lf 53331750395921) (lf 8560145011103226118156) (lf 53331750395921) (lf 53331750395921)) (lf 3285391)) (node (node (lf 3959660571) (lf 864770298124697616) (lf 3959660571) (lf 3959660571)) (node (lf 101717107974313) (lf 9298077842039919706156) (lf 101717107974313) (lf 101717107974313)) (node (lf 1826971) (lf 11408998442) (lf 1826971) (lf 1826971)) (lf 3162439))) (node (node (node (lf 13221568645) (lf 878307490117713936) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335525) (lf 8265060162915189489688) (lf 101716168335525) (lf 101716168335525)) (node (lf 864796144299327646) (lf 1507411) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 860233) (lf 1098968476816998436) (lf 860233) (lf 860233))) (node (node (lf 112709673787525) (lf 94568939323436) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 6346436652957855711262) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 936823494652952584) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135041812513980596) (lf 8707908134668730171440) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 99516071190675) (lf 837748699420655632) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 7527091329569755938856) (lf 1482805) (lf 1482805)) (node (lf 16443449493) (lf 96766955749396) (lf 16443449493) (lf 16443449493)) (lf 3277077)) (node (node (lf 1302559) (lf 819738698689249304) (lf 1302559) (lf 1302559)) (node (lf 34638710399019) (lf 7600923348458071916596) (lf 34638710399019) (lf 34638710399019)) (node (lf 2072797) (lf 12349489202) (lf 2072797) (lf 2072797)) (lf 3490135))) (node (node (node (lf 10134610055) (lf 1008913529116033048) (lf 10134610055) (lf 10134610055)) (node (lf 128105521160329) (lf 810740295393411100) (lf 128105521160329) (lf 128105521160329)) (node (lf 1614019) (lf 122606955495466) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 855785095410728998) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365063) (lf 1008913530995081268) (lf 87420906365063) (lf 87420906365063)) (node (lf 1360121175547920398) (lf 9297933719155262193694) (lf 1360121175547920398) (lf 1360121175547920398)) (node (lf 8707854109071898132620) (lf 127552744914956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8255266875) (lf 134152767569980) (lf 8255266875) (lf 8255266875))) (node (node (lf 10268893319) (lf 6715371526736136437776) (lf 10268893319) (lf 10268893319)) (node (lf 99517816152213) (lf 1134999473396187176) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777815) (lf 801722101559345172) (lf 1777815) (lf 1777815)) (lf 3490079)) (node (node (lf 417827) (lf 9297870665461944008728) (lf 417827) (lf 417827)) (node (lf 1126002723126591642) (lf 9297996782744185028662) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925349) (lf 13959299132) (lf 1925349) (lf 1925349)) (lf 3342691))) (node (node (node (lf 92918464454791) (lf 878294296917508126) (lf 92918464454791) (lf 92918464454791)) (node (lf 8633913990596238000266) (lf 1008900880973791260) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503777927) (lf 15973736508) (lf 15503777927) (lf 15503777927)) (node (lf 131407344877774) (lf 1062950678538584106) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10035389073414974177288) (lf 107215269199936) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3288702993) (lf 8264979101420431556638) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297806) (lf 8707628891700623392780) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980549853) (lf 1044949469739221052) (lf 16980549853) (lf 16980549853))) (node (node (lf 84122774184073) (lf 6862999522521609830416) (lf 84122774184073) (lf 84122774184073)) (node (lf 1396146124410372118) (lf 9297978762848117375020) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1777817) (lf 114360215797796) (lf 1777817) (lf 1777817)) (lf 3522871)) (node (node (lf 99517413499013) (lf 7600833261072361553944) (lf 99517413499013) (lf 99517413499013)) (node (lf 68723570810925) (lf 9298167921729048674362) (lf 68723570810925) (lf 68723570810925)) (node (lf 7047258149) (lf 6494001601647080685604) (lf 7047258149) (lf 7047258149)) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 107214463729699) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 8264979098121896673304) (lf 26940786663461) (lf 26940786663461)) (node (lf 516155) (lf 14966423564) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 101166076100644) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 927833893154439208) (lf 11476885643) (lf 11476885643)) (node (lf 59927477723173) (lf 1008908577555300380) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758980235) (lf 8560036922513145774088) (lf 13758980235) (lf 13758980235)) (node (lf 2007157) (lf 1098979475960266800) (lf 2007157) (lf 2007157))) (node (node (lf 3422773267) (lf 6862873421732043227152) (lf 3422773267) (lf 3422773267)) (node (lf 100617462112403) (lf 8264916056523206393896) (lf 100617462112403) (lf 100617462112403)) (node (lf 5436416017) (lf 8707908114877520871436) (lf 5436416017) (lf 5436416017)) (lf 3482023)) (node (node (lf 12550660251) (lf 9298023783451228373008) (lf 12550660251) (lf 12550660251)) (node (lf 101717107875993) (lf 6863008549512073887796) (lf 101717107875993) (lf 101717107875993)) (node (lf 1126021967398912154) (lf 127554758180906) (lf 1126021967398912154) (lf 1126021967398912154)) (lf 3424585))) (node (node (node (lf 11074183301) (lf 107212584484888) (lf 11074183301) (lf 11074183301)) (node (lf 128104984289447) (lf 756691601501437980) (lf 128104984289447) (lf 128104984289447)) (node (lf 1581121) (lf 15570108499) (lf 1581121) (lf 1581121)) (node (lf 15638249700) (lf 7010528451209908797478) (lf 15638249700) (lf 15638249700))) (node (node (lf 918813498284261508) (lf 1135014320024813612) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062946280693907596) (lf 7084306415907579953182) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886871693) (lf 8707908112678497615880) (lf 130305886871693) (lf 130305886871693)) (node (lf 206715971502168) (lf 1044936280565940274) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 10268876933) (lf 1134986279256293392) (lf 10268876933) (lf 10268876933)) (node (lf 29140480991253) (lf 7084387486198430908456) (lf 29140480991253) (lf 29140480991253)) (node (lf 134155184308372) (lf 104463537258516) (lf 134155184308372) (lf 134155184308372)) (lf 3473689)) (node (node (lf 1288063580368977934) (lf 918817891967795224) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 94905178124558541550600218) (lf 927840484519903284) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826975) (lf 15973367858) (lf 1826975) (lf 1826975)) (lf 3490139))) (node (node (node (lf 13356032135) (lf 107212987154460) (lf 13356032135) (lf 13356032135)) (node (lf 8560118005452542083208) (lf 92363808899100) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 97926681079912863791333380) (lf 1004407182319927344) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 110016824868412175078228012) (lf 130853024268326) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 113810124955783) (lf 927848737836482614) (lf 113810124955783) (lf 113810124955783)) (node (lf 4362477613) (lf 810734799177547806) (lf 4362477613) (lf 4362477613)) (node (lf 1504246261309063238) (lf 6493992581253686394892) (lf 1504246261309063238) (lf 1504246261309063238)) (node (lf 16846315707) (lf 1062963873617641552) (lf 16846315707) (lf 16846315707))) (node (node (lf 10671546503) (lf 7527028265980833103888) (lf 10671546503) (lf 10671546503)) (node (lf 134702591025317) (lf 6715425585324827770924) (lf 134702591025317) (lf 134702591025317)) (node (lf 2023623) (lf 1044936278552674324) (lf 2023623) (lf 2023623)) (lf 3260709)) (node (node (lf 1466531) (lf 6862945483724127797272) (lf 1466531) (lf 1466531)) (node (lf 35738222026781) (lf 8265006136212335362102) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 16375513148) (lf 1925351) (lf 1925351)) (lf 3375473))) (node (node (node (lf 92919001325701) (lf 878300893987373086) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538393350187) (lf 864790088797028380) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535120453641) (lf 7010393326728413020168) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040902862) (lf 1098971775351881770) (lf 16040902862) (lf 16040902862))) (node (node (lf 79724190736521) (lf 927848738507571264) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751766697) (lf 7600923336363444011038) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535523156041) (lf 8707655913298387664908) (lf 44535523156041) (lf 44535523156041)) (node (lf 25636585534) (lf 130857453813820) (lf 25636585534) (lf 25636585534))) (node (node (lf 119307280490633) (lf 7600869285471334072336) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015777091751) (lf 8264979109117012951084) (lf 105015777091751) (lf 105015777091751)) (node (lf 1007709) (lf 93469628776486) (lf 1007709) (lf 1007709)) (lf 3244349)) (node (node (lf 8412490009117514285188) (lf 6862999526919656341528) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 95509714830349899919687724) (lf 7600977398250670227520) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15906709733) (lf 6494019616045590200356) (lf 15906709733) (lf 15906709733)) (lf 3187075))))) (node (node (node (node (node (lf 1138821) (lf 3441021) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 8264952076524132401176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592315) (lf 927853678659469384) (lf 4362592315) (lf 4362592315)) (node (lf 15906676933) (lf 8707628904894762926116) (lf 15906676933) (lf 15906676933))) (node (node (lf 756688309476966532) (lf 107212987498526) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926403964965) (lf 1135006070465789980) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 96766150443016) (lf 57729796874249) (lf 57729796874249)) (node (lf 202317388120144) (lf 7674728333653995716650) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 114910844559503) (lf 123158389325896) (lf 114910844559503) (lf 114910844559503)) (node (lf 105564995944616) (lf 9298077834343338311710) (lf 105564995944616) (lf 105564995944616)) (node (lf 44535523123217) (lf 1062950676525318156) (lf 44535523123217) (lf 44535523123217)) (node (lf 2064608) (lf 8707908152260916215888) (lf 2064608) (lf 2064608))) (node (node (lf 972878684850667668) (lf 819734301850910736) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 7010591510958326464662) (lf 8265006130714777223212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007643) (lf 104464745218086) (lf 1007643) (lf 1007643)) (lf 3440961))) (node (node (node (lf 4630585349) (lf 810737552788455440) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 8265006119719660945432) (lf 57727112241161) (lf 57727112241161)) (node (lf 516127) (lf 1062972117002059788) (lf 516127) (lf 516127)) (node (lf 16577781927) (lf 130854233079844) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143965709) (lf 1008913530189774888) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577771) (lf 1008911876090232860) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 8560081958509419560968) (lf 1679437) (lf 1679437)) (node (lf 16980549875) (lf 1062946276330930224) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013756563) (lf 8264825971336519286800) (lf 12013756563) (lf 12013756563)) (node (lf 133603213631667) (lf 810740296735686696) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085556881) (lf 114358739402766) (lf 123709085556881) (lf 123709085556881)) (lf 3326217)) (node (node (lf 33537050976269) (lf 9298077826646756917264) (lf 33537050976269) (lf 33537050976269)) (node (lf 864792845495992488) (lf 9297978767246163886132) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389369933) (lf 12349472816) (lf 8389369933) (lf 8389369933)) (lf 3490125))) (node (node (node (lf 4764803079) (lf 819738698689306648) (lf 4764803079) (lf 4764803079)) (node (lf 97318121808009) (lf 864777994168942620) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953575609) (lf 122607895871524) (lf 12953575609) (lf 12953575609)) (node (lf 16040960235) (lf 7674638259462424887334) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973579) (lf 837768497676632116) (lf 1140973579) (lf 1140973579)) (node (lf 3288686607) (lf 9297915704756752678942) (lf 3288686607) (lf 3288686607)) (node (lf 130306155323533) (lf 91268860657676) (lf 130306155323533) (lf 130306155323533)) (node (lf 206715971502168) (lf 1098976173398392882) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 1677910035) (lf 6862900443329807499280) (lf 1677910035) (lf 1677910035)) (node (lf 64325524299797) (lf 864783492264230952) (lf 64325524299797) (lf 64325524299797)) (node (lf 680007) (lf 738671706776043540) (lf 680007) (lf 680007)) (lf 3440925)) (node (node (lf 999903581552459926) (lf 6346391613663047041048) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 138001528610987) (lf 9298077846437966217268) (lf 138001528610987) (lf 138001528610987)) (node (lf 193520556802128) (lf 13960151120) (lf 193520556802128) (lf 193520556802128)) (lf 3473761))) (node (node (node (lf 22541666230281) (lf 105564055535644) (lf 22541666230281) (lf 22541666230281)) (node (lf 7181131819) (lf 810742494416699420) (lf 7181131819) (lf 7181131819)) (node (lf 15369543813) (lf 127558315606120) (lf 15369543813) (lf 15369543813)) (node (lf 139104127393965) (lf 828759099868315690) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 927828394254614662) (lf 107214866546746) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 401449) (lf 6863008537417445982238) (lf 401449) (lf 401449)) (node (lf 131405666967755) (lf 8707601870102859120652) (lf 131405666967755) (lf 131405666967755)) (node (lf 14020088513050675347548) (lf 1099008063799459948) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 13745439023113) (lf 6862963493724590800912) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098979476296319124) (lf 7600869300864496861228) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510288969) (lf 91270471270436) (lf 6510288969) (lf 6510288969)) (lf 3457327)) (node (node (lf 88255274378863047984037892) (lf 8264898033328603856920) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33539064438813) (lf 864793387868880954) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925315) (lf 134153170223166) (lf 1925315) (lf 1925315)) (lf 3195253)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 127005875298439) (lf 819738699897421848) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362592287) (lf 1135020364117164104) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 7674638258362913259556) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 1135014319085289502) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350181) (lf 918834384642424860) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135754527527676485877768) (lf 114358336749576) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852679219) (lf 7674647272159237783600) (lf 7852679219) (lf 7852679219))) (node (node (lf 114910844559497) (lf 1135030264486920288) (lf 114910844559497) (lf 114910844559497)) (node (lf 864788446778294416) (lf 6641602578033813061672) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5436448841) (lf 130851279437836) (lf 5436448841) (lf 5436448841)) (lf 16913268928)) (node (node (lf 1269787) (lf 837748700360425488) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 1008900880974020652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056413) (lf 96768432144426) (lf 2056413) (lf 2056413)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 837759150552727568) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 1008889885857742872) (lf 57727649128457) (lf 57727649128457)) (node (lf 105015911309471) (lf 14966620196) (lf 105015911309471) (lf 105015911309471)) (node (lf 860263) (lf 1044925280483246116) (lf 860263) (lf 860263))) (node (node (lf 112709673787531) (lf 878304193461829676) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390243469) (lf 1135019264605519900) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 1044936277747367944) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104664461493) (lf 1071961176730484784) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15944596496389) (lf 774698303697944592) (lf 15944596496389) (lf 15944596496389)) (node (lf 8929043885775664726162) (lf 9297969753449839362088) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123159329751184) (lf 1071961174448783374) (lf 123159329751184) (lf 123159329751184)) (lf 3457297)) (node (node (lf 10478164998020038606860) (lf 756688302966538264) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 864792845361676440) (lf 9297996781644673400884) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101305037) (lf 127555160834096) (lf 15101305037) (lf 15101305037)) (lf 3490127))) (node (node (node (lf 10134560903) (lf 864780748853870616) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 1008893184392282140) (lf 128104447385737) (lf 128104447385737)) (node (lf 1597507) (lf 130856850325540) (lf 1597507) (lf 1597507)) (node (lf 16040943787) (lf 7010564480006927826982) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301854223) (lf 927848737702264884) (lf 5301854223) (lf 5301854223)) (node (lf 2886000655) (lf 7084324430306089467934) (lf 2886000655) (lf 2886000655)) (node (lf 8707854109071898132676) (lf 9395732492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1007731) (lf 127555697705020) (lf 1007731) (lf 1007731))) (node (node (lf 3691241495) (lf 9297870661063897497616) (lf 3691241495) (lf 3691241495)) (node (lf 101716973740197) (lf 918826688061177896) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827033) (lf 7674638249566820237332) (lf 1827033) (lf 1827033)) (lf 3359007)) (node (node (lf 303139) (lf 7084261376612771282968) (lf 303139) (lf 303139)) (node (lf 1126004372998078634) (lf 7084387493895012302902) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1013431976714764496) (lf 16376070260) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3162467))) (node (node (node (lf 79791760605864921497911300) (lf 123158389325852) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 837764100167843978) (lf 94562832187420) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 98531217785703672605851654) (lf 127558314950716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135037413930401964) (lf 801734196187250730) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 26939175854089) (lf 1135009371618508858) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941055115281) (lf 9297978755151535980574) (lf 26941055115281) (lf 26941055115281)) (node (lf 113813078204559) (lf 828755799320117260) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980599021) (lf 936856480001851452) (lf 16980599021) (lf 16980599021))) (node (node (lf 10330573011789929414664) (lf 8264916043329066860560) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638307680295) (lf 7084369473998944649260) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973286937) (lf 12349374500) (lf 5973286937) (lf 5973286937)) (lf 3359031)) (node (node (lf 125905692598437) (lf 6862963498122637312024) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723839311925) (lf 1008908577555415098) (lf 68723839311925) (lf 68723839311925)) (node (lf 8929278100447367282850) (lf 129757942218856) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375481)))) (node (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 7084387477402337886232) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638576148511) (lf 122607895642120) (lf 34638576148511) (lf 34638576148511)) (node (lf 6912794663) (lf 828760198977306660) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403045515) (lf 878301994170105896) (lf 10403045515) (lf 10403045515)) (node (lf 59927477755949) (lf 102259413696540) (lf 59927477755949) (lf 59927477755949)) (node (lf 5302214667) (lf 6493992579054663139336) (lf 5302214667) (lf 5302214667)) (node (lf 16846348531) (lf 1044936280431722544) (lf 16846348531) (lf 16846348531))) (node (node (lf 936845489248256136) (lf 6346364587667236257808) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 92487031301390908245950482) (lf 774711499716657192) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436448785) (lf 7674728317161321299980) (lf 5436448785) (lf 5436448785)) (lf 3293443)) (node (node (lf 3959676955) (lf 7527136352371890192400) (lf 3959676955) (lf 3959676955)) (node (lf 101717107974297) (lf 8265069181109560524844) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056395) (lf 104465013653546) (lf 2056395) (lf 2056395)) (lf 3342663))) (node (node (node (lf 10000375941) (lf 927848735286345744) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 9298077831044803428376) (lf 92919941079177) (lf 92919941079177)) (node (lf 105565935583390) (lf 679996) (lf 105565935583390) (lf 105565935583390)) (node (lf 860201) (lf 8560226089090658467876) (lf 860201) (lf 860201))) (node (node (lf 112711552868493) (lf 107213927022636) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 6641584558137745408030) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082829) (lf 1044909887320457224) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577880247) (lf 1071984266475012144) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268876947) (lf 864770297587531792) (lf 10268876947) (lf 10268876947)) (node (lf 33538661834789) (lf 7600878305864728363048) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443285653) (lf 97866467393556) (lf 16443285653) (lf 16443285653)) (lf 3375385)) (node (node (lf 1288046537603203086) (lf 837753097467166744) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 33539064487979) (lf 8265006135112823734324) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353229) (lf 11945869362) (lf 16980353229) (lf 16980353229)) (lf 3539287))) (node (node (node (lf 11208351879) (lf 1134990677302861848) (lf 11208351879) (lf 11208351879)) (node (lf 6789194545579406164104) (lf 819747494782369820) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630403) (lf 1004417077522071594) (lf 1630403) (lf 1630403)) (node (lf 8389501005) (lf 1044936279760633894) (lf 8389501005) (lf 8389501005))) (node (node (lf 113809185431687) (lf 837769597188259894) (lf 113809185431687) (lf 113809185431687)) (node (lf 1360121175547887630) (lf 6715425577628246376478) (lf 1360121175547887630) (lf 1360121175547887630)) (node (lf 8707854107422429315212) (lf 129751768203276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980599027) (lf 1044939579503476798) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282175639) (lf 6862945479326081286160) (lf 12282175639) (lf 12282175639)) (node (lf 134702322573477) (lf 8265060171711282511912) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827015) (lf 9002812830075578630164) (lf 1827015) (lf 1827015)) (lf 3522847)) (node (node (lf 1351843) (lf 6346436649659320827928) (lf 1351843) (lf 1351843)) (node (lf 9224227823600260169882) (lf 864791188845625398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 15570108476) (lf 1990885) (lf 1990885)) (lf 3178861))) (node (node (node (lf 92919001325703) (lf 810734797835231262) (lf 92919001325703) (lf 92919001325703)) (node (lf 1053944578863022218) (lf 1135001672419213340) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1035941177349128326) (lf 1044957721847988286) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040935654) (lf 936842186350624810) (lf 16040935654) (lf 16040935654))) (node (node (lf 10035389090457605750796) (lf 918839888039215168) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362477609) (lf 9297996769550045495326) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092566125265038) (lf 1071950179198124044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484317) (lf 1062963868517138492) (lf 16980484317) (lf 16980484317))) (node (node (lf 101715094462613) (lf 7084360451406527102992) (lf 101715094462613) (lf 101715094462613)) (node (lf 1396149973036613654) (lf 7084387488397454164012) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 15101272217) (lf 127554355527716) (lf 15101272217) (lf 15101272217)) (lf 3359035)) (node (node (lf 125906229502117) (lf 8264916047727113371672) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570810909) (lf 918839882200711232) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693637) (lf 828753601907441700) (lf 7315693637) (lf 7315693637)) (lf 3473785)))) (node (node (node (node (lf 1597587) (lf 89619861569552) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 9297996766251510611992) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228341791) (lf 1004392886252634124) (lf 4228341791) (lf 4228341791)) (node (lf 15638257831) (lf 855785095276511268) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 927848736896958504) (lf 13624500363) (lf 13624500363)) (node (lf 59926403915789) (lf 1135009369000722460) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772278987) (lf 7010528434717234380808) (lf 15772278987) (lf 15772278987)) (node (lf 8389566579) (lf 855780690384879664) (lf 8389566579) (lf 8389566579))) (node (node (lf 10134659219) (lf 7084234350616960499728) (lf 10134659219) (lf 10134659219)) (node (lf 133602945179827) (lf 9297933724652820332584) (lf 133602945179827) (lf 133602945179827)) (node (lf 6510223377) (lf 96766553096206) (lf 6510223377) (lf 6510223377)) (lf 3514795)) (node (node (lf 12550627475) (lf 918813493921644560) (lf 12550627475) (lf 12550627475)) (node (lf 106115288703145) (lf 7084369478396991160372) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810525) (lf 129753781469226) (lf 1810525) (lf 1810525)) (lf 3457353))) (node (node (node (lf 13221666949) (lf 878288798956634136) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335497) (lf 774706000279355420) (lf 101716168335497) (lf 101716168335497)) (node (lf 175926223028284) (lf 15571083368) (lf 175926223028284) (lf 175926223028284)) (node (lf 128108541542568) (lf 8560054953404329705510) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 918828891648401546) (lf 819754091852234787) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1062944631225090188) (lf 756691603649003550) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323589) (lf 1071984263790657544) (lf 130306155323589) (lf 130306155323589)) (node (lf 25233883240) (lf 130854233194546) (lf 25233883240) (lf 25233883240))) (node (node (lf 12147957909) (lf 6198817656675055681552) (lf 12147957909) (lf 12147957909)) (node (lf 64324987412517) (lf 837761894499958824) (lf 64324987412517) (lf 64324987412517)) (node (lf 134154915709076) (lf 15973122068) (lf 134154915709076) (lf 134154915709076)) (lf 3490073)) (node (node (lf 10551816850382935736334) (lf 927825091356753944) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 94905178124557991190806554) (lf 1008905279020531764) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843297) (lf 134152364916786) (lf 1843297) (lf 1843297)) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 107214463729692) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8560118009301034123400) (lf 918826688060915740) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 11953940559313576148996) (lf 1004417077924724784) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104127639757) (lf 8560145025396877279270) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 711647915559436422) (lf 1008906383028650038) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3288702993) (lf 7527082316872943042590) (lf 3288702993) (lf 3288702993)) (node (lf 12322785372643846045710) (lf 6567779557548658819084) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16846250171) (lf 1062977067757174888) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282224791) (lf 8264898028930557345808) (lf 12282224791) (lf 12282224791)) (node (lf 134702591025301) (lf 6862999537914772619308) (lf 134702591025301) (lf 134702591025301)) (node (lf 1630359) (lf 1098979474081218580) (lf 1630359) (lf 1630359)) (lf 3326245)) (node (node (lf 1351717) (lf 7084306412609045069848) (lf 1351717) (lf 1351717)) (node (lf 68723839311931) (lf 1008906378532159542) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 114361960628286) (lf 1990887) (lf 1990887)) (lf 3441009))) (node (node (node (lf 92919001391241) (lf 878301993499017246) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055131661) (lf 98960878764060) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259986953) (lf 7674476113383164837896) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726417) (lf 7231979454286396899370) (lf 7315726417) (lf 7315726417))) (node (node (lf 97316511015053) (lf 1008913531800387648) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318390276241) (lf 8265006123018195828766) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750412365) (lf 1071953477733056524) (lf 53331750412365) (lf 53331750412365)) (node (lf 25636585534) (lf 130857722282044) (lf 25636585534) (lf 25636585534))) (node (node (lf 119309428007061) (lf 8264952072126085890064) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015642841255) (lf 9297996777246626889772) (lf 105015642841255) (lf 105015642841255)) (node (lf 761883) (lf 96768163708966) (lf 761883) (lf 761883)) (lf 3277117)) (node (node (lf 8412526037914533249156) (lf 7084360455804573614104) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564735) (lf 8265060184905422045248) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 6567806592340562624548) (lf 16443580645) (lf 16443580645)) (lf 3219847))))) (node (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (node (lf 100616656707719) (lf 9297969744653746339864) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592311) (lf 1008918473160097864) (lf 4362592311) (lf 4362592311)) (node (lf 15906676901) (lf 1071950180808736804) (lf 15906676901) (lf 15906676901))) (node (node (lf 756688309946753158) (lf 927848736225869854) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 33538124898317) (lf 837769590141796380) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135754527527676485877828) (lf 12349145096) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 202317388120112) (lf 8560226092389193351210) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 97316510998665) (lf 1008918479804039244) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318323159184) (lf 8265069173412979130398) (lf 97318323159184) (lf 97318323159184)) (node (lf 6510223439) (lf 936825693676208140) (lf 6510223439) (lf 6510223439)) (node (lf 2064576) (lf 1071984268622495824) (lf 2064576) (lf 2064576))) (node (node (lf 7969822186296669536392) (lf 8264961079325340647440) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651925158) (lf 9298023798844391161900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696388744587329562) (lf 114360350015526) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 3506497))) (node (node (node (lf 2483134469) (lf 878300893047848976) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 9298023787849274884120) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691405495) (lf 130856850128908) (lf 106115691405495) (lf 106115691405495)) (node (lf 15503777959) (lf 1098979475154960420) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217707533) (lf 810742501865848876) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119232770189) (lf 1135012667535654940) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 8560090965708674318344) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664576181) (lf 130853695356976) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 801725406134829203) (lf 9297843639466133225488) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 133602945163411) (lf 7527082322370501181480) (lf 133602945163411) (lf 133602945163411)) (node (lf 123159329751244) (lf 15973072910) (lf 123159329751244) (lf 123159329751244)) (lf 3375377)) (node (node (lf 10478020865789331144716) (lf 9298086833846011674640) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864792845495992472) (lf 7084387492795500675124) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6241755165) (lf 11811651632) (lf 6241755165) (lf 6241755165)) (lf 3359055))) (node (node (node (lf 4764852231) (lf 819738699561877528) (lf 4764852231) (lf 4764852231)) (node (lf 128104984289445) (lf 86866250678300) (lf 128104984289445) (lf 128104984289445)) (node (lf 12953575601) (lf 122606552842276) (lf 12953575601) (lf 12953575601)) (node (lf 16846266603) (lf 8560081975002093977638) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080514063) (lf 837768491234181172) (lf 2080514063) (lf 2080514063)) (node (lf 4228259879) (lf 6641602572536254922782) (lf 4228259879) (lf 4228259879)) (node (lf 130306960629957) (lf 93467883945996) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056315) (lf 8707718984583891894322) (lf 2056315) (lf 2056315))) (node (node (lf 2080579607) (lf 7084261372214724771856) (lf 2080579607) (lf 2080579607)) (node (lf 64324987297813) (lf 7527136365566029725736) (lf 64324987297813) (lf 64324987297813)) (node (lf 679959) (lf 9002749779680795328532) (lf 679959) (lf 679959)) (lf 3473693)) (node (node (lf 999903581552459918) (lf 6641539518842936737816) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 102816351084699) (lf 8265069185507607035956) (lf 102816351084699) (lf 102816351084699)) (node (lf 193520556769360) (lf 15570763880) (lf 193520556769360) (lf 193520556769360)) (lf 3490145))) (node (node (node (lf 40133852274697) (lf 107215269134364) (lf 40133852274697) (lf 40133852274697)) (node (lf 102815948431499) (lf 819749693805658140) (lf 102815948431499) (lf 102815948431499)) (node (lf 1026932878448541828) (lf 122608297689148) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1135037413930598604) (lf 792726996932493354) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1187857) (lf 927848738104918074) (lf 1187857) (lf 1187857)) (node (lf 4362477585) (lf 7084369466302363254814) (lf 4362477585) (lf 4362477585)) (node (lf 114912858300559) (lf 1071946880663191564) (lf 114912858300559) (lf 114912858300559)) (node (lf 14020088513050675216444) (lf 1044939574134423612) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1261021641035644936) (lf 7084324422609508073488) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1098977826827436180) (lf 8264952087519248678956) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 794713) (lf 93469494558756) (lf 794713) (lf 794713)) (lf 3162419)) (node (node (lf 88255274414891845003001860) (lf 9297915701458217795608) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 68723570860061) (lf 7527136375461634375738) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 127557308317776) (lf 1925283) (lf 1925283)) (lf 3228021)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 819747502366670982) (lf 7527091320773662916632) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 532543) (lf 1135030259721961544) (lf 532543) (lf 532543)) (node (lf 9003074085041038983332) (lf 8560081973902582349860) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10403029131) (lf 774711505823563816) (lf 10403029131) (lf 10403029131)) (node (lf 26941055082509) (lf 1008906378532012060) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485861384) (lf 127552476479496) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577896691) (lf 101166881407024) (lf 16577896691) (lf 16577896691))) (node (node (lf 792713258540826760) (lf 684626310076760080) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1466419) (lf 6715389554328785485864) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 1098955282677465100) (lf 44535388905489) (lf 44535388905489)) (lf 3162371)) (node (node (lf 2080612379) (lf 8264979093723850162192) (lf 2080612379) (lf 2080612379)) (node (lf 9076653868811560468630) (lf 1135001672419442732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 97867943788586) (lf 1810587) (lf 1810587)) (lf 3260741))) (node (node (node (lf 10000343173) (lf 878304191582781456) (lf 10000343173) (lf 10000343173)) (node (lf 10920940892388331929608) (lf 1134990677303164952) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 864796144299327646) (lf 14966669354) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7047274537) (lf 1062939679261163556) (lf 7047274537) (lf 7047274537))) (node (node (lf 112711552835723) (lf 864785697394393132) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577765) (lf 1135020364117164060) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 1062950676256882696) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980549813) (lf 8560226095687728234544) (lf 16980549813) (lf 16980549813))) (node (node (lf 29139004497941) (lf 810727101253779472) (lf 29139004497941) (lf 29139004497941)) (node (lf 8929061900174174208146) (lf 6863008542915004121128) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123159329734800) (lf 90169885884436) (lf 123159329734800) (lf 123159329734800)) (lf 3490065)) (node (node (lf 85837127663780156267462668) (lf 774702701744455704) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1531963) (lf 864790089333997620) (lf 1531963) (lf 1531963)) (node (lf 16980386013) (lf 129754184122416) (lf 16980386013) (lf 16980386013)) (lf 3359063))) (node (node (node (lf 11208302727) (lf 927848735823216664) (lf 11208302727) (lf 11208302727)) (node (lf 101716705222793) (lf 1134993975837704220) (lf 101716705222793) (lf 101716705222793)) (node (lf 565315) (lf 122607895887910) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 8560090982201348735014) (lf 16846250155) (lf 16846250155))) (node (node (lf 87420906365067) (lf 1008905283517022260) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228210703) (lf 774706002158518302) (lf 4228210703) (lf 4228210703)) (node (lf 8117504253868195217548) (lf 104463000387596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1007723) (lf 129754720993340) (lf 1007723) (lf 1007723))) (node (node (lf 10268893331) (lf 6346436645261274316816) (lf 10268893331) (lf 10268893331)) (node (lf 101716973740181) (lf 927833887450136616) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777863) (lf 8560081965106489327636) (lf 1777863) (lf 1777863)) (lf 3408159)) (node (node (lf 319523) (lf 7526983234382605828120) (lf 319523) (lf 319523)) (node (lf 1126004372998078618) (lf 837769591081353270) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106994141370981130044981282) (lf 12751192124) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260771))) (node (node (node (lf 79791760605869319544422404) (lf 756691601501478942) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1053944578930204834) (lf 918828887084204060) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15503843527) (lf 129749620514876) (lf 15503843527) (lf 15503843527)) (node (lf 9298226494919463764140) (lf 8707664936990316838954) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 26939175837705) (lf 1135014320964337722) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288703017) (lf 7084387480700872769566) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297862) (lf 765688906493804556) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139105067245805) (lf 1044942872669356092) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1261056275853262856) (lf 9297933711458680799248) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1396149973036711974) (lf 819749695013699628) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 729113) (lf 11006345252) (lf 729113) (lf 729113)) (lf 3424567)) (node (node (lf 99517145063557) (lf 7084324427007554584600) (lf 99517145063557) (lf 99517145063557)) (node (lf 68723839311901) (lf 1135009369000837178) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852597349) (lf 15973810280) (lf 7852597349) (lf 7852597349)) (lf 3408249)))) (node (node (node (node (lf 1335435) (lf 3506559) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 837753098406936600) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4228341815) (lf 122604673794056) (lf 4228341815) (lf 4228341815)) (node (lf 16040927463) (lf 801730897652367396) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 837761900606865448) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416781) (lf 918836583665713180) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893214411) (lf 8560027915313891016712) (lf 13893214411) (lf 13893214411)) (node (lf 16846315699) (lf 1062950678941237296) (lf 16846315699) (lf 16846315699))) (node (node (lf 936845489248239752) (lf 6641512492847125954576) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 92487031319405306755432466) (lf 7527046293573482151976) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510223433) (lf 8560226075896518934540) (lf 6510223433) (lf 6510223433)) (lf 3326211)) (node (node (lf 10671579283) (lf 7600923328666862616592) (lf 10671579283) (lf 10671579283)) (node (lf 106115288719529) (lf 9298086849239174463532) (lf 106115288719529) (lf 106115288719529)) (node (lf 1663131) (lf 107763548586026) (lf 1663131) (lf 1663131)) (lf 3375433))) (node (node (node (lf 11074117765) (lf 1008895936393117712) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 9298086838244058185752) (lf 128104447402149) (lf 128104447402149)) (node (lf 105565935550622) (lf 1826876) (lf 105565935550622) (lf 105565935550622)) (node (lf 7047028777) (lf 8707800041680603316260) (lf 7047028777) (lf 7047028777))) (node (node (lf 112711552835717) (lf 1008913530458210348) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907620) (lf 6715371534432717832222) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886871749) (lf 1062924286098374664) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781943) (lf 1071986465498300464) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147925139) (lf 79169669267472) (lf 12147925139) (lf 12147925139)) (node (lf 33538661834773) (lf 8264961092519480180776) (lf 33538661834773) (lf 33538661834773)) (node (lf 134155184308420) (lf 12349243412) (lf 134155184308420) (lf 134155184308420)) (lf 3408153)) (node (node (lf 1288063580369010710) (lf 864774695634042904) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 34638576115755) (lf 9298023803242437673012) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843423) (lf 104465550524466) (lf 1843423) (lf 1843423)) (lf 3359067))) (node (node (node (lf 13355835527) (lf 1134990677303123992) (lf 13355835527) (lf 13355835527)) (node (lf 8560118009301034123428) (lf 837761893560287260) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663171) (lf 122607895969840) (lf 1663171) (lf 1663171)) (node (lf 8389500973) (lf 1098979475289178150) (lf 8389500973) (lf 8389500973))) (node (node (lf 113810124972175) (lf 864791194952532022) (lf 113810124972175) (lf 113810124972175)) (node (lf 1450033) (lf 6862999530218191224862) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 15973056524) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980599019) (lf 130854635896894) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671546515) (lf 7084306408210998558736) (lf 10671546515) (lf 10671546515)) (node (lf 134702322573461) (lf 9298086847040151207976) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023647) (lf 101165002358804) (lf 2023647) (lf 2023647)) (lf 3178789)) (node (node (lf 1368227) (lf 6641584554839210524696) (lf 1368227) (lf 1368227)) (node (lf 35738222026805) (lf 7527136373262611120182) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876163) (lf 15838576700) (lf 1876163) (lf 1876163)) (lf 3244397))) (node (node (node (lf 84122371432581) (lf 810737553727979550) (lf 84122371432581) (lf 84122371432581)) (node (lf 1417261) (lf 819754091852234780) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 130856850686032) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407344877774) (lf 1062942977796046890) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10035389090457605750792) (lf 918841539252813888) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3288670225) (lf 864777994706092062) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092016033906830) (lf 792710504258076684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1139548161054703836) (lf 130855843004476) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 101715094462601) (lf 810727102596153360) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107957927) (lf 837764093523214380) (lf 101717107957927) (lf 101717107957927)) (node (lf 761939) (lf 129753378816036) (lf 761939) (lf 761939)) (lf 3391803)) (node (node (lf 6641602578041397330052) (lf 9297933715856727310360) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723570745373) (lf 927847081589669952) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564517) (lf 7674593222366639472676) (lf 7852564517) (lf 7852564517)) (lf 3506553)))) (node (node (node (node (lf 7158066364012550996100) (lf 107212047613968) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 864774696171208728) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228309023) (lf 1004396184787566604) (lf 4228309023) (lf 4228309023)) (node (lf 16577847527) (lf 936849888569327652) (lf 16577847527) (lf 16577847527))) (node (node (lf 7453250302387237781643) (lf 1008898681950502947) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59927477723149) (lf 105557948629020) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893197963) (lf 7674611221371986198536) (lf 13893197963) (lf 13893197963)) (node (lf 8389566565) (lf 882802288551755824) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403094675) (lf 684626313029550096) (lf 10403094675) (lf 10403094675)) (node (lf 102816485367955) (lf 6715425583125804515368) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709085573325) (lf 12349194254) (lf 123709085573325) (lf 123709085573325)) (lf 3547567)) (node (node (lf 12550627467) (lf 1008885487811231760) (lf 12550627467) (lf 12550627467)) (node (lf 106115288703129) (lf 819754093060210740) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321741) (lf 15973302314) (lf 6510321741) (lf 6510321741)) (lf 3375437))) (node (node (node (lf 13221798021) (lf 774708756306296856) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160359) (lf 810734797835190300) (lf 128105521160359) (lf 128105521160359)) (node (lf 1441187619047702576) (lf 15839518828) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638249640) (lf 828759099599880230) (lf 15638249640) (lf 15638249640))) (node (node (lf 918828891447050372) (lf 819754092724666420) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062946280693858444) (lf 7527028273677414498334) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724033677) (lf 78074720927756) (lf 114912724033677) (lf 114912724033677)) (node (lf 25233883224) (lf 1098979476094484530) (lf 25233883224) (lf 25233883224))) (node (node (lf 12147925125) (lf 6346391609265000529936) (lf 12147925125) (lf 12147925125)) (node (lf 64324987412501) (lf 7600896320263237877800) (lf 64324987412501) (lf 64324987412501)) (node (lf 134155184144532) (lf 6493992585651732906004) (lf 134155184144532) (lf 134155184144532)) (lf 3522841)) (node (node (lf 105014032031887) (lf 1008889885857382424) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911276715) (lf 1135006070465953844) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401323098192) (lf 1507388) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3375457))) (node (node (node (lf 1122313) (lf 107214597963804) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 927833887449874460) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 11953940561512599404548) (lf 1062972119417978928) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 139104127639725) (lf 1071961176059396134) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 927820697673220230) (lf 1008913531129298998) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 401453) (lf 7600869293167915466782) (lf 401453) (lf 401453)) (node (lf 1504246261309063182) (lf 738667308729532428) (lf 1504246261309063182) (lf 1504246261309063182)) (node (lf 1135045111048913082) (lf 130857454469224) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 12282159239) (lf 9297915697060171284496) (lf 12282159239) (lf 12282159239)) (node (lf 134702322458773) (lf 7084360466799689891884) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023575) (lf 1062930883168141332) (lf 2023575) (lf 2023575)) (lf 3162407)) (node (node (lf 29140078370853) (lf 756688305114120216) (lf 29140078370853) (lf 29140078370853)) (node (lf 33539064504365) (lf 1135007169977581622) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892547) (lf 127556100358206) (lf 1892547) (lf 1892547)) (lf 3457393))) (node (node (node (lf 6198790635083801870468) (lf 878304192522305566) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926672416811) (lf 918833285130780700) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874309) (lf 78074452492296) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726385) (lf 8560145027595900534826) (lf 7315726385) (lf 7315726385))) (node (node (lf 114908697059469) (lf 1135012670153392192) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751766673) (lf 9298023791147809767454) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465229) (lf 801717703512834060) (lf 5436465229) (lf 5436465229)) (node (lf 3129406) (lf 1071964476204941374) (lf 3129406) (lf 3129406))) (node (node (lf 119309428007049) (lf 9297969740255699828752) (lf 119309428007049) (lf 119309428007049)) (node (lf 100617327796375) (lf 864785691287486508) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007699) (lf 97867675353126) (lf 1007699) (lf 1007699)) (lf 3350935)) (node (node (lf 8412526040113556504708) (lf 810731500642664472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356244535) (lf 9298077853035035983936) (lf 35738356244535) (lf 35738356244535)) (node (lf 15638241477) (lf 828755800930730020) (lf 15638241477) (lf 15638241477)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p32089 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c6c3818ff7163a253c364902f20d3203c406903ea05f1c0c58e85a90e821ffc8348b1103260f9c0d681ab0dce0294094869b205d41a639a87ed0b7641442148fc9028627542b7905d9e3e05ac34d905ca093159c2d185c30f7e203c3b6880d08421bec36386d11622066c828842902860f3c818c30f06e10b9e5878b13081640c4588907316364124834894f05ce41d6220904d0f0141260a883ab209141ce20590678ace168c82785c29fef1c0c58e85a90d92419c588841707ce1bec406880f0ffe1ba433885251fed419e2dd8703163a1b240cd8429038e030c06b8b190842419c37d4f2d86223cb2838c13d0a7541be58a906d8ad641ae31986c2a0d316ec0cd81c30186035c58c86ff20cf20543f087ab0b56173427c80891629419621286fc8b7f159428b85bea0c73c4400f50618cf2310282fc6c91fe941760948fa0a0b704bc1fa81aaa0b318040fc50518b76414282bc5bb0856415c02581c8a0af16ec21590111f8a065c00f50558d9240ce8198f1aa0a7159428c85c0a0a310a4791504f8f7e4136407880d0dfd412e2d18feea08f1b44823504996260c141748da4a08f101480550459fde051c3e581b70eab1e2c3aa50438b5a14942e65041885a3c8a81fc4210df540f63a8837120771fcc3b750398b4615a47f7816b206f1f0c81ac7f30e7140ce7978ff4a0631b441ed8fcea05f40a458b502d8afa170a7fdc339101e1db41b84feb88d6124c79f4fcf88163fac7fd47eb9f9e20323f3c7eb0fcd404e809874ca05700d40a08015017d40a62d8853aa04f148424b84cea04b17ec3345023860a3692810c0c3035a0284087501f8f921f1a80ec1210651406e7ec87369f97063c0a38fcb036d3cd679a816a811311ac2704087810e000c0445019818e06ea80bc3190795405618c83cea027203c3df50118b7610ac807c15d038940362e1900b8f7e4026407880d0df5401e40487c90e9206aa802c199019e070a3b9c78b0ee5400e3df9001901e20327ffc31907113ff61f78fcc9ff7102c37d4ff9833616ec79183cf02ae05741964ff78caa2c5a7fac4230df53fce21281b69fe310b40ae8f229fcb06ac7f287489fdf15a42e14fed8df63fae406880f0f0210f27f4c6cb029a0c4420a83b90eee200c3a781b69fcf200c4004fe58f9220243734fe3814a195466a479990061e627f0c6c91f9a1bec7efc8011fbb200c4084f418dce170c7a088009fb705540c247538f921d4a7ecc8030e853f5e35f8fd58f8e1f243fb4fd388123c7421e8fd18e9a3f3e40787809f9b1b243734fcb83561d3440787409f93054479144a1833e12842cd46718b6e19c27e3c5b3163a0fbc5284fc5833207120f2c02b03c93f0e2b7816e9f8302447b14fbf8c4e18942b04fbd8c9a19d27c8c1d70c4e3e427ddc035017d3ee63fb8fb78f921cf27dac09101713ece2fd863c9f6317f431e4faf8bf619aa7d6c64b01220aac1394f8b8c3a3e2a7d5c6230ce9030604d859a817b02f400280c09f53192c1374fa383b63e8a7d3c6090d653e9632282bc8477187411d8f7c8efb1f643be4fa382420d5c7b44fa18b5614ea7cfc09704e13e760ed83510d260cb27cdc5fb0ec13e662ea85e30cd53e5e25d84cb0b353e560908f93806a05022fbc5dd0baa18f222ec44f08b9078e0e685f70686078a7c8c05b04293e3e32286689f1b067c0ce801e9f17015410b4f89901e1fb27c3c5e30ce91c3e38780009f0b06741e74f838c0e19a23b3c64f0b35131e26384b70b351cfe3fd87668e3f1c7c39f4f818b2a134a3eac5cf0faa1fec3e64f7f80b615823f4c7d90fd13df602a82129ef7083c108800d0bb609d27b0c1d51ec11d7e3fd875e8fa7075401f860d03f91d8630b863c8e231c443b047198b9e1c643e94f798cce191e32386490b353dde2f6801f041a17b400f86b702be0e327bac01504ce0cba7b9c6930d653dae11881d51ee207ec2e885d31ed53dc600180050426176c13847698c9609c2389c7130ed13dbe229803f0c1a119a7b6c64b0cd53dae109800d04e1135e2a9838c89a3135c2c584d09ed31a4c1974f6783aa00fc30681fa8eb31fac3ac4f658ca202741394f638c9a09c27b0c3290656001c2ea81fe8ce316ac2b885cc8cdb19b42e986709ebf1c9c7aec80f0e99038e2ff863a81c3038400680e29eb7097412a86010c753d6604b864b04e91e1636184410fe21fcc3c2471d8c6618d455e471b8fea1fdc38d871d0f3a1cf4246854902d93d5e3fa8f558fc21e72320c63315b518fe32085d10c7d3d4e2db85710ac1325e111821b192d3d462db851f092e13c27a7c091054602e27a6c64f04e13a5e74b86830d023b7274bce950cfa3a5a7a5c3d31e931b7436d85ec9e573cac0e58f478332007a7a2c5a3035217047a1c7431e83200c3e04f3f902e136c79ec71d0f593cee30b86749e731b6437b467b8c9a09d233cc67b0bb619e279bc16f1e6b1d3440787349e67065436881b91e631bec797c7530f92205a796c19307c20ee21e6c6510b35062e0c5855303010f2e1e6859907953cae0ab819703953ca62fe863a9e4f197433085ec9e3b063c78e4f258cbe198c2f64f2383360712790c31106e13c7e2b786be9e3b102478dc14d036d3c662cf851309553c5e28e85690b8d3c562cf85131e2715a42df4f11811e024c2cd4f0f82420cb2786c0350175) (ReplayFast.packedGroup 6 0x1b6480a50238c6a1e121d5c6ad0756408a858c02d0171408e0c082e120451da63b685af0b6e06042ba8fc90b9a0ff427c82e1216105c60ec876882cf05c42a181668edb1db40c04f23884242723b6c76d216e27bc2b785b721361fdc3e4873d2132050c791476da16e27bc2b783fd085a2db40a5820306ea1db44078735213142de2d785b70aea3f242e690b587fa13e4859c2e5216318d4857c68b0dfe42b680087daa15716142bd81aaa153150c1ba50a78d161f7e3f087dea14b04bc851c14b207142862b390490f8e1f243fb909b8c6a1b0a84cc16f00d62dfa70ec781088132ae2d990708f5b05442dd81c303120614067813321291e1e3b8876f0f921fcc3d6881309be1604380473983021ce484d8cab081e2b4482487c70f921e1c84c4cab8db2066c1e781db061e1ab42078181213e0eac6558b7113ea15bc0a583710eda203c3c087ed0e6a1104361822d02dd32ae2b390490f8e1f243c387f708821b0c1168223045232ac7298e1d009e085401885d103f5427e2dd8fc8a13b080c1ba509b87fa0604826878121330b842204801902a1d963f087648e731b645c28acd0ace066c84c89ef20961efc3e387c31002203c3e487f3079e1db43fb8739061e1b0c84d86ad16d9426e0a58373044a05ba84cc5bb0b46159c2e18fc910031efc407880d07fa1bfa3a2c7451001425e20e8b1a929f15bc4a75047901e2034823505b8d92416a846c13f026e007a833c5bb02ba066c0e5505b87ea1a847a0504788361bea820c6330919403e0c983e1025e06aa7f2c55d0ab60e227dcc5b30ded2c7605281a896331be42c084de9623125c2cd4b0f826a007a586c6bf068a05aa21ec3eb08792ace2d086c9201929463a6880d036e27562c286fa929f05ac7dc86be8e871d040d643878dce0b9e400880321190606528838716221d0c0c082e70e062c741f3841b1b9d0b9e1c38b110e86060417383fd08562acc79980c7019a253c58c87eb8a4619c23a2c8030fdd0e1e807818105ce109c3a186710fd61d14183844a870b0e142af83868e8b1d0c0c0857105ce1ab45598fe513aa051c8078b1d0b52063c1c88b0f161a1fcc3a2905a9fcb403c58e85a905ce1ab4559818f03021d0c0aa85750732061409486c9027a2c341fa86a11fc940863a487c91011403e0c087030e853fc636586a11fa30f8c3734b1b9e6206da3a1ca5116361d0c78e8b109f8f05547e1c57303093c762b385a30b8637b63df8b17901e203458ac6d10df12c4e2c6858f079d223e357853a8e870b9c3568ab3084a419c58d46ad8b763fc2221c3dd0879100e2028fec83032c4c35689d5030229442018ab3031e051c2b88443129e104417c859d836e3f4422044438b6e110c58985cd08221d0a201cb13030216dc52882e702ba410458883db0806253c2ce8b12880706042b884028fd72c742928b150c7e2c5c33686330caa37b2356c6ad156606042db84430aea173458984110e86253c18682f9129e2acc0638d1d1b6213ac070474389f214942918b15162e2c6423584931e7e1bfa356c1810b6e15d4173815514a22c4c8208b1107b6100c4a7859d880a1b4417c843f8df610363f5843e8807060422185b70b9a148c58a863f0c6619e46f7418194a22c4c58d90490f7e1f1c40787c90e9a1e1c0c089d508062acc0c78147081a06da201c2e70b7605748208b1107b616720c0ca5116362c4c82487c70f921e1c3e088030e861efc407874d0b460b9c44781551f862acc0c79021201e253c7e38f1d0302411c5869097035a1ab45888403037203ac21f509785ce223c1ed8b110d5b1ab418c803106c1411e1f58dbe9e3b41243e387c90f0e0b9c1ca8b0d07d63c72810ca5116262c741f78b1b1f862acc84b9048a01f063c589900f20411ab618c83650d5a0d82810d049212e0b9c0aa888f07b60fac5888b0d072a0c640c0836506c201dc356c6ad03f5403e5898fc7a0921f0440187430b4604a40d583eb027a2c327e1ca51162616ec173815520822c441ed90490f8e1f243c385bb05ce05548208b110b3b100421e44438b562944589859d05ce2c6c82487c10f8e1f0c40187c90fe61d0c3c38739201e253c84c89d5208e3f0c7e38443087a03bc1fe81ad0b12063c559500f94a22c6c58990490f861fcc39c87c70f921e1c3e088030e861efc407874d0b3a0b9c84c89d5208e3f0c02f8fc7088610f416b83fd0b122acc0c79021036916262c78589201d411e0a18147208e2aca84cc5b314a22c4c58e83ef163641241738155208e2acc84bc7c70f921e1c206843ca08f16241739041208e2c4284ac07700e2007a849c3990312061401790569e83159c2d08f40a123200c3bb508f901e1db2846c7ef0d7d422e80087eca113203c3d7854aa10f16147fa50858ae614ea841c69b0d7d420619a8d6c8f131e2c3c4507f902a1eae3f087aaa0fb3c6425785830dc606b282ec06702dd3c7617c8442961f15bc3f8873920b90b9e58782e7156629440c78f1d162641f458d8703163a41562119054a0fb294483dc18f0ace168c2e190798f7e203c3a69077883e3c6a839c0a519a941be35086be9e3b3c743a6880f0fda41ba7e9c3ef1fa541262b38ff78b46170a173ca5105ce3fdc2b88b1a9fef2c3c2b185530b463fdc8288b11205f1b4420b900c9fef2c3c8398b1285cf294458782e72092)) (q (ReplayFast.packedGroup 6 0x1ecc83550fd8926136a789c5a31e25415e18c83849ffb1da426d4fa98a6e14ec09f84669ef700f42334f75892e13c27b8c4210dfd12ce259859a9e671b248324f2b809601442784c97805e00cc29c480f82be200e02885608ffb00ec29e47fb82b2007a3f9c57321f91fc60ae90568e3715b438d47e58b763caa3f0c567205d1f6620e8f328fa30d1487f41e58bf207923e7c5a91ff91f360ec8f7a8f9307647d442218442325a3ddc0171ee91e2e0ec8f70862b074c18a431783a60c5a22dc44f08b5117e227845e83cf07340f341e1839a07823bcc78b0ef1161e3e485868f271f243c9472f8f921cba3a4c7c90e911ee63fe87e48f471f843d1472d8fc21cb23b1c7e10ec51e563f987948f671fcc3f847b190061ec23d0c8030f411dae401876a8eff203c3d94775901e1dd238bc77f0e2d1e463bf87908e671f6439947b78ff61eda236c7fb08d91c3e3fd870e8b9f1f3c2e747b78f9a173a3dac7d10b9d161e3dd85868f671edc2c347b18f72161a2a5c7b50a951e563d8854a8f271ecc2a5446d8f2611b238bc79508d9000638b8000a12f1b440ca9096840b184c0e7820486f30054197435186a21a4c0918379065944460a881c4a08716dc8214fc58b763f1280ec1db20393e2e0eb8f8a9f3f07647cf4f7d83ae3df27e0c1d91f813d660ec8f589ed3076c7b44f4d83b23d3233dc1d90cf507fe0ea81fe83fb07540fe41f983aa07e20fdc1d503f507de0ea81f6842b075c10a421783ae085a136c1d904d917362db85cc8427075c109421183ae0842107c1d7041d128e22b84a2a21f023c786446788a6119a278c5b909e111d622a847484eb076413a426f83b209ba139c1d904e509c60ec827089e716e427944ef8b7213ba27ac5b909e913de2dc84f6865f076c197433183b60cc2196c1db06590ca60ed83288657076c1954f0f83b63c3a0e4c5bb0391070e2dd81c2838b16ec0e241c78b76071a833c42d20cd3eb60ec8fac8477075c11d4f6583b23d927b5c2a11ed544360a78182839716ec0e5510b836a160c26e51098ad205bc81b8f12a20f125c2695105a1161afa881c02d00fd0e1e2d086c9070d44060a58374a1ff0d1c70d50fd830a062409a9094a00b16ec80250fb885a05741c450f985ee1a2a87bc5a903260f9c0d547c7831e41523d2c8090f921e923ccc7990f411cf67f787c70f921fdc879406b80d61cf287ac0cf01a6007a879c56f21e318e436150ed831e41da1c3c567070d1e761f386cb1e811cf62b7863921da1b0c2a487f50fee1f843e4879d0e7a122c0b38459025214e2877c425163543b62b7806b0c7243ae61d816ea1d3029466650e7861a1c1a872c49721af16b428f84cc9f9316dc7e450b98d9216a41fa86a1070d41663f786ba901b0e5409e8fc68f0b051c0db44038a2e1a2a1d5c1d520b10c3640683ab03020c3420187849f1304a429d478593da0bd431a90b8861b20341d5818121be0c342ba90d6861b203420190df101a0eac5bd85af0b6e060431a82f516ee18fc2b5878507fa104456581510b9a36b40e4810506191e9e7c487a6a1c71b5c36a85eca1c3148426650dfa142060286ec58f0b321bda3cdc7f30f35436e81b81668e971e2c3a550d7a1ae2e32201c6d107b6100a86bd0d716f543663688402a1af18e42b586d1080a435636190090fd9434e7ea86c2a1a31b4420b86fa9fbb3cb458a87779fba1dda867c5a30da2064c20e900da01a150c58d4f2d8da2105c7964cd1814a3342406c3ab16ea060440689ef217b15bc84cc6351fd5411e1728e949fd71b4436190470fd920361d58b75032606047f58acd0c6a1b4420e86fb101a203c3f68b1b0a861b0a811c5670da210748064cab8ae632aa7f5c5bb07562dd40c090230b5e18d42ba85cd09f23fac4b382f7162a203440787db0d153fae2dd85750b9a13e4368841b0a4614945bf86fb17063fac5c050239e3a2e1270ec0b3003d294605281ac8d831fcc3f886c287570eac360818108220bd4811854314a2203c70e50238302104417a90228edf1d443f9876f21391b061d581810d8227bc31a856f213230ee39e87c90fee1b0a3d7c46b09191b06360856b16fd1b060c083ab0e1622bc2d7818f0db2433c5b686c116be0e5418c86af0dee0d8c1b2803b21791b060c0870b0aea18d42d786c10d861fb43fa880f0fc21ebc3ce853708b22dfc61d8549090e3fce27c8670963b169c58e474d8fe21fcc3ee46c183020ccc1d5818f0e16433c5b68635115e16bc34d86c10fea1f843ce86ab03f21d342a481810aea2dfc31f85b70b9a35d46e38dd509f20cd42468db9043a0ddc6c4474d830218d434d86c10fda203c3a68ff2987706045bf863f1876259c18682f71b5930ee2ba85b70b9a30ec291854b08d62e0a867c63520ee1d3440787ed0d85433628b8b7e8f7b0cfc19c81aa8e2b00043de8714a197168c0c7904499571abc6554f6383b23d8a864c14702d542162d99084a18f051c862c12f02d5430e0cf849b0b354306032816ea17f04a40d550bd8c0e07ea84cc14721310e960c5818302aa0e9285dc55d0305429e7ec87288e733d5439d43ab8e720eac566818105ea18d485389c5217315bc2078784a14f1ce41d581810c6a2b3417a85af0aea16dc2e68acf09f215ac3b6c6c3214e1fd2398c78b0e611da640787a687571da41d5876ca16f) (ReplayFast.packedGroup 6 0x373a8aec6c90d424572882c6a10d92441437d52178d7e3f542e05215879e3d341e55213800a09c26bcc3351af148461a18d6aa41f36d419e8d6ea41b0aac0b8520b8afa15ec58d520985f60afa903c2690bd91dce3b98818a40b105c79052038aa60712900d08b21a10b9e1738ff0a3ff441486851fd832632fe2d483e7035931fe65f8c7f01de34728fdc51d0b893d162b38f44a3f3168c8fbc567236d47d621383191625408e81189eca3e701940b351f18c3a085a877c147031e43ba895c425225547be88f8fe70e9d47b60028080a3d7031c3ec51e9a1da1d4c40b84230dfd479e7f386e6a3cb04bc81c40018f2200028f1c03701714786175868a8e33025c00f40618e3201840005165885645927c1c64b1f05477e7a1904aa3bb1a6c8edc7b31e3d47660488270a3af45ac3df51d5a11e1cd28e9c4570b35474639880f6a033109480c51cf828e1b2479851cd85d6031c07b51cb8d9240fa61dc0670c6630ea8e4c415032a1efc7ae8f1aa2e7194413850b78ca202741384fff8aa615442138ffe883310640dc509f8ee240ec3a990879026421a7e8c19b216d2e0e3038b81806e07fa5bfc6cb1fa12db636287f71f6e05ba5afc0c9213e137a566c7c3206a1efc847814b02d605bc094805f06ca0974187820106e529ae3c8875c92cf181423348b1803e1ed60cc80d9038505a60b48b8114d61c2c33884f916fe22bc5c1852312ce029405e87b5199522be319856b092611ac5b684da82d305a45af8a6b027604d4385867109f216ac2ba85b7115e22c4821851f16fe259c5c1846b0e0e0c342b586330f6a471c56681510312017c03a848d003e1e5c24d8199200245cc2cd51c78ad611ac06491c589c22db636087a88f6b1c1c0b48b7f0c6615ac535830d07361b0c5b687b50fd947061fe81c896bf05a438585750b5614e429d869b0c1247045358b5f061a2dfc233856b0c66325c8d4818b03061d441cd814302a22db4566842321cf063c0db47b5a0021ed25afd1c102d21c2c8738a6b0b5615d429c853b0c123dbc5af50e7a3821c2c2d581690aea14e429d860914d6439c1d0818b2387325c23351c18e1616ac0b485750a761a6c29c84590ce213e428f8b7f170611ac2b58633090e3d5c35d4b8788ea15825afcb5f170e0fd469c8d6f06763dcc6da51bf8f261fda26ec4dd036946f62fe8f2923771774359477987721de440551b9893613528dbcf430b8546d634886b2a367054c04151b1811a02e28d7cdcd068635b28d6c15503111b1631a86c4a27b3f647f3913ca357160425651a98f661aea8d3d01f0b8946962af8184a347165c26951a188d643f28cfc0d5003d46768bf86f6a33701f40c547d58faa196a8ccc07d0311465e27080ed0d1546561928698a327157c0c4518d82a2062226ec54909b9451620a81951e35427e2c181b496eb40048b049ef8c8a19aa3dac16921a21bfc5ba83fd0846427c5664547809e095a0b4c54712ce05a428d8b7e82d31c2c4f7854712ce29ac383918d0b5e15c43da8b7f00ce18cc8a281690e763edc7aa87f7091e1aec8c8c4590d3614da8a2c9ef0a8e259c033918d0c6630ec5b68549028e123456687970d5a40048a244ab814a12aa8c7c5950ded46362b789eea3171eac40a86fea31303243ec51878072119a8c2c4731ea5460e34b8f0ea2c7458c40a518189b641fc37c5151992e097a885c46b0192442c3cd848c891315b434d853f08b24544244517f8b2a13528bec033010145ee25687a30e8d45e60409177801e05028bad0e30b3545ce36386f88957169c7ec87a10352160c2555171806a02e218ec6b5063a1a628b7c4db22db160437c516b9eba45a68009087a10e41da8b3c56f217145960cd831920ce1b761e783cb0dba3e7a8b1c7ab09bd458636486f8a2bf0f242cd4f31818e109479881baa2bb3fd48458f1e987730ec5c2515b8336072a8acc02f0101455e00a8140a2ab00b42675153812e3d8a885c7510f52442a8a8c54902dd453e2a48488a29b1b4437e514b8d363e225c2c14b02dd1fee30186688a8f151c5c28b810a1a2dfa0afc15f0ff52e165c2854713de410c2a78b7f0a062e0c7a880c301ae2b340a384250dfe205c3a981baa293109486550cd828e063c0da4b85970a43342a351338b46170c0c787bf1eba06d2789c20104b11e662708587a0fe1bf22a3cf13226614945c08b7f0a462e0c4f7856d0c6645243cc849302d6151c0a5814716da2b343568b7514d6169c0c986c30da2161c3fb514988d6124c7fe87349e7b136c342888f9e7a1f8a3cccb7f0a462e0c23585251702124c3cc81290b5e29ac097888f16bd1e660948b7f0c6615b45c08b870b4a19542e585c90a72116424387990951451e08f81c2a28b2c545ba504188d641028a1c157003d450636486faa27f070c0cd8430a27b42ac373513b8caa1a2289cc6331bcd44de3048466a26b125c27751338ce23c4e4f78b851e2629aa898c157024d44be3578536a25b14fc7b783688f6b04a4097853b0d5e2d7a38ac7150f69223e2b8888ea2571e14894c753102e1bfa893c47d211144962ff84669e273c4c3e1856f21fe2dfa891c7b3224315bc361511f8b521b2c1f386e6a23b024405f50ef8d9243ba88dc69b0a7d444e889816ea23300fc30681fea22740d488951179faa171a88ac6330d89444e3e185c6a1ff))) (q (q (ReplayFast.packedGroup 6 0x11f601d853e88db00ec01f853888a3434c2e041cf8bb200242f581410d6614ea022c5f3008e15a40db839d072e011456a8a7720961efc3e190010f661afc34d81cf0aa6050c81c81290a7616cc8b08ba4839f4144036cb15173501160a585f3008e15a40db839d0432073c0228b85206a1f0c825806c839f052c2b48793207240d4036c1cf147d01160a580e70ad2011451f81cf0f661b0c022856900da15dc2e187bf200240fa0e7c8130f8643442e18a790b421e1c542406d829615a43ca847d14f90116010814b0ad2168c937904b02561efc3e087c3211e40043d981cf0d8617bc81f879508a21844022847d00da1c84391846d0e1e1ee40c884950f62458436686a2a07f15fc81f506b829a159c211920b1f13475c2e141b78be6011c1ce8397036e074c5cf43738f6640d47c441d38ace145c88b906a839f073c0e98372a2d31f7c3445069a0d2195c32a8b62a0d32f1432c8b68836f112422285f3008e107c0a685671b5241a40db857d0b8645a43df50698ace1d447ae87b30f7e1b0c34185c6918b0fdc0d6473983b607641e588c4891f15bc319806702de1ce424747938ade05aa2f9c397073a0e8c38190690ce217cc2918793140e2efc61d897e8f2719c41ce83a30e060e5c83485f30a3e148c8e5879314022ee461dc56f1875472e3648977248641b23c9c6550b4a1b24338839d074616ac2b887030f260e5c83485f30a3e13e48e587ef0f423f9c372869b0a6e14ec22c8f6f007a12bc23380a1014e18149048a64a39741b453e45f38ce213e48e585f29f1315bc7c48f1e91a3169446851cba0da1fb43b4900123962f248e2c46b22dd46462c084da8be715c42d58bbf13fe052c2b79161248e204c34d90350be51e4e381839d072e1e4c834cba522c2204c3d9906d173d2eee3d9906c8f2715c43818671073a1e4c5dd897f2086148c5df8bc517921e9e8d087a720d92eee1ce85710f262eec834906d16ea1fb28a5c51f12f541a64bb904317712eee32a839d0b5615c433887930b520e8c36488d11776148c48b8977029615bc31986c30fde1fdc7f38fb70dca3e268a5816a97771b241ce83a3140615bc5dd863318731b0c83487ec91a31b2432a85710b5619c427c849322c220443d08fe70952464437244798ae216ac12986931e1e11e236ec6dd038d1e4e224844505d610846d4475d8c061aca38bc5710b5608f629b823d0a7517ce7c4816a88f31acc304853884a714ec29b8121047b00f40a041e78b1a163c1e84047888a0e74023897d074628141cb8ba3029615bc0f38c39177a019c5c28c8b0e6a093c11e8253211236a46c28ddf08d60b2423c8bc71bc6348c2758ddc88f73efc10b40f3814a143c079423f893e007a0f3c39d072e10845d14047872e0e745d188d3119e4a0c2228047083e43d45704047888a11ec9418301073a0e8c50283971746052c2b788d111a6233c10c90f51b5230e457091c506ea36143b88233047e08f43a987931ae2377c64581bb008e008c2f981e70c2211f406687170eb947161648de31a4613ac8e2447b888a4a0c1cb839d1746234c46790f515c2107c1ce83a3140a0e5c5d1856f150630e46ee814b031e3c6c3a890350f2a05bc23d8bbca50701e4180839d074628141cb8ba3250602c40599286a5130b246c5528796ce2f0c5de86330cb20b7c6d78dad0bf64a1633585db0c754a0e0a5856f021e030c9418ae1083e06ec5de90ff0ea14a0e08780c3022e15bc06b91c5978e13e45de863308d64712940c035007214e293fc56f20d53cfe23584931e7e1c0287ad26721e9460e1e89183079543d687a8f47a4ce07240e3815b1e8d49f603c8073003d487601b921ca4f7023406f52238a32488a93cc5d5065549de10b8258a4eb1b448054da39b46369c1da8d8ca4e7165426652718336071a937cf1f1faa412a91dc47101aa13c23c3c6d9033610a40e383cf0186035c187878715013c4e1ba862b1e2534d669a923b06760cdc6b74d359a6a36d41a08d6a8f0f1084283878706e149b62bd86f8a40b43443b99204a4d71a842d092699fae170a586c5c30f861ecc81a8b0ca4cf065c0ab81c4a4cb0ce41b85131832e44c27f4c19507c63fa2931c429038d49860ab9050a4bf051c8f2525d8cca135292dc49309bd48f634d894ea47348e491e9144a4b31b641e75257833a0cb27fdcffb0e69495634b832ca287056c8a151a18a1a4682929c46b09b549460a58147148146fe8df86c28f2f1e5c246524f85d636b2926c18f0f09492e32a86e8a493195436586e8a48f1b24922c6bf24871fb4920d0010df148e60a69238a47f128c2cd523d8ea61dc291dcd39066a34ba7a0c6a10d960f8c7a05239882a3c8279ac14d1e6a3c6a91bc0e50a46037291ac2b51eb33d6415f42e78d420b9a917d22f246e48d4733829919d148de13c828f051a33ba91ac281050633da917d22f1c16336c1438dfaa45f48bc66c82931c0148ce13c8291051a39da918c281050a3a92917c27d04f6337a0b0c11d02c148b601d922b8c1607fa914c421084a106c57252278c6642ba912c1471e6a1e12911c0672211488684586c2a4034804361521fa076204c86852118dfe400c2e0520f8c3618642b04d79a41e35e2805d00b0b81483e90783392421487630382b303fd486e2dd84389b7b052c0b54d799bb635e46de5219888a) (ReplayFast.packedGroup 6 0x432a900d04b208b400c868500d831e4032284c5b90b6e41142848b950a0a2e32284c5090a322e2a822c5b90b6e25b44b5850112d13ece2e290130371317e2bd85852089312e2b7920098874bec621828d0536317a621cc43052a312a618cc4918ce0a3462d4c1b986230dc1498c1a989b017c07c4c3f800600140724c27984e0a646264c2584da09bc00292f8983b3ecc6118c1d05363092616cc37187e0a6c616530184e20f4a906c09124194bfe6188c37051a30b2181c10706050b6e16d8180a5fb002405f52fb98e231641488c46a3bf00dc8ef52f98ba607ea617cc2f18594bde048826c985f30c413c8c2ea5eb1804979c03703f54bc630e8210a5df1a3418b52eba5d63084611828d18394bae9758c430526311a976c00d04e14bae147829918b14ba60ca8784a5c709049714fb39f660a7414c8c70a5cf0c6421b52e58bb619aa7d9cc47053e312a62bc61d1f65313e20e8bcc988b315c627821b18894b8e30e804f042943ae0a390eaa5b3106c96c52e18c46084296fc055041d4b6620785bb084a2bba80ac5930b224052632c02f010530566328c4518ae086410d8227189e4b6460a52dd809e084a96dc04f041d4b66027861d04254b5e1ce844aa5ab10942108ab688171044205840515c94b4e2dd8436a5a3084c00985eca59f08e4966c04f0c46084a830c5b920c14b2e2db870aa593039c07052c7812e19ea962c18f0b4606a2961c5670b8d4b06371895ea57f16e433c52bd8c463df2013c02703c131966328c5704523112823c635208d4aee20d8425159505860b98160a573192c1528f9ea56f3dbc233803304bd354695b8d510682385295bc337066a350a95ac57520854ace2ba8184a5631a4c19644ab805a03ec2554c058a223012957c4ff0a06301a602c5070a2e3012956c4ef09ee040c29752ab809a05cc67f51758b6a45d2954c5650a021702953c11f012a007a952c5650b8d4a8e0ae842b03914a862b586332351136e40a88170f56407c26d85410b81462e8c591a0a53f15cc03b813b03054a762b2851720154a6e67b8e0b053a3a9294cc26f04ea024415f52978066449276dcedb1d2619fc76c52958c96181c154866aa52718d43198b509be337c46d8867f1bdd4a461538037017d4a3e10184211ca545a62bd92449cdb237c4528635040639526fec5670b8e45a43e24c998012005c05c4c958c6a296a649c6331649210e4218229044608b46494843908608ac10f8c989087210c64a4db99b7238b4684828f1d4536e66dc8cf9051a338a6dcc2990526383a6c4cc8f1b1208746ba4d7f8c6a060267fc02f010933ae6b58d7f043e36e266eccdd19fe39b414c8cea99ff0a041418cfe99bb37f470b828719b94a369468e2b0506341a946c28705023382678ce7519e20a64701528b86d2048419850ffa51643fc677828519bd43fe14590fea517342c71782831ced4a1e943828705323812943ccf305023392941c5670a22485a905c019001602fa901c6331209477e30381faa3af1cc43e551cb8c6a2c7a8a7c0a501f1445e30581f8a213331c1408cc2a1ff0a74700507d806e07da81fc00107513c6678891709be73f640d34cbf9e8606b25d0c64d04dd25de03d8075003d210e1128df29083159c31a90d30b851ee68ef900e8f43080c6c04787848a07da391c2ef03be35a2387cf11250202e236ec60703f106c62d380a9035d069e0d3857d036117ce30c86b88aef1a8450e41b78a3a1444490404783361b72000c4450be6011c1ce83a30002159c0db89c7072e27e442188410e0a15dc4fd92010c6627fa2bbc5b324ce066c36c83cf07a241440e38f9d012e154c0ad853b0a6e00f400f44af8ace170a000c0010be6011c1ce8397095e29dc3088a7c895f00042bb41918b3e1702079c6eb0b3501162cf85110b8100062f9804720961f0c022839d000215a487f897681b3036c06c801e800317cc023856920961f0c81a8001029605bc033903902521f047ec81b7073a49bc34d870f01e612bc29e855303211c3e2b4904b0f8640d40a5816f00ce2b6a257c5f3008e0004937869b029640e4094856920961f0c81a816f073a12bc2a990290e1e028c0d280a501de2d8c17d8da68e1f17cc023800124de1a6c0a59039025212bc2a9853b0b1e40a41ce856920961f0c81a816f00ce03cc3e087a11fb201142228449038e1c8c66480f10d3640a45df870f17711c8e01c84aa895f0e742f98047000215a482587c3206a052c0b7806701e61f047ec81908957023405d4191a0a22efc5d4819307ce32fc07781498892369a079c14b20961f0c2d185b306e6154c82887e1175100062f9804720961f0c3d987c10f423f642d18569036e0e741cb88bd117e2b5428e819117420294000812901e6116478c84af0b06194c52886bf0d361b8c5d284450b661bdc29d8599240503ce2d1904b0f821f0c45e88bf03222e8400081290f961cc43d981490b1e2e7c03380f32212030c0a181c2800302947ec80010955064682587c3206a1e6c3d985a30b6206440a4812902ce019c5cf41918ad211645cf8067229e44220a4c569028b420c29f4001a06a1e4c0d4912302ce05140a481910be2018c03380008e43024405d470f814a168c34d853d08b241f2308c5690a32019c2e39037170915de1ce8045125d0006000845c892b171c497851914f9)) (q (ReplayFast.packedGroup 6 0x485aa13c3eb1539223e345888f09c150963198dd4a70f14949c354238a861afa7d3c5391f4e14eaa10d1bb270a19daa0fc43b0e0d50761a18d74a2f702948bd8a50a83718d43198b44a83318d459e54178f66421a4eac0c7084a2752a0acc97030d504e0aa839b030d504634d86531e710b4e40082d2a8173dbca058466a81f18d435e540d8ca2128a243c79b090d3e862b88fa08a1f143c07c540b8c0a0adaa04c72701e9210e2128842a80f04a498154058ae24a0477054038fda41b2a00c633175d4ffe315825a9ebf3d7c07a45458a8a1ec29fec45927f71a6c98c53a78bf618ea9a3c39303d20bf49d352e787a64b9c1e8503d8d56198c37b4f359eba40049a34f1b828e3cd478d833720794fe6319850d0d15496e27f80cd24b54fde13082b48e9b1af43a686848eff124c3b4877f21fb151487e53f58c6611ac32c8f3ca7e717642f586b2a7e3045c275810ea7df00dc8ed51bb8ba246ea9f6ced30682389a6a8cd511c363ae419d8d5696ff1de45bf53eb8bae17a435953e99f7e08529c6c5d127194d0e2ef85e90d724d0a9f3c5d70bbe18ea9f2d20f0c753e2e12a8f8b04bd4f8e2ef8212a507177c22a85e508ae4a0a9f0c5d90bc218f29efc5d90bc2075c0ea863b04ad4f7602580dca7b70e341c286b5065d4f6631a93d78da2107486a53d586b24f4e01d81fca13f427c2118370a1d7019487553d180764d2a9e7c1e906d14a2e9458362a79b023406e4eab8c6a109475553cb8c6a371a9e4c121065d4f1e9a78a04a78b1adc35a8f24a7874ef437e53c18c6a3aae1728eaaa77f17642f3866aa77b18d4910539d8c664e729ddd22d27733dbc98c53b7828e3cc29dac68f0d66174435c53b3841e084402c8fbe9dcb44948de93189dc315c47d0913726053a6e7728e9b0cfe3b829d8c7ed275f40047b853ad813a09d29d5c6d1275315bc92253a780e6081c12a53a5883a108c5e853a38aa2154c1c553a184be095430e8f28a73f111c6e0539d85d642ba845d08b20d94e6e0f49208992718d4649539982420d3c196539782420f3a9cac4e70b354e4e30381fca723192c333538f8bf618ec9c6c5db0ccd4e2e2a8855307114e260a3894ea70f148c25153858ba6178c3595379a6f21d729c1c04b00fd388e30582ad25e532be76e8e23045632ba9c0d381056d4d7612b935d04bd4e062e99298a6ff15342cd537d8d264d829bdc6030c0a14fa9bcc5d50bc6199a27ec2eb1b49136e24984fd09b61bfa9a5c60703fd467e211934a81a303448cf5357884a4d5a9bbc26707a14dd62129104a3b7182c0fe4615a3b620122e7c37106ea0c5c30a85cea10f1d4484353738f6640ec78f83710d360c3c1b253718b2e13c2818d03b20614dbe21c844a8a8f151c12f4bcf979e019c4c0536d8836402a26bc55109ad4dae75e81e90a8f151c0405369883a4532934c56724d14d9e364900aa6cb00b4225838d020e08e49b1c04f01054d8630586b2a6bf14bc279535d809e085a9adc00104b94d6613183baa6af317c37d53558b3e3fba81bd0371fdd4d4e34d86f6a6a3325c0c147458e8a1af286cc3d721b14d3e0a39096a69b18cc31a8958a0eb0ba4207907485eb000c00280dc85b70bd416d534b829605ac79a87350b0a40047fa51ab8dd215ec8d553498d6e11bc7a953478dfa16143c249d59eba40044ea81b8a1d715bc8754ec79b8236fc1d98d909d87124c235933a9d0338449188e6a9cdf39bc7408ec7076a3ba2737cec31cee0ec47374ec3876e0ecc761534584e6174c0ff534388aa15829a0c0ab0162007a886c573026a44328d2c31f024f053c09350bb8aa246927fec15300b932562a790ba8edb204484883b88e2718cc64a45418eda1a2c2a08ffd0fb5173e38985cea67f1bfc83f925aa67b055403e839b03110cc61b483610d260cc299dc6d123014ce632a86330a1a124c2358f3ca66f153c2e65335a00242242bf86fca667148c2e6854f0aa613c42cb81c293bf18d431989dea5a3075c9684edb8b463e2274bce971db549262d2924894a3169c52850c582964312998c56f21811b162b786c4a613192c9844ebd873a3af2957c507255d4cbe0ab81c2a46309e49184b858ade2e120b0c04d02c14a4604892908f0f00c43c34fff812e09b27e8c3911ffd07962168fd0839b07340f2532d82a24142981c571260548b61af922ca6271b4420286fca60f0e640aa92b2a323464437e44f5877242444089312847f13d42798471047d494e18c81f103de4c1a280c50124a54cae0cd85bb0db216d42cd53298336070a993c1510312401484a5325a4821efa991c4f70a4d4c8613883d0a63f3b9476783431c454c762ef85d70c794c6e4088fe71f99435e229845721ad4c662b885ab0a6d4a3622b85e508aa177c291928ca62f114c2f485d70ae614e429b813d0d654c5636f859a82e705cc2b0528d8cea13ba941c67509ed383e12281fa9bf3167c9414c9b8a2e210e16f90ae8443210c70782211bf2089c64d4cf1a51a33c2989c41d0df54c460ee90ff05364a1a1e1c3c30b354c3e94c82b6a61b1b642cd4e0f90863294707821d1c8d4c2e12392f4a6130a943354ebd83d20bec12f4e259d7a389419a8ed0a60f0e1410382091f1a3d241e7530583d20d8a24fc0d1093e13c289dc51522754c0e2d58538a5f716e42db85bb15a203345ca52f9882a) (q (ReplayFast.packedGroup 6 0x390a2dfc5670c6616fc7ea86baaa0b06240c2804b005e4a9aa21c1d5288607f2a81c0310c0207f2a80c67508363c0a9a8c57302764d42a7fc35f27a54e4e91a803b272607f415d85d329fb025c13a54fb81de3222a7cd08d1f41534e0258081000a037a94dd29b29a541c62a1854909193cfe2b990709da7109c769831907960e141b083630412081c84686b10d5209ac2f64ed3884e3cfa75fc64f04e5389e75f8ed3066a389aa7bc2030622392258cc76920022c62a7ac7410ffe43dc88f9473825251caa79c20305a953c61ad91daa9df382471082231be94a6ea77929b051a0a3c685529ba9de33ec14c929aa9df0a6c14e829119ed534ea7794d319b60a7c94d54d3852a534aa77ce1119ca0a4c71754ed9b4a08a46e354eb9f7e2e1aa74c64f04dd13763b48f5d09b94fe62cf85130b89103698983db08194cce08f8140a27f103c37f503f82a244fca7345878a324fe2271d03f074d06ee06b93330b16163c278855d038506e60dd81b90a92160c2c2858709c5539e0a881c888b7120c22d54e58bba085a6aed1a71ee1350e6ab8d5d0686350a221c3ff08851eb63d68197264d538e3258f9ea027451480994388fc3168c3f054b78312112c0278239042541ce05e9072a75b1da47ae8b5ea65f0674a5b51958d6a4652929c197265d194632893aca38f14148e346c18ad61b02736d31d1cd945a62b39168a32f142c8cb4f3f83aa494a247c51b091d073e00d81ce89f713ec79f54e18ad646a27fcd46d1ff1537e4ea87bea9bb40049b454db884a413aa6cc6231f79535e04b93fca54b146495254d585764e4c15a54d3852e337a639c7bf0b89309e6138c72a9a348b49e886f6a87f48aca1f81fea99f115c22984d4a99b1b2437447858e6a40d47ae87c30f09532e23784f0a38b145c8e254c9884a40b2a63d01f0ea61e167f7857d0f09317e2b4814708463e2462f857d1635531632b86e8a34f469c40b502d98be051c2b38f352059530e30381e90cd5530630f86b8a97f0b8c07b409f8936027aa5ec51d0b8d31360508c4ca97718cc34254b989aa134424b852ca82701d4a0954b78646049aa5accab133552ce24b84f2a963199437b4b0d89a2134c29a918e870f159c2d086a1161a0e1a588c5b9162152be2318538a95b03344d351138a32019c88954ab892e248aa54c087294f18fc110548ba0d62462a3bc49904e12d7e0648b5ea89307ac15f4b5f96be15242704419832a10629fcc06701ed137606484dc8833031c20c5079a0f21702962d48b102146de2d191b7258947162838bf68f2b0e84a2445418f2a15048c8d2b50e1522be0a990628a8351f483a8541238a22bc5fe8bd70ce213e4291842317762fec3d4881308d64642457d1c50a8241d49fc867109f2148c83687ed200222bc7b88bd8a7f351f48e2854120ea2a945ed818f17761d443ee856b0c661b0c3f6908f029a107c0de837505924fe28e2c54120ea1c2c3388bf517aa13e4291842328ee2fda2a0d07528fa1504a538bfd0ce213e42918bbb17f61ea440991c4a94f1e542b98541267a41d4385867109f2148c31988af1692109417290aea94b11bc2b045418f2a15cc99e90750e1619c45fa84f90a462fdc2498b450c6a0b942a044db8b3e136aa51c5c11faa503aa50cbb307c22fa2a4fc639293b1b4486a51938aa2464aa4dc3e502d11e569aa8794a933199405a945ca6a7002400d81408f2b41d4383870b0b5e1e545108a1f26a61fac51153538ad618cc286849308d6468479e91810f52194c36387b326a61aea3cac795292f063c895549586e6421aa49cf11017d52467ec900e8f2b1e549aad4470e151e5683a89b70ade051c5509355153e15fc3f58aa28aff14348d0849308d61ea48c0857f0f294d569aa89b6a91f3dbc29f548d8a2e14445fa548ba1220eea9aacaa526aa1efc8009356a9130a146c95487a76241b2a42d341021d520e28b85c6a903153c27850c9a0d626ca81bd225219215f481b44038c66100aa3fc539226e14eaa3ec5bd0e1550f62da80b50cca50f2a3dc03b03ed51e679386f6a8ef033499f51a5a002104437f50098fda15ec8044fed826646921f5c3eb087a3fb43c18fd9215551d63578fa0a8e71a6c7d05471831e04bc912546f8d4a4652a36c1db03b20f2aa35c6af1f71427684e90f0a8d3159c83c942aa8cf48ec7c65465884a06e284ec7ed211e4272a31c0a1035d5186886801ea13b053420f909ca8bf181430185368edf053420f876f20ed51760f482fd057d1e869d987a0a8b740843744f758a423dd2a2cc7f7203e50e279bc7d309a906d60a38f370369515e0ef8e1aa3cf417c8f38810a8ab1aa418e54538602112aa28c2ff089543c62b590f0a89f18cc4dc544d828e053450951a5833a4692a25c25f04aa054c8f8544980f6167609c818a881310240a6859c9e53483c79454478a4a19c27afcf5f037151160389341022513d60ca84f4a887175c00f54418a3203e2a1fc4610a7d50f624b852109a53f6e1ca8fdaa877028c0d653fd80aa03728d5d281017512a625493fd0dc91d1e32a85a9014a14540d687470e961e8c40591aaa05b1efc8168b1aa873159ca1554378c721af2a1ac63f1dcd2d3631a863316994cde2d6851f266e44d2a19c573267950c628f85cca85f15d42e6542d88c24c62a15c5a10b8550a62d092178ace) (ReplayFast.packedGroup 6 0xc0e2ff918680530c540148dc3062a34bc13f8da504ee0a2c1ff8dc50606332a1ffc2771ece091c33e8dc68607042c1814315805234bc13f82892912194c13b957b1ba2369c1218f66860712fc05e41d1828204c62b98536805334bc13f82892912194cabd8da7005204661218dbe8053194ca44957b198e00dc697828904fe369c32181d104ee07dc97a8e23066637546ed8d9b1a7236fc1a68db50d1a04646df80290bea113c13b84490606365c3c6878f0e7e1edc39987e90f220c5431781310d460ffc5a2430389060c0c6444d9b851209dc01b81f706b236fa6cbc02908b934bea448d672afa55cca448d670ca609dc6978d9b25ea331a697cd2f190652246b382771ece365c24180252afa194c6638f671b2e17d401b8e2303ee3684199845d0f1e1fa46c986e30d461a346c8834d1b1d34be697957d9b1a0a546c94d2fa912359c13b80310ca6091466381071a5d55c600680b89a5f34bc05c52ef82160c223c8c11925dd1c966b682851b2101be3c8872500dd331eab88ccd198e0a2466a557b9ace35dc1448d6eaaf355e4a44c29b291155e66ce82811bad093e12781790759383e0188e0eaaef00cc4b349219242359c14c8d9292430a1c1418d6e814f248405380a9121d248649080a3137555d66cd82871ba955ce1218d90aae355c46ce82871bad55c614f828b1b2555a683895692ada0a4cab7c27d1b2555b6666827b198d55ae13b866caad341c46c68cc9050e369a838c277017941961458d8ca0bb41c482e48b182a21e541d08189030a14a403a8133116132fe7b3853c94d7052c1b945c58b46064c1f280a3197e17120e6d4651e5e4192031ca6b03990186031806088fb00fc23e5567a28615828e6c9d50e4e4732aa8c30100fa043a270c46b0a0a1382805c5670b0215e480546d58d363ce218ec6d506390b7616e9550a5534aa43df8769200245b68b68500aacb37b425755638822432a827d04f20951e963d286e8a2bf0f1c8af55618d4a1b6478783ceaabf00b4040955d801a02eaa59c5ab285a52cc5888f510c423d22aadc59903851226244812902cd55662d9859aaaaf10ec38555558b9a16bc38352898aea0e7c09e92890315061e03d8186a8cb031ca32555387960f440ce92b0a6b31b4458a841b102242449ac48c581462312aa8c0a301f151060339440aa9f106c882519d8b6a19948ce44eb89d619e2a7fc41b084a2ae27b9c60b07960d547b94e8582a254a264fc60b29fd1e0e0ed81d707091e0652b8425084228ec3568a5488b717c422d44439d0a120c64f43ff8b521b2c0c983ff08861e043c187751fb20eec14581aca1b7436c2e14f6b8632109c82b83cb06c63dac22550f98c6a43e2204c18f0811553604780baaa9705541c68189030a31960278c64aa9305440e1488f8196223aaa3c09901bd551666480e91909550e9d982209007054c40153ed851637ea9cac05108e922be0a788aea46306fc9ca50eb8a3618cc7574efd8c6a43aa733c575267938be77b8efb0cfa3bf2700ce01246648c47334e019c1638bc13f8e00a64f035c951514782a206249938101228d38560cc81c29a8702f42da8f108fa3350c3e893ec86870d0c70a55418672389aa9fce1b067a3ae21d5c247075554f60908f0f084e0cba9bbc01f1f1a4dda5c3c07102ee2e1a9d6c50b275954ee2da86651e7154e60a89328a86316b4a1854c58b520fdca62553787121adca5b55358e3e1fe484d4fdf9fbe4922a99c5512a0918f630b863d0ce954c61cc95288edb1b4420b83110eda43429acc19307ca4d62a97c6cb07ce064c1dc53afa75e1efa559c567156554b61f786c91f9d52ce28f94b285d30ba4913552b8dc2507aa94c5752a4b5494a7350aba1561be2a93c05b04255496a8281c48ef31b2c3bc86e696ff1b2c18883e316fd40262b386330b7e402435d549b992e51fa944c5ab192e3b82943c0af016e007a719cdbf1c66369413d829505264a1a719ce331ada0a6c1408299250f37246c8920d199538ce9438ccb050e0a7c6c88dc92572347c719939ea50f00dc94381fb04620c046c091b11e9e347c1668d90a50f174c3038dc905120a7c6c891d919953b161ed949a9c670b3c1688d911ed6360270cc5d10ba619d26cad37b0a7e13248c34d619b7e34dc1a28dcc9aab09dc3354d538c3a3ec231ec5d30c790ec66998dcf07620edc6c94d4784ee0c12699c3b1076a365210acf91042a01642b04d319b624a246934d2f801a00140414cc5998a34cc697821b1a6133166628d6f034a330a662cd41034a332410d8cc49a83369c10d8d828677350419d8d5306860cd46aa4d419a82351c719833f1c2d351e19b83451c3135066a08d450672351a6a9c33b1aa60cf46b0433b868e0d0419d8ec480ff0034002807ea1ff43fc943829f0512336218ac68d062941762b6905caa47108c8c5552182a206249938103032e070aa8fc42b02ba44441cc81972a0a4f6c2a88f7d07121774197540981924eb4a0441bb8a4606eaa8ec15301a6070a8d9c1852366062a304c609230d546e1ab8f0eaa2f0014a8b533f89fe4cfaa8cc11f0341545e04b94d4aa2b413c0c85513958a195455f55118c6a1142a87c5bd0e09543615b86f71e721b5c13a550b8f66426aa14c6a1285111462b384509f67063c7d95509a7f2541e8eb80f4a9db53b46b64fd585ca))))) (q (q (q (ReplayFast.packedGroup 6 0x10a43db89ed114f052c791903b107f204c7b847b78302080c1fe90d10c5f204c81d90a92a150f561618181107e052c10183d507fa10a41ba921f11550f560c081d903ae076ca36862f11550b0e1ea86e105860e7c31f8d7f03020dac1018e5502a24b6c5cc818885874cb40c0836b04060b0c009801d115a22a49f3820f065218d41888e4e8587060499681510406401413688a718320b0a317c7b70c5d30ae2838450858718fc6bf8e3d088a112472e82c31c8d3066453836b03ae111439248a787aa1b844538b998aea1c12453c1510c7e0f54370932d03020dac0c4818500ee4b6c80e81f7173217642f588a70d66080c7244b9982a206148a394ec87ab4cb411d837315a60604655842107aa2e5e2b38b93a762426a5c7c25523e2097a5bec01f0bbe2dce10b8f5a96d30c0496b43d596f60f545b34ad3847641d40b48ad316c3108453386ad083629a2569cad314d21b640cd842924e20f4406180d7019e45cc538933f265629ba569cb1510261ecc8368a6c8883105c22090d089b7108426d4a758c6643523bbc5150eed27de3f6896fa00244fa45dc5490f2522e6235850322dd22d603386330a3641b43fa87f71eaa3edc82e431d8d4e0c7227ac6d109e91e5e3198dee8aff3cbca3242e98a360ba21b9d07504761c0c0b442e9881e0ba2170c41b1bc508ee83a816905c22dcc45a8b6907221e5c4fb8373173215fc5be934f15a610ac0ae81c905b6112c31988b90aa20e3411d841b1bbd22e683a816906e62e643cb89f70afe2df49a78ad305c22dcc45a8b6908560e4422582d70b1205740e480c305b6173427c810512de019c07b8b170e4d22d63cb89f706e62e642bf8b7d269e2b4c83a816905c22dcc215858905b629d41f08dbf072e15c403581808aff0b845b986ad15a610943cb89f70afe2da41708b730d5a2b4c2b78f350e6a431c53a457f85c22dcc83a81690d5a2b4c21383910632415c1e594d9084a378a1b9c79706e616f4697437385c22dcc1b986ad16f9152e00281fe86e729d43cb89f71bda412a170c79706e60b84697437385c22b4c16d916b28050b863cb89f705c22e640a585710b560dcc3d482db116a30ec4b742e18f2e27dc1708b6902962d82220c7731e410b8653a90890f2e27dc45d88b905c243d41fe857f209e2e62170ca75211204fc1708b990a9616aca239405185630640d28c3485c31e5c4fb8b8f02d229d40a5856920961efc3e187cb211e1ecc81a878902de017c203844105ae0b840c0912103de3c4a5c7ca750f2e27dc2bf8b9920962e3c3df457fa1121e5c4fb814b03760b6ca238b970ad615fc5c94b8f8f2e27dc2d1904b0f861ecc81a8b8f0f2e27dc2b483330e7a449c0c080011865449e0a59121224e2e122a5d08903760b6c5cb846b0a9542263cb89f722f22e644b78611171d152e3cb89f70ade052c2a590890e3e1fb43c994731e3d45e63cb89f712de30ec16d4f2182963c823cbc7970e091c0638093f8a10304f429e4fcf873246b23cbcfcf0e0e25bc2ba88bb11720b6c840856b16d20e7c319851b22f22e4c2d685cd0a3e2e5c23591c715a60544a94818907fa017c8268796a2f342045b484a5251142067e7857514ea42045cb91810b9a16b48bc518194ea0b6c319896f0666172428f8b93017a02946699133a37a14dc7d0803d224942067e7896f05b618cc8e38ad3265a2df436886f90d82204a7e7d2b517260b6c33885230f4e2e5a762c3192a6e415a5c4c14d171134be5698b99299227da5c5c14729292e26063913296df13e48e64b61a3ca29d23eac6890d9a1b3c3ea48b58376410c16d8b9723422e4a206c6c909fe124c8b0840d230122ce3ff92488a8b4cec206c54510210b6e459816914da420445a8b770da23b142068fcf05f20b6c5b78e6712d122d645a8b89116642045b08541159e3f24a9c81bb07fa030c99f8b8a96c32e2497a8a6c916b22cc0b490810aea16b495a85cd12d2147c17c94ea881b101420648b3a1021c0c5c78a6d116622d46978acf02a24cb45bb8b610ffe40048a090d107fa54c45b74b6187ce16a488f8ff124921a6c5b08b890b5a3cfa697d0810e062e3c2ba8d2f1716546c27c84ff0b9a16b45c44d2f94da1c0c5c787eb12d219c428f8d2f1711546e8409161102a205c3d5875316be25a495a88d117114bd6252816912d202f497a54eb8cf20c246d85081a102522683a8168a5eb029417c8309199145e65c980bd12de1454668510b80020602697c66d0caa34ba7b5c3911ed543060708d26a10327c4381908112d22e3c86091cf159d43065c791610ae216ac5368813200253d45bb905102860dca840d081159e06ec5c58703171e2344a238b88a103525c536507988da48aa839c56d00ce442a7a1c633159d3cb60eb81d504ad395e7bf94ea9a5f039c8394777831e031c69747019e8629421eac6d11e5a1ddc38043cd879a0f52724ce571bea0cf47244f5f8d26546a726c14b1e4538ee64392db1b01388e6d990811b7d36862ee86b7065e0e226cdc02f22f1365e2d1818f20f1116e012845a9a5f0bac0528f5e8fd339541148e3e8f6f080c2098e3b076a3962317c2030c5d1e462b490c48f1f052c860473385ca36b2392c21125be083c2ef80031e8d18be2098e4c8beb10941ff444fa22e11f40fb43ff831e489218ac4bf224900a601483150e49) (ReplayFast.packedGroup 6 0x37d27d9c21b043e3a527adc5bb0b3528ce0db89250a2a28ca789c1d9000a006404b8f469a6707e40fb85d3000a09ca0e3cfff038e06641364c738a5a134a482c15d27b523ee01d88fb0b1e4ccc0be83a30fa653c429b48fb8076499c888814091df362c1608d9e911b168c7d9484b8852035c9384797803e054c3f94709873205542b99198887b1acc981835d08950fae2f285df0ce610f40d983eb0032004c07289048cef028c07a443d8f2e19dc21e870911d6232c21e867711de19dc21e87970e1223ac425856f08a64c6434d9246887b223421e88fb0e1231cc46f8f130f2e34cc4464f13921a21b4a9688fc98e71ab444648fb911a1ab4446819b0032004c6399007111a066c47d870698e73d6c1f5888d0f2e3c4c2a9819b11f6410c639890111ee4ce4479500781be498a7adc88d033623eca0f4f21a6060d7498c4f13911a16ec2b893428f2f22343cb81510b761ab42b993428f2f19dc2f285df0ce623949f387969cd31ea440988b88e13223433b87091e264cb447286771e264cb473483ea9e2719dc69983eb11ca39a643185a325510d7e29b835f0a7139261a983550a7d380e0a0853e9bdf4a6c0c04d3388520064009927101be31ce0cd90510aa61ab421484530bca007400c843d12de31cc699853903ce2c4c1388f9d28a134ce1ab835d28a24852639c4530bca006429e853703ce2c4c138834f28a125be229800b003a05049f5853c8b8f171c3e187b32101242e5ba87be8e132234384867711c6242c43147098b7a10f4384490ba09225bc3df488d911a216a484c3a3233122361f5888d1116141c2b385a30b821efc800876922da2212446c88d20ea220a446c88d0dc241cc41e856f08a64c6434d916110261ecc35d863311092236381888c920b033469348fb8b6e115c2d7930c916700a46d74887963231ca42cc19b24c519de1f586770a0e2c5c3bfc7bf258519de3bf8677110e21642b7845326321a6c3689244910f1c0c839485988a620ec98193191196064c094869b10b2447c2d483e7200d1dfe4368905121a0f9c2d486cb11f6064c1f58887120e13fc3bf88b2920b23ec43683eb08a61b4437c8813102a15cc65585b30f661e6c3d587df0a6e234c34d8fdd281e237c452933d10721ebc48248fb90a61b4437c88130f6615bc90186c2919b16cc229800b003a233429c48e78da24db246dce751cd20a3470148cd913a14da465c453001600749819319113b1abc0a046778cee17942ef867327ce1e5c43483db1bb1221e2d8931690d71b442b3936c906b05449a14677906a17942ef93e70cee37ba427d303245a4c6241ac63311e51b9e3738fe720b11ebe285856b0c6611ac3d747cf87c2232a30ac0cb297d10466e78d331b6d102698890fe8687389c1a1953e87d7102420887ed07d6213c229856f27f61afa208c4090c2a242c2d7889d11f6400420888871e261e2636c890288233d741f5884f113a23ec0a3841121ce21aa30ac45308124c6434d83eb109e227447d886b0c2a1f3a204c89d11f6102448583eb109e24242b4942b0f7e4004364840f0df910261f5884f113a23ec484886b2096558c3df888720021024473843d8db216cc4814409913a4c4c47d43eb90d60fac46d843d110e227447d854108120be441a43eb90d60fac40688cc87d7227447d843d110e1044724890908a6501c1f5443d9e42236c44e88fb0d5a239c98988190f121014406886b087a2332790ce49121216dc2ba815106d64d0a724c89d11f621ac82487bf20023924789d31311cd392643590490f861ecc2b384531c92242c83788cd1eb61afa724c89d11f621ac82487bf0db216cc48191a5110d240e2dd819b23a5227644e890b0b66227448584531206213c38189090ace21ac7fb87c30ae61ecc841853692072274485890302c61c0c48484530016007443581410b46446c93449039206213c72488db0296227448584530b661abc29f886b263204a481c89089c9322744858f1308a647d47e8912e92073c4c44e890b0bbe4cb4381839f110e242483588db084e3f440aa94b720ad227686387c3206a1ecc72489090ace3c4c22990890d361a844668f21109e449c7e8890311b618448799121106a2274315800106022b32893c4531e42213c789853d0a6e04a48fa87930296236a863c86b1c92412448450899c922424840c5670d7d39264359081109e3c4c72488db0d5a43bc4434e49a102213c7248453029648f498c50818dc241ce2d59316a0bb0e7c7e1c15117313c4e4738f1312123c744354f5b8d363c862b990809e2721ac78988cd11ce114c98c869b0d5e242c88f8b170ffd3c4e47385e90bae0ccc78986b31e421c0c4844f218bd2175c1998f130d6616cc34d84531e42213c2b9853910d604a41f081930b4647dc0d54f218ace1afc3fb901f209621aa789c33308a6002c00e8f130b6614dc29f857302813c4e229931912123d044854e5d849a540a72ad5792af5393e37886669c93114ca034e3d8b221582697d5070b81334e1f2943a8b0f475c2c34c798b6614da61ac14720e530ce12494f0985712fc05d45c58a3a171260cd57519a51ebe8cb87ae81d703ac63c4b99827a3f0a456c6d10dfa400c25748ab8c724352454d27903f90f5690a82710bc60cb2161c3d503020dac10182c30e4a10846c247b78c6a30aa161c1810586)) (q (ReplayFast.packedGroup 6 0x21c619c88711e6e3e8c74a487190e20ce66df8db31c460cdc19c8d37193e37320e8c44703a12c7e6b091db1d2921be2ee8f8683a3112417d886f03a2313c55a86ad163e10846e04c4f85f6074417f8951189e294a7e5c7db0d11313e8b68b2d0e062cac599d4df20911e0635086c90df216a498d43b3879649541e841d190de112417d83b324ce1ab43c082a107964ac40e8478190de0ecc356946d05f61c940cd9267075e112417f8dc11e6e3a54958918316260f3c15282a30b2a332c29a878109aa2ccc6278dbf066a36ca599c953014a2cca1d9c2fb08920ecc6e082ff1f960a8c6658fd3084a24f40528a3a9fa737042128abe9f97112417d8dc11b220b2c6e58d81257a0b3c68f4e959b7e35b41a08d3683a3358479b812105421f4c01d81e703a10ece437844905f60ecc79b82ad055e0a843e98e9503ce45fc1e84f37a35e36fa727c5b529610ece22482fb0766370443783af1c9d228e53081d314b50ece451886f07660f1c0c683af08920bec38186f11d2a370415e87811b1e02842d191f9035206b41a08d6c9d2b165c2c782ad1e6d0ece4378e95089237041d782fb0f020ecc71086f316223df633c8dca9d2b11246e0886f075e0bec3758e4f8f020ecc710c4251589363e2128ac296ff165c29a84d492b71474288895a914721bc17d844907960a841518dc125aa0e14712889f8c461f5a438c8711ac23da4003928290e300ec9e484118baa07f21d9c3f51b7d0ec620883b1245a0ecc6c741cd8da20732437c2fb089221bc3ba879d29fd21be2248dc08ef3064c3bc479da4ce05740e489051b423df23cccac50d5a2d0a3bac41b08422cba38ac42113b1180e15f82b50c06192c727469f86660e7c00080868d3b01dc0c546438cca16d4a5c46139d2a089c710441581961e62189d0d107ce3f7a096c6a108262dfa045c31315862ae451d83e70b421b2c55b86e10116270c7f894390f3a1f0434d8573027a3f9c81495130dd1022e0a583e703261684365886f10e250e43ce87bf0f821f0c34e869f2072423c3ba8fd91fce1ecc81a812b025a47f43749121170a104c1dd83750116190c3094313a3ce0c4c5a08a57031e51a2189d1e70dc206cc8098a611fe23f4c5a583e70b5210541898fcb13ca04f482c869b228a4bd43a7830f212254ba189c8a3113e3f4c5a583e70b5210540ca86cb029a04a482c869b0d3a1a7c97487ed0e6a1d043ff86e9228a1d3c3a89091207654bc1dd830f0626190c97a89e5170a448409691fd06ea022c309c0430c261c52974cf5d0eea4ba4a9789e5061e4bd61cf8364a027404c8f3cb3703a62cc27f8cff1165a2c7c55a8b21032a41527f8d2f51fe22cbc55c8a5707ea16a435086c923cd3fc69858a55156e16a47f894dd0ffd4c2e7f48fdd14754bd65a18ac524722ce2256c5150caa12b2972c3010c7d438624b90e08b8f159c2e34977874625dc0c54e6b8f661e6c81a84890d7533ee66c8e111cd60a0c67d50f3a06a43cc09485f8a5af18cc28d868aa33346645954d6b84e242dc137819f0b35313e6b28d7106da35aa205c40b189e104c20f8aee989f313c5734fbb9e223eea0c3c3a1030d44f62d4913ca51b4c647bd8fa0a5070d548ed5279812e037a935c511137d49a62e892e4a01f16d426947a58b622c422c1c5b1220d12b62c185850f4a12b23a5c5a90e96403a76bd2e11dad498e2248dbea4931f449e483428e8b18d43a252458ae208f2916c3b11b6945de0019176a44b02d426947458e8a447a90ac63f1be1480e104838ca2af00148ab51f780fa096412f81751cad47c69b093b890173efc1c7474b8e96202c7f851ef8ace49aa8efc397135947367a08a8ea38f17fc2fe8536a34b18fc76647b98b461ee22c3c58720a546860038082a0a7168c8295199966e0c445a05197825e34e28cac5711f4d460615a922f047545ee1d38dbe87df0f5ca1343dd87de0f7453c5179834a0fe2832c2570fd2060215cc10d02120ae2752c27b1a153396672906519d20a2467b4ce599f639ac1438ea499b33364147829704fa381266cccd919ca09e46794cd984fe0a4466c517384ee0c228b7cf6f193e14da8b6c18f228f1b240e6513f89da13ba713c01300320372603cc070a2a14444cf4c07933a147460344ed8b7213b42cd4343868654fc713512f801e005406e4fa58ab60e2a1a1d54106851f5e33a8fbd1f491c4638887d687870f141e15113818e52b233bc2f30ced1176241845c9b7b0234a8b456d8ada444a2fcc56f1b7900ae2fc802a9f070aa47c1507f8db641fa893d28307d5446e94683ea986700c46195115855a4c2a159c2b323bd027604e940ca1af435c1f545cf9efa176c7cf45498a92173a87fc56b222943ce0a59372a18f0bec9b54f778f063dda586c5b31619427e2b7922496bf142c5af4ec389fe3b0a844c5b1287d41be2b7906ea06f15a481b5083829a427a840c565290541fe35a946e88bf16aca02402b8056117a270c6f920fe138282cd1ef2289401e90d821700b23dfa120c24125b9201e28995088f47169c3d185830b02516c52847a38b4e0294256917b0f46161440386e89f67063c4624eaf82a24a7c87a4e61805a46c2722c6db232937de01d835903ed37d62d894ae843737d410d8e0d044638d210dc21f04363aba6face611c8a08a46fb47e98fd23ecca7747e98fd2) (ReplayFast.packedGroup 6 0x2abe2d5857122651e7e364814d08463fd440888131fce40ec37292650dd112a636485a50caa124c920879f0ffe12a2276c6710a46511c38184ed18122ab460944ed8b561c0ca2386710a4613b45578333150a2d5c974863f22de0bfc33c8df0a2df2d5c1b986590e06511c199916f0b562a1433891f70892042c98f8409270a09c400291571dc14ba6381944722de16ac54283011dca0dcc8fbd1f708be4a6a8fbd02b25353b961808703288e45bc2d58a850ce2148c2b885b724120adc058845f021202741e18ee50282112c12c800f023a0e5c23d516f8ce2148c2d585710b6e3dbc23691f12606303698c85e30d22227a5abc5ab0ae21c0ca2386710a4613b4557833325fa446c2db8b571212466c1808c0d0abe04ec0cf8ee523ee3dbc8f893bb026217542ee869304ce3d2a5abc6710a461c0c8b78b570f4e2d4a8b7c5710b56511c1998ec30c7e1c0c542863522de0dcc32c81df1c7145be31f86710ae216dc17f82bf02123f3caa14ec388da45bc8ed948e981b24241d1919b029e04ec3cb44ed875e1c0ca2386710a463b0c60684ec9d87511c38186710a460ebc27c92e909d9303638194470ce213e42918aaf032630342b886710e06446ca238523155e0ccc97e86330ad64f5c97a92f7146a3b0c51b52fd8bb24fcc94652f79d5e1114a9052f5960a3b0c58452e983264b74606cc09181a1b442d38545962a124c2a252dd8c662ede2b78fea955f2fbc5f88aad977639a2542c57126f2517c94644ed95562a745568ec3155d018e02b859b09da551a015c06300550fbe1ed8bb687db48bc15a81808677076c0ea833a87bb0fb41f743db87ba2a141ed8baca3a708846fd8180976f2e9c5db83e714f5436e91d84971d013aa62b490da9cf70fac2dc91d29c27352475482791cf534fe69f83451c254b362b98179293539962b98e11a502524a46dc8db1cca0a047084e659cca38aa919c68f0d712e1e0bf8b86a3370e8c8cd4ea5a5be4b6c0874e8f85660e7490e4e818006003405f4d4985020a341a08d489cef153c2a886289ceb1b641e94e6591b609ec7064e119cea09e47504e059c0a359e6b38281051a36326b3cd6904f6359a702cd6f1c03364c13c8da689df115422b84ef07d537ee7008e651bf609ec14a8e049bf738441448dfa9ccb3804919829b1d01382618f8f849bff37fc1f083df14e537fe5bd83f1153533ce36c94e899df02441394c3f986653c461f810e99cb15bca384c53915a272a628cc511c3639c413c8e8e98a33144732828d1bfd3146140827b1c11308e8158d949843005c97e4c1f88364b325aecb5d18b230841438c5096bb2d746298293183d2d7613e827b184509fe672827f16ba09f47524b5d84fe39dc1498cf284ff0a5414b827f19dd1a6600a8007017d0c9e2f586b5003e0c9c34c417b96ce29945ae90cf158d05ce0bd8172a59b109457952c58052372295ec783264e0fac87a52838ae646ba92ad3db071a048485d45c5a19e17144a04d9d8052367266dd2f72535336666c8cdaa47f064c8fc522d84da3ffc8fec09b038547e6368826308364b1458a51af8b66446483c8c78a2f316cc29f454b84de09b42e9854aa07341245e84f3ba0f214da67dd02d136133a63228f3a99b733ec66d829d27d9336e66d828519d12e6e20d842117353fc600a800701713e1e8678ab49b9b53743a0437986f209ca6cfc60b170136267b280c104d935ee01881f69907077c5614b5f8002097a44fd157266648fa44ac23b05e625fa3ccc02708951c561ad91168dc71f7c87c4623a7ba40e210fcd811b8e087c6b645879b12087c1128c80859f019471d41d1830a053c198402785f61c540b18f870f3246bc20d91af05f6074422380270c461c0c167871502c63e1c16b85868c471b647f842cf8c460bec8d780270e2a058c7c380e905a20b3c6bd8d9f259a320a311c2fb235e009c38a81631f0e111c0e884490dc61e0c44a87990186449c16882cf1af6367c3118e1921c6084c7f880031e8e53fa44ac2d7112a1e643818b5e912b1474a838f168dc7111c3ba8ff10db21e62013d1af24c6106c15182a1054a46bc22381d10666112417d8277087637246b68ccb004e1d6c3be83fb22f21b8c69b8dcd06ae22541c2889f1b9522566e683571b66076496a877523f241447898d8102b60db444a908ca3f31c9496a47998f321c12762cfd11d891c560e882fb235e1c5440691f89d8b055476251f9883610944ed86ad1385362e2d6942e8e2b1c5496a932d0ee9161e5a089db167a161c52b4d279b3e362c1668d26a3cf3efc96e51af88924e7a81cc2d11a3d404ea358704a00714746fe4ff187960f4418c819b25a93f7e0cd83d096bf363c20d86ad16811e6616b84470e062d7c8b08f710dfe2c5459c84250f312d7e33884f90e0615c42d58813102a205c53587ab0fbe1d4c8f0863316be2d3489d8b5296bf147c5988679169e378c5af841b0e3a1ab459e4f8785fe0bec16b89131f0e2574338870309f2257c8b088150fbe4d343454fd3a1e6204a7c3c2ff05f624ac17f82fb1f0e145c4ac4f878b4615a417f82fb0b821efc7ae8f87127a10949264f878ad2168c2e087bf20020bfc17d8d5d162a254c35689549e6318cc5a94e238a22400c0c84b1f8672388c58f8d61000e4ac2711c3392a7a3d7c2ea93d31e6d313e364814d1e61))) (q (q (ReplayFast.packedGroup 6 0x369a58cc4471b9d2a1690c8dbe918b16a4a6290211189223e319846b05d6223a537c51b273928ae8e494bc8673048419c48d18b4647ea44fc5e7003d203e0c98cd2887f1b4421f4089819a02221a2c3450d7d201627b83ea8fe31b2499294388f3b2dd43ff478b8a2e489a372c62b1d791b069d790488d67141c58c46a9884a41343df8ff70a8644a48734613815a3872301c4bf057d173e28e8d5c8b4b028c0d344ed9bda3c5a0d6c0a307e206b2254c42520991036319851708a10d5e094946305750ae62ba8fcf0fe200bc98342158a861d4c80c41038ae216aca238103042a09be3ce8ec2842b040c31f84ed223619c429194470e0608542238449020a043408582ff0cda0ae413781d71e8e0d5c1e4871d09523cc45a687130c6616940c7840d169d0f261e485cf1c5a0a7c67145cf85360a7468444a98c7e32bc6b6822b053632a21e4cd1b1c720a6477c43578c7e35fc6e3426f8206085422482ff0952511c38184ed0206085422486710a460dfc1378b25165a2c9c99c8b2884df19c410a810b0b56511c38182ff0cda1024276810308920ae477085b70b9e0d5c94685d304de0f246b545cf8206085422384490ce2041408594470e060bfc336911b09da0ae420481d91e8e0dfc1c292d51b9e35c414c8cce86ff18fc10f42b98cda19c429184f90b5616dc002837f0952102404e826d04e23d342cd85d30bc60f1c94682b90d6512a631f821f03010dfe001866d0ae216dc9d9878b042610247df8b5706fe0ae609f8360842b16ac08184ed0ce2148c27c94470e0615c42db8215192e4a0408782b9070619b4254929b16ae0e449d94383857e0e0c15a44a98c7e19b42e78cd9030235fc3098cac857316ac2b88215192e4a04081863f288e1c0c11083ed05720afc1c1d45f27210ae63368dee842b0e0c081863f0d82511c3818ee1042a00442ec81d703b2179c9f980850cce0d7415b8804842b511c7708383020618fc36087030ce212a410a81092556021402780511ea648cc9da938d06ba0afc94d9064842b12a4a238ee1070616ac08186c109da19c429187030ae216dc10a835d0d620ae422593b30dca19b47bc8603011e54640df86a88dcb16dc2b886710a461b0408194471dc212a41c1870309da08541ae93b30c7e1b94402d06523a6447494d46e5a88e0e0c3388103095215c42db860301fe4ecc354c6710a4610f633c8d308573511c2d586710a4613b43608103070612a421e8ee10b6e0d74301844b01fe0ae42db857102064ecc33885230cf2349a21ed1370c7e1c0c2d585710b6e19b410a86a90d6210f49d991d3057302741e142158c7e15c42db93852376138c9da8673042a088459682b9165112a6a238ee107061b042d5911b0ce2148c38185b709521b9440793851009203e88d84a90dca203ca238ee10706040c31f86710a461c0c2b885b7026e0d741ab844b084e0e0444f860301fe02ac9a0815f1f4a017244fc66d20ca336c8e9480fa88e3b841c181030c7e1b0438186710ae216dc0848085001a013c40786b50d660d741ab83850fd2180c1f6842704d91b9633885230ba2174c33983830d62511c77081030d82455c0a0800f246e084c69844a9885643d21c1c5710ce2148c2d59447251a17442e9867328be040c90a42b991a22d3476f410389da16ac88d86710a46511c2b8830100024f7c15c879d09521b947d0928d007a17442e991c70ce62d7c0848103113e3daca2f930f0fe21c0c336826f19b20e0c95d8de2913f0c049ae46e58f3a1ac48e193a0895315c42d5944705721e7418084ed000219c429184f90e0616dc98193190d361aa49d0844b0212040c1fe86030cda4a6c11d8383113e058442c84a90b521b2437e88111fce1b9488f865516f1227e5188f2904ad0e0e2b885b70cf234c41c0c3810706395a254ca6f095229c23cecf6f06bd0ae62d5830109da000436086710a46511c38185710b6e2abc3ce8ee1057228aa402d1b5113d0ae6a2385710b5613b400083010e062abc3ce8ee1150a1b0433885230b6e0424402915726662d8c77282b9013a1d9c13a4b638b561c0c542867109f24a6c5abcb63047612a45b24a319cae3efc35c48058ce2511c2b885ab09da00041808703155e1e7477086c10a4616dc4024a2b84be20167b78c0d23e11b0627694470e0615c49448aaf0d820c04000933d121201f45af815316ad1b062b886710b56446c381944725124bf497b84ed0a461b042248399259a2abc2d58a85100a2b8c5e28bbf1792548c5d248058ae216ac761880511a245848458bb8900b2ca45e0865518111b06a2386710a4613b49448805169a2ee45e086c11cd1201638194470b5619c429184ed25122a145578c93145620145e44a2b91a21e9c5df48058caa3b723cec46d22a11d36356879c89db511c5158cbb09da1a84338852309f220145a6874c900b1a8436485a509521b9440287b31776503c5a74a2b997613b435086c90e06511c2d58333155e2a14338852309f20c0460983a31462169425486e5100a1ecc5dd906f145528c635086c9275228c265dd4470ce2148c27686a10caa3fd41808cbb0c6619fc923856f14520e8c33c8e98946328c451491338ad618cc74d4ff58caa2d3465d4e9ba35239a265dc6a10d92490c35e4c139d3650847714c098c6a3acc65d82271c712d5e12e94e523e1) (ReplayFast.packedGroup 6 0x2bfa5cfcb9f0d5a271a5cfc6ad0f471e044e947478f462e7c601911f0e8e2f8c5d1857717a11d1e3a3920315c22eac58a881117364244a9788130f6605442b993ed12fa4ffe5378bbca7db24245de90f123311de620986a10ef1447e88f8a1098072e7c3d18c03265a2b84585920315d5300e5088a39240628125cfc7a320ea300c5ed907524062ed23d1c7a30e0e4fb49fc8b9b020625c45378b9ea7f31e045e9841b020619c427c898905d6489c5ef53eda7da2e6c9fc810312fe4fee5378bbea7f316a43648fe122821a6c4088fd921223f9c0818fa126321ba4094865327f2064c1dd81af04c2028415d82fb0fa60af29fcc97327e729bc5d453ed9fba040c33884f924062644175842126d742cc0138b251d390c4e1898a0913f2284c2bbc41b090f1a847f043138aee27ec5cd8a0706263f84500869b090e29bc4ff45779fba15dc50e84211fc1492e2d486c922823f8440886a11fce492c56e46418aea16b4a1885cd09f21904584894d111e2c0a320d1411fc2205435087df26d619048f04fe18b523f823d1c7a302061c1a3d1c7070f464fb4576878115a94fb69f684211b9d4fb62228dbe8f4710a40cd932d10b241449338dcf0aa6056c1d992792862108448c8a130f46283a901c5a90d4210847f046a78d6e480a190c6a706414ef69de86fe86df4c1412b830f04020dba9f5c5b30a754f9e1008256a7a71d1c5f153cf87d6035c89353bb96e22d9c3b68b7a826704cc18d9130970709dc13c827d1ade2e0c6665151814645429dcc0bd0b621c3a716c967057d1b4e0a885bb0ae616c471642658da609941dd53afa0523dba9d4d23f14350c861909304a73b140c615c63318554e561fe94e6a72317dc2f9537da88a0452447c50b111d4de69978ccca6e714a433844d38ae20554955907f0db216ac2db91fb0a3e2c4424b8f271f1a133426994130a6a54ec38750438de231e2615c68b0fb622e63b490011171178e2ed85e70bc61ae42b08057272a51822ffd0e3243d121e33884f90b5615c429b8459208650c448f89230ad618cc23584871cd117c690383d089df4f1437b445f8ae216ac29b928d1ede17fc12c40bb8ae216ac94080bb22ae117a1eec039185508fe277823e87b70f741ed445d8be21172730c0fb1cc10d561aa937ca3f715cc8fd431580720c52458d1a9116123ee1ac88faa4634cb4a8f50c78d5e5582769c3931da522be1ce90c68ab315644574e338b7248c261ac2771c651c960eb87248a0b141461a4fb38b523eca9b6c003041d4dae34d86a11e7e250272bc5b72862395a63fc1c91f8a037a075cc7f2a8a03b407553398b5615c415f82b7012246aa99ac39b06154cbe78891aaa64b15bc3d990350d7e51cc8f951858d6e46121e6c19b0b5615c42db831902ba10b4a3683cd263f1b6ca2a41598b5615c42db8253248a3914a16819d02b20f32405c56b145d0f361e686b710154c6e2d48fcc891718cc2b5848aa627446442753118caa25e2985c6b128594bf62cd84b126314bde8e3863aa5eb04fc6fa52e9826a4cba955c5b90d6e529292bc4e90ac149061608d82900b115422b8804a46f1abc9e7521f9e4a51aa90cc7b50a51485617e9484a3fb3f7459547798b521de21e6cf49079a17b28fdc13b1be947de1e5925707a13e963e38ba28e8f3e945f944ad814a12b43a3511f94363f745024f79a8be3de244fc151200a16ec0cd86d9223e54742cd889f094547c600f8127826a049a8eac4f107d51ff688c87fca3a712f415f51c98c8e19a28e1c5530385385677285cc830f054470a81510742061a8dac6791b6146a61d0807d2319061e0c381e911624634762866500ea49ec93c82bca33b0c6480b8385271609a47df92d0a2df09a415b51518152268a894c29d1999447e06b9538a1fb4ecc71f50e792fa261c7ee898ea15b4ecc94750ab8b0a2c72854c0b52339429e03c8b8ea09b054c0388188a04f16d48134e1580ea385400f4fcb8a1641347e550418a3e44d280cc7c712793fd62b08fbf2a4d3e967ee8bca830f04e40c340898a0602227bac51f220d06fe0df86469ed735f46d68225190919ee33d92c723f9161e2c38d82898712d4261859a9d730adc9f782ba9ca33ae4728836d1d913ca6065850b05aa03dc345820100be4ffa772c58f0385022e0458ac49dbb035c7ba4ec58f6a036c00f4549a0961f0c81a87b30f7e4004847856f0842052c9378791224217e437e8371266a1a342f7812b0d9e15223d8c49309fe169c0c98b150da21ec2761c2032152426a75ec18f0aff10942bf4e398e6a1cdc8008fd92155151636885449c3b146c734879b1c3938b603185609c3b15bc03390409bdf159c9d780449bdb10948594d27a71a4e3c9ae47218e420ada671c1530311336e2ea863a8b3b01dc1cf859c99b3537c9fc4cd38ace011265dc633195f15ac86a4ca98ade4f0a609c0032ab930366d58de90cfe379a604c4250eed1ec640888150f621eac87e4807814a201a295d35f0a551e8e32a85150f452f162ca8597079d1e3e3c791d51c992e966f6804496f30bfc5a74b7594a22c5c3a04b65a43e39325b1d1e1215a45825afc5a907ea1a843734b57873e109c762457f8afe1bfa1abc35706c92d3e215839108952d3628194ba96534c1c7e7812900be069c85380f885730e64215878305712c9e6e78b25888e)) (q (ReplayFast.packedGroup 6 0x12b65758f7110261ecc93f8b0080f301240ee85e30e0601e4256842b025e1c4476486ad08362dea256c04903ba178c381807902c6139421484ad08521b640cd83cf0b660d42256c4ad16e11c46356871080f301e409786ad0cb61c461cb842b0892499c56f842b0e224c9c33c8eeb1d4e106c1728b408e23263c85e895c80f31c4446e812f02c636fc1d484450892499c56f90e7279e1d1c87a8eeb016201e49f8867895bf058c69c8da7028200d401794fb19991c462d981630db210a40cd83cf1b7e0d4682892610aa60d4411e45e383ba012483a85e3176a2b6438881bb144f2ecc5568bae8e2341d44ba8711174e064c5138b751761289e83a88bb176638745d747118ae216bc83a86ad0aee2e722f1c04903ba1c2c2f1871120ea15c42d78af720da1ecc7348adf15f51c4683a8947116a2bda2f1ca270d5a1c440dd944720ea2e6c2d385e303261b4427f86f921162fda2f1c5e317c92e6e2f18bf48e23289c35690750e22262c96e89928e2322d40b186ad20ea1c4445d80bb21d22fd245dc57128611c46097816311761c422a2c06700ca2d1227fc4ff0a892b7e29185cc917704bc83a806717ca2fdc58a88bb102215e4a4848bb8a1638e445d933a944f058c8bd47738ee639322f8cf490be1289621484ac9207204c474d03b1e451d1e20d842117a1161e00181eb214d12b62108ec883bb0124383870503ba161c5718103128215c42d48adb095a387456e943115bd161e0ee86d30206253445a8b0283bb07743a385870d5a2eb4081897f177e106c53747ef820616ac7d0924522ae45dc06f92528e8f1d1c808818d0856499c2c486ad02ba058c922869b1ed215c42d485b7263620243a481ab0252465435a8389071e0e5c7fa474783ba161e0b184e31b7d077636981dd04750d2e214945083bb161c0ee842b24ce16243568163020649144c8869b275507762c3842b24ce16240ae81c90d5a058c922938529fa1a6c097856f0d7e1fbc3fb8fd90ed63edc0d3834b23e602840ee80272301161e09781630206161c3a3883f93123f744c84747825e058c2c388b517de11045ef458788f2040c2b885ab0852066c42c905124c21c441e78d3900a6491402f86db028200ec8dd91bd0eba4a0410b82bf0b0e009a388cc891b3634e236ac6791bb10c9635a832521f51b4e350812f227a1fbc78f44e189c243422bbca6b107d1386535881289471f7c8f0448d85ca53ca024c5770092123425184e115a21b543888af30da62c52388c399084e112c17d871d23491b565758f710da7204c3d9906d1601196e215844b05f61d32270c151265a15cc270842b0732499c6d094b7120913965bd8193277513862b98151265a13845d58b9b162a064c3688811102642443d983b927da4ffc87344e1a65a13842728fdd17b913969968bec89c313848458b1489c3521c5e844a38aee0124385448d8aee01244e8848d14362c5440987b320da28b2246d075144a105621486d903360f3c2d99051202249842a992b104a5012602484e484cb18cc2b5851b09c239a42358c2b0f3603b424640498e061b841b99075009209945778b1510261ecc8368af684cb41d43818881110615d42d785cd09f206bc57d852315ee251c2b5863314de478421087dd15ce1ecc0aa907f26921aec79286d4835f2ab457b40498dc20dcc25185af0e061b4c0a885af26a215d438186e120ea1d1c0248be503262c544088fd917ee50c45fa8ee10b4e04a40d781bb014a264a024c5750b9a13e483a8049256a2f943d88bf480930dac83a8be503261b4420d8b150f62204440a90910eca1f7c132899321660bac065841523c23f2c16a80490c62196c38882048e8f05449a885750ad618cc2f194311dc204d47f581bb02a2238c470898b1d8a4e5453746d382a24d442ba85cd0b6e41d481f843126861d1c27592671d8a178c83a82e117c9178e2b5863317763fac7348be8894741d47e485750b5e1734a9c84eb01860ff4356819b0db2240c27c81510e0616dc9a895591c66124404c85e309464e1ca9d86d30d4a17cc4748bf722c61bfa474c6331df5139683a84e50e062732272c70320ea139450a8b1510261ecc320d06d143d13960cd86d920ea16dcaac86ad074e3b4433c84e50376125c765891d0a2a28822bbd0750c8205a42bb89f515a24cb40a88b7b03264eec21590110b12289c0e445778c8208ec4748577173e2b1c95d8486973f41d40b48b9f05b6040c6018961173629ba601d07502d22e7c11d8c031fba4fe2601d20316d515de4f6857713d123a683a816911d24cb416d8ac70ad61b247a18b5e91d327144f484870d5a10844f548dd91d223747ee88ce95ff15ac3198b5e8e8f41d447088d71fba2322320c7470c821c12513c3990f0605543c0c573262e5412320caff144e1e043838b9f15ae2b8c20d81030c82492a3c0c707173e1e0457a841b020625345378b02973f41cc15c4a2795fe41d451389fd138e27ec50390110836163c0cb8b9f1fc1289e57f8a270f4640440ae842b0b1e065c0e48781143a1b4420d86fd10261ecc0818671248a249c34d84eb281e0bac0138eac973f1a6c9224a27a0ea28542bb8a2695ff41d45cf86ad15fe2b8c56c84270732112c01382ff1282458431a88150fbe19c427c91e095ff2bfc213839908960bec013863523492bfe83a86ad0f02) (q (ReplayFast.packedGroup 6 0x249405185b103ba28e49d4892504ee1b6461b8ccd1e223c648f182f302923a52272c04713a2011c2728a390b6a032402493a90cdb1b64214926120a23fe42a986a5047913960238a050d922bfc51641af8a42125ca338b108193011c38540a78b764ee48d8955a808f01240d78703008e029c064867304ee040c05e866d09ca25fc4bc86578cae02a46854673819215d4a188673177e2ab45e440c9819209dc08180bd0cda139433989a50dab02a432c8d0a89cb028c66640c98aea50c495a84e50192269c55689a0819315d42d685cd09f250c405181ad05e603245948be089cb4ad40c785a90d92195ca62879f10121d247d984e5217e4c1a272c6c915fe2612053c0a7140e1b240c78103118a245a053c6d504ee040c05e866d014e1e7427246d58ae2040c2d685cd286213e427280c903ba28da272c92709ca247a15cd3b92535011e381804704ee4c4c08182b9017a19b436a8673129a2c1432c879d8146342a36ac277265a4a6c2048447038d0ae6081857504ee50c415c8673112a2efc9ce8bc8857315d4a18867305722c0c5568b08857315d4a189073265a0ae436a8aad17c23f745f846d597be3f745f746738d920c4e3ce94c4814f195c32c8a34808f040c13b8313017a029c336804720d2342a023c103062609dc33680bd0f4609dc9898047081210ac356864182ba3ffc0e44313820615c41898a07122e1b24a1889ff04ca280a189c1030ae2190449386a1263650c43ff891f1172248a023c479062610a40234641814609dc9898571020616ac3d194310fde46ec9c291bd0ff619cc6f88ccd1caa4a047a741af809206bc32085410daa09dc3b6c0bd19991906a2386408e8f146c5d746418e0e15c483a8641092750c424946418ae216dc13b80a30ce2333425f8641277106b60c7916b037a1d042bd81ac83bb1a840ee8fb28e53195c32c8bfe867b064c3b641af809206bc19e46d5a0ea028c0548994835f15d413b90750b564c4c38386d5256a446c3f581af02a240149a88679017e51fc09a889f245a0a0e7188d0d050639e236ac6d504ee02f42ba93130b560c24388d29b245e517c7b646d58aea09dc83a943109260bcc18486791d4d124e4cb8aad132506be0d78afa867b41d44e6870720ea19c427c833d0376511c5118a21143e124c9fa433da0ea15c413b91af0b5e27f448e86e901460bcc66f8cf70daa288432c8d0b0de2517c98482531a1e0cf466e46d5a8621b5450f466b8c8e19aa374c5710b5e16dc7f893b90dd6491236ad39d144515e6484807d0602512a1e4d29b25ca0f2226ec5b304ee33346ed8c370dd61c3a064c18f019219dc393872909ba3f642bc81ac8c831bac98c407982a2424a024c049292e01e22fac12f0ade17d22f1ca511721169e2228ee689a72fb45a086391d9901e603c84d3009114a631f92931d99134e2128a8487733e945e543a787320bfc31e407980f21c2a0acc33f06e101e602480790e0605620dec423206505663708373037a41d40ac83a709a60ee42a08974877314a40c790750a82262c4ca93690da210742d3881121220ee49b488130f6620447ec818f212e1ef4a114529a0ea4ad44c5936910261ecc836899289a7134c294818f20ea2fd42f18be48a5341d42b5863327ae30245f344d38aea134ca18907517d253743f6906d17ed134e83a9189275a1fb48368be4874f1b841b984d3074e05542d793510aea173483f90750db216dc2a088311066265499789930a5218cc9a48f2525ee1bdc6848ef9226e129c77743a7a0fe05542d79075256a199486b953b10621a6c35589930ad618cc35d87b31cd20e9c4cb44d381ce1b640aa85750b5e16dc83a85cd09a64cbc66680a50c824d245fa92f728491906073852889a750c436a43a79eea4d2426993ef0bda0c2c8b74159a0ea05642a0891c82b341d40ac8a1529ba1fb432041598ce215c407385af0b6e41d436c83a702b228821d3d53b0a3e1a6c50f9133144506f60de85750b5e41d41d386331baa471c31d86171bb1178e6e68a50874f47a45ea41bd836641d450583a7084610dc7644159814a4de203cc0490e0e0564024810300f208ec0de85e3095a26449b4865b90261ecc83689a08bc715d40de8fcf00be2dbc33844ad884e10946e741bd820606f40d58988837b19c427c82eb084a4daa0d5c423150901e608180490d9201e416d87c7037a4c1c0d58aff12c106f63648aff16b501e608181bd0bc6196c03c84ad12e5196e1cc867109f218f46f680268bc706f498381ab825216a40c785e3035518f6213844a837b19c4081916d0d9216a40c7863d029a108c82f8811102e3f9c3a986e9037a121c98880cd229518f603c897082b31c1c0ac8a07031e040c8a3891682b31c1c0ac810300f2249a0acd16d02b247ac50e4159a2da196c0ac8c091469056621385ab0ae2073c4b781590c7a28ba32dc18f22da284ca268423210e45ac8418b1b0f661d042bd87bd10161afa31ed1bd2849178e4ea874089cb15ac85c44ada9ba53d21bac54113050776810931a80f310942434049809207742f1870300f22b845b38375095a1ab45d5856f0002426459544ad8cb60dd65d1814b02c6138c5128bab03261b4420b90d11d9220444098b25212240ec1dd82c106e901e602481dd0bc61c0c03c84ad1b7e0e5c2248ac30c6a0b94753863d1d45) (ReplayFast.packedGroup 6 0x39a45e3852121b606bc58886131756065c9a78ae084db41d45da826d0daa2f0a136c5b304ee2ef431983c9223245e4870869b1d362f1a0dec16304ee0ce4272826d03790ce619c86f11f410ce62d785b704ee15c47d086eb037a511c70841bd84ee4c4c381907525360b5c0de86d5176106f638185af1eea2ecc9ce8bae81f301e419e8047009209dc0de897d0146333405e85b505e615bc0518bbd00ce18cc28d80f91cd61caa0dec16320ea1c0c4ba80a304ee1ba466640c984ee3ce437b8ebf1bf501e60248047067a032403c84870672058c2d98277037a1bb437884150e1f308c01a84c909764ccc9bf8c78882b121c02482770192011c19e8079067206f49e8816322ae1052335c14126664e5a0dec33d008e058c2d99157009209dc294902b006a4ccc0de94d10db24d142d3c0291bad06f613b8c431bf651dc0de955886731c2c13b8449060251ec19c84f509a71bc479b433984ee0c04224816326a645dc07e902b224e0ce430944878092011c19e80c900f204bc13b85b3090e352c269827705220a5c6a28cc12232367c8bc4487890e1c2a03cc16304ee16bc381919722ae139403c852904db511c815407980f2042c338407984ee058c989915700f209dc2048f631a1901e60b182d704ee4c4c2d785b720ea02a403c80a904ee455c2048f6304da0f0e14e8e3084db455c83a826d216e3d3479c955907862dfc774842515f101e6a2381bb00f10326024804702c60cf413b85b3232e455c8b880c90a524f4420a4579851e35ba294c27704fe4a6ca6881bd8db23afa064c049008e0cf40de8163025e498c06444d39abe1bc48bc8d95223233041478d44837b04bc0b1827726261ba40de84e509a64a6a27acdd7225235ba272c5710b5e16dc37686f128be4c64922811f098e19aa269c70322e512b670d829d1d9d06f67d086f10379121e2248d56867b0124023833d0e0910560b8922e819309dc83a8999014634e40648ccc867b1c1c081827702c60cf48ab9171262615c42d582771ade333414e89211bae192ca2f8668867b09dc98985710b5616dc7d08fa7270a1a443fd870f1ad610220decd451abe0a7466041b1a92e2b62064d15722e1029e8b3894c80f32fd49ce8bfa808f012402380a70ce601e40648047014e28149968ae10362109c1cc844b177a0c042128b2b0c6e50d20d8c047014e0324502932d15c201245d181b1067a2caa0d8c047014e01e40648a05265a06f436c8ae11746108c0c788cf11a601248cd807d060204a437f82df10223a9c7ec867903624fc45e18035077316d40d7433d88460bbc59341dd888a3a720dec0a7008e0ee457040a780f206f40ee9433019206f40ee8399014e011c024863f247e134a0eec1bd014e01e40648047009209dc46e833d074607740ef857309ba111420a8e29274a12b219ec27709ca466c180901d08960ff424393d325060c04225807d2326466c12a825f067a0d0a272c2770ae607740ef8e1b09bb445c3fe81f6895b2bac7ee8af2882b15cc2dd815126863aba19ec61d0a66401a0eecb41067a2cda0dec0a7008e4ea402441ad8856112a0d5cc151fe9029e03c80c9008e01243b680a703560e64213844b06020554a3686ad0db209dc2b99283253e3f3c0388101224e3e341e890b72ab2319c62381df1b1d06ae3b68047019201e402480a70d5a12b44e840a784ee06ac94185730b661b6413b81bd014e11240d6920b18423a0434c8e112502007c0488c2e835b09dc38840a78ae64cb436c85790b6609dc0d6842518c2384405341bd8b664cb436c81bd0746077431f84252526169a19fc65d1ad507768fd888911162b0c0d782ef16024e7458341bd8ae615e429440a7814e34020d6d457158506ae50884150356274203cc0790192011c02481ad037a12b433941bd8eda16cc02481dd04ee13940ee8573009203243b681ad037a0e6426e869b1e6d06f60ee81ad019201e43b68047009245442da839904ee139421280a6835b01e40c78047009206b44be8ba3014606f48b5857b0e8506b603c876d03ba032402380490f3e1e7487393a5035a2f44a6e909709ea1fb43a08543034e0cfc35f479d8db21e7c3ce827705e615cc3d1842516311e8e62c93b919ed1e7e051879d8356261a053cec91c360a3c592407983ba0324023804904ee01e405e9151014e0e6468040a7808e012403c915104ee02f43b681dd0192029c5708d010b6613941d18c8319bd029e023804903ba03249968673008e01248a88277017a011c06481dd265a1db402482770b6613943cf8fdd1a020e8c3d18b4080f307740648047014e1e7441b8839129615cc03c479d81920774053876d008e012413b80a30e921fbc36c83990ae61e723f7d23f15e51d260aa8399265a10ac93393db1b420e6421581550ae652da053c1dd0192011c053894b265a439a053c1dd0192011c02487490092011c06481dd0eda028c2da8277014e2bac7ee8af30db215cc272879d07462b0c0ef8c472772337a3cecc6127723402053c76d0b6a07740648047009209dc0a8932d0f3e3f743ce83a30ae647ec2728b41014e1e8e0ef8cde8f3f4cb491f8bd08f3b054413b857323f6029c680476d808e1c123a4cae1265a19ce91f8baa85db077c1768d6889cb15cc88c907902610776023804904ee2494051876d008e2814064804909ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7416e82fb03d227c441589811052066c5cd42dd8b760b740cd8b9e85bb412c3e5873113022dac28e8bcf05b9248e82587bf20021be436385a310823dc449189529003412c3df90010dfe0ff437c8b150f8a1f7c3e5873103ca0c741c8815d0f062784353880105f607a44f1882f13e314744f949e38d8e487a400d04b0f7e400437c86c7162a200416f82eb12c92006400904b0f8a1f7c201898c93c3412c3df90010df21b1c2d18841162a2554491c2eb100314746fe865328d51b8e1728db08b83412c3df85a30b811b062248dac8b83400458a8f710dfe21041fe8b690d821dd442592710b822cd2360c1e525464c9c06186b3167d170606186b2836f1c144f88b790b46278478e85670dc60e740f481b705d61b0448c41b785f606dc2e092110f961f1421087310fbe200448c41b78b76141c28e81b71246246c2da849703364c324f0c5a314520b944f08b07109610a45b489d913c6159c210850724212786368841b162a4a7440b901f0ace21ac022850713c128a617f85a314522c1c42591b494531b4420d8b15253a205c80f856710d6011428393bd13c32784a4c8a2893c32784a1e89e296f327c43828b790722079478e891b0a3a23443e587c50e621f7c87c89db05f607a44f9c2eb100127c638289f305ae2d3c4f849f38e0a27cc4f846e38b462eb428e88d11aba1f1437189d8975b24645c9891293e3168c5d68b0726b21b4420d929d13e12eb62dd842903361b645cfc3d116eb42dcaac4b079412159c21092110a2e285a4f9c1e50b4627cc583891515be27b2583d35916ea23443e287df0806285a4f9c42b0722168c0d692a3264e041433c8b0726b2106c4f985071e012e6e5cd83cf07a20c7c1338b9f005e007c02581c0973f0e7491b43bb85d6249a1abc6c903260f9ca978fcd299a0eec187869b0ca609841ab4b9b885207a417d8b8f1f162e6a400c68b0d1218ac329825f189a0afa246c80109192e7696f820f1737056c8ad4b918a3a145c4c645cf8b46173c5094b838b46028c28e8d2e96eb4d6448d45cf8b9e249a5b7c5071ded1196232917896b70b7c3c54b29882e10745754b1ba69e293258cc1512a4923f683a88fc8f37075c3cd4b07a64e28649548a1696070fac06f805515fd0b4e16986fc940309dc5004afda0ea2bf257fc7832a660e3256fc51d10d5280691680288ec740149e790948b3b10ac1ca859d25791c6693589ba8c73076438c87e4845f43c431c80690fea1d8c117474f940243da2f1d059228a1a6c3a78fd91e7e16c42f14adda08e4bc471f479b8fd22282244c51b00ce1ecc3cd9035091243fa500d01b0bf114165dc8add12f228042828bc091734e8445c450f80ce143a528d17d22a928de0288f50946b325c517ca25010128b636883ba944b01340288f52939b4d644c548f5a0ea23d24d3d07515ed269683a89929347204c8b049a18aea46b2282c6330a0926762ba918c932b32146d6822b1ad125366d48ccf01de322a48fc6a10ade491a38dc51b0c66019c38d906c91bb105c9e148c584aa082497b48b9a632097c12a861d01c5227e211910488ff54ac1b942b1898a0ac222bc47f08ad19163228faa88bb009422e44579de632cc2418eec879330141e4445588aa115c8ea480b8c96202c3e44895801a47b241bc4e70139202e36c8d6a90132e0c6c947ff99323c9c05e47fd924233320bbcd411add013e0278177073205fc9f4468f8d1e4d823fdd2df25c20b161628ea6842717442e992ed04251fbe00195708f4709dc138479f806e3fc40a090888f3b024415391e281db03b46d3476d8ebe08123b3c03123b51d0e13b80b88dab42dc33c8fbd22a61b523a0c1f903ee174c909472b8b1a3e02388c58d22fd1c3e2c791a28dd3041c01693628dab188427844858a36301a195d28b065511fe23f8eef090a32c223fc47f090232d214ecef51c560a7468346738ae209ba042c00d000a02122c1c5831edd1976963810e8cb316c48e341cb8b76559a0e0d1430395039604b81c101c903b60768d20878b1a441e280f881db03b464442c59cf20b14695464f9ade0a446eb45319ffe3e7c9fe819b0ecd14a632682a323b1090630b824089cb05e467f42b182160ac405e44878a3a121a256c607055e383a243c5110a2e267223bc605230d10561758946880f00b49c1440188022a4c2098a8884db103c13644018802101c54343c9a55e302c2868c10867f14344d143398c662a52181c633148d03063258651018209d2136c41b152506f6328876682cb4c6425e867081f3193c36f40798a822bba024c57502a20612023c33d008e058c024807901f206f40b286f10dda1bd483a8bb504ee0c0c387827720ea2ed418193d104da2f0c93480a906722ef49d386331b710ce62248d0084db09dc18193d10dda1bd432e8bbd0c6609b491792eb1ad50c0e37886ed0dea09dc9bd8d9522f214ec88c854d177a18cc136922f1b720cfc942426d88920c048d24165a0ea2ed40b185b302ca455c13683c902c609dc8158339177909b613b852908920c04a3d84ad1a0105962b7827704da10545e186591abe05948bc8bbd060618cc77c416598e231bc2d9856f0dd63844a498531005a2ef47788cb70c6611dc0b291be882b15bc13685b304ee2ef419c83c99e7219ca19cc633016616cc2b788cf11a61a6c37586bb0f66) (ReplayFast.packedGroup 6 0x48d405a93411132225c27f889a80ef07543e99341022e49742934071803a18fca8782ff02a240141c48061265a138c038807725b614dc3f480c524a61d8c44888971fba224a062c0fb1eb2031229bc2ff0fa61d9c45494432152494c89884ab2725144e00e80610a6e144c2d2c4450549144e29b84490a6e1114289459d8ace4262289c01d0712543c03091110e4a167400e8061265a18fc11087750a2516762cc858f222e1b7437b4537803a054429b84ef0202111c0e445138a26060229bc01d0c7e0e24030932d09de4b6c6bd87e920ca1dd4289c2df26b21e2c59e44ef803a138e0a88573031111369088517277a256209cc01d265a112c1fe85a3089a259409c8968889b4d6416f898d1722489a1c4d05d00390cbe197897f07ce25ca197c3f5107d0c9664f87d30a6d0a9603b93cf02a216ec0e490f501ae17842f586b9170d0706412882d1fba20a20dbc82b1fba20ba09cc6d12539031608080fb0fd20fb2030c01d00c20ccc3a44061803a054421581c90186162493383990f06404499685a30b7a1c1437080c5120a01540308fc726a24a9c226881b0ced0186030932d025755944b940c58b7a0074655870480db05442158fc5039240445a781390b2e0e640c290bb0316153c1c6936500964b3c11c8b0301060c1c95680330c850186215926707321e0c99681510b3a1d8c438874d1b4206240c5803b06024e2c12f8cdb065d00762de870b068a00740308429033647940a181c4803b0d1482587c3206a1ecc03084290336543c36c83d1003a06dc062806d09c6448478f85f90c561a6c09485b32a7645e479c8605054a4adc649406d80c210a40cd950f0db20f44062826700da0d1482587c50fbe1f2c398946d003a1b840db88c1117a22fc28e91e109c6472c33b82fb13e2030c0f581c0818b0184214819b2a1e1b641e885bb16e901b61a2904b0f7e400400e806d036e3dc44b84061803a0d142b4806d0b46412c3e1903500c204bc3dc90c5179e3aa2030d50f0b4606dc1a28569003a01b40308971205e25ca00ec6ad085601b41a280c52a1e168c0db812f0f72412c3e1812b0a260e5c3c1832505f6057435387b30b663c7c8918ea90d3618ac02f806704be07b40f585a5291e050400e812121c613bc1c445a59c9e23948714513a0961f0c09787b922461c6ca0c4325a0961f047ec812f0b4a1ee438d8b7682571ecc836898c81b711946fa85ed0c7e39da062c6ad01b60d14a8781b700c3412c3e287df0f823f643df90010dc214741928061162a231c461870080c30c9428e904b0f8a1f7c3df90010dc204ac1758b1523c2231c461862d0c621be433b87d50d9e1b3406280610a250c9682587c11fb2168c40780a305e62c7c5d441a99082060206dc3452a1e412c3e08fd90f7e40040ae842b00da06dc2dd85a3104a209c420895100021a9c2e7819b0db2419c19283cf07a2030c19186b312f61be406d85850c721ef40d480a116ea0bec79294488f7b1b641e881292ab211942f890b68e031be485587d482af51b40cd815722860ece13383b28b9f2c544b945a587e216921a2c855100e1ef421485cf03361b641e881b70b761b842d188d10a3a1efc3e187c520021ecc3ef856710ae556485b82771aba211c42286f90faa16140528701068a3d1242bcd5d13f1215640387bd0336173c36c806d0b76168c48c85672ab216f421092111466141ca5548078d5a1ef233bd0490f8a1f7c3e587310f7e400428e82eb0cee201c3ea45cf90aa221c82d85ce90ab242c3de90490f8a1f7c3df900100da419c061856710ae215449383bb0a3a201c5c187d49217416c443c1b7140e242c82445cf80da173a3decf1d0f791f568f082eb0c6218b43ea86f88f7b074c50b43d583d62e3a170c3e117d501b6a3e81b72a1e0b8444383d50f7a035c82587bf200201b48f286ff028647023dec67920961f0c3d987c11fb21efc80085690b4601b40978d3d203a1afc37c8dbb0b0a1ef2443c1b72a1e0b8444383d58b76066c21486d9109649841d98ff9079e3c4c34983d52a760274aac4887836e0b842d18b0708361b4494e89fe85c31ab4951932701860b8433c904b0f7e40042d186b3162a21046e58397167d0b8699386792546030c99386ad036e168c50182e107c2221c50c42e1a64e4a8c356842b16de2dfc17089ec96ff1ab421582ff035a3bac753839708360b944ed4b6f85be4d6450c8ea7020a2dba443c507110d280e4fd8a030a0e21aa036d04b0f7e40047b8806c87ab0f541d94b7996f227b41f889fa96f30f841f289e893ff27fc5068fdd142d2dae7b78e2c836f06dca3e4b358f9251aa289cf1523ae144a58fd05323ae51023fdcf671c91144e289914e8f9b1f343fd4acd8d961bf44088fd921223f9c1ab4a29827e0da24f9c7c30f6644843158acc836f16f40db404f8746013a242c0e7090919ce2d5867281cb014c07249e3a1b61fba232c6ab08c91ba611c86e8880f03ec20349e199564a0a23bc4c908ed061e8d481868f2f1e5c0a04549a4021522167c36b059d248e1998b1e91f7163c5bf45e9a9d236220e8cfdb03a1155622288fa864f17a419340638aaa018a438c42b25791706199887085bb16ac8ca41b78e0a06dc2e082dc90034e6c15a86ed01810b7682587c50fbe1f2c39887bf20022c547b886f90dfe1b1c1fe88011246)) (q (ReplayFast.packedGroup 6 0x8841088f910c4a3d4a1eec70500060ea42ba85ad0b9a0f7420891d326050f763828003075215d42d685cd015e0f74981481b8422083c2ee800f0659203e2128942900f2e5c4d9414d829a240c82f48039c9a108481d881322811fa64d68a3b18be29523eac3f506791f2e2b793748f7b0d641ad834d162614ea29ec02f0cd5003600c800c882315cc29e8410801b003400280150ced1e2e8fd87630442476c2084763a3f615cc4018082844f26541148227191d094e31f82528db7324c92f89de86a311240ab42538c6a0b943604157883e080c7ea400384a61c0c12984450ce2000c1d1839d072e0d4423c83cb178a15c44b781030b560bec0cd88591eb6414493086db02b6055c38b84eb24f207ac3ae933726710d4608185ab0ae20d445488a411366473c498435186a215dc4d58c4f13810d464948b8b121d094e129819b08521c142d986d906a10c0e2b386bf0fee407c8b485c284a7094c001839706062a3c52694170e6b41b4554430380061cd43b18a490a22167c18184508ec7000c39a83971482159ca9d869b27621afa39ac00307460e5ca6490c88e671a6c804425380060e8c000839704a626ac5208a4d149e15a41c3c4212209094e399856704a6051c62f838715211cce54789bf22ba2ac2129c9b3113e27020e0ca4f0d4216842df8a468007094c381800303820e8c000839d072e1ccc2148731008d1cce129839d0382011c2d986d900060e8c00083970e62066c1a8c3cf07460e741a8473193a22bac22fc14b08420eee7b888130f6640ec9328f1e84a7111400181c105f60e8c000839d072e117c338833d07ea040c1dd812f04a6414493081430d9b48f438b425384a62bb21ddc9d314260eec42c842109d63ab222fc1c1074600041ce8397067a0fd451c8be3025e094e210814b0bf23fec4a74003888a094c38182530002117c09780030d364e2222fc1c107460e5c8f48a1084a711140c781c105f60e8c000839d072e0cf41fa82530ae2040c4b786cd025e16ac2b885b7289a51b40d9879327121cd434d8f5d047a1c5c7d090cd0b32003c08e912f222611eca598d9b08bd1b368f48a1284a72f8c51c84230ade3c6a0e0c6cd074600041cb82530d9a0e8c0008397031e497c82487bf1eba1c8435081c084a7026412985690132168c2e187c30f66094c09790a320de2bb2129d1ef13a5000e2d986d905f60e8c000839d072e000a11ec2531f0a08f2366c4450b661b6417d83a300020e741cb873100073ce47278003252a1b32001c5b31e721b646bc800322ee4e6433585dd005e4e9c93b40038db2393c2d98f3922f2259cabb8003000e0cb42ee821701c60962398c69b0e43159c7eb8ff68e0346ac1c1453d8fa6327c8ed8539000e4ac458944118ae61f4c098853d162604ec2088f0e8d13079c2b981310a761f4c01e9183056a1a2415b46f99c4e449a367d54d1ef11b360f381eb291e4ccc8c146b185423dca2e7c13d0ae60da42e7836483eb0da40fa83648d131324aa64677a8da4dda321c455268118e61638d828c6342dc7b184f68c5b15a47f787c3206a051c0b745cf86a64ebc29e41f586a632fa009c319070a07d400993e283eb405c134826706324c7c0fa836106c604fc09b86b11eed07d680b8267202a51b40f981f502be46722d2c099245115964e38fdd139114de24487c28a2702644e58ad7214a2b9227fcb1515ad13be2d194db0b85138e3198af0891b003c8d0444d8b46433c7c48a08871316d4a3c41c1a0ee284a0dbcf711391062e64f87670315063631a8732830b0a7c344412b891a3dc207bc1db03aa0d8a062c721057d026600e947c80c31474a14404f85c64e7c6d2401d80c2111c00e804f07460612030c01d02a202640e480c300c20b5c062805f01ee1cb43e29048818b007402783a309c5018600e804f0746112a027c12b0892007409580610b76013c02f80c480c304ac222812b0892026400e815103920184996818d0eea322c6d480f11bba13ac6f1418d8132063431f82e31ed506360308724830b13f404c40c5818a0262095c12b0132111c27e413991de36c2095c061003a054493381c91f8a04ac277804b0c7e112c3928139043e00c4a2141398132039c013830682573f0c00e40f78a3a03da062c01d265a0544468851d05d61f2c8e880c31afa34c4166867b1b190266030801d265a05442dd85a32a1e0e2403881c1018a0e8c0c6812b09de01d403d8573030a407409a801f03321ed40e1927924f619e404c955902720914712413982721bb415d418d836e209a062c01d265a01841c48071038205442dd844d031a03140bf9343088a05e40a885bb24ce07247e2804b003e013c016803108923312062c0c5088e063400e815103924cb41c4806100e21134392804b0c7e020c018821e818b063400e932d00c20e24038844d0b46112c96d82e50c7e4d340628e470aca080c4c2418d831a1124277418d831a11140c6801d00c20e24038872502a24cb4226863f044215542b98182889b25444aa8fdd12a5063600e807102a2168c0c48563089603161fe844c80ef0544888926703921c942c7859701a6035c03b822080e300740a880710ae62422038c01d00c2144c03885a50a2601c400e950f071201842d185bd088a18fc17f93cf265a0544888926703921c942c7818d0b2e034c06b80770442) (ReplayFast.packedGroup 6 0x78c09486630b6613947d4804b0ac6044c27c82f5062f27941ff8ac285eb168c90841e38fd229820b6c6d928d616cc8308e4f291e14fc1b382b52aee0f1c0878117106e166a0b3cd9505560d3c1e54157802a060c36c946b0cc616cc1cf833300420bfc3818e4f0dc2000c1d7827705ea0f2c15582a906ce04a4a53805f02ae18fc7d484e50ac6012c08984f9087605b40bb8ceb02ce0fec38f877b0ff21f9c36186bf0bde1a34351416d83c6168ca88415782ae49442b7953502d90bd62d9834d069e14fc31f8215aaee08820fecb9315d5078e508835113a1060e00a802105fe000c07883a882372f1499140f18db2393c2d98131210a3ce423b80a7807a2daa010c449002a1c0c01080150d5e111400a86d91c9e029c0108003075e09dc078819b079e0d3c828855327d503c61c883330dc210ec96a8de51b9e0fec2d9877b0eb2078c6b88359291d029e01080a701db1abc00a40a7888a005436c8e4f00420e441cf800328d6029c5e283cb055252a497092db25e24b7c9af852b044e0f246b940a78b660d3c1a6853f1b2a52a49b68b6a804311240104053947644ac4d6402181da1a6c0298399084e005436c80030e061bcc37886ad1d72029c010811b02fe03c45618b551b1e1dda078c95b0b46485a010c6ad01b6060c1e783770041036e59589d714a6452455a4021878e1e9401040a781da000c00a86f11d7209a402986ad0df21c0c1cc842728da036c05382f50d561a942f680f106ee53643138bc50a5613dc1e48dea81e352a4018863f01e1036e0768003002a1bc475c826900a61ab437c86f30e06109ca3683990db21aac35285ed01b60ddca6b94d90c4e08345e283cf09ee3e3405b8c7281b71a9475c826928da1aac2f686b70db2003406d838f0aa6057c23694a881b71a9475c82690db20f1c3d28679295253c464f80da83070f1c0c1866b006a23ea0c1cbc51a6a1f4c9f784d481db005436c8e4f00a60e6435680ed05ea44bc0a085b30a7e259c79c40ed80a61ab400a87030db2393c213800d0732000c076811b0b663ce4043817f01d63c346ca417f92ba244c4a8925f1279046e51d892b14ba336453040ed802a014c1cc84270006046c58983cb1e7203b41548c571af2021c0adcc93044e35d208dc01500a60e6400183770b6603b636c8e4f1e72198c0768d311f36046c0fe803101e30b947b540ed855252a2029c44900a5029ea7880c480a7000c0538dbd00a60ea499692d527ba11146d48c8b1bc613ac70c8ddd0ec203c49a68dde814f21640298003088a4b5438e80ec80a7000c029932d0751014e00180a71b7a4b7c0c180e127ba015c02985b9088a0ea42b984110ac24e4411040a7888a029a08dc2b5056e304c67491030441029e00a86d900060ea405383cb23ee1a4c34440a7802a000c1d486d9014e4afc970886f1c3253047de87610c42046c589857308221e2c0ad932f057d046e1968007029e07f42b0817f0441029e00180150db2029c1e7811b0751056e2b986630cca1bc48428f7b18f1046e2c985730235029e001881b0752005436c8411014e1bc4842939902f217dc11040a78b661bdc7ce848d221900563828103002a029c013932d0e0a1ab40018429075241442a9819b0ce23c843de81a302b5029e22480a682b716ac10a40a78e0a040c38285ab00061c1400a932d085221643568b9d20a2154c0ad83a9014e066c10ac5b70f7a3de499c40a7a86249e4a6983cb069e0f7200ac7050206000c00a83910732029c0da81e1040a085455a9167158908568b68b2d1c423392102c95122ce257a0f0c92b1476473c53141b5935a244c4e1916d13cd029e00a83910e0a078410280a700ca06d410a8ae3025e0b8c8f9873b0e5a19c427c8615229e2c2428f8b04842b07840538705264a268a0dac18f00ca031c2b781b4814f08140f08015072208540538940842b0e440c790ef12fe04bc212909e840b078400a8391040a3bf4527891f147d081649789290f9624ea0f0c4490e0a00542138391073207842de833d040a0b8c10a84251b5108564e383f513a5081648b83f5124d07864d8890f138226ac7998425102e085488241a3897a180a0abc9ad1366055c4d54015888a005208dd3b31a61008e49d880312610086070843c802b112400a83330e0a000c1d78277087600841a7835906ba1a7c31f81a304424b546458db71ae237946e78d850046078434687570eb61d7c39f877d062e0fec08d8204834708441078f910c4a01647a94021802a0ccc00183af04ee10ec1d9876325aa322c69d8dcf0042068c0f08d7106b60d346f283cb05520a9c6f0894d2581068e96a87570eb61d7c3be83f907f6068c1028d850e3b4b846f142059916010c6f18e190ec2377c10290550e391d8e001825287bb18fc110835b1f410ece34f801481db4b546c28da90592348a00ac4490e0a000c1d480ed002a15d420885ab0e0100560cf8014830736f406e4015802a0eca076c70500060ea42ba85bd286203841ee92d5104a060c0bc80ed104e1d8c529916d1569209e31f8f31249d1d8e1fa91412116296a0c1c0030e0a16f41d483dd104a4b542ba943101c21be4a3685b70ec632540c1894d27663ff40a79286904b24ac4af87d512a11d8e3828003075215d42db9029276a1d8a1eec705000618fc2d683a90aea0f740ba8179064a))) (q (q (ReplayFast.packedGroup 6 0xd163898c4a84230e7c3818a53042a298a096c43d14a903fe1a4839707462842030c4e5073a0e7c4d64015800603fc00a8397073a0004030812d04220c8c5e842118f72026492f8ae4825b24c454384ed151d018600a8001073a03fc0018061214a0c8c097898f0e362fb2030c015000203fc001806108822a6a030c0ff002a0004001844103a62a5200ac0ff002a094c0018061025a07041c88b3712a641243e185b309122cc20e0c003038208445a041c1813207043dc8f8683832c8492f8ab8825b24ac52b84ed14c1018607f8253000604b40e08061029602642d185692446170c3df8f5d167a451455e41c192aa257404c92f9127904b607f8253000624ac52b8a61208a3c5a07fc253000603fc096839d073e0e4448989e513b627641a285671456270a096c00304a603fc096839700020e8c247809903822724226c5670899070624681c0891f0c8c50d448d8fc2159c04c8b8913950706492891b013248e4488412d8006094c07f812d03820d264f28399166d07060d3809903820e64173d0cf138507068678ab6834f2cbc1cc89da825b000c12980ff04a6000c09681a7038208461918b2a83831f840d3cb410132159c28e8d97157104b64aa895d12a2026491c893c81ff10f407f83a3137e26d44d98567082e1b4453a89b881ff10f452b8a6114aa159c20b86d1004329d452d401584a6000c13b812d0042543c00a839d0722257459b806198762d4200ad50f025a01841cb8001002a459c5f14015829604bc00a81630ade03fc3c987371fb21dac0d380a503820c443a783490056123c60741c1802a08445f940ff9352263c2d482e680c3543c5958b410e962d62010c25300420e744958a6314c2168428e871308a100860018253091a0e5c00080610042473454840218006094c096848d072e018400084e700420c44001844524ce0ca40e080ff1b6907063088f41155500860109239038101860308a9a89cf24ec49c8f41126504b6096839d073e543c4f2412d89ca139ca8789e51472281450d83970b52064c0968a1089cf543c00a83a307322d045ac8b2b23321de459b44e589b627044df89b11e8226d226dc3a3091b295c5318a531e82298221ec39923bd10ee36889bf1366159c46e4183830624c21fdca9b06a224ca1fcc3e1217a28121eec04707c22b821d9c04707c225f21c7c7ed0fee45ac80f903886cf42f44df43518ace18d486994bc869f243c9a78928869b0f8419e432387c2011a18bc989124e2d944c84303907e25fa17ac7d513f507ce0f980050ae216ac97a870085531b2431a856f24861b0a0b7c21902dd094e10c825284d3246c4018980845b26d454e8803150d089e20e84171481085620b92050a8644120b6c21902da2a1a108ca1b0da62eaa0cec3e7033901860308932841b15a4817419d882e2a120c1c441121d018654e806114f105be171820302cd05b6101842102cf390c9708eac82af0b8c49840ff95622a6c1f18a8281db2ac45478803137d036e00a8046804329345588a8f15363fa45414015802a2fcc1f08bca802b0fd41f38baa8007000c07683910d5a0054381802101fe055c34d80db02ce1c846c789e519ca2b0a0b3c30314c100860ab8015004203fc07686ad0722059c2d9842705fe1b6400186f1030605b40b7869b057e02c4335863f033a0834570812f0c6a0b946a7420d828e046c02f949b0ac62db20cec215278105be34d85a302de4fbca78803108da045c2b184f9294505be34d863f033a15a4825811b0f86017c3d99035284605ba0cec19d1bf2273a0ced0490f861ecc36d86bc82db05b40c1d3ef29e200c408781170c7e13ac6f8416d8d3618fc0b68eab149905b60b6811b00be45a439e862d148d05b638c85c682cf008407686ad02ae0bfc00a80030cca50f405a8c3f057d03b607f8003075203b40ab411b932a089c640822d1ae903fe00180ff07320e7c222841081ff111408d80150042000c3818399073e4cb40ab82ff0db251b4aa992d504d21bcc37882bf016202d430485730d4a1aac966910d0a7205d4863859327664d0c33b85ed08e601742b080d101fe53041e48f00823711141cc839f000610440ab801500420bfc37886f3073251b4381839f00060afc05a816704224b8410792df1f22206c2ef800f02364df20b3c63f259a08820abc44502ad056e27884f308de3ef20abc01500420bfc001870302ae1ab41c8839902b6036c2d98f390c7e059c1bb83cb055235e20b3c6d91c9e16cc79c8167047a154c2a8854f0a9a3914a36838f064605b4087811709d6149c31484e71e4a556400583c729a905b605881411b29059e29e816c82b7055c72283910042005417f86d91c9e000c0b3837716260f2c1e78f3904d20aa40ce866318ae4b442ef820d0cee060c6bc815a842b10944e841e394fa074c5414183805e05b6abb853e82cf055c1cc8391002a008417f86d91c9e000c2d9823d1e7215442a9838f0c7e0c8c0b38141007614f41104167a91e085429f415780420bfca3680150db2393c0c18e0902ae066c4259271279e0f441e7809d01a60d347ad93410dea0afa0abc0150db2060c704839f00420bfc381946d1c9e000c2d9946b02ce3a940ab92d502da04a409f81e305ea043c08b80c309f20c5c446834f10e6034218bc9e50ade0c5a1a7c88d156e2afc26d8ac085eb) (ReplayFast.packedGroup 6 0x2984531892b14ae1684435851914b5005610a806100060054a8780db17c62bac1298bd0845f15cc58c416fa7c21e6a06dc061002a543c10a800302de08bc16080db16160f9c1718b248583252c4d4825387ce3f0c023422faa1e2bcc06dcfc301b505bea87816f045e0544392911124ce07242c781511f861e0419494f7119d08bea878b2916160f9c764416f931e0b8c101822f17d900560308015150e2a3c54885a115be24c200ac00300c20854129816f002a104c1018447054b1c94729416f84a60a940b7921b05c6080c2b990fc82df104c0b742a59252139c7e1892e84a724cc1718203045e2a52116c44721f90856030800303660854013936e842b01840d984390c6a18fc9148dde84232b3402341dd8b522b32030c0030ae601840aa880d1f8e18f48d680270e0a16dc2d5863f064a479c10f4061a65a000c1088061004e2b1451d870503ba16f43ea8ab484234cb40018061004e4b54225870503ba16f441281a7031e248c8a38b2c83bb15cc09e81f32365069e4958a6f14b5018600181a70ae61c142db93b3088e01841bf41a788961c1403bd0b50ce100565278a4d0b420052030c6b10b9e104200ac929149a18d428e8450800700540308103074600041ce8397000601dc0d38099008e0f845e8845f1435069e0d3832315e6286c2b793a528e1069e0d387b903ba433c4e441dd8f7248e42b241a7834e05aa03bc077002a018408183a300020e5c00181c1137e084454d41c1825a159c0e08441174a2a320e0c56702061c644dd859f11cd04b65438def152d01de030812d002a0bfc05a86652412092c03b8df0834f497c289416b943611344e5412f8882074c545412d802a03fe081870480ef018400a82ff0006482415d82490cb901c63418dd480c300540818071000601845a0812d00ee27940e0839101db2cdc9498c4a80ef058c1cf91fd01fd0186038801500c204b40768077025e05ac1c88635176e1b44508841721a24354409854311d105ae1fc8046825f0054030807101da01dc0018a1b0c6a15bc36187ed200204bc1c88f7117a104be17f83a9264e19e43714077873e0e649e7807681db01c4096800301da04bc0a3839102d62bac5b289d082d7000c097814707224e949b494dd269e204c3f68a1102cf40ec7614147808e0f741f093c6825f2bcc50d8635028e15bc36187f7071e3edc1c8816b025e2eaa076c071025a0e7c1cc804701da0f843688b2919762ef2076c0710732000c0768bd080e30054096807102ce000c0d390490f7e40040ee82e703820e4486790d1156d07760e98b3c834f0e641cf81630b46159c0d390cf156a3f7455b41a7834e3e2455c4167a14204b6001812d073200840b383671535008652b89ad0da215bc20d8020833b26b49a78a3a82cf0054030812d0732000c2ce816682db159c9ec4167936a15bc31a86c30fda1fdc800901f008a2a5ca1e8a9924da1eda096c167073e000c0968a55150e42f44d9412d82ce0e7c001812d0692295a096c01502ce0e7c17f8003025a2d9421d41678006059c54d8a8f082e000c54d86d115524a4c65741678006059c52b8a5514a61b4420b83110df6204c81d83710a8605b20b3c16700062a1c368841b0ace05b638990d482cf000c00a82ff02ce0ea400a93cf00c201de222863f05fe0a9403b412d888a04b20b3c4390842059a096c2e502d9018600a82ff00060184a87812d16822d640c983e7033a0e7c1c889e5166e1dd486888111026424481d8a2d22020b040ee419d96b20f9c19e412d80060184a87819d17e604b41cf839114722d945f1412d800604b20cec00300c2543c00a82ff033a0e7c1c8821507ce42f4508841b0f9a080c2228e58842b286c4018bd0833b000c030812daa1e036a076cbed213a2bca030c12d033a0e7c1c8841b01da01844e08a6315221dcc8a640ed81da2982030c003025a06741c8821500c20d1452a4215825a1b2c0ce839108360e7c10a8ca9136508560ce83910ace04b41cf841b0406085421d416784060b940b34215a202423c3f6909a84231104547419d825a06741088ab11506247c4df42118ace084484c8a628423159c7a0909914a506760968003073206745478a771e822a420cec41b09b606745588215150506762b3819d293e2aaa0cec5670d963d044558a7c825b000c52b812d073e0e44116412d80062a6c0018a9d14f2295c3509459281d005600a8703002a08441d18001073a0e5c0ce812d0b7a000c1a68a0922ce2f4a108c0150e06067409682530006084417a839116720f9c3ba8a8485eb094c00a812d033a000c1b5821196862cbc0d3839122ce2c820cec0150e0600540ce8445074600041ce812d0b7a000c19185bd05ea052c097821124ce1b32108c12f0ade459c1088af485eb0bd450e419d802a1c0c0ce421188460ffa0cec12d002a094c108836b0ae216ac270839f033a279a1b5c5bd008e0f9c1f08b2c84230dac09680150b7a094c0018b43042215c42d58a6b10261dd48a042119686276c1cf87d5164104b600a812d04221c0c1d18397136615bc0018a870002553c5484211802a1c0c00a812d088a0e8c000839d072e000c23c821108820c444e083e3082e3b02108ca9d136a15bc1c3412d802a094c0018a57042204b452a87030ade0e44529954f14c5084612980150006295c1088349935a)) (q (ReplayFast.packedGroup 6 0x5ce0de827481f316dca188d9b27ca05ca071c2dd0bba1ad407c81eb1dc24c0c2d585710b6e50c40718a3502e70e0412e41618b5615c46cd88c504bd03e67d085ab0ae228d49d040e180b21c142b8802f00220bec00189a1260e0554129813b026a112c33893df003e03040f6823501c23e8c347838a81c319c42d585710b6e4c6494684bd096250c405782bb0136166c07c85dd0d6a11d40b940c18e0a16ac2db801105f6053c05781a3056a482498c83c501810166017801105f60136001863c805f000c382802f00b200440f4807b0ae216dc17d81f3029e4c2c07088b9115e4f94026915881c307a400183610662048c9f288ae80f715c40da40598e0a004417d800301c201ec0a781eb155e01620a7c5ab0ae20584002870080f70384382802f0b6e004417d80030aea4dbc1298049133a054403d934327be04d43389219003d0386382802f0b7a004417d800301c211e422583fd045a08bc0f681eb00b246f431d86190c36053a117c16523760d0a116c215067a0f9c9f9832e82cb4d7431d93a7270103862d685b70aea4dbc2e6943104a601244ce815127be0fac03d8135003e0664070849b0bb6177498a40e18b5a16dc23a8561276a1ae434a92fc805f1c1401780e1002207a417d80030ae216ac0f988af25ee186430e8a2f04a905862d585b726721b3c1c1411d94ee108c51f40e1805e000c382801105f603840b081eb00b315c408e91bb276a05948bb8a251dc2097402c8e5682cb02045b9411d8ae216dc38b8fa1001e04746cd847b04b9058600882fb0006095c9ae91bb0c4a189c0a740e1805e03840078705237a1c5a070c01105f6000c382844b085200bc0b0824d046e03820b0cb8f25c6225404093dd005a0afc6748d3081c32dcc30b861b1a6203849e680dd012e41049c782ba829f1c5c7d0811d1ea500be001870500220bec2ba932d0df2094c134802f1e5a053c0f681eb02ca0582106c94112f6496c4bc4165a37608ba0b0c01100060bec382802f1e5a15d4129932d0df2053c0f581ed1f424cb437c813502c9053e00182fb1e5a15d412985b7171e095c9ae807b0c4a189c0b992b3029e007c13382b7056a4a1c9c6402f8006004417d932d0df215d41298269005e07540f681eb049a3e340c4814f003e099c11691bb25623d2a017c003002216dc17d8575041a4cb437c8253171e00bc0a7816127be25dc13382b7056a4a1c9c7426983d23fb43ca93df003e099c15b82b5250e349a117c355045d094e03a8ce2845f3e347a5826723e1059600f8267251a4a1c0b2422d8ce24c6418a8f6f02cb059415d4215925e29bc53e402f800615d42db82fb25660624017807502e6186c23a93a728620312106c55f0be617549f242058842203a101c01103c30bec001844a83bb106c49941d1926224cc106890e839b1f0c8ee89f2836b04f40e841a79fa61bf20d2d0f30ea1059e1a9853a81b701845084077895214743ed90f8802b316c7fa40118006005410880270c7a004422583fd0856059ca8781b501b601dc9268755103245b48a68b4282cf07844d6414d931e24949a7894a80ff106c859406589461fd2011c933217a243a00ac01100060054013844b07fa008c032807f01b6000c095c02709f9036e102895f03ba255203fc015004e000c2258023085201fc55b8b3922da254a03fc4fd2032257a032c3fd0006279c4ec85a92282204440b8fd921223f9c3a990ed138610a44ed8fdd06ae275a011c003002a009c22583fd034d005603f80230006004406d801505ca04ac0328da51c76059c2238d1f05a23702095c98913020f9c9a691a4802b036c03f80230006004400a831704d218d41f391a481b701fc00880611232282420d8a6f141901fe01180030e0a004409580db029a019403f885902cf36fc6439383080e00bc66581a51a6d01fe03282e51b4a38ec643844700fe188c6e0414d85522622095c0030e0a16dc2b887a081b7018448c8a1305ee45b44e490510aa6458440a87df21f244ec27c8a0f0b5a1732030c2031ee2108431740238022008c03080db150e1c4c5db40db8022008c030800305ca036c2108203054a111c56e4061936a26cc20b90d110261ecc0b3402380060044030802305522a42011c061002a008a06dc0151252053449d4061921e26cc03080c3018e21644d54061884204aa00ac203059d0046108802700220184001844b07fa10ac00a85bd260e01dc0d3818f01b6257c0e68b4281b7036c8b68954802b000c10a950f002a2d644ae80770326451a10aca611566298a108c0030115055e5378bee811718fc9e5401597e6263c8b68af2802300540018011004e112c1fe85bd042a018403b8049034e022c06d895f14de2d4a045c00300c20044013844b07fa25545378b3c80ef2ae45628a3b0b520f9c566833c802300542ba85b7011605449a180770021036e1f3813d067900460018049133a00bc74280110105022e0308215011610e400180db15ca2bb41f38635245250d206dc4211dae4a3a045c0150006018404580db150e055c31a841b1fe642ba06dc1510aea16dc9a180db05ca080c11640db9d0a21849f084170c6a3b52045c003002a0854030808b088e4dba045ca410aea16dc00190ac802b085403080150116036ca878b4116b20f9c2d48027000608bc1fe8210845f2284452822e81b7) (q (ReplayFast.packedGroup 6 0x62c0a7807b0b7a0044001811d0d5e54ec0ab857d0b3e26ec8958a48845b062c0a7820580f628fc0ded4c91361055e0ab8a411356068e7b884211fa5055e0d1842503ba201ca4c87e8823b04740ab418b8022000c1a5414f81fe01ec00882ff00064cb4225814f0b6632ac2b980f1209a1bc435280e500da51fc09a953d033e1aa443b887b003d053e00880ff00060bfc22583fd00f632ac078873314f905362b38a7d0a2e484203dc07b031605340a78099037a412c3dc87c309c6448a0dec5a3013255944e5407b80220bfc001863d00f5053e354814c80f7053482487c3206a1efc80080ff0db2062c2d985a301320ccc00882ff00061aa439081b70d361e44a9d807b10821bfc55b83fd029d062e0a68011000602640de82ff089615cc0c585c08407145c93a419f833e099c73a41cf8ae60044001869d28fd0706008800305fe112c2b985b3016a199415f808b03174cf421c40e58022000c17f844b016a50f40c582bb2aa20394484414d829a159c00882ff000607040d681cf0406074c54a934f148d080e4d589b5289e4f5a0f0d4c9148d05360a681c181fe004417f800328a20ff40e08665287a19e42b386ff10261ecc3618e990cfe3b8a0e0c01103c2000ca288429039e07020f9c441148507860e781e103a6291c62f8a8a83c343244d541dd8ace16f44dd87192a29073e00881cf02a2401400193cf05fe112c21483fd03ba4f7c3f941cf8022000c0e781bd05fe112c1fe943303bb159c389949d0399074628b90b2839f06f40ca41cd8e262a5428b80e2837b06f4008800305fe18f407f8333233601f49ef858701e215cc09a8f5f209a2dcc2ef8f8d242a1e5c04b8e74837b004400182ff0c7a248c22541b58db216cc078857301161bc475c82bf00da076413385590fe5062e05a86652a76062c15f416f83aa05ba0d3c5b1026103fe07f8010834b168c80641a3a9b63fba07dc10901f6190a0cac01105fe000c9b74183883e069483b41658ace21f442081cd10e50586187831b077a4d049fb4157947e33ec541414fa2ee14f41ea866a82871214243833f133d04ae06380cb1495014e0298a3b032a295a07cc9ab23d626d2070c9bf14360c8c502408b8ae61f4c23691db026101b62369281057d01861918ba2809f00740e889330af6105c0c181a7125d00be0f490d1102640ec368841723fe435434d862b06dd009e52189ab09da24a2011c56f213500460278003002210ac045844a802300443818003004603840278027025618d406d856f0d861fdc7db802f0c6a01847f58bd0805f41440a19330804f004402780e100061c0c996802708561e0c225802f05f618d43a6806d0bbe1794475931d2a01009e02780110e06038401180f9005e0ff45378bdd009e0044001802301c21c0c07c802f07fa29bc013932d029e2aa45f68fdd177a01de0f48076829f00443818b5081f34cb40308bd1083629bc5ee407782ca176c2ee930f0de24a2a027c0110e0601dc070804f029a03e4011414d8006109c31e808b805e0bec04540f9983e29bc580404f80221c0c070802300ee000c5758421009e04aa071c56708a215ec86a406d82ba10ac7e281c924ce4044581806d1d890386011851d25861efc3e290010fbe1bfc87c80e280470044381802301f2053c03b80e10006004441c898f08360ecc8a68813102a1ecc3b287df029a10ac0ae9011169e00bc0e482d70c6a030c34382d50ca6080486e8aff0d361b14492414d804603e44c7841b229a204c81d87b3029e0ecc001807701c2261c761802712ba07a47e189251896440431593e681f301dc01180e100221ab499684290e06261c49288a7005d038600887031295008e2de80770006004407c80e100b200740ae842b2022207440f9267089600bc0e48fc505f6008c58180d900da48c202cc9290b460162070c0f900ee038400e81dd1266453440987b320da24da07cc07701f2109c356802f214224a207cc07701c200742148931172e00ba070c929040a159c2d192110a2e252203bc0110e0601dc0708ebd084a29bc5544077802201dc07080f9029e06cc381898f029a32ac1d9414f80221c0c49c40f98022000c213863d0db200bc16b84250c6a1bfc40988150f661f7c3438653281e1a6c7dc40e181c2159c25487bf1fee420449b40e387fa00ba03bc0110e0601da070c4a90a3a1dfa03bc077004e038400184fc80ef03840018ebd01c601dc54740e38842013a070c0110e06038483591e91271038649886a9130d03069db85850afd01eea4787d080b355944a2402f80061e62008c70500b2000c00882fb018206b401781e920c21be42b8814f03e64c2c2a388b927be4f9444a815e80b31c14060802f027a4c1a026c6d1034d00be02c804d00f616f4017801105f6000c22583fd067a03840d680e307c225fc8f58ae281c7055c4c840e18b7a0cf422583fd06064fec1fe83e102ad0166017800300220bec02c404d80220bec02680c18006004417d802f09fa262432d8f7080f700bc00882fb0006543c27e89a880b313f449d402f802201640f4800305f61c1401781ad0ae216dc0f9814f26160784213807b0df219c406093df0a8e057c9f240598006004417d802f035a1c142d58571005e16dc00882fb00061be402c80e1039e080c071915702c254640f681eb02be03e47868f790576) (ReplayFast.packedGroup 6 0x1fc449d851d000608ec179932d149e275406384250e4e1f6c07a8185164d01b64e087f10d5a532452740358132109c3f88003025a01b411d90490f7e03b41cb844b006a00ac022d1af0462135a015c23b008a3cdc378802a806b25844ea8ac6805708ec36c85b3047a086474a85350cd600d46b68dc91b86332c253802a81db000c86f40779ada3a5479b853d190e08ac10e8dc71aa63602036c12d084e000ca87806d072e0c1c00185b3089e1b6497f80ed0ac602642de85a30b861f0c3d985b300ee05fc05181431a8602e478c80390289050e6648ccd051a330a076c5b30db2137411e92ff0de20ae2036d50f20fe16cc36c842728da02642de812d0006112c03686f9028e15342a9938b09ae1a9c11880ed1caa1ffc793880b0a5e050c6784147813216cc36c85bd235e08f43788e55185a42dc6b593b92ab209ac32684f5078e0fc41c28fe50a6218c463990490a561efc3b481430a0a3344106411b82aa0e6421386a70f06000c12994b7023500462b98010825b543c2d980030db2109c1cc878325d215cc0aa8099089646b49a880ff04a608e437c811b9f1a0e3400f83d10aae09ac6b540ff873201b6213806d089503ee07087fb271502f63cf80bc81e3193c0a440ed878e42dc9bf40e5a5363ed46fd40e19ece0d7a06dc47d1c0501ee88c8f3a80ef18fc043811a80db000c1834061924244243fe40459e6e14cc74a402f98ca0e2a008c13b282900360aa92550709000e06d801101fe0bfc0018077035a01b40228703001a307c030801101fe0bfc00181ad005e1c0c006888915e6222c0c986d101c24532030c0db002203fc17f800300ee06b40368703001a307c0228061005e063c03d934f0da22c54428885301c3204484880e10d5e4c12070c1e9268e058206dc00d01fe1c0c036801105fe000c03b81ad00c208444f28b41269e2b0a03dd497143501de036807b008a03fc00882ff000601da03dc00d01fe1c0c030806d0022000c03d945107fa1bfc40987b3004603b45a0406d80220bfc001863d00c2011407f85b30d5e54ec001912d026e03dc006870303161b64017801105fe112c036832103d24c141df83c1056a39ec0559341243e49f4105825480db01ec2b7949700d901ee06d89e480db07f45614061829e0116030801101fe0bfc0018045035a00bc381800d028e01b40708af31756307c672406d80220bfc001863d008901860228011074e03fc00182ff035a1c0c00685b30ae63f1c0e0904d267a46b409a816f011603ec0539043057d01160368045005e03fc381800d01c2011c030856f00f62eac368841714ea2ef203dc14b0022000ca2883fd077501b6017800d01fe1c0c023818b008a01b43988ae080db011400680ff0e0600bc8f494971421011602280ff0022000c381800d05fe15cc0ca8151279e4014484816f0fe501860308bd0808b004400180ff0e06003417f85b30ae603c482686f101ca01b40e781351ebe067c022807d27be2df2022c573209a06d41078e6c805f03fc381800d00f62a6c00882ff000600bc54781ad149a01149a789be805f03fc381800d00f62a6c096801105fe000c02289bf0ade2d940178a60825b011403d80ff0e06003400882ff00062a0c54d89bf08822a3c0d68b1a80f7004417f80030c7a003407f8703151e3dc440987b30e69011600680ff00220bfc001870308962aa41fe856b0c660114a4e8a9a808b003407f870300220e9c54792211ee1004e4da8c5f150d0036022807b209e053403d812d008a168c00882ff0006004c0d6800d18a50536354804480f7000c00882ff01fe003400981ad008a04b403d814d20921efc80084250b46210458a80030d5e03dc83085b300220bfc0d68ab910fe4d1c0f49237211a02ac400414d8b4641243df814d115a27ec79a8ad6829b41243df9001084a13fa096c0ff008a16cc2d1801105fe000c00981ad0ace003403d8cab0ae6112c0e0933d04de0ff431f812d15ae080c56d412da19e53b4590404582ca0534096801101fe0bfc0018013035a159c006816b148626ac8a68813102e1ecc80f8023008a0674a4c8a4882d70594096801101fe159c006902d136a4da4a6e88150f7e1eac02289bb287a26f4283900b0a0226e20b2c01105fe000c00981ad001a055e212841b14850536096801105fe000c00981ad040904b607f8cab01fe004417f800308960ff400981ad001a01ec0a6859f038229fa009c003001a004c0ab812d0b4a168c04c85bd095e22b43e1816b21e6432c572412d8022000c07f82ff001a004c0ab945107fa159c37f8813102a205c3d987ab203e01140b28507201642cc28081b7025a077452e41b7a932296a0b2c56702ca008c0db8a5d152e07760178a8c836f5264a1e8a5e82cb0774a1e89bc82af004c0a7ccab01fd04762b38a7914ee1b4420b8a7514f9004e07f800d00f6004417f800308960ff400980990871004e53c8a7d0da24a74556859f150250f453f400d80220bfc001863d023a004c07f86af2a7616cc001912d026e04a436c946b0ca603dc2b385a30316053c00882ff0d52055c82587bf0f861f140b29001206a1f7c2fc8ae90dfe210428883fd156e1a14006927d0dc9055e0db8e23139d047603d80130316053c2b384ef138e2b5443c88750a91004e07f8003023a109c11683190d5e4c14009411d81fe))))) (q (q (q (ReplayFast.packedGroup 6 0x88402f81790a72116453694371eae122a053c027008a0e6c2b98155241e1adc2b0847300ee1bac04d8027008a0e641cd857302aa483c35b856108e6278495585e10bbe176c2d986e11e22399400f92e9026a09cc29c8dfb097e0c340c0837314e2086c2838a728137009c022839b0ae6055490786b70ac211cc378807793c217442d99085026204d40bc8f7b0442060403b84c910160fb203bc5e10bbe4a6c30980e4808b1adc2f085df0bba17440aa8573195616cc02280771e72421409886f7026a4f242c88e3d1f7e11cc7bd838b250e0e6c9ea82be80ef000c96580270ae6055435b856108e601142f085df0bb601dc15f82b70122007c974929880ff41d40238b2307c22cea03bc57302aa1adc2b084731f7e483c2f085df0bba32ac2d9808b07360e2c12e807d00ee01fc09a93c9250e1b64997407f82aa15cc35b856108e617842ef80270b6614e4a3f84b9250e04940794049809210d203bc57302aa3efc1cd86b707161a9c02285dd0bb632ac15d83bf0f7609d2036ceb51d6219f475b40599e0e1a0478540538d063c22022c665004e16cc02282ab0de2502c09840458de219942d99085014e04c2015c57302aa4aac04e86b70bc2177c2b0859b28fe11cc04d8b0e804f16cc0aa935080430264023401d884a2912008c01105360a6466a401199860a7c6bb400daa1e00341cc83910056000c2de8011003a02642d1817b01e2497c3dc8aca803b1fc40068399002200ac0018a69135e4d3c51e8ad300060044006839703020d444964011805600341c88399072e0044010801d001a0e441cb801105b216740068397073200ac2de83fb00fe030c951401d805600341c88399072e0044070805305de00740a483df037900765218a3f07be0bbc0a440118b66000c2278076801b03ec006830108960ff4a8780fb00da009c00687090602007401580030b660044063804507ca413c09640458d5e16cc61b8da70b4e364c376827904fa35bc66681ef2926365478895191f2d004602280c11b4e03b4008805881db1f2440440c187ca2de48658ad680b31bdc36394e9034a169c1f28ad6808b0fc40088d611e6e152c9e885a6801b009c00e802b001a01141fe85a3115a04b4865805914de2bc2022c02b2a1e03ec0368027003a16cc001844b008a1abc83080c7018208c41c284d702cd03061b48e55124203043768f192211031ea748b34818339543fe86ed1e3101162d980c1008a0fc479b8011986e1bc42f485a6801b009c2b9950f195616cc0aa8011005603ec00e806d1f9e031c22582390019031e00189e11956111c06084d301c903062e280ec804f03ec0608709004e00ac00e80e0818300ac00e8027148624cc4ea87bf254a2a52013c06d003a543c01595650afa47e41ef80c70836453440b901f0ace009c6558494804f0d3c01380c101f1031e20d914d102e407c00e80fb0e1242040f089b880db000c00e806d147a00ac53480fb269e1f644d780c70e1224b2036c0fb003a168c001802b257622b456584af21961efc4f689d50e12259200ec0fb0856057400e802b00060724061814500da03fc53489af09da24b207fc2df01fe24cc500900281ff0b7c0a3407fa64e0074015814d01fe26f44da850700fd053652b814788361b4413182d281ff4c9c00e802b00461fb42ce86b3153103eea8780ff005610ac0ae801d0fe2000c2c481c9038e1d345a7830710e22b4c07e8cc70de203ec514414582ba2e643a440ff828a03fc015814714b653fc3898c9a828f03fc015814702ae07320a3c0ff0056051c523815703a1051e07f87130ace4f5a0a2c00301fe28f40158a6902da0602096c6a9139503fe2d18003186a06a207ac8b304f63672078d023138903b656b8b3312e5038652194c9136901b618081ac805700ac213806d072e514a036c00300da03b47e891f501c103b603684272a1e000c88b86dd1e721d040f3406daa1e01b41c883190d5e0d8a036c00301da060403688410b462992036c0ed00da112400180f10e42074c53640f183021a6c6bc83770c7e35fca0e817681db01b4a8785bd00ee078c2de844901da1bc46bc83770c7e228c0ef8d691aea088c6b240ed889203c406ec0dd051a0a6c6d740dd9ad20a546bb407780ee18fc6498dd50c7e324c360828d1ae901de1f881491ade0a3c82487210f820d1c6f9406d80da543c36c86ad084e000c61a818100ee2b1c532914913d101b6a8784270056112c0aa946d0db2000c2b985b3253e41347e78101021a041c22a8f8d07a242dc2cd863f00da35fc61e406d983a1bc431f8f37192630f2015c42700560e4480b800320ae53648b294d7100a51b422580359da60c1a015c06d084e000c0768397025a00d4022802a806b03d401a81bd0d5a28fa015c0ed01ea01b401a86ad072e109c3f880030b7a3a5479b917722ae14d48b886f10de600ac06e8409216e3d8c26a852b1b82371428e80fe825b03b41cb863c81ff109449440f5a65a03b41cb806d006a109c001844b0df203fc07a87870462135c7e740ff947e109410a40f5872e055436c8f370de615cc9749351023503b607f803500061ab4076892d147a26bc77e818081db000c183803501fe1ab403680f5000603b40fb81f928f6119207ac92f14a628fc77e89b081db03b417689ad116a296a076c723125501b601a87f100da) (ReplayFast.packedGroup 6 0xfc402340e18016006438180b91116000c01a934f07ca214c65580468173002c2d980190e06000c01a878926b223aa00cc00b0b66114c00c80b920ea220c3c4809911c623f498188cb027a1f3c01040b981c202e400540e1801616cc00c885b0f12218c4338cab21b2217205cc8cb10d2074c47e40198366150437c400b81c2002c1f585e50bbe175c33380190c7641d4479890111ee143431986551e0a148c38640198bae03842f286670016114c00c80b926063c340789075120223dc7f1886681c30fac45d80b98e1a002e005950f000600d42f285d70cde482c05c890d10da241c1fb86568173114c42780e08017000c1f584530016179400c85d70b62038c07c80b881c717942eb80e281f319a487040e38b62038a07ad06b10bd03ce2148fde81e341d441940ed81ea169a071c669299d03862f2801904e201f2063c27f057600d2053c00305be00d2044c2ab223901f615e84090069017e212840f15dd00d602f803500fa029c03e86e106e6022402f80c723d22dc2063c05f20ea05a403e80350dc20dcc5b380471bfe1b6445b85b3018e27d41cc8fc70ae6278409a8027002a046c0c086351e6e3ec46e340c780fa00d4370837316ce017c2fa80898112017c01a807d014f08ec3ea80a716cd022603e803500be41d40b486e106e62d9c56880470b6637fc996866c80fb017c04c85a300fa1034567407d8d52017a01ac0a7006a017c83a816900fa02245b889f5018e00d4053808916e201f44fa856f01c225b4071878f0301038e83a8169073a068a070d07502d215bc1618b69084210a45bd86d114ea2e32063cad1031e0ccc0c1876f2215022603e805f011241243e187b3013241ec4e28f432241022602f807d013241243df9001006a27ac9ab8ac880fb029c01a807d018e2dc203ec05f014e01f4044805f20ea05a40638193195604f411d919b07ce25b482e85e315a1031e655950e8113060483a8169073e15cc655813d047607d434d874480fb01f4655823a80fb029c03e86e12a1e2dea03ec05f20ea05a4053932d0fe21f1c5684035814e01f483a8169001a00d49518ad0806b41d40b4800d101a27d401a934f16f501f683a8169001a0e4401a8b7b00fa0224568842b1d8d022606187d880fb41d40b4803500fa10ac320407d806a3d94130805f20ea05a40068b7b03260e44568808900fa2e5420e86d1229a4d3c40889f5212205541de830f0716156c7ff8ba109ed01f683a8169001a2b445bd841d229a20543d5807c81133d945bd8fff174210748a6934f102a205c4fa87ab0ea6055403e8b950b7213dc2a7855b1fea4cf420c896c80fb02245c6403580be41d40b4800d0722109ca36916500fa112c08186f9006901f683a816922ca2b44a4b8b5713e9017e02f807d16c228f203ec42500bf03c402f81810c6a03b4071405f81e6003402f89af018e0c041d1807d0fe208ec2b989e1209a2e3a02fc0f3001a299c2b380c700be28f407680c701c22b4a02fc14b0ace531c3c29037170a1fdc3b8909b22423c7c880805f030218ac0ac820106024d6a079d47d01e3029c53940ed8a2e29b2070c5a126cd031e06380a72aad031e53680a714e605a40068a67125a18444d7906b147a4cb4534841714dd030679781b8814f030405381032911029ea4480a706e61b842de80c712c21f5449640c7814e0dcc36482db0c66208c410856b018e24b448a85a901c225941f38c4b0dce258c34d842b02ba2d3c98c8fa124ce072416b803d1d8a4e744b540e186e61b24319856b22ca30e44b140c1814e0dcc16d847f0ad605a4081893f125a18cc3648b5f12c2031c0608914818f040c05382db0ae22ab4944943112d50306053810306e643bc49640a785b6146c3198b6306e5014e0298058813741d45fe40778b661aac8e384610c1d01262d9903c805f41d45a48abb2812255a015c1d9240d0056017804900560c2c00a402f809200ac35b85dd004e05542b98cab0732026c03b8fcf005e46ca04dc399009200ac2b986b72a9501dea9e91b280931adc2ee815519560e6c10486a707160124a9e8fc680931c2c00a839b009209144d04049804e17442b98155255600ac04d80770d6e3d4c239839b04120e2c35385dd19564dcc05393c90091029e1cd86b702aa08241c586a70bc2177c97483bf250e0af204dc02b06120052015c01500560c04733870a8057055400a857325561adc2ee8cab0b66022c0158003073200347e78fc70202041c04d838b2a7a0e3204dc6791f7e309c97d8c28805716cc2b9802700564644a3f404587e20f7c1f48a92805704d40229191004e174403b8cab0b66022c35b85e10bbe05542b9846702621bac965802b0ac20af4239934080ef16cc378866508ce04c2022c305002b1adc2ee85db004e05542b98cab008a278400a8077071a0e2c04d920f0ac2419423980a7077e0de2053c5e10bbe15cc2d9922f1bf611dc09885390dde04d4831409b8d6e05542b9807707160e3495585b7188a026c0c0906504aa185c03e85090a5a31da04dd2eb188630bc1df8fac80ef1adc7df820903564bfc0c04015808a278435b81550ae60e641cd80771f7e18741bd83770b22164c1e792d9189200546188c750452060203bc39925960e6c1cc804513c21adc01381550ae616cc907856108d211cc03b869b0136029c94d830d0302)) (q (ReplayFast.packedGroup 6 0x78e13b8fae83c309dc4f741df84ee44620eec2770755076e13b8ebe83af543401a41d384ee42da0e8c2772455073e13b934a839b09dc9e841cb84ee1f220e4c2771f31071e13b93be82cb059401a416182c200d20e2c2771741070613b91b0837b09dc7e041b984ee3d9a0a2c145006906de32f8034836b0abc01a41b383d600d20d7c27703fd06b6153803483570ab401a40b7816e00d20d4c2a1006906961518034815f02bc01a41a383d200d20cfc27703f5067613b8306817f09dc05f4195857e00d20c5c1ed0069046e15a803481e709dc33440db85fa00d2055c0ab006902c60588034816b393c01a407b8cca00d2021c0b5006900662d786f680270d7c03d40018486092c124823304320e741cb800104ee44647b08445002637545428c890c723a7c720845d00860db43b6878c80273a2c76082c71c950006121824b073a0e8c000839704ee1114989911907be0fcc1f88dff136a2a742d980130032499c54a855501b618cc07986f105260a5468d40f384ee446454e91791b3e1bc419c811a812f332414a8cd4800f001c37880030c164bcc07980351b7e332c01dc29f1b91001e0018f67000e181c0fd803b22f1001e07981d50006437400392f30ba2174c2ea8097088e065436c818b25220f420cac003006a33bc9624097800600d400392f30ba617442ea809719de03b204bc1d5000600d436c818b252203b2003c007018e000c7b39179007607ec2e9821304e2025c70c8d30800f437400380031ece111c8bc835324b2000c01a8c25198d001e00180350dba41f40038d33198d001e00181f7000e00140fc85d50ba61b7486e86d9032a0cb42139320832b1b64001930081e7000c6fb8f670e2a45e206ec6d901e500ae06e8dd71ade0a446d3400b801600aa0c7c00b250d062e005838881b3002c06c41878016072a0c2c00b0be1060e00585fe8303002c1e6417f8016061a0bdc00b0c2505de005927c82df002c45840d1801603420b6c00b1d0905ae005914282d3002c2ac4167801653e20b2c00b27890586005934082bf002c0af4159801645d20abc00b254d053e0058f8c829b002c7a341498016438a0a3c00b0f5905160058f24825f002c2f6401f8016007a096c003186a00d208ec2190c7d03c614e80f105360a7c670411b9d663a8c14f8cf881ff34fc70540e38666038a07dd07515f103e68e28bf90a06300207ace07053233d2078ce3705323462070c01109e9004e0098a42805300a46f440bd83b2076c0704009801241d446481d903b6219405e888100420fd41f088ff11c203860cd8e74817b002483a88650a823af4418401b87ae10fa00bc2b71bf600d2004c003006a02f407881d903b603ec1e580ff0bce07542ec80e1001203d407c8e17050a19a47374009801607640ed83cb0bd6179c00d8009002e075c2ec84491eee394446a40ff87e60f7c47640e183b207540018035245e37ec2ec85e701e219bc26480bd0bd61d7407040fb81e202f400180350bd607640ea81db088e37ec222875d068503c607880bd088e000c01a81d903aa37ec0ea81db088a03ea078c1d903b60f2c05e8003006a03c407f83f110c103fe0ec85e70bc219d473c85e703ae178433a8eeb0596396a078c0bd000600d40ec81d503b60f7c07880f501f2385c1428e6f089203ee378834281f303d405e8003006a0f7c1db84491d9103d605e8003006a0f7c0ec84491ce103c6001803503b207546fd93bf03b2000c01a81d5245e37ec26480bd0de2038619d81a726a502f60018035017a1ce42f381d90bc219d4131841b1d0502f6001803503b20754223844518a102e6a9d80348153163493940a38a822b62027cfa327921a5c37b404d809a41d45da8bbd0016028c2da804d119e000c01a8a83008e0f945d586d9009e2f1c05480b3035d02a62909027015200f4019869d0892045a027c503009d02a600586d90771028e0268bc315061434026804fa0ea2ed400180350c66011c1f28bab265a210c570404d8b5e1c0c2ba85cd0a4641d45134019800627842d9800d009a0ff400c804f017a2e046cf911900f60c0408e85d10c02036c8bc8553001e047c094903703e6070c10b8e61088a0972027c0a3009b00342b385b3009a013c5b48931151614dca5e404f801a2a1c0978a76809b052c62f80a918be00341ce804f1486089c026404f80160e740a58037000627840ea85b3001a2da48d887ef0fca154c02784e10ada2a52054c00313c216cc0068d9f223201ec08e80db22f2154c902811f038a290a051c019073a0ff40018035009a2d6c54a401987fa00340018035150e453440a87df05be100c545400b87d616e400585b300321c0c051886d001a217c054885b0f124f3c431881f21a2205c80f8f17107615cc41a40a981460064005870310da003407a40a3801616cc22980a90ae614e409480a3001616cc22980a902621a6c05c85a3013216fc44240a9817202640058453015204a48bc869b01c249bc41e40e18016114c054812922f21abc00c80b9001a159c76d884924be2302054c0a30172026400c800d10fa428c41e40a3803202e40068567000600d400583eb08a646dc76d80a1014602a4415902711b102e600580190e06114c05c888b01c223ac0788cab0d5e233442991790ac63f44094919f11bd03c600580190e06000c01a88d301c7) (ReplayFast.packedGroup 6 0x181c13b4001825a029c13780010122098c3268db0800309bc096800301da000426281f31b4e38046b78d930566374c920823700e107ce096800301da09bc6b38e8f03e609ec6c841f3825a000c076826f05660a0411a8d7d050607cc68e4283825a0b346c64281800604b413780ed1d1e0acc140823719d204e2140c25d0c8a36c2137c12d000609bc139c27305020a4c1438d8c850355bc6d34273aada3322137c003025a306c04b81431f06000c134c6f50425025e04b8dd71b5e0a4c66a409784d20a7c04b42699b4e0a5c6664253868e352a126c13b0ae6094a11dc5b924ad003e007927b24a506669cc839b1f2905f60be851b00ce323209dc13b033108ce57e851101f508b620d8a1483ef07dc06340158d561a9400a812e845708cc64f41fda0ea2d2a0f6c5031bcd062e73e8c9d090639fa0c2c2f305e2003209acf39009d01ae0ea81d9002d0196262956a804f142c28d8bf6801b1c2c005c00b00ca00344a394971269002e38385750b5e04d437085b70b7a24d441894b512ea011c07183e113161b6401a932f00d641fc0138015028a002c79c807d018e476c1228243134104d62ba849280cb0194035c9831ee2204c3d9906d1349019611685ab126a02640ae81351316066c833842d00d625d402380e307ea266c03286a50db2018e01a8063030904d649a818b00d71c1c3578065845a3e842b885b3126a264c0328f391316062c09e800d00d6255c9ac8134831725d41f08020826b16cc37b86d70b2a3ce44188fa1263200f409b81a304d208ac16b939d244e265c27c80d9053501967d09319007a259c25b807b26562732026c06517662ebc23585030b5616f4383804d280225d42b58e6904ca1ecc2c086d10d763cf4a08806c80cb1fac2b8943100ca2b641388bb1181225d2032c7eb001209c42b885ab0b6e16f40a8943126a21ed45d8947f1e1a04d406c801f2a72552423885970ac213dc30f804704de01140f484a50ae207b42d5808b031616f402689750ce213e45d79401251a15ac34d80650d75076e36c81da83931bac36f41bf84762d2a037c1bf00de0a2c14f8e7080df33b4144806e837f39cc68282871d9d06be1f183f5152506863df8cd2801b0684001800d124e1b24189890e801b06bc4889075123a1c0c492800d291506be4879075013224743818924834341d448e41578d5e4a32089c2471a8d03760fb81aa81a304b48b9409580060c2a025d07513f900060018001252a07f40968142800f0374141400184e6000400181ff0392071cab581fd025a046c30380070dea1bb4378812f03c21924ab48095022606bc1ce80d10095044e23e811a81a3000cab4811b035e3dbc06880f5824a047c1b240d18236000c009854f0a4e034427b4095800607f45ae81c9038e07fc08d86070c8e04ba025c1c9038e07fc08d8607025e19240f08113022e012c01881af012a0a8c89f83c8812b053c04a8157049a068206ec0f5050e0a046734001825a000cab580dd0b7607fc0e481c703fa046c3038007000204bc0f0844b0dea0a940df82c4854b0b7c6c6828719f90a8e1518dd283fb000c0fe80372ad6181c0ff81e10406052405f808f01263104aac41fda41a000cab5812d185e1bd437686f103fa36520dec1bd09e509ce13980028547191c62e827b18a9089e0e78226841f0a74323820f1aaa1bb47cb42a18dda082214ec6f5099655aa14dc4f109e60a662378674829b499c06c814c80df3b3c1458d00804b120c22d802500dd0a461658de2851f36fc6c88287199504b6224812c851b0a7c66b4285a0c2084a13fcd991ba60a046b9427d9ae637a414d8dd284f3153c2a9805c84ef41c43a184cb011e3c44376820e84e71c0cab54271a0ea29ea137ca7b07de011a114c5d3045109ae1999248803b103c00e4269a532005a000c0010005006e202801a80ef198403b410382061502133c00325a5098e3d18002823748bc08d40f781ee00220bfc79502fd075e1758f28819303240eb4185a8da0612130c0030e15065694d819484af41d45fb4255816e09520bec4970b5a05f2060c42501821bfa0e6c353039909560d98194828709540a182930af109560a18da7053235a2126c12506c908f603d84d08477026452c4239829e0f4a022c04500da0f941ec8a7a845f2f6c04c8a88845b266404c893482fb05f4528808082fb012c51b41318ae604c47bd853a82eb05d40be8fbe8457106c4c54223898212ca07cd07501f1066609a801e80db41d45d34059a6aa029c02c852101ae125c76e923b02b6494c0cc82230aba3b9202cd35502060164003870480b34d5418091b480a701b4029867f00b108a62ed849902b106660568199013d089e0ef84cc8447075400f817b007e133a031c0630d6e3d4a009c2770025088613b8cf2843b09dc977404984ee3e3a01ac0490069086e91280348017002c01a40e584ee03920c7c18f0069031606280348007000c01a4219a8ba00d210bc2772161085613b86d4842709dc4054185830a00d20c1c1830069084699c803482ff05fc01a420f84ee4722106d305006905c613b8170841309dca49420584ee1a62101c2771841080613b89e283ff09dc93441fd84ee3eea0fdc2771e3107e613b884e83ef09dc6cf41f584ee35aa0f9c2771cc107b613b91ae83d709dc81241e98fae00d20f3c27729c5))) (q (q (ReplayFast.packedGroup 6 0x136000804c845b0004116400d80020032117c001045d093e0008270808b000402240fb800203ea036c00100d90876000821c8137000404d401d8002007211ac00111e901e60008078844b000420a421f800209b2108c0010e5107f60008374835f00040d741fb80020e920f6c00125cd076600088f8838300045fd41bf80022ec20d8c00117ad06660008aa2832f0004511419380022bea0c7c00117b106160008a2083070004505417d80022a4a0b7c001179905a60008be682c70004552414b80022a220a0c001154104f600089b6826300041d6412980022ed208fc001086903fe0008a4481f3000457340e380022b62066c001086d030e000907517d102f628f817d00410276000854080c705bc03f40418c66008683a8001008200844d280cd037602f4031809d143e4ad45fa8a9f267e1ec4061953917c9033600089a7004215044d240638002106c2108062813b00043838001008200844d28a9f292e2bdc0dd80bd0b6e511c5fa87b117ca1b64356819b17aa5564210814b1ee20274409903107a5018e5f286ad17a90086000870700022a7c0668a1f01f22bdc07f815d008223c4010947503ca0c740948be503262c549ac841b1022204c40a8fd90f661cb43b287df163a008c5fa8b452616068c1c9818303ae4d2405e4021800203e457b80ff02ba01042d580e70b7a2a7c5d7802101c60f845f286d90336419c216907f00c5033600080ff01f22bdc54f8cab0d5a2ebc066802081ff000402085ab01f22bdc2db8a9f17aa03fc655903f0ce22ebc06184f91fba3dc45f288150db2066c7e487ab2ab238cc24884df017903fe0008bd5143e01042b885ab0aed03e60008ebd153d03361f08be48083000407c8a9f00821aa44d340c1819a030207cc00120ea2fe205ec00104ad01fe83a800100fe06fc55d81fd0d52296203fc00101f201fc0b1808720ea255c2a2830b05d6321203fc00120ea27742ba9555000241d44ee800120ea2d1403f8b470a3e2ab45a4407f8002129405e907501f216f42e487070ce632ac591804700fe02541f886d9042200d4378813081f3000483a80b70b5e03e45a380ff13ba15d42e68b450a461e9c5a440ff800202f483a80ff292e2aea07fc00120ea06ec5a48aad168903e600090750a4a03e455d81bb16922d1431f941b03d903e600080bd20ea4ad4a4b89dc817b000483a8a58816f00043834031805a00c40ca404180020102051c1531efd02860009075291901de00080f8804b00040ea81d90049017e000842e80a719e4029404b80020096012870a804f065c1074025804a009c26486f1263101065fc8099153d001e24b94ca8007002ca2380070002000c2da804b0de21bb4020805f030a03fc7098d4904a5017e0fd811a8097010400b400b80021c2a003c0010e16000400185bd001641d41388047008a017c03b804b092e001a025d2b500964cac56c404b84e2525c0254077801202cc07e80ad034e028a02fc0030002002c2de8271008e011483a92b50096046c00b84bb265606c2005c0030002010408d8017098a236c83a8747001501060688002804f3954001402580c2000a007cbd5273a2f62001c07b00fa003c00140159c3e0d04765400380061c2c98184bf0ce1003e013807b002a01f400b800f04c200240c78041016e3e4c05780030b6a0134a1784bf096a050499586a5004a09342e04025816e16d4a1784b5265615cc2dd80af001205ac03b93e5097e22ec001804d02c6010c1279335000602bc05b800902d616ec16b84a5146219e421880bd0862017c72f8cb91dfe0094781405f880200841f08263273a2f92013c0150b76003c03d807d016e02bc021800304c2017c0b5818f01420d7405c82351e424c2c2b88183097e11cc7df8f530d6e530489a8431017a00340138e6305223a2205ec40f1bc502860c780af016e05ac09e889d01720d8c11a930b03064614195405f80f6098400a807d002e017c35780f680bf000c0219075017a23842da830b07420e4c42688d70ae21382017c3fd0796102a00ac261001e01ec03e80b70b6a005405c889d005e12fca17402f80f601f42da800f0ce212d427c90e5016e005405c889d0aea1b6400185b7002e0b5c02180a1195601dcaac8009029e05a49f2805f00ea1ba40bc821f005d017e03d807d016e003c00a80b9113a1b642da8cab001205a435280030382017c0cc839b086e0f2a02fc00300f601f4021830b002d00961128024802b01ec03e8671097e00547d19318802b01ec03e800f0ce212fc08f86d7117602dc02f828900123e4c00a8140851301ec001807d0086005c18583930d5e083208fc07b00fa003c05795190b6e02dc2da80b5113a130ca17400f84c222ec007405f800619e420584331bc5003e03d807d0086003c001811f024239d433c84350762017c6f1428584e241d404c8bb48507181c14280f2850304247b7819484f7383419a8e8c83f730bc0fd427780021c32137d0612ab1067607e810704f102560ce8094835f0fbc1ed81ae84c741d4a50412d825a351a12fc573250205a211bc0db04bd069e0b593288283069c0a0408b8736022a0d7c1af05c22a9a11ac5dd0baa07ce0a480b48227044c0da40f38c9603ca0e0c5750311013683a804c800f19e4003412f8a4a119a053c6a50d5604ba046c08d0382034c00f4071806e) (ReplayFast.packedGroup 6 0x546ac4007800e32acabb80070066119c2d992cd0baa3ce4135824f20ea0134129806d0252433c0714007801e001c94b807f02624f2a007c5b3001e55dc7b7803308ce44dcaaf88950ba63ce40c2400faaee4a5c00280db050219c404d8c0c800f55dc7b78033000a418423391370bb200d486e85b30db2001c008800f01b60864039809102ce0122008d55f112a05cc03e40078066119c2e98085010e09d40074005800e004404b80170122004c0028216802f005c008c011039616cc36c80270c0e418401590c309423552015c1710023001c0088272804f001c08d8011a41a0014008804b20c201c2009c013004e0014015828520e100ae01380070055004e0098027805a001c0138272805b009c0038097004e001c0f380aa804f00148308071004d00a628d8020804f001400682f3004e001c4594027800a1e72008d071000b001c00280ed000a00a40088007012500460028029000e02b4008802b004e043c1ad82631b49009e0028017800e03b2008c029000e02cc00280ad002e004408740178052001400385b3002e07dc0ef86f71e7202a40228109007100460e8802a800b00a400880ad02e200440148661015a0014013804b05664874830806502ee1bc407a820e802300a4002802d017e41842d9826c800b00a401380110009009e0128202800b0084002804b005202cc2d984c520c2001c90e866108ee1bb437880271b2a07341ac8115007200dc1788e931d2212046514037813a03fc1f280790472080402a8679027100160028029000e02fc01b8e04800b00a40038005015a022401480ad011e16cc159921d20c2191ca614029800e025c00385b320c2084c1394013800e050a008c09102e1001e06880070022038401480070022042c663400781a202340088007009600ec0f78243046201840109061095a00e401285b30dda1bc406681cd01d6010425e810504460164078814f00264e8c914805f03160a1c6898d11090631ea078c279002503ae83084c91f2e03d40bd819d0025033637880610042038489c8007097a45e2046c06100420044003804b00fe0acc31b8c1880c30044066800680770044003804b039e16cc378847c800f00ec04685b3038e07fc303814903be12b40ee80610022001c070802101e607e4293408d807602340f7812c811b00ec303819f0076090c2d981c703fe181c0a4806100220a3a030c03720c2082201dc01101c200ec158827e80770184008c0e101a20044085920d04fa00440689291288e002a008c5b300220a0c2d982210022192c0468c2703e9004609680d101c20044086824501e100460468039002204b41218039007600e41468cd4811b16cc0e2864d257e1b640fa400781a2001c291800a800f034400380eb025a038407c8101257200e40788583048e023414f8de881f3074c0ad40eb83a603f408581bc800f04b406885b901c216cc07580fd0216080407c8025092e02cc025817b000e089c12181f102b203d4378802881f30344075810b040203f42dc85b3040a080c07c8037003e08fc104849f0dae0a6207cc0eb01a2042c070827e81d704b4075824700c103ae010863318310106070804101d503ce01c80eb011a0a1c22140eb9de6345c1438e8681c313e403740cd8226012a058c50b0a2a028683a81c081370084050850d0135024e948802a811b345463e81931a2d01de0668319023d01ae2db85710cb24f92032c2490565014683a80f88093065408480651bd606540158043095601ac028804880cb065401580430956042400b8091016201ac03280491bd234946d5867f1bce090403b4049832a00ac021804880ef0b246c3406582d6069c33d4049813a08ca01cc03904e20194024911500ed012613880651bb214a404685a70bf6012203bc21d04c101960328077012600e4075826120c2058407082692ad503ae03b809302e2072c32581eb03c61bd41108c372185038601c84c10042076c109827680ef333403b8920809307840258048812701dc070408d804200e40754077807201dc075802080ef09c4123812c807301941388039021601be338800a8073002c0378039011a006436c8077007e1834097872b08cd01de03e81c500ed023613b80391bae511c108406f8072038401c8dd7011a084413881b9048e01bc07980931c5d03ce10a80938a4a09da037c1b904e200e4037408d811a1abc0ef408d8072038203bcdd70786343201cc03900ee0184302808d04e207840dc82431da1023604680770c0a09c4231804b0232067a046d56b00ca511c13b40778c0a09c498484b7097a03cc37a92b9042616dc109815b00ee31aa032c0d104e100e601c84c90c0a080c05f808f012655ac0ff814904dd009e14e8027011a045426282a100c90a16906804a84e30b7c6d34211a0ea08420edcc6d18d2120c60b411b8dea046a0b0c64b0a4a17242e5945f1aa9043e2da81db0ded03ae6448dd509063742037c07d048601ba055c10f01d60032028d25301560424016816102d601440e1937100ed022604480bf053a55ac617826d8dda3c42131cdc9052a36fa130c4570041064e24180208237046c9758212830b09d403e400da0ea0032083d0750325039683a8184818b0394062400f802e041c03e40018002003a017c001005d095e000826284a700041424233800208ca089c0010225)) (q (ReplayFast.packedGroup 6 0x242cd93330a66097c1cd8179001601ac12c81752466395a00dc00120c21bac12780091aa2166c12693328023004400cc067001500460008017002230cc72e8007005e00140d685b5003213542cb91b90366093c001801b004218cc0409177009d006e0048075024e007a008c02f000a06b40d48010803300040178017049e000c00c8005035a06a40088c33006d006629a80178002005c36380190106002c03380210a3e093c01d82f9003500ee0008265033100e6000807f0c6e093c2e581fb0c7e04c402740379b6636fc19b8d36805f00bc2b8800a805f012c003802f18f212fc3e980c70486002c28f8f7c805f001c2da807d0042012c00180050012182c8ed803700be02bc25f85390276054c01780390c764184907402f801204ec00385b500fa012c8ed86a5000a08ac10582070d72016c0518187005e099c6314039800200ec0258037000a00240018021000e16d403e91db00be02bc25f8539027601d40a980390d360174238863317761af43d487dd0fea4b5c7aa82f90f5e066201dc04b006e001400480030042001c2da807d23b6017c05784bf0a7204ec0a9803900ae00ec0c3823b259100ee2da804b006e00240018021000e01f48ed805f01ba001405784bf0a7204ec03a805504ba00ec35286b90c3e04e202fc04b000e031c1218245048e18cc00385b500fa1bac0c4815302a2055411c802f00be3b5201bc0010096001c2da807d23b600e40108003049e00dc29c84bf018e090c1238633009f356c75d83371d9900e60038005008601440634037800e16d403e933322ae45dc010804b23b600dc29a863300721c4406387a50486091c03c8d29195a03a468140398042012c00180dd1cea020c0008da3116a0be409e40378096001c0028245018e010c8bb8080803b0024091815f2561000e00585b5000e000c09a8fa0800716dc2da80070006013c7b49303024a12c401b80392ab1000e00085710d36147c03385b70b6a1b6486180a1260604847af86ad014a000c1df8679025600749648d2c814b002423691db113a0e6c12640a1804218cc2db84f90b6a001c25f84b129c2457c3ee80c705ae1a2a03ec46d250201f204ec03528e9026e2e6858b008e13c42ae8e148133162c8c74011802201bc27580aa812f00040b1409580020502049c07f012304740c6408f80020072046c0670119020e83a8082811b010c006408b80ce362a044c497010f02dc042c0050086008a041c00102f90116022801e8103039c040407b81ce020a03cc0e701bd01ce073808680e3039c04a400d822e0032036c1110019010e021800c80cf149400640658a420032031c52300190186082800c80b30434006405181b60032026c0d30019012606a800c808f035c0064045819e0032020c101001900f613d8ea080770e5404540398d22072201bc5e7045100d60038b0c804b001411e4023800e403a00cc0050171005e00280b4800f001403d4001801600040818ebd001900060038001002e1fac0834007a0ea0004112800d00424b5c5dd87dc8003005c0008025000e1ab40614007802e41d40128037032e00d400c800b0002106c8a6935910261ecc05b802300fe0e4c0d194750d5e04fc98c820d000e0574892825b046e0df41038c7e806f00640008395002e41d401281d9001615d40a3800d006a02c458a80b7102a16bc3ef942f21f2018a01ac017004a002c00c8001261606040619447001a00c620d802a804b0064005800102ba00c49a480b7000a1abc01a930b004a07ca01ac6af263251d409f89670d5e4c647b79475027e04dc0ae81bb018a02541c980f701b2070a018c00b0b3200642b89431016e001401a81568033002c01881bb001a0bac00c8fa10d3600b601092a10fba4b5a00cc00102ba002c01893490ae200b40dd800d016e16bc00280090b7641d401092f71b3618cc00c9319014e127436b81b70b3643940cd9333221e11b40f48a6f197a019c1164019a2ee455c00280090a6a00f4999803700320c9c0a240378b5e002436c86ed029205cca16860d017601f2018c0170132011c12b86ad000100b604c801700021ab40168257008d00b600580010d5a002404c81bb001a011c17581af008a008401683fd14dd00b601086330aea16bc2e681bb001a05742dd816d29ce05341cd84e900fe025431f856100d232940b28030802f002c00b87a70041005e26c8679005a005c07380cb2181005e0069447002d00ce2818f06805b005c2d68001005a0034356852500b202dc025800500f6194410d402d911e008200bc017018203ea00bd075016e16bc0028235000200b40f281690836453440988150f661cb43b287df002e03942ba8133072a2684a1784f902fe42cc03f4017800205742d7800509b215bc011807f0726068c0eb800d200a036c0108633002e1aec329869b019100b62de800120ea011c0df83e10d5a05a2015ca6f0041009e010842114dd000601094870001005e3198685169a14340504015834a06ac025401389520682000c00100a2004c0008051084a0084537800c8003008483a822f002a0034175851b0002005c31990af07fa106c7e4816e802f00340109075030602f496b81b10fc60294397850e80030bac0004015a0ea08bc01081bb155a063a009d07501ce07f2008cdb1192203bc66b40079ede00cc89b8006801f) (q (ReplayFast.packedGroup 5 0x404b85110b3e469c0024001816e16bc0038001001e15d401085cd155a018c00a40078002003c003802a8003000404786ff10262eec01040018006000404b85110ad206443df9001000b3dc458a8017045d000600280010062011c006859700c6520404d4001800600143688015000213ec0104005800a005c008800b001a0054001842123160082006c063008e470c04d400b802e009c0084003a0ea000c04a400787fa001c0474003800601ba000c3af0001001e7e48082800b066c041400380160084001851f05d20032001c0190006001c05b40038112000c010801b000a01fc00e80b7010a026434d89f7281d007603f8637002a19e4019401b800618fc002c01b00a1000e00e80b7000a001c001401d8086006e00280b6800713440018194802f1ab4041400d911e0052001c00d016e000c7b7400d9ede00840d1863f001a1abc05b400d8016005c006808303463e841a9807f0c6e006c17b807300d2329c65a8ca5076a06a4650401b8016010c033809d016d005e6558277002e183401f85730346022c03d801d02a62e6200bc1a3001601fc045860d007e15cc0108069003a321a006c00d0346024a006c00d034601c2006c00d002e006c25e806720250076a7893d52051006e021801b00d900360d1807f001a0184048400d8036010c00e870f036a003200ec01b002e418401f81d5098e007c00e83d104720c7c0228076803f068c026804903da06a431f8052803b010c0d4800c8037068c03f801b00b2024200dc01f0346418431f81d5007e005c2d8801d098e006c029401f8b2e021a00ec0651622125c795814e8037010c0ea8041035207b404f81a6802f1b6405b40018002087a00ac00103310046000814a801f000409e4009800203fa001c0030012003c175801121d60082008c00f0012000c038801104860084319851b1db1004600080030022003c004824f004200d4319851b1c6a3bcc1a08d62801f0004004824f0006001c31f80150022091c128802500460264010851b0a6a003a00ac009005218fc00a824b00120bac0018e92802b0004003863f000a095400482eb049e000c2da8195004202bc28d80c9007a31747508e0d0bfa00741a0863b241e14cc6a64011800a0052004c003000e021404c85b5000a010c883800b0cf2022c008805100120232008c07f026218d431f8ede801306546198e5d1d2d000e0058017001200443b38c9f000600e401040118012001c00c801100e20652008c009005e00140d280928013005c34d800500120b5c0168050801300240008011049e000c69a40098b6a000c00b8011000e06540028255015e12d400d90610dd6) (ReplayFast.packedGroup 0 0x83a80010fda41b40104001962e000c0008097000a004c00440058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32089 : (runProg 6 (evenMask 217) (s32089,get4 s32089 0) p32089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h56 h60 h63 h64 h78 h80 h87 h94 h100 h106 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s32089 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,Z4983,Z936,Z936⟩,⟨(R u23 Z1574 23),Z5769,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u113 Z2552 113),(R Z7414 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z189 u100 100),Z4214,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1100,(R Z5120 u78 78),Z1100,Z1100⟩,⟨Z1850,(R (R Z6764 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u56 Z2856 56),Z7608,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z385,Z4584,Z385,Z385⟩,⟨Z1244,(R Z5280 u100 100),Z1244,Z1244⟩,⟨Z2054,(R (R Z6992 u28 28) u94 94),Z2054,Z2054⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u59 59) 63),(R Z7805 u55 55),(R u63 (R (R (R Z3237 u47 47) u55 55) u59 59) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u59 59) 63)⟩⟩,⟨⟨(R Z612 u80 80),Z4838,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1403,Z5465,Z1403,Z1403⟩,⟨(R u45 Z2309 45),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3990,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z995,Z5013,Z995,Z995⟩,⟨(R u63 (R u23 Z1590 23) 63),Z6056,(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,⟨(R u113 Z2613 113),(R Z7448 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z247,Z4294,Z247,Z247⟩,⟨Z1122,(R Z5149 u78 78),Z1122,Z1122⟩,⟨(R u109 Z1936 109),Z6813,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u60 Z2959 60),(R Z7654 u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4743,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1287,Z5341,Z1287,Z1287⟩,⟨Z2079,(R (R (R Z7059 u16 16) u80 80) u94 94),Z2079,Z2079⟩,Z3351⟩,⟨⟨(R Z665 u78 78),(R Z4874 u100 100),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1453,Z5590,Z1453,Z1453⟩,⟨(R u45 Z2332 45),(R (R Z7330 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3672⟩⟩,⟨⟨⟨Z88,Z4070,Z88,Z88⟩,⟨Z1025,(R Z5061 u78 78),Z1025,Z1025⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z6284 u16 16) u55 55) u80 80),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R Z7503 u94 94),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z299 u78 78),Z4424,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1149 23),Z5201,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1983,(R Z6908 u94 94),Z1983,Z1983⟩,⟨(R u60 (R (R Z3076 u28 28) u59 59) 60),(R Z7697 u94 94),(R u60 (R (R Z3076 u28 28) u59 59) 60),(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩⟩,⟨⟨(R Z506 u78 78),Z4771,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1324,Z5368,Z1324,Z1324⟩,⟨(R u43 Z2212 43),Z7191,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3451⟩,⟨⟨Z767,(R Z4919 u78 78),Z767,Z767⟩,⟨Z1504,Z5625,Z1504,Z1504⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R (R Z7354 u16 16) u28 28) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3759⟩⟩,⟨⟨⟨Z146,(R Z4146 u78 78),Z146,Z146⟩,⟨Z1042,(R Z5083 u78 78),Z1042,Z1042⟩,⟨(R u106 Z1774 106),(R (R Z6536 u28 28) u94 94),(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨Z2777,Z7552,Z2777,Z2777⟩⟩,⟨⟨(R Z350 u87 87),Z4514,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1206 23),Z5242,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R (R Z2021 u47 47) u55 55),Z6940,(R (R Z2021 u47 47) u55 55),(R (R Z2021 u47 47) u55 55)⟩,⟨Z3158,(R Z7761 u28 28),Z3158,Z3158⟩⟩,⟨⟨Z559,Z4800,Z559,Z559⟩,⟨(R Z1354 u94 94),(R Z5434 u100 100),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 (R Z2241 u105 105) 107),(R Z7263 u94 94),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3501⟩,⟨⟨Z904,Z4944,Z904,Z904⟩,⟨Z1525,Z5691,Z1525,Z1525⟩,⟨(R u113 Z2514 113),(R (R Z7373 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,Z4991,Z971,Z971⟩,⟨Z1578,(R Z5794 u100 100),Z1578,Z1578⟩,⟨(R u113 Z2556 113),(R Z7424 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z193 u100 100),Z4234,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1104,(R Z5128 u78 78),Z1104,Z1104⟩,⟨Z1859,(R (R (R Z6770 u16 16) u80 80) u94 94),Z1859,Z1859⟩,⟨(R (R u56 (R Z2864 u55 55) 56) u64 64),(R Z7620 u55 55),(R (R u56 (R Z2864 u55 55) 56) u64 64),(R (R u56 (R Z2864 u55 55) 56) u64 64)⟩⟩,⟨⟨Z392,Z4656,Z392,Z392⟩,⟨(R (R Z1251 u87 87) u120 120),Z5296,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2058,(R Z7004 u94 94),Z2058,Z2058⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),(R Z7837 u55 55),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩,⟨⟨(R Z616 u80 80),Z4847,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1409,(R Z5473 u100 100),Z1409,Z1409⟩,⟨(R u109 Z2313 109),(R (R Z7315 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4002,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1002,(R Z5021 u100 100),Z1002,Z1002⟩,⟨Z1601,(R Z6132 u28 28),Z1601,Z1601⟩,⟨Z2626,(R Z7453 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z267,Z4320,Z267,Z267⟩,⟨Z1128,(R (R Z5160 u78 78) u100 100),Z1128,Z1128⟩,⟨Z1964,(R (R Z6839 u28 28) u94 94),Z1964,Z1964⟩,⟨(R u106 Z2982 106),(R Z7658 u94 94),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z459,(R Z4751 u78 78),Z459,Z459⟩,⟨Z1301,Z5345,Z1301,Z1301⟩,⟨(R (R Z2098 u100 100) u120 120),(R Z7132 u28 28),(R (R Z2098 u100 100) u120 120),(R (R Z2098 u100 100) u120 120)⟩,Z3393⟩,⟨⟨(R Z693 u16 16),Z4896,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1463 u124 124),(R Z5599 u100 100),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2339 45),(R (R Z7335 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4076,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1029,(R Z5065 u78 78),Z1029,Z1029⟩,⟨(R u128 Z1669 128),Z6320,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2713 113),(R Z7512 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z309,Z4430,Z309,Z309⟩,⟨(R u23 Z1154 23),Z5210,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1988,(R (R Z6920 u16 16) u80 80),Z1988,Z1988⟩,⟨(R u63 (R u45 Z3108 45) 63),(R (R Z7733 u28 28) u94 94),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4775 u100 100),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1328 u28 28),Z5375,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u43 Z2223 43),Z7215,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3456⟩,⟨⟨(R Z775 u80 80),Z4925,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1510,Z5636,Z1510,Z1510⟩,⟨(R u128 Z2475 128),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3763⟩⟩,⟨⟨⟨Z160,(R (R Z4156 u78 78) u100 100),Z160,Z160⟩,⟨Z1077,(R Z5091 u78 78),Z1077,Z1077⟩,⟨Z1784,(R Z6576 u94 94),Z1784,Z1784⟩,⟨(R Z2782 u120 120),Z7572,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z354,Z4534,Z354,Z354⟩,⟨(R u56 (R u23 Z1210 23) 56),Z5250,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z2029,Z6959,Z2029,Z2029⟩,⟨(R Z3182 u64 64),(R Z7772 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4804 u100 100),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1359 u94 94),Z5441,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2249 43),(R (R Z7295 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3559⟩,⟨⟨Z920,Z4953,Z920,Z920⟩,⟨Z1530,Z5710,Z1530,Z1530⟩,⟨(R u113 Z2518 113),(R (R Z7384 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z984 u87 87),Z4997,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u63 Z1582 63),Z5818,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u49 Z2578 49),Z7430,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4262,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1108,(R Z5136 u78 78),Z1108,Z1108⟩,⟨Z1890,(R (R (R Z6776 u16 16) u55 55) u80 80),Z1890,Z1890⟩,⟨(R u113 Z2924 113),(R Z7645 u28 28),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4734,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1255,Z5316,Z1255,Z1255⟩,⟨(R u56 Z2063 56),Z7009,(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z3322⟩,⟨⟨(R u45 Z627 45),Z4857,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1440,Z5483,Z1440,Z1440⟩,⟨(R u109 Z2320 109),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4010,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1016,Z5029,Z1016,Z1016⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z6248 u16 16) u80 80),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7458 u55 55) u94 94),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z285,Z4332,Z285,Z285⟩,⟨Z1137,(R Z5185 u78 78),Z1137,Z1137⟩,⟨Z1970,(R Z6849 u94 94),Z1970,Z1970⟩,⟨(R u106 Z2992 106),(R Z7675 u55 55),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4756 u78 78),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1306,(R Z5354 u100 100),Z1306,Z1306⟩,⟨(R u106 Z2195 106),(R (R Z7174 u16 16) u80 80),(R u106 Z2195 106),(R u106 Z2195 106)⟩,Z3399⟩,⟨⟨(R Z697 u16 16),(R Z4908 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1467,Z5609,Z1467,Z1467⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R (R Z7340 u16 16) u55 55) u80 80),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4102,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1033,(R Z5073 u78 78),Z1033,Z1033⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6404,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2726 113),(R (R Z7522 u28 28) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z330,Z4451,Z330,Z330⟩,⟨(R u23 Z1165 23),Z5217,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1992,(R (R Z6926 u16 16) u80 80),Z1992,Z1992⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R (R Z7738 u28 28) u55 55) u94 94),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R u107 Z545 107),Z4786,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1337,(R Z5385 u100 100),Z1337,Z1337⟩,⟨(R u107 Z2229 107),(R Z7238 u28 28),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3463⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4932,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1516 u94 94),Z5658,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2506 113),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3773⟩⟩,⟨⟨⟨Z172,Z4191,Z172,Z172⟩,⟨(R Z1091 u87 87),(R Z5095 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1828 107),(R Z6588 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2786 u120 120),(R (R Z7588 u28 28) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z372,(R Z4554 u100 100),Z372,Z372⟩,⟨(R u56 Z1216 56),(R Z5259 u100 100),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2044,Z6965,Z2044,Z2044⟩,⟨(R u128 Z3195 128),(R Z7778 u94 94),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4826,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R Z1383 u28 28) u59 59),Z5449,(R (R Z1383 u28 28) u59 59),(R (R Z1383 u28 28) u59 59)⟩,⟨(R u107 (R u106 Z2269 106) 107),(R (R Z7299 u16 16) u80 80),(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,Z3578⟩,⟨⟨Z924,(R Z4957 u100 100),Z924,Z924⟩,⟨Z1536,Z5736,Z1536,Z1536⟩,⟨(R u49 Z2525 49),(R (R (R Z7392 u16 16) u55 55) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3886,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,Z5005,Z989,Z989⟩,⟨(R u23 Z1586 23),(R (R Z6037 u16 16) u80 80),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u113 Z2603 113),Z7442,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4282,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1112,(R Z5141 u78 78),Z1112,Z1112⟩,⟨(R u109 Z1924 109),Z6794,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2942 u105 105),(R (R Z7649 u28 28) u55 55),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨(R u1 Z414 1),Z4739,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1281,Z5320,Z1281,Z1281⟩,⟨Z2067,Z7023,Z2067,Z2067⟩,Z3328⟩,⟨⟨(R u109 Z659 109),Z4863,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1445,Z5501,Z1445,Z1445⟩,⟨(R u109 Z2327 109),(R (R Z7326 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4032,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1021,Z5049,Z1021,Z1021⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R Z6261 u16 16) u80 80),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u60 Z2648 60),Z7479,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z294 u78 78),Z4362,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1144,Z5197,Z1144,Z1144⟩,⟨Z1976,(R Z6860 u55 55),Z1976,Z1976⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7688 u28 28) u94 94),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z499,(R Z4763 u78 78),Z499,Z499⟩,⟨Z1314,Z5361,Z1314,Z1314⟩,⟨(R u106 (R Z2203 u105 105) 106),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,Z3434⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z4912 u78 78) u100 100),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1489,(R Z5617 u100 100),Z1489,Z1489⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7348 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4116,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1038,(R Z5078 u78 78),Z1038,Z1038⟩,⟨Z1731,(R Z6460 u94 94),Z1731,Z1731⟩,⟨(R u56 Z2750 56),(R Z7531 u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z341,Z4484,Z341,Z341⟩,⟨(R u23 Z1202 23),Z5237,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1996,Z6933,Z1996,Z1996⟩,⟨(R u109 Z3141 109),(R Z7754 u28 28),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4790 u100 100),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1347,Z5410,Z1347,Z1347⟩,⟨(R u107 Z2237 107),(R Z7251 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4940,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1521,Z5665,Z1521,Z1521⟩,⟨(R u113 Z2510 113),(R (R (R (R Z7367 u16 16) u55 55) u80 80) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3823⟩⟩,⟨⟨⟨Z179,Z4203,Z179,Z179⟩,⟨Z1096,(R Z5116 u78 78),Z1096,Z1096⟩,⟨Z1843,(R (R Z6715 u16 16) u80 80),Z1843,Z1843⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R Z7602 u55 55) u94 94),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z379 u16 16),Z4562,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u56 Z1221 56),Z5269,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2049,Z6977,Z2049,Z2049⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u59 59) 63) u64 64),(R Z7787 u94 94),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u59 59) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u59 59) 63) u64 64)⟩⟩,⟨⟨Z605,Z4830,Z605,Z605⟩,⟨Z1389,Z5456,Z1389,Z1389⟩,⟨(R u45 Z2299 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3596⟩,⟨⟨Z931,Z4979,Z931,Z931⟩,⟨Z1540,(R Z5756 u100 100),Z1540,Z1540⟩,⟨(R u49 Z2532 49),Z7406,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z941 23),Z4984,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1575,Z5781,Z1575,Z1575⟩,⟨(R u113 Z2553 113),Z7417,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z190 u100 100),Z4216,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1101,(R Z5122 u78 78),Z1101,Z1101⟩,⟨Z1853,(R (R Z6766 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u56 Z2859 56),(R Z7609 u55 55),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z386,(R Z4596 u100 100),Z386,Z386⟩,⟨(R Z1248 u87 87),(R Z5283 u100 100),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u56 Z2055 56),(R Z6996 u28 28),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u128 Z3306 128),(R Z7809 u55 55),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R Z613 u80 80),Z4839,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1404,Z5466,Z1404,Z1404⟩,⟨(R u45 Z2310 45),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3992,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z996,Z5014,Z996,Z996⟩,⟨(R u63 Z1591 63),(R Z6068 u94 94),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2614 113),(R Z7449 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z261,Z4295,Z261,Z261⟩,⟨Z1124,(R Z5150 u78 78),Z1124,Z1124⟩,⟨Z1939,(R Z6819 u28 28),Z1939,Z1939⟩,⟨(R Z2971 u42 42),(R Z7655 u94 94),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u65 Z446 65),Z4744,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1292,Z5342,Z1292,Z1292⟩,⟨Z2084,(R (R Z7060 u16 16) u80 80),Z2084,Z2084⟩,Z3352⟩,⟨⟨Z677,Z4878,Z677,Z677⟩,⟨Z1456,Z5593,Z1456,Z1456⟩,⟨(R u45 Z2333 45),(R (R Z7332 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4072,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1026,(R Z5062 u78 78),Z1026,Z1026⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z6304,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2688 49),Z7504,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z300,Z4425,Z300,Z300⟩,⟨(R u23 Z1150 23),Z5203,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1984,(R (R Z6917 u16 16) u80 80),Z1984,Z1984⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R Z7701 u94 94),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z512,Z4772,Z512,Z512⟩,⟨Z1325,Z5371,Z1325,Z1325⟩,⟨(R u43 Z2214 43),(R Z7192 u28 28),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3452⟩,⟨⟨(R Z772 u80 80),Z4921,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1506,Z5627,Z1506,Z1506⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z7355 u16 16) u28 28) u80 80),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3760⟩⟩,⟨⟨⟨Z152,(R Z4148 u78 78),Z152,Z152⟩,⟨(R u23 Z1044 23),(R Z5086 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u106 Z1775 106),(R Z6540 u28 28),(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨Z2778,(R Z7554 u55 55),Z2778,Z2778⟩⟩,⟨⟨(R Z351 u87 87),Z4516,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1207 23),Z5245,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R (R Z2022 u47 47) u55 55),Z6941,(R (R Z2022 u47 47) u55 55),(R (R Z2022 u47 47) u55 55)⟩,⟨Z3176,(R (R Z7763 u28 28) u55 55),Z3176,Z3176⟩⟩,⟨⟨Z565,Z4801,Z565,Z565⟩,⟨(R Z1355 u94 94),Z5435,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2242,Z7278,Z2242,Z2242⟩,Z3512⟩,⟨⟨Z905,Z4945,Z905,Z905⟩,⟨Z1526,Z5700,Z1526,Z1526⟩,⟨(R u113 Z2515 113),(R (R (R Z7374 u16 16) u55 55) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z972,Z4992,Z972,Z972⟩,⟨(R u63 Z1579 63),(R Z5797 u100 100),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2557 113),(R Z7425 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4236,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1105,(R (R Z5129 u78 78) u100 100),Z1105,Z1105⟩,⟨Z1861,(R (R Z6771 u16 16) u80 80),Z1861,Z1861⟩,⟨(R (R u56 (R Z2865 u55 55) 56) u64 64),(R Z7634 u94 94),(R (R u56 (R Z2865 u55 55) 56) u64 64),(R (R u56 (R Z2865 u55 55) 56) u64 64)⟩⟩,⟨⟨Z395,Z4668,Z395,Z395⟩,⟨(R (R Z1252 u87 87) u120 120),Z5305,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u56 Z2059 56),(R Z7005 u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),(R Z7843 u55 55),(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128)⟩⟩,⟨⟨(R Z617 u80 80),Z4849,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1410,(R Z5474 u100 100),Z1410,Z1410⟩,⟨(R u109 Z2315 109),(R (R (R Z7317 u16 16) u55 55) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4004,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1005,(R Z5022 u100 100),Z1005,Z1005⟩,⟨Z1604,(R (R Z6169 u16 16) u80 80),Z1604,Z1604⟩,⟨Z2628,(R Z7455 u94 94),Z2628,Z2628⟩⟩,⟨⟨Z276,Z4326,Z276,Z276⟩,⟨Z1131,(R (R Z5163 u78 78) u100 100),Z1131,Z1131⟩,⟨Z1965,(R Z6840 u28 28),Z1965,Z1965⟩,⟨(R u106 Z2989 106),Z7662,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z460,(R Z4752 u78 78),Z460,Z460⟩,⟨Z1302,Z5347,Z1302,Z1302⟩,⟨(R Z2099 u120 120),(R (R Z7142 u55 55) u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3394⟩,⟨⟨(R Z694 u16 16),(R Z4904 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1464 u124 124),Z5603,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z7337 u16 16) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4080,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1030,(R Z5066 u78 78),Z1030,Z1030⟩,⟨(R (R Z1672 u80 80) u94 94),Z6336,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2714 113),(R Z7513 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u23 Z310 23),Z4432,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1159 23),Z5211,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1989,(R (R (R Z6922 u16 16) u28 28) u80 80),Z1989,Z1989⟩,⟨(R u45 Z3115 45),(R (R Z7735 u28 28) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u43 Z522 43),Z4779,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1333 u28 28),Z5377,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R (R (R u43 Z2225 43) u47 47) u59 59),(R Z7229 u94 94),(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R (R u43 Z2225 43) u47 47) u59 59)⟩,Z3458⟩,⟨⟨Z776,Z4926,Z776,Z776⟩,⟨(R Z1513 u94 94),Z5645,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u128 Z2478 128),(R (R (R (R Z7359 u16 16) u28 28) u55 55) u80 80),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3764⟩⟩,⟨⟨⟨Z161,(R Z4164 u78 78),Z161,Z161⟩,⟨Z1088,(R Z5092 u78 78),Z1088,Z1088⟩,⟨(R u43 Z1789 43),(R Z6580 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2783 u120 120),Z7574,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z356,Z4536,Z356,Z356⟩,⟨(R u56 (R u23 Z1211 23) 56),Z5253,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z2032,Z6960,Z2032,Z2032⟩,⟨(R u128 Z3185 128),(R (R Z7773 u55 55) u94 94),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4806,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1360,Z5443,Z1360,Z1360⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7296 u16 16) u80 80),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3564⟩,⟨⟨Z921,Z4954,Z921,Z921⟩,⟨Z1531,Z5715,Z1531,Z1531⟩,⟨(R u113 Z2519 113),(R (R (R Z7385 u16 16) u55 55) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z985 u87 87),Z5000,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u23 Z1583 23),Z5821,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u49 Z2579 49),Z7432,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4266,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1109,(R Z5138 u78 78),Z1109,Z1109⟩,⟨(R u45 Z1892 45),Z6779,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2928 113),(R Z7646 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4735,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1266,Z5317,Z1266,Z1266⟩,⟨Z2064,Z7011,Z2064,Z2064⟩,Z3324⟩,⟨⟨(R u45 Z628 45),(R Z4859 u100 100),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1441,Z5486,Z1441,Z1441⟩,⟨(R u109 Z2321 109),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4012,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1017,Z5031,Z1017,Z1017⟩,⟨(R Z1621 u127 127),(R (R (R Z6253 u16 16) u28 28) u80 80),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7459 u94 94),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z286,(R Z4334 u100 100),Z286,Z286⟩,⟨Z1140,Z5193,Z1140,Z1140⟩,⟨Z1972,(R Z6850 u94 94),Z1972,Z1972⟩,⟨(R Z2994 u124 124),Z7678,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z488,(R Z4757 u78 78),Z488,Z488⟩,⟨Z1307,Z5355,Z1307,Z1307⟩,⟨(R u106 Z2197 106),(R (R Z7176 u16 16) u80 80),(R u106 Z2197 106),(R u106 Z2197 106)⟩,Z3417⟩,⟨⟨Z724,(R Z4909 u78 78),Z724,Z724⟩,⟨Z1468,Z5610,Z1468,Z1468⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4104,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1035,(R Z5075 u78 78),Z1035,Z1035⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6416 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2734,(R Z7523 u28 28),Z2734,Z2734⟩⟩,⟨⟨Z331,Z4452,Z331,Z331⟩,⟨(R (R u23 Z1172 23) u55 55),Z5220,(R (R u23 Z1172 23) u55 55),(R (R u23 Z1172 23) u55 55)⟩,⟨Z1993,(R (R Z6927 u16 16) u80 80),Z1993,Z1993⟩,⟨(R u45 Z3125 45),(R (R Z7739 u28 28) u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u107 Z547 107),Z4787,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1341,(R Z5388 u100 100),Z1341,Z1341⟩,⟨(R u107 Z2230 107),(R Z7239 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4935,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1517 u94 94),Z5661,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2507 113),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3774⟩⟩,⟨⟨⟨Z173,Z4192,Z173,Z173⟩,⟨Z1093,(R Z5097 u78 78),Z1093,Z1093⟩,⟨(R u107 Z1830 107),(R (R Z6592 u55 55) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z7593 u28 28),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4556 u100 100),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u56 Z1217 56),Z5263,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2046,Z6967,Z2046,Z2046⟩,⟨(R u128 Z3196 128),(R Z7782 u94 94),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z593,Z4827,Z593,Z593⟩,⟨(R (R Z1384 u28 28) u59 59),Z5452,(R (R Z1384 u28 28) u59 59),(R (R Z1384 u28 28) u59 59)⟩,⟨(R u107 (R u106 Z2272 106) 107),(R (R Z7301 u16 16) u80 80),(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,Z3579⟩,⟨⟨Z926,Z4959,Z926,Z926⟩,⟨Z1537,Z5745,Z1537,Z1537⟩,⟨(R u49 Z2526 49),Z7399,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3922,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z990,Z5007,Z990,Z990⟩,⟨(R u63 (R u23 Z1587 23) 63),(R (R Z6040 u16 16) u80 80),(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨(R u113 Z2604 113),(R (R Z7444 u28 28) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4286,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1113,(R Z5143 u78 78),Z1113,Z1113⟩,⟨(R u109 Z1925 109),Z6801,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2946,(R Z7650 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z423 1),Z4740,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1283,Z5322,Z1283,Z1283⟩,⟨(R u56 Z2068 56),Z7027,(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3335⟩,⟨⟨(R u109 Z660 109),Z4866,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1447,Z5587,Z1447,Z1447⟩,⟨(R u109 (R Z2328 u105 105) 109),(R (R Z7327 u16 16) u80 80),(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4052 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1022,(R Z5057 u78 78),Z1022,Z1022⟩,⟨Z1625,(R (R Z6273 u16 16) u80 80),Z1625,Z1625⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7493,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z295 u78 78),Z4364,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1145 u94 94),Z5198,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1979,Z6874,Z1979,Z1979⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z7692 u28 28),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4766 u78 78),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1315,Z5363,Z1315,Z1315⟩,⟨(R u106 (R Z2204 u105 105) 106),(R (R Z7180 u16 16) u80 80),(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,Z3436⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4913 u78 78),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1490,(R Z5618 u100 100),Z1490,Z1490⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7350 u16 16) u55 55) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4124 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1039,(R (R Z5079 u78 78) u100 100),Z1039,Z1039⟩,⟨Z1754,Z6464,Z1754,Z1754⟩,⟨Z2759,(R (R Z7536 u55 55) u94 94),Z2759,Z2759⟩⟩,⟨⟨Z344,Z4488,Z344,Z344⟩,⟨(R u23 Z1203 23),(R Z5238 u100 100),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R (R Z2017 u47 47) u55 55),Z6934,(R (R Z2017 u47 47) u55 55),(R (R Z2017 u47 47) u55 55)⟩,⟨(R u109 Z3150 109),(R Z7755 u28 28),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u107 Z556 107),Z4791,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1348,Z5431,Z1348,Z1348⟩,⟨(R u107 Z2238 107),(R Z7252 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3493⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4941,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1522,Z5667,Z1522,Z1522⟩,⟨(R u113 Z2511 113),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3826⟩⟩,⟨⟨⟨Z181,Z4204,Z181,Z181⟩,⟨Z1097,(R Z5117 u78 78),Z1097,Z1097⟩,⟨Z1844,Z6723,Z1844,Z1844⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z7603 u94 94),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z380,Z4564,Z380,Z380⟩,⟨Z1238,Z5270,Z1238,Z1238⟩,⟨Z2050,Z6978,Z2050,Z2050⟩,⟨(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R (R Z7788 u55 55) u94 94),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩⟩,⟨⟨Z606,Z4831,Z606,Z606⟩,⟨Z1391,Z5459,Z1391,Z1391⟩,⟨(R u45 Z2300 45),(R (R Z7307 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3601⟩,⟨⟨Z932,Z4980,Z932,Z932⟩,⟨Z1541,Z5761,Z1541,Z1541⟩,⟨(R u113 Z2549 113),Z7411,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z960,Z4986,Z960,Z960⟩,⟨(R u63 Z1576 63),(R Z5789 u100 100),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u113 Z2554 113),Z7419,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4220 u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1102,(R Z5125 u78 78),Z1102,Z1102⟩,⟨Z1856,(R (R Z6767 u16 16) u80 80),Z1856,Z1856⟩,⟨(R (R u56 (R Z2861 u55 55) 56) u64 64),Z7612,(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩⟩,⟨⟨Z389,(R Z4604 u100 100),Z389,Z389⟩,⟨(R (R Z1249 u87 87) u120 120),Z5290,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2056,(R Z6997 u28 28),Z2056,Z2056⟩,⟨(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128),Z7833,(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4840 u100 100),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1407,Z5468,Z1407,Z1407⟩,⟨(R u45 Z2311 45),(R (R Z7312 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3998,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z999,Z5016,Z999,Z999⟩,⟨(R u63 (R u23 Z1592 23) 63),Z6088,(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,⟨(R u113 Z2616 113),(R (R Z7450 u28 28) u55 55),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z262,Z4296,Z262,Z262⟩,⟨Z1125,(R Z5152 u78 78),Z1125,Z1125⟩,⟨Z1943,Z6824,Z1943,Z1943⟩,⟨(R u106 Z2978 106),(R Z7656 u94 94),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u65 Z449 65),Z4746,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1293,(R Z5343 u100 100),Z1293,Z1293⟩,⟨Z2090,(R (R Z7062 u16 16) u80 80),Z2090,Z2090⟩,Z3359⟩,⟨⟨Z688,Z4881,Z688,Z688⟩,⟨(R Z1461 u124 124),Z5596,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2337 45),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4073,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1027,(R Z5063 u78 78),Z1027,Z1027⟩,⟨(R u128 Z1658 128),(R Z6312 u28 28),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2708 113),Z7506,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u23 Z303 23),Z4426,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u23 Z1151 23),Z5206,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1985,(R (R Z6918 u16 16) u80 80),Z1985,Z1985⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7703 u94 94),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u43 Z516 43),Z4773,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1326,(R Z5373 u100 100),Z1326,Z1326⟩,⟨(R u43 Z2216 43),(R Z7193 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3454⟩,⟨⟨(R Z773 u80 80),Z4922,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1507,Z5630,Z1507,Z1507⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z7356 u16 16) u28 28) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3761⟩⟩,⟨⟨⟨Z158,(R Z4150 u78 78),Z158,Z158⟩,⟨(R u23 Z1057 23),(R Z5089 u78 78),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u106 Z1777 106),(R Z6552 u28 28),(R u106 Z1777 106),(R u106 Z1777 106)⟩,⟨Z2780,(R Z7568 u28 28),Z2780,Z2780⟩⟩,⟨⟨(R Z352 u87 87),(R Z4520 u100 100),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u56 (R u23 Z1208 23) 56),Z5247,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z2025,Z6942,Z2025,Z2025⟩,⟨(R Z3179 u64 64),(R Z7764 u28 28),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z567,Z4802,Z567,Z567⟩,⟨(R Z1356 u94 94),Z5436,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2247 43),(R (R Z7293 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3540⟩,⟨⟨Z906,Z4947,Z906,Z906⟩,⟨Z1527,(R Z5708 u100 100),Z1527,Z1527⟩,⟨(R u113 Z2516 113),(R (R Z7375 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z982,(R Z4993 u100 100),Z982,Z982⟩,⟨(R u23 Z1580 23),(R Z5800 u100 100),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2558 113),Z7428,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4248,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1106,(R Z5130 u78 78),Z1106,Z1106⟩,⟨Z1862,(R (R Z6773 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u49 Z2902 49),Z7637,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z398,Z4704,Z398,Z398⟩,⟨(R Z1253 u120 120),Z5314,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2061 56),(R (R Z7006 u55 55) u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z618,(R Z4850 u100 100),Z618,Z618⟩,⟨Z1411,(R Z5476 u100 100),Z1411,Z1411⟩,⟨(R u109 Z2316 109),(R (R Z7320 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4006,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,(R Z5024 u100 100),Z1008,Z1008⟩,⟨Z1610,(R (R Z6236 u16 16) u80 80),Z1610,Z1610⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7456 u94 94),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z277,Z4328,Z277,Z277⟩,⟨Z1133,(R Z5170 u78 78),Z1133,Z1133⟩,⟨Z1967,(R Z6843 u28 28),Z1967,Z1967⟩,⟨Z2990,(R Z7664 u55 55),Z2990,Z2990⟩⟩,⟨⟨Z470,(R Z4753 u78 78),Z470,Z470⟩,⟨Z1304,Z5350,Z1304,Z1304⟩,⟨(R (R Z2100 u100 100) u120 120),(R Z7149 u55 55),(R (R Z2100 u100 100) u120 120),(R (R Z2100 u100 100) u120 120)⟩,Z3395⟩,⟨⟨(R Z695 u16 16),(R Z4905 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1465 u124 124),Z5606,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2357 109),(R (R Z7338 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4082,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,(R Z5068 u78 78),Z1031,Z1031⟩,⟨Z1678,(R Z6340 u55 55),Z1678,Z1678⟩,⟨(R u113 Z2720 113),Z7514,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u23 Z320 23),Z4444,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1160 23),Z5212,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1990,(R (R (R Z6923 u16 16) u80 80) u94 94),Z1990,Z1990⟩,⟨(R u63 (R u45 Z3117 45) 63),(R (R Z7736 u28 28) u94 94),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R u43 Z531 43),Z4782,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1335,(R Z5382 u100 100),Z1335,Z1335⟩,⟨(R u107 Z2227 107),Z7232,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4927,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1514 u94 94),Z5653,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R Z2483 u80 80),(R (R (R Z7360 u16 16) u28 28) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3765⟩⟩,⟨⟨⟨Z164,(R Z4172 u78 78),Z164,Z164⟩,⟨(R Z1089 u87 87),(R (R Z5093 u78 78) u100 100),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1807,(R Z6584 u94 94),Z1807,Z1807⟩,⟨(R Z2784 u120 120),(R Z7579 u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z359,Z4546,Z359,Z359⟩,⟨Z1213,Z5256,Z1213,Z1213⟩,⟨Z2035,(R Z6961 u28 28),Z2035,Z2035⟩,⟨(R u128 Z3186 128),(R Z7776 u94 94),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R Z589 u28 28),Z4808,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1371,Z5444,Z1371,Z1371⟩,⟨(R u43 Z2251 43),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3572⟩,⟨⟨Z922,Z4955,Z922,Z922⟩,⟨Z1532,(R Z5720 u100 100),Z1532,Z1532⟩,⟨(R u113 Z2521 113),(R (R Z7388 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z986,Z5002,Z986,Z986⟩,⟨Z1584,(R Z5992 u28 28),Z1584,Z1584⟩,⟨(R u49 Z2591 49),(R Z7434 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z231 65),Z4268,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1110,(R (R Z5139 u78 78) u100 100),Z1110,Z1110⟩,⟨(R u45 Z1905 45),Z6781,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2930 113),(R Z7647 u28 28),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4736,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1278,(R Z5318 u100 100),Z1278,Z1278⟩,⟨(R u56 Z2065 56),Z7016,(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3325⟩,⟨⟨(R u45 Z634 45),Z4860,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1442,Z5489,Z1442,Z1442⟩,⟨(R u109 Z2325 109),(R (R Z7324 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4024,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,Z5034,Z1018,Z1018⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R (R Z6257 u16 16) u80 80) u94 94),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7474,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z289,(R Z4336 u100 100),Z289,Z289⟩,⟨(R Z1142 u94 94),Z5195,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1973,(R Z6851 u94 94),Z1973,Z1973⟩,⟨(R u107 Z3041 107),(R Z7679 u55 55),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4758 u78 78),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1312,Z5356,Z1312,Z1312⟩,⟨(R u106 Z2201 106),(R (R Z7177 u16 16) u80 80),(R u106 Z2201 106),(R u106 Z2201 106)⟩,Z3432⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4910 u78 78),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1471,Z5612,Z1471,Z1471⟩,⟨(R u109 Z2363 109),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4113,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1036,(R Z5076 u78 78),Z1036,Z1036⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6428,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u56 Z2748 56),(R Z7526 u28 28),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z333,Z4470,Z333,Z333⟩,⟨(R (R u23 Z1173 23) u55 55),Z5235,(R (R u23 Z1173 23) u55 55),(R (R u23 Z1173 23) u55 55)⟩,⟨Z1994,(R (R Z6928 u16 16) u80 80),Z1994,Z1994⟩,⟨(R u109 Z3137 109),(R Z7743 u28 28),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u107 Z548 107),Z4788,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1342,Z5392,Z1342,Z1342⟩,⟨(R u107 Z2235 107),Z7246,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4937,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1518,(R Z5663 u100 100),Z1518,Z1518⟩,⟨(R u113 Z2508 113),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3810⟩⟩,⟨⟨⟨Z175,Z4201,Z175,Z175⟩,⟨(R Z1094 u87 87),(R Z5100 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1833 u100 100),Z6612,(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z7599 u94 94),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z377 u16 16),Z4558,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1219 56),Z5266,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2047,(R Z6968 u55 55),Z2047,Z2047⟩,⟨(R u128 Z3198 128),(R Z7783 u94 94),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z594,Z4828,Z594,Z594⟩,⟨(R (R Z1385 u28 28) u59 59),Z5454,(R (R Z1385 u28 28) u59 59),(R (R Z1385 u28 28) u59 59)⟩,⟨(R u107 Z2275 107),(R (R Z7302 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3589⟩,⟨⟨Z927,Z4961,Z927,Z927⟩,⟨Z1538,(R Z5753 u100 100),Z1538,Z1538⟩,⟨(R u49 Z2528 49),(R Z7401 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3978 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z992,Z5010,Z992,Z992⟩,⟨(R u63 Z1588 63),Z6044,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2605 113),(R Z7445 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4288,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1114,(R Z5146 u78 78),Z1114,Z1114⟩,⟨(R u109 Z1930 109),Z6810,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u60 Z2947 60),(R Z7652 u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4741,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1284,Z5325,Z1284,Z1284⟩,⟨(R u56 Z2069 56),(R (R Z7056 u16 16) u80 80),(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3337⟩,⟨⟨(R u109 Z663 109),(R Z4868 u100 100),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1450,Z5588,Z1450,Z1450⟩,⟨Z2329,(R (R Z7328 u16 16) u80 80),Z2329,Z2329⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4056,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z5058 u78 78),Z1023,Z1023⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z6276 u16 16) u80 80),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7496,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z297 u78 78),Z4421,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1146 u94 94),(R Z5199 u100 100),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1981,(R Z6875 u55 55),Z1981,Z1981⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R Z7694 u28 28) u55 55),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u106 Z501 106),Z4768,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1316,(R Z5364 u100 100),Z1316,Z1316⟩,⟨(R u106 (R Z2205 u105 105) 106),(R (R (R Z7185 u16 16) u55 55) u80 80),(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,Z3437⟩,⟨⟨(R Z750 u47 47),(R Z4914 u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1492,(R Z5620 u100 100),Z1492,Z1492⟩,⟨Z2435,(R (R Z7351 u16 16) u80 80),Z2435,Z2435⟩,Z3756⟩⟩,⟨⟨⟨Z139,(R Z4140 u78 78),Z139,Z139⟩,⟨Z1040,(R Z5080 u78 78),Z1040,Z1040⟩,⟨(R Z1755 u42 42),Z6472,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨Z2768,Z7541,Z2768,Z2768⟩⟩,⟨⟨(R Z347 u87 87),Z4494,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1204 23),Z5239,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R Z2018 u47 47),Z6935,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u109 Z3151 109),(R Z7759 u28 28),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u107 Z557 107),Z4794,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1349,Z5432,Z1349,Z1349⟩,⟨(R u107 Z2239 107),(R Z7255 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3496⟩,⟨⟨Z883,Z4942,Z883,Z883⟩,⟨Z1523,(R Z5675 u100 100),Z1523,Z1523⟩,⟨(R u113 Z2512 113),(R (R Z7371 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3828⟩⟩,⟨⟨⟨Z184,Z4208,Z184,Z184⟩,⟨Z1098,(R (R Z5118 u78 78) u100 100),Z1098,Z1098⟩,⟨Z1847,Z6725,Z1847,Z1847⟩,⟨(R u56 Z2852 56),Z7605,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z382,Z4572,Z382,Z382⟩,⟨Z1239,Z5272,Z1239,Z1239⟩,⟨Z2051,(R Z6979 u55 55),Z2051,Z2051⟩,⟨(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64),(R (R Z7791 u55 55) u94 94),(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64)⟩⟩,⟨⟨Z607,Z4833,Z607,Z607⟩,⟨Z1397,Z5462,Z1397,Z1397⟩,⟨(R u45 Z2301 45),(R (R Z7308 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3602⟩,⟨⟨Z933,Z4981,Z933,Z933⟩,⟨Z1572,Z5763,Z1572,Z1572⟩,⟨(R u113 Z2550 113),Z7412,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,Z4989,Z970,Z970⟩,⟨(R u23 Z1577 23),(R Z5791 u100 100),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2555 113),(R Z7420 u55 55),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z192 u100 100),Z4228,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1103,(R Z5127 u78 78),Z1103,Z1103⟩,⟨Z1858,(R (R (R Z6769 u16 16) u28 28) u80 80),Z1858,Z1858⟩,⟨(R (R u56 (R Z2862 u55 55) 56) u64 64),Z7618,(R (R u56 (R Z2862 u55 55) 56) u64 64),(R (R u56 (R Z2862 u55 55) 56) u64 64)⟩⟩,⟨⟨Z391,Z4632,Z391,Z391⟩,⟨(R (R Z1250 u87 87) u120 120),Z5293,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u56 Z2057 56),(R Z7003 u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128),(R Z7834 u55 55),(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128)⟩⟩,⟨⟨Z615,Z4844,Z615,Z615⟩,⟨Z1408,Z5471,Z1408,Z1408⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z7314 u16 16) u80 80),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4000,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1001,Z5019,Z1001,Z1001⟩,⟨Z1599,(R Z6092 u55 55),Z1599,Z1599⟩,⟨(R u113 Z2617 113),(R Z7451 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z263,Z4318,Z263,Z263⟩,⟨Z1127,(R Z5155 u78 78),Z1127,Z1127⟩,⟨Z1962,Z6834,Z1962,Z1962⟩,⟨Z2979,(R (R Z7657 u55 55) u94 94),Z2979,Z2979⟩⟩,⟨⟨(R Z455 u105 105),Z4749,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1296,Z5344,Z1296,Z1296⟩,⟨(R (R Z2096 u100 100) u120 120),(R (R (R Z7065 u16 16) u55 55) u80 80),(R (R Z2096 u100 100) u120 120),(R (R Z2096 u100 100) u120 120)⟩,Z3392⟩,⟨⟨(R Z692 u16 16),Z4887,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1462 u124 124),Z5598,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2338 45),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4075,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1028,(R (R Z5064 u78 78) u100 100),Z1028,Z1028⟩,⟨(R u128 Z1660 128),(R Z6316 u94 94),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2712 113),Z7507,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u23 Z308 23),Z4427,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1153 23),Z5209,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1986,(R (R Z6919 u16 16) u80 80),Z1986,Z1986⟩,⟨Z3105,Z7708,Z3105,Z3105⟩⟩,⟨⟨(R u43 Z519 43),Z4774,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1327,Z5374,Z1327,Z1327⟩,⟨(R u43 Z2218 43),Z7200,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3455⟩,⟨⟨(R Z774 u80 80),Z4924,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1509,Z5633,Z1509,Z1509⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z7357 u16 16) u28 28) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3762⟩⟩,⟨⟨⟨Z159,(R Z4152 u78 78),Z159,Z159⟩,⟨Z1076,(R Z5090 u78 78),Z1076,Z1076⟩,⟨(R Z1780 u100 100),(R Z6572 u94 94),(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨(R Z2781 u120 120),(R Z7569 u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z353,Z4528,Z353,Z353⟩,⟨(R u23 Z1209 23),Z5248,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2026,(R Z6943 u55 55),Z2026,Z2026⟩,⟨(R Z3181 u64 64),(R Z7771 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4803,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1358 u94 94),Z5438,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7294 u16 16) u80 80),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3553⟩,⟨⟨Z907,Z4950,Z907,Z907⟩,⟨Z1529,Z5709,Z1529,Z1529⟩,⟨(R u113 Z2517 113),(R (R Z7383 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z983 u87 87),Z4994,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u63 (R u23 Z1581 23) 63),(R Z5809 u100 100),(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨Z2574,Z7429,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z225 65),Z4254,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1107,(R Z5133 u78 78),Z1107,Z1107⟩,⟨Z1863,(R (R Z6774 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u113 Z2921 113),(R (R Z7643 u28 28) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4733 u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1254,Z5315,Z1254,Z1254⟩,⟨Z2062,(R Z7007 u94 94),Z2062,Z2062⟩,Z3317⟩,⟨⟨(R u45 Z622 45),Z4854,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1412,(R Z5479 u100 100),Z1412,Z1412⟩,⟨(R u109 Z2317 109),(R (R Z7321 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4008,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1014 u28 28),(R Z5027 u100 100),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R Z1619 u87 87),(R (R Z6244 u16 16) u80 80),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u60 Z2637 60),(R Z7457 u94 94),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z283,Z4330,Z283,Z283⟩,⟨Z1134,(R Z5176 u78 78),Z1134,Z1134⟩,⟨Z1969,(R Z6844 u28 28),Z1969,Z1969⟩,⟨(R u106 Z2991 106),Z7673,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z471,(R Z4755 u78 78),Z471,Z471⟩,⟨Z1305,Z5352,Z1305,Z1305⟩,⟨(R (R Z2101 u100 100) u120 120),(R (R Z7173 u16 16) u80 80),(R (R Z2101 u100 100) u120 120),(R (R Z2101 u100 100) u120 120)⟩,Z3397⟩,⟨⟨Z696,(R Z4906 u78 78),Z696,Z696⟩,⟨Z1466,(R Z5608 u100 100),Z1466,Z1466⟩,⟨(R u109 Z2358 109),(R (R Z7339 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4096,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1032,(R Z5071 u78 78),Z1032,Z1032⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6364 u28 28),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2725 113),Z7517,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z328,Z4450,Z328,Z328⟩,⟨(R u23 Z1162 23),(R Z5213 u100 100),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1991,(R (R Z6924 u16 16) u80 80),Z1991,Z1991⟩,⟨(R u63 (R u45 Z3119 45) 63),(R (R Z7737 u28 28) u94 94),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R u107 Z542 107),Z4784,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1336,(R Z5383 u100 100),Z1336,Z1336⟩,⟨(R u107 Z2228 107),Z7233,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3462⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4929,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1515 u94 94),(R Z5654 u100 100),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2505 49),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3771⟩⟩,⟨⟨⟨Z165,Z4189,Z165,Z165⟩,⟨(R Z1090 u87 87),(R Z5094 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1827 107),(R Z6585 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2785,Z7584,Z2785,Z2785⟩⟩,⟨⟨Z365,Z4548,Z365,Z365⟩,⟨(R u56 Z1214 56),Z5258,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2043,(R Z6962 u94 94),Z2043,Z2043⟩,⟨Z3189,(R Z7777 u94 94),Z3189,Z3189⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4811,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1382 u28 28) u59 59),(R Z5445 u100 100),(R (R Z1382 u28 28) u59 59),(R (R Z1382 u28 28) u59 59)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3575⟩,⟨⟨Z923,Z4956,Z923,Z923⟩,⟨Z1535,(R Z5723 u100 100),Z1535,Z1535⟩,⟨(R u49 Z2524 49),(R (R (R Z7389 u16 16) u55 55) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3885,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z988 u87 87),(R Z5003 u100 100),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u63 Z1585 63),(R Z5996 u94 94),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2602 113),(R Z7435 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4270,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1111,(R Z5140 u78 78),Z1111,Z1111⟩,⟨(R u109 Z1918 109),Z6788,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2937 113),(R Z7648 u28 28),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4738,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1279,Z5319,Z1279,Z1279⟩,⟨(R u56 Z2066 56),Z7022,(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z3327⟩,⟨⟨(R u109 Z657 109),Z4861,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1444,Z5492,Z1444,Z1444⟩,⟨(R u109 Z2326 109),(R (R Z7325 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4030,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,Z5040,Z1019,Z1019⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R (R Z6260 u16 16) u80 80) u94 94),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u56 Z2647 56),Z7475,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z292,Z4352,Z292,Z292⟩,⟨(R Z1143 u94 94),Z5196,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1975,(R Z6852 u94 94),Z1975,Z1975⟩,⟨(R u107 Z3045 107),(R Z7682 u55 55),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4759 u78 78) u100 100),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1313,Z5358,Z1313,Z1313⟩,⟨(R u106 (R Z2202 u105 105) 106),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,Z3433⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4911 u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1477,Z5615,Z1477,Z1477⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7345 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4115,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1037,(R Z5077 u78 78),Z1037,Z1037⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6456 u28 28),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u56 Z2749 56),(R Z7529 u28 28),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z335,Z4474,Z335,Z335⟩,⟨Z1201,Z5236,Z1201,Z1201⟩,⟨Z1995,(R (R (R Z6929 u16 16) u55 55) u80 80),Z1995,Z1995⟩,⟨(R u109 Z3139 109),(R (R Z7745 u28 28) u55 55),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u107 Z551 107),Z4789,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1343,Z5401,Z1343,Z1343⟩,⟨(R u107 Z2236 107),(R (R Z7248 u28 28) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4939,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1520,Z5664,Z1520,Z1520⟩,⟨(R u113 Z2509 113),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3813⟩⟩,⟨⟨⟨Z178,Z4202,Z178,Z178⟩,⟨Z1095,(R Z5115 u78 78),Z1095,Z1095⟩,⟨Z1841,(R Z6664 u55 55),Z1841,Z1841⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7601 u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4560,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 Z1220 56),(R Z5268 u100 100),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2048,(R Z6973 u94 94),Z2048,Z2048⟩,⟨(R Z3209 u94 94),(R (R Z7784 u55 55) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z599,(R Z4829 u100 100),Z599,Z599⟩,⟨Z1388,(R Z5455 u100 100),Z1388,Z1388⟩,⟨(R u45 Z2298 45),(R (R Z7303 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3591⟩,⟨⟨Z930,Z4964,Z930,Z930⟩,⟨Z1539,(R Z5754 u100 100),Z1539,Z1539⟩,⟨(R u49 Z2531 49),Z7405,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z3980 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z993,(R Z5012 u100 100),Z993,Z993⟩,⟨(R u23 Z1589 23),Z6052,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2612 113),(R Z7447 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z244,Z4293,Z244,Z244⟩,⟨Z1115,(R (R Z5148 u78 78) u100 100),Z1115,Z1115⟩,⟨(R u109 Z1931 109),Z6812,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u60 Z2957 60),(R Z7653 u94 94),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4742 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1286,Z5340,Z1286,Z1286⟩,⟨Z2077,(R (R (R Z7058 u16 16) u28 28) u80 80),Z2077,Z2077⟩,Z3339⟩,⟨⟨(R u109 Z664 109),(R Z4871 u100 100),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1451,(R Z5589 u100 100),Z1451,Z1451⟩,⟨(R u45 Z2331 45),(R (R (R Z7329 u16 16) u55 55) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4062,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1024,(R Z5060 u78 78),Z1024,Z1024⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z6280 u16 16) u80 80),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z7502 u28 28),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z298 u78 78),Z4423,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1147 u94 94),Z5200,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1982,(R (R Z6885 u16 16) u80 80),Z1982,Z1982⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R Z7695 u28 28),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u106 Z505 106),Z4769,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1317,Z5366,Z1317,Z1317⟩,⟨(R u106 (R Z2206 u105 105) 106),Z7190,(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,Z3439⟩,⟨⟨Z764,(R Z4916 u78 78),Z764,Z764⟩,⟨Z1503,(R Z5623 u100 100),Z1503,Z1503⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R (R (R Z7353 u16 16) u28 28) u80 80) u94 94),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3758⟩⟩,⟨⟨⟨Z141,(R Z4144 u78 78),Z141,Z141⟩,⟨Z1041,(R Z5081 u78 78),Z1041,Z1041⟩,⟨(R Z1756 u42 42),Z6480,(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨Z2769,(R Z7543 u55 55),Z2769,Z2769⟩⟩,⟨⟨(R Z349 u87 87),Z4496,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u56 (R u23 Z1205 23) 56),Z5240,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨(R (R Z2020 u47 47) u55 55),(R Z6937 u94 94),(R (R Z2020 u47 47) u55 55),(R (R Z2020 u47 47) u55 55)⟩,⟨(R Z3153 u127 127),(R (R Z7760 u28 28) u55 55),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u107 Z558 107),Z4797,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1353,Z5433,Z1353,Z1353⟩,⟨(R u107 Z2240 107),(R Z7261 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3498⟩,⟨⟨Z894,(R Z4943 u100 100),Z894,Z894⟩,⟨Z1524,(R Z5678 u100 100),Z1524,Z1524⟩,⟨(R u113 Z2513 113),(R (R Z7372 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3829⟩⟩,⟨⟨⟨Z188,Z4212,Z188,Z188⟩,⟨Z1099,(R Z5119 u78 78),Z1099,Z1099⟩,⟨Z1849,(R (R Z6732 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u56 Z2853 56),Z7607,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z383,Z4582,Z383,Z383⟩,⟨Z1241,Z5275,Z1241,Z1241⟩,⟨(R u56 Z2052 56),(R Z6983 u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R u63 (R (R (R Z3236 u47 47) u55 55) u59 59) 63) u64 64),(R Z7800 u55 55),(R (R u63 (R (R (R Z3236 u47 47) u55 55) u59 59) 63) u64 64),(R (R u63 (R (R (R Z3236 u47 47) u55 55) u59 59) 63) u64 64)⟩⟩,⟨⟨Z611,Z4836,Z611,Z611⟩,⟨Z1400,(R Z5464 u100 100),Z1400,Z1400⟩,⟨(R u45 Z2307 45),(R (R Z7309 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3613⟩,⟨⟨Z934,(R Z4982 u100 100),Z934,Z934⟩,⟨Z1573,Z5766,Z1573,Z1573⟩,⟨(R u113 Z2551 113),(R Z7413 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32089 ok32089)
