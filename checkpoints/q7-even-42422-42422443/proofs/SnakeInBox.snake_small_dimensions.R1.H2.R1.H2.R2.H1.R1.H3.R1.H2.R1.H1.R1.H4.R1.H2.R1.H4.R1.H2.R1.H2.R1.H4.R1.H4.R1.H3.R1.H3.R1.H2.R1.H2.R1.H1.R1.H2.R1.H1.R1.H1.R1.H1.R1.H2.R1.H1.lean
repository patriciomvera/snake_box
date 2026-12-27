import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s27811 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3539313) (lf 122060556337246) (lf 548871)) (node (lf 29140078370853) (lf 1035930179480633402) (lf 29140078370853) (lf 29140078370853)) (node (lf 6107537483) (lf 8412679167994082541622) (lf 6107537483) (lf 6107537483)) (node (lf 974931) (lf 118759873077336) (lf 974931) (lf 974931))) (node (node (lf 9597722763) (lf 138547391594540) (lf 9597722763) (lf 9597722763)) (node (lf 11879645328) (lf 1135006070465789996) (lf 11879645328) (lf 11879645328)) (node (lf 12544308436063486509076) (lf 8043744298613848326220) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1108019664322756792) (lf 120958091378702) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 84023517546404981246148614) (lf 102263641997370) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642841255) (lf 1026919677798285358) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376087639) (lf 9371972930014716657754) (lf 6376087639) (lf 6376087639)) (node (lf 3293453) (lf 972874286870757402) (lf 3293453) (lf 3293453))) (node (node (lf 12684845197) (lf 1144039658134208519) (lf 12684845197) (lf 12684845197)) (node (lf 105015844192414) (lf 9371765743541136310324) (lf 105015844192414) (lf 105015844192414)) (node (lf 15638257893) (lf 103364428587034) (lf 15638257893) (lf 15638257893)) (node (lf 3522881) (lf 999903582692819006) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 10604118094) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082885) (lf 918836583800078394) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859763) (lf 124809335324742) (lf 1859763) (lf 1859763))) (node (node (lf 1171471) (lf 138546786975749) (lf 1171471) (lf 1171471)) (node (lf 12148170915) (lf 1035930175722176556) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881943) (lf 117653516222542) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436586065756268) (lf 792721505279803412) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214797335) (lf 9060384846) (lf 2214797335) (lf 2214797335)) (node (lf 11511025036863824265240) (lf 102260219002926) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1144036915530088606) (lf 1022401787203895308) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3293463) (lf 882808891795603488) (lf 3293463) (lf 3293463))) (node (node (lf 990895282853200012) (lf 100066161770540) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 14161633475) (lf 98963563331636) (lf 14161633475) (lf 14161633475)) (node (lf 1941731) (lf 124806382256164) (lf 1941731) (lf 1941731)) (node (lf 3490125) (lf 17181573296) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1171591) (lf 102265185689658) (lf 1171591) (lf 1171591)) (node (lf 7046897705) (lf 119857371545690) (lf 7046897705) (lf 7046897705)) (node (lf 8707800064226900869260) (lf 981886979388637242) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023543) (lf 17181728988) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 98965107114036) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740197) (lf 138546787237932) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401673) (lf 1135033558256894030) (lf 5973401673) (lf 5973401673)) (node (lf 115457101795695841518534718) (lf 120958896734228) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12416458905) (lf 9060614228) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559979) (lf 125351037091886) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876069) (lf 1022399588314824718) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 990910676283883556) (lf 3375405) (lf 3375405))) (node (node (lf 105014032031887) (lf 10603839534) (lf 105014032031887) (lf 105014032031887)) (node (lf 47834058006599) (lf 9371972909123995729972) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389501029) (lf 1044959919260631078) (lf 8389501029) (lf 8389501029)) (node (lf 3391835) (lf 114362364166212) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1187973) (lf 138549069406332) (lf 1187973) (lf 1187973)) (node (lf 3959808043) (lf 117653515911212) (lf 3959808043) (lf 3959808043)) (node (lf 5839167571) (lf 1026922977138868282) (lf 5839167571) (lf 5839167571)) (node (lf 16577650871) (lf 972874285931233292) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 1135007169977434117) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 1135026961187029036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510733439131) (lf 1144039658134208596) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326211) (lf 140749300744214) (lf 3326211) (lf 3326211))) (node (node (lf 14698111115) (lf 1026940570734198874) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 1144034160575987758) (lf 1564735) (lf 1564735)) (node (lf 65427989127207) (lf 1022435872601735188) (lf 65427989127207) (lf 65427989127207)) (node (lf 3473719) (lf 972878686393663544) (lf 3473719) (lf 3473719))) (node (node (lf 10805829785) (lf 837769596852715574) (lf 10805829785) (lf 10805829785)) (node (lf 5973286981) (lf 7896125297933001785398) (lf 5973286981) (lf 5973286981)) (node (lf 7449927759) (lf 17181311075) (lf 7449927759) (lf 7449927759)) (node (lf 3457383) (lf 120960239255614) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473779) (lf 999920078051590232) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 112160789872716) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107521091) (lf 9298140897932261146678) (lf 6107521091) (lf 6107521091)) (node (lf 679987) (lf 127555966140515) (lf 679987) (lf 679987))) (node (node (lf 10403045515) (lf 100064484048942) (lf 10403045515) (lf 10403045515)) (node (lf 11879645328) (lf 100061195714604) (lf 11879645328) (lf 11879645328)) (node (lf 65427317923927) (lf 9298122895628379537484) (lf 65427317923927) (lf 65427317923927)) (node (lf 1040507) (lf 114361826918414) (lf 1040507) (lf 1040507))) (node (node (lf 118209782161559) (lf 1144016568860000314) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505322647) (lf 1144013269854748718) (lf 135802505322647) (lf 135802505322647)) (node (lf 8523604055) (lf 1144034160576168026) (lf 8523604055) (lf 8523604055)) (node (lf 3260687) (lf 140751448260634) (lf 3260687) (lf 3260687))) (node (node (lf 12684894357) (lf 1135033558861054054) (lf 12684894357) (lf 12684894357)) (node (lf 4228325409) (lf 7896044232040197341236) (lf 4228325409) (lf 4228325409)) (node (lf 909421) (lf 140747823931418) (lf 909421) (lf 909421)) (node (lf 3227973) (lf 114362364067908) (lf 3227973) (lf 3227973)))) (node (node (node (lf 106501) (lf 3408255) (lf 106501) (lf 106501)) (node (lf 88859811120685952352403462) (lf 125354929586260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793849485) (lf 8486421110491804434490) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389566565) (lf 14765654139) (lf 8389566565) (lf 8389566565))) (node (node (lf 79174434898054) (lf 139647037456430) (lf 79174434898054) (lf 79174434898054)) (node (lf 12282388627) (lf 112155421147180) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631447) (lf 981902372551442510) (lf 122609976631447) (lf 122609976631447)) (node (lf 141304224653501) (lf 792724803814735892) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3825410069) (lf 8926396494) (lf 3825410069) (lf 3825410069)) (node (lf 12416639129) (lf 1035930175722176558) (lf 12416639129) (lf 12416639129)) (node (lf 23623090264) (lf 124806382059532) (lf 23623090264) (lf 23623090264)) (node (lf 3244315) (lf 990896382364074016) (lf 3244315) (lf 3244315))) (node (node (lf 88521357615247) (lf 10603888684) (lf 88521357615247) (lf 88521357615247)) (node (lf 55531042086981) (lf 1035926877187506228) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958115) (lf 124808529739812) (lf 1958115) (lf 1958115)) (node (lf 3490127) (lf 127558114213992) (lf 3490127) (lf 3490127)))) (node (node (node (lf 204807) (lf 10603888645) (lf 204807) (lf 204807)) (node (lf 15637749927) (lf 125354929684580) (lf 15637749927) (lf 15637749927)) (node (lf 43435743043599) (lf 1144016568389894202) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986798679) (lf 7969633027961332547596) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027202705) (lf 1144013269854748679) (lf 14027202705) (lf 14027202705)) (node (lf 99517816152213) (lf 125351037141036) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311374549144) (lf 1144052852273938510) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358887615) (lf 140751448211476) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 50031738707979) (lf 138547525812308) (lf 50031738707979) (lf 50031738707979)) (node (lf 103916399583387) (lf 139646433083438) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598678076771388835266596) (lf 1022418280012775438) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506477) (lf 114361021808678) (lf 3506477) (lf 3506477))) (node (node (lf 122606218043535) (lf 126454441230382) (lf 122606218043535) (lf 122606218043535)) (node (lf 98531217821732469624815622) (lf 1135006070466281524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389500973) (lf 15235252400) (lf 8389500973) (lf 8389500973)) (node (lf 3539291) (lf 118761215983704) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1253521) (lf 98964972404780) (lf 1253521) (lf 1253521)) (node (lf 12550758563) (lf 138546786975788) (lf 12550758563) (lf 12550758563)) (node (lf 6107586579) (lf 9371981919621785370682) (lf 6107586579) (lf 6107586579)) (node (lf 16577667257) (lf 855787292689154060) (lf 16577667257) (lf 16577667257))) (node (node (lf 1220629) (lf 1144014369836744758) (lf 1220629) (lf 1220629)) (node (lf 31339772796951) (lf 1144039658134208556) (lf 31339772796951) (lf 31339772796951)) (node (lf 120410684874907) (lf 138546787516500) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 972880883672088598) (lf 3547567) (lf 3547567))) (node (node (lf 102815008776331) (lf 119855828041818) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228309039) (lf 126451354222638) (lf 4228309039) (lf 4228309039)) (node (lf 128108608413863) (lf 1022405086409916438) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326265) (lf 140749837828152) (lf 3326265) (lf 3326265))) (node (node (lf 2886000675) (lf 981884784928833590) (lf 2886000675) (lf 2886000675)) (node (lf 14027399367) (lf 9371864823832450269238) (lf 14027399367) (lf 14027399367)) (node (lf 7449731119) (lf 103366441852984) (lf 7449731119) (lf 7449731119)) (node (lf 3342697) (lf 999920076306759742) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 1035940075085283404) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980235) (lf 9298185933928534933558) (lf 13758980235) (lf 13758980235)) (node (lf 2007267) (lf 124808529952830) (lf 2007267) (lf 2007267))) (node (node (lf 7453250302387237781643) (lf 9060335662) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959857203) (lf 1135007169977434156) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 9371927886321861476428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089211) (lf 120960238862350) (lf 2089211) (lf 2089211))) (node (node (lf 118209782210711) (lf 112159246417996) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 100061195714606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451407) (lf 1135033558256975974) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195157) (lf 103365905481760) (lf 3195157) (lf 3195157))) (node (node (lf 14832607393) (lf 1144040758250029158) (lf 14832607393) (lf 14832607393)) (node (lf 175926021652512) (lf 9297996781644673400884) (lf 175926021652512) (lf 175926021652512)) (node (lf 909411) (lf 103364831240224) (lf 909411) (lf 909411)) (node (lf 3211591) (lf 114362498285638) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 1035927981128999046) (lf 139648580960340) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 130306960662733) (lf 102260219166778) (lf 130306960662733) (lf 130306960662733)) (node (lf 7852564533) (lf 17181573219) (lf 7852564533) (lf 7852564533))) (node (node (lf 1140973581) (lf 98964972666932) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 1026932871938015276) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 1144031961552699470) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513900345131196) (lf 891809493175287828) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5973155865) (lf 139647037456462) (lf 5973155865) (lf 5973155865)) (node (lf 1531963) (lf 112155421147182) (lf 1531963) (lf 1531963)) (node (lf 827491) (lf 1022421578413490188) (lf 827491) (lf 827491)) (node (lf 3195173) (lf 855780697230000164) (lf 3195173) (lf 3195173))) (node (node (lf 105014166282391) (lf 126454441230380) (lf 105014166282391) (lf 105014166282391)) (node (lf 125907840311491) (lf 8486466143189543338036) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859755) (lf 124806382272550) (lf 1859755) (lf 1859755)) (node (lf 3490133) (lf 114361827262520) (lf 3490133) (lf 3490133)))) (node (node (node (lf 598033) (lf 117658348478550) (lf 598033) (lf 598033)) (node (lf 12416589993) (lf 138549069316208) (lf 12416589993) (lf 12416589993)) (node (lf 12322920488879339945998) (lf 963872582355566650) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2023655) (lf 846759202713157644) (lf 2023655) (lf 2023655))) (node (node (lf 1812111379) (lf 100064618463286) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025317) (lf 981902372551442476) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696389844703002650) (lf 1135024762163740756) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9445881521099734106302) (lf 7969714098252183502870) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1270064576834265098) (lf 981902375571374166) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 9224227824150619963546) (lf 138546787287086) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 130307497435301) (lf 124808529559566) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440943) (lf 936849888703348774) (lf 3440943) (lf 3440943))) (node (node (lf 8191075032088930599054) (lf 819754098831573044) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1035937878814244998) (lf 837769591484006454) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16980484301) (lf 124807858749510) (lf 16980484301) (lf 16980484301)) (node (lf 3473761) (lf 120960776110168) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1646745) (lf 112159246352428) (lf 1646745) (lf 1646745)) (node (lf 1351139264859291660) (lf 918833285130780716) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 14698569923) (lf 112157702864972) (lf 14698569923) (lf 14698569923)) (node (lf 16443449529) (lf 140751448145932) (lf 16443449529) (lf 16443449529))) (node (node (lf 83418980840614172431630340) (lf 918836587625283642) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 139646433361964) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224362949183415074970) (lf 9298140915524447191126) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227913) (lf 990896381692985366) (lf 3227913) (lf 3227913))) (node (node (lf 120409073868939) (lf 1144034161180262490) (lf 120409073868939) (lf 120409073868939)) (node (lf 69823216705591) (lf 139646433361966) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870067985174806694) (lf 124807187447830) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473723) (lf 118759873708120) (lf 3473723) (lf 3473723))) (node (node (lf 11476967587) (lf 1135007172259708982) (lf 11476967587) (lf 11476967587)) (node (lf 14564270277) (lf 100063074959414) (lf 14564270277) (lf 14564270277)) (node (lf 202317723713644) (lf 124809335210040) (lf 202317723713644) (lf 202317723713644)) (node (lf 3506539) (lf 999913479639646276) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 10603888718) (lf 30239724216359) (lf 30239724216359)) (node (lf 42336231399437) (lf 9371981917422762115126) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 124809335308356) (lf 2023635) (lf 2023635))) (node (node (lf 9887797105876965343236) (lf 119855827861550) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959840803) (lf 102260219002924) (lf 3959840803) (lf 3959840803)) (node (lf 119311441748167) (lf 9371981929517390020684) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436586065756268) (lf 6789077440436839301140) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7896026205551489900678) (lf 112159112429644) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1515577) (lf 1135007169977434158) (lf 1515577) (lf 1515577)) (node (lf 140202699612319) (lf 16845865059) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162391) (lf 972874287273410592) (lf 3162391) (lf 3162391))) (node (node (lf 14832607373) (lf 1144052852743716988) (lf 14832607373) (lf 14832607373)) (node (lf 13624713411) (lf 9298077846437966217268) (lf 13624713411) (lf 13624713411)) (node (lf 811051) (lf 1022435873407041568) (lf 811051) (lf 811051)) (node (lf 3342663) (lf 118761215885400) (lf 3342663) (lf 3342663)))) (node (node (node (lf 122887) (lf 98966650789940) (lf 122887) (lf 122887)) (node (lf 3825541159) (lf 1135024764445753430) (lf 3825541159) (lf 3825541159)) (node (lf 130305886822541) (lf 102262098214970) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007221) (lf 1022439175700070488) (lf 2007221) (lf 2007221))) (node (node (lf 10805715087) (lf 1026919680013271092) (lf 10805715087) (lf 10805715087)) (node (lf 11363716797751741530148) (lf 117653516173356) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9076798002144061472918) (lf 125351842578510) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093884496544902529118) (lf 999895884232376340) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14563877015) (lf 125353251864660) (lf 14563877015) (lf 14563877015)) (node (lf 11585104751532957909018) (lf 1144026463994478638) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876195) (lf 1022435872064864268) (lf 1876195) (lf 1876195)) (node (lf 3211559) (lf 1044931881579905060) (lf 3211559) (lf 3211559))) (node (node (lf 122608365609119) (lf 98966650126382) (lf 122608365609119) (lf 122608365609119)) (node (lf 1026930679425286276) (lf 981883682330198068) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584194661) (lf 1022421580158320678) (lf 7584194661) (lf 7584194661)) (node (lf 3211609) (lf 990910677626060856) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1187975) (lf 126454441500774) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 100059182383148) (lf 1400875) (lf 1400875)) (node (lf 14027423888) (lf 8486484160886587736122) (lf 14027423888) (lf 14027423888)) (node (lf 17114783959) (lf 792723703766220812) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013707411) (lf 1026920779524898870) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 1135024762163740716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610379350227) (lf 1135026961187029076) (lf 122610379350227) (lf 122610379350227)) (node (lf 17249059068) (lf 103365905399830) (lf 17249059068) (lf 17249059068))) (node (node (lf 14698143899) (lf 1135024762163740677) (lf 14698143899) (lf 14698143899)) (node (lf 139100906021045) (lf 1135024762163740718) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003056068993060733092) (lf 124806382125076) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424565) (lf 103366442483768) (lf 3424565) (lf 3424565))) (node (node (lf 8191210140077751713934) (lf 1035926880945750068) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1646665) (lf 8486340043499488362550) (lf 1646665) (lf 1646665)) (node (lf 8523751535) (lf 124809066709080) (lf 8523751535) (lf 8523751535)) (node (lf 3424613) (lf 990899682912272446) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1006739467) (lf 125351036813319) (lf 1006739467) (lf 1006739467)) (node (lf 11142112669538808283150) (lf 981883680853491756) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12544308436063486623812) (lf 981896874993287244) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 15638143161) (lf 7305658328797149446158) (lf 15638143161) (lf 15638143161))) (node (node (lf 810731505810817156) (lf 981886982408585274) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957911) (lf 98961281417262) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353243) (lf 1135024762163953750) (lf 16980353243) (lf 16980353243)) (node (lf 3178765) (lf 103365905432602) (lf 3178765) (lf 3178765))) (node (node (lf 14832378011) (lf 125353386180708) (lf 14832378011) (lf 14832378011)) (node (lf 105015911309471) (lf 8412535051706494795828) (lf 105015911309471) (lf 105015911309471)) (node (lf 62129454227529) (lf 124809334931478) (lf 62129454227529) (lf 62129454227529)) (node (lf 3350935) (lf 882809992380973118) (lf 3350935) (lf 3350935))) (node (node (lf 12013887651) (lf 102265185271866) (lf 12013887651) (lf 12013887651)) (node (lf 15638143177) (lf 1035927976699134006) (lf 15638143177) (lf 15638143177)) (node (lf 958563) (lf 107764756799556) (lf 958563) (lf 958563)) (node (lf 3441009) (lf 120960776274008) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155659) (lf 3359091) (lf 17181671632) (lf 155659)) (node (lf 55528357437477) (lf 102265185501242) (lf 55528357437477) (lf 55528357437477)) (node (lf 5302214723) (lf 9298122883533751631926) (lf 5302214723) (lf 5302214723)) (node (lf 974899) (lf 14765490275) (lf 974899) (lf 974899))) (node (node (lf 10403029131) (lf 139646903238700) (lf 10403029131) (lf 10403029131)) (node (lf 1450152) (lf 1144013269854748716) (lf 1450152) (lf 1450152)) (node (lf 1761367) (lf 8412679180088710447180) (lf 1761367) (lf 1761367)) (node (lf 1153056760108089528) (lf 140749300678670) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10256777044238889312262) (lf 1135009369000722437) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015642841239) (lf 1035926877187244078) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376087631) (lf 1035947768579670106) (lf 6376087631) (lf 6376087631)) (node (lf 3162383) (lf 140749300776986) (lf 3162383) (lf 3162383))) (node (node (lf 14832328845) (lf 126452763590758) (lf 14832328845) (lf 14832328845)) (node (lf 139650796044470) (lf 7527109350565335220276) (lf 139650796044470) (lf 139650796044470)) (node (lf 15638241481) (lf 124808529657882) (lf 15638241481) (lf 15638241481)) (node (lf 3547567) (lf 1044939578966605886) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 138549069316174) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301387) (lf 7896125300132025040954) (lf 121510062301387) (lf 121510062301387)) (node (lf 1728691) (lf 124809066971224) (lf 1728691) (lf 1728691))) (node (node (lf 9961448974183116652550) (lf 138547391594542) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170899) (lf 102262098051116) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 7516880974) (lf 119311441649815) (lf 119311441649815)) (node (lf 208915598835820) (lf 6789122476433113088020) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 3825410071) (lf 117656804573262) (lf 3825410071) (lf 3825410071)) (node (lf 101717107974297) (lf 963872580610506798) (lf 101717107974297) (lf 101717107974297)) (node (lf 139652943790238) (lf 1022405085738827788) (lf 139652943790238) (lf 139652943790238)) (node (lf 3326231) (lf 114361827065888) (lf 3326231) (lf 3326231))) (node (node (lf 990895282450497676) (lf 102265185058860) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8338874188302428700867) (lf 1135006070466002996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056429) (lf 1022418281489170468) (lf 2056429) (lf 2056429)) (node (lf 3359055) (lf 120960776011864) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1237127) (lf 112160790323276) (lf 1237127) (lf 1237127)) (node (lf 11342766245) (lf 1135026963469008986) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132620) (lf 1035930175722389562) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523800679) (lf 1044959923018727518) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 1135006071070359604) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740181) (lf 139646433083436) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691760790363645214744) (lf 1144040757645852750) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304358953183) (lf 990896381558767636) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14563942553) (lf 138546787287045) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559963) (lf 126450682937390) (lf 105016045559963) (lf 105016045559963)) (node (lf 57731139018789) (lf 1022407284896333838) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391789) (lf 828759099599945766) (lf 3391789) (lf 3391789))) (node (node (lf 122606218076303) (lf 10603888686) (lf 122606218076303) (lf 122606218076303)) (node (lf 56630687948871) (lf 1035926877858742324) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693645) (lf 140752723427366) (lf 7315693645) (lf 7315693645)) (node (lf 3440987) (lf 120959433932868) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1253509) (lf 139648581034110) (lf 1253509) (lf 1253509)) (node (lf 3154468875) (lf 119852807602220) (lf 3154468875) (lf 3154468875)) (node (lf 6107603027) (lf 9371972912422530613306) (lf 6107603027) (lf 6107603027)) (node (lf 17249001705) (lf 120958091362316) (lf 17249001705) (lf 17249001705))) (node (node (lf 12013756563) (lf 1135007170581987382) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 1144034160575987756) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 126451354222676) (lf 122610245066955) (lf 122610245066955)) (node (lf 3416479) (lf 936849887629606934) (lf 3416479) (lf 3416479))) (node (node (lf 14698373275) (lf 1026940570868416602) (lf 14698373275) (lf 14698373275)) (node (lf 4228341815) (lf 1035953265466703918) (lf 4228341815) (lf 4228341815)) (node (lf 57731273252903) (lf 124809334915092) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211577) (lf 120958628528184) (lf 3211577) (lf 3211577))) (node (node (lf 10805829777) (lf 100066161967158) (lf 10805829777) (lf 10805829777)) (node (lf 7047028805) (lf 8486421108292781178934) (lf 7047028805) (lf 7047028805)) (node (lf 7449927727) (lf 17181728944) (lf 7449927727) (lf 7449927727)) (node (lf 3178857) (lf 999913479236993086) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 1138821) (lf 1138821)) (node (lf 125906229436579) (lf 112160789921868) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107521035) (lf 9371927874227233570870) (lf 6107521035) (lf 6107521035)) (node (lf 111830139851395718072385586) (lf 127558584074344) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476787339) (lf 102263507337262) (lf 11476787339) (lf 11476787339)) (node (lf 11879645328) (lf 981884780365135916) (lf 11879645328) (lf 11879645328)) (node (lf 52232775720983) (lf 9371909871923351961676) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007707) (lf 120958896685070) (lf 1007707) (lf 1007707))) (node (node (lf 100615985488019) (lf 1144016568994218042) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 837769590141796398) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523604047) (lf 9371981942711529554020) (lf 8523604047) (lf 8523604047)) (node (lf 3293455) (lf 792723705108398112) (lf 3293455) (lf 3293455))) (node (node (lf 14832378005) (lf 1135033558256893959) (lf 14832378005) (lf 14832378005)) (node (lf 21475344440) (lf 8043618184630142189620) (lf 21475344440) (lf 21475344440)) (node (lf 893027) (lf 1022407286104293408) (lf 893027) (lf 893027)) (node (lf 3293509) (lf 120959433834564) (lf 3293509) (lf 3293509)))) (node (node (node (lf 172037) (lf 3441023) (lf 172037) (lf 172037)) (node (lf 819747502366670982) (lf 126454441230420) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 121510062301381) (lf 918836586081779770) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389566549) (lf 122059750137950) (lf 8389566549) (lf 8389566549))) (node (node (lf 86871083442310) (lf 837768495663366196) (lf 86871083442310) (lf 86871083442310)) (node (lf 12550824099) (lf 112155823800364) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068487) (lf 1035945568885194830) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224522429) (lf 828759098391986196) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5972893717) (lf 9060614222) (lf 5972893717) (lf 5972893717)) (node (lf 12416622761) (lf 102262098051118) (lf 12416622761) (lf 12416622761)) (node (lf 193520355442720) (lf 1022418279878557708) (lf 193520355442720) (lf 193520355442720)) (node (lf 3277083) (lf 140751448309792) (lf 3277083) (lf 3277083))) (node (node (lf 105014166282395) (lf 117658348077100) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926090784102505085681668) (lf 98963563380788) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958091) (lf 124809335046180) (lf 1958091) (lf 1958091)) (node (lf 3375445) (lf 17181671600) (lf 3375445) (lf 3375445)))) (node (node (node (lf 204805) (lf 10604290132) (lf 204805) (lf 204805)) (node (lf 11879653541) (lf 1135032461027147876) (lf 11879653541) (lf 11879653541)) (node (lf 52232104534031) (lf 8043744288718243676218) (lf 52232104534031) (lf 52232104534031)) (node (lf 7986798647) (lf 6051198665889813790732) (lf 7986798647) (lf 7986798647))) (node (node (lf 7674638256168252850316) (lf 837769595174993974) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103916265447589) (lf 7516880940) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 981902372551442516) (lf 1794139) (lf 1794139)) (node (lf 141304358756543) (lf 846761402407534614) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1270046982567772170) (lf 139646433132549) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 105015911211163) (lf 119852807913518) (lf 105015911211163) (lf 105015911211163)) (node (lf 130307766132901) (lf 103363623280654) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522861) (lf 120958091575334) (lf 3522861) (lf 3522861))) (node (node (lf 122608365592727) (lf 10604118062) (lf 122608365592727) (lf 122608365592727)) (node (lf 98531217821735768159698950) (lf 1144013269855240244) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315497005) (lf 104465416609854) (lf 7315497005) (lf 7315497005)) (node (lf 3318163) (lf 14765654204) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1384593) (lf 100064484048940) (lf 1384593) (lf 1384593)) (node (lf 12550758539) (lf 139646432821292) (lf 12550758539) (lf 12550758539)) (node (lf 14698602707) (lf 1135009369001164858) (lf 14698602707) (lf 14698602707)) (node (lf 17248985321) (lf 882808890453426188) (lf 17248985321) (lf 17248985321))) (node (node (lf 46732801122323) (lf 1144014369366392839) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638441930791) (lf 126451354222636) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956933029675210) (lf 139646433362004) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3383707) (lf 120958896750614) (lf 3383707) (lf 3383707))) (node (node (lf 120407194820747) (lf 1135026961187028997) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341879) (lf 1135033558256893998) (lf 8523341879) (lf 8523341879)) (node (lf 9076870068535266394310) (lf 1022408384944848918) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359035) (lf 104466222547006) (lf 3359035) (lf 3359035))) (node (node (lf 3422871587) (lf 1026920781202620470) (lf 3422871587) (lf 3422871587)) (node (lf 14564270279) (lf 963870381587415094) (lf 14564270279) (lf 14564270279)) (node (lf 17114718439) (lf 124807187726392) (lf 17114718439) (lf 17114718439)) (node (lf 3359083) (lf 936857587298123844) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 1026919682161262724) (lf 112160790151244) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14698504387) (lf 9371972910223507357750) (lf 14698504387) (lf 14698504387)) (node (lf 2007251) (lf 124809335259198) (lf 2007251) (lf 2007251))) (node (node (lf 1155085) (lf 8926167086) (lf 1155085) (lf 1155085)) (node (lf 3557187619) (lf 1144014369366392876) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151126) (lf 1026932872743518284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056411) (lf 999913476015767566) (lf 2056411) (lf 2056411))) (node (node (lf 6715326495144419672198) (lf 963882479369502796) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 981884780365135918) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364418639) (lf 1144040757645934694) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227925) (lf 882802294725836832) (lf 3227925) (lf 3227925))) (node (node (lf 12684796045) (lf 138547391594608) (lf 12684796045) (lf 12684796045)) (node (lf 1597507) (lf 9371783757939645825076) (lf 1597507) (lf 1597507)) (node (lf 909387) (lf 124807187529760) (lf 909387) (lf 909387)) (node (lf 3227975) (lf 120959568052294) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1220741) (lf 10604290092) (lf 1220741) (lf 1220741)) (node (lf 1035927981061849222) (lf 981902377114878038) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301325) (lf 963872580610670650) (lf 121510062301325) (lf 121510062301325)) (node (lf 7852433461) (lf 17181728976) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214731791) (lf 98961684070407) (lf 2214731791) (lf 2214731791)) (node (lf 29140480991253) (lf 112157702848556) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191327264458147414166) (lf 119854284357710) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513900345000124) (lf 114361021661204) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10268893333) (lf 117656670355540) (lf 10268893333) (lf 10268893333)) (node (lf 34638576115739) (lf 112155823800366) (lf 34638576115739) (lf 34638576115739)) (node (lf 843875) (lf 1022424876948422668) (lf 843875) (lf 843875)) (node (lf 3227941) (lf 882802294994272292) (lf 3227941) (lf 3227941))) (node (node (lf 122606352326807) (lf 10604118060) (lf 122606352326807) (lf 122606352326807)) (node (lf 125907840344261) (lf 963869283820683316) (lf 125907840344261) (lf 125907840344261)) (node (lf 1663147) (lf 1022418281623388198) (lf 1663147) (lf 1663147)) (node (lf 3408215) (lf 936853188446240824) (lf 3408215) (lf 3408215)))) (node (node (node (lf 335897) (lf 119857371734106) (lf 335897) (lf 335897)) (node (lf 15637815465) (lf 139648580960368) (lf 15637815465) (lf 15637815465)) (node (lf 14027423944) (lf 9298122885732774887482) (lf 14027423944) (lf 14027423944)) (node (lf 2023639) (lf 792718206208000012) (lf 2023639) (lf 2023639))) (node (node (lf 1812127763) (lf 100064484294710) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025301) (lf 1026938369496236076) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696389844702937114) (lf 1144031961552699476) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9445881521099733975230) (lf 7305658333195195957270) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10671579283) (lf 1035945571099918422) (lf 10671579283) (lf 10671579283)) (node (lf 9224218816401005428890) (lf 139646433132590) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003074085041039229124) (lf 124809334865934) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457327) (lf 936853187238281254) (lf 3457327) (lf 3457327))) (node (node (lf 8191210140627843104918) (lf 98966650388532) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486466154191170060422) (lf 837769591886659638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 138554371768524) (lf 13960085603) (lf 138554371768524) (lf 138554371768524)) (node (lf 3490145) (lf 999917877149286488) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1646761) (lf 9060335660) (lf 1646761) (lf 1646761)) (node (lf 11068532857727317475340) (lf 98961281417260) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569875) (lf 1135019264605536332) (lf 14698569875) (lf 14698569875)) (node (lf 17248887001) (lf 792714907807285262) (lf 17248887001) (lf 17248887001))) (node (node (lf 10182981059645284720644) (lf 102263641718842) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638307581975) (lf 1144052852273938476) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956382669815962) (lf 9371927891819419615318) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260681) (lf 936857584211116054) (lf 3260681) (lf 3260681))) (node (node (lf 8043618172539877081226) (lf 1035953267547095140) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823216705583) (lf 1144052852273938478) (lf 69823216705583) (lf 69823216705583)) (node (lf 1908841) (lf 1022425977131155478) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 14765490352) (lf 3506491) (lf 3506491))) (node (node (lf 12013838499) (lf 1144014371514466358) (lf 12013838499) (lf 12013838499)) (node (lf 15638012101) (lf 1135007169977630774) (lf 15638012101) (lf 15638012101)) (node (lf 202317723713640) (lf 1044959920468590648) (lf 202317723713640) (lf 202317723713640)) (node (lf 3285391) (lf 1044949475913433156) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 30239724199971) (lf 117658348077134) (lf 30239724199971) (lf 30239724199971)) (node (lf 1495254455082893380) (lf 1135007169977909302) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 2023603) (lf 140752723673156) (lf 2023603) (lf 2023603))) (node (node (lf 13758472331) (lf 125353251864622) (lf 13758472331) (lf 13758472331)) (node (lf 3959840787) (lf 963872580610506796) (lf 3959840787) (lf 3959840787)) (node (lf 119311441748119) (lf 1135019264605814860) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436586065756268) (lf 846759203250028564) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7896026205551422750854) (lf 112159246647372) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655861) (lf 1144014369366392878) (lf 3825655861) (lf 3825655861)) (node (lf 140202699579551) (lf 1022395190134030348) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211543) (lf 120958091526176) (lf 3211543) (lf 3211543))) (node (node (lf 846764701211852940) (lf 1144052852877934716) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 14161584323) (lf 9371864822732938641460) (lf 14161584323) (lf 14161584323)) (node (lf 614443) (lf 124809335013408) (lf 614443) (lf 614443)) (node (lf 3375437) (lf 14765654192) (lf 3375437) (lf 3375437)))) (node (node (node (lf 188423) (lf 98966650806324) (lf 188423) (lf 188423)) (node (lf 7046766631) (lf 1144031963700510806) (lf 7046766631) (lf 7046766631)) (node (lf 130306960629901) (lf 1135009369000886330) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980549861) (lf 1044959922616074328) (lf 16980549861) (lf 16980549861))) (node (node (lf 11879456911) (lf 1035926879402246196) (lf 11879456911) (lf 11879456911)) (node (lf 11363716797751741530132) (lf 119852807864364) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9076798001593970114710) (lf 1135032458745249870) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902529086) (lf 140749300727828) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805780629) (lf 125353386082388) (lf 10805780629) (lf 10805780629)) (node (lf 11585104751532957843482) (lf 5637783598) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892579) (lf 124809334849548) (lf 1892579) (lf 1892579)) (node (lf 3227943) (lf 140749300858916) (lf 3227943) (lf 3227943))) (node (node (lf 87421577519247) (lf 100066161770542) (lf 87421577519247) (lf 87421577519247)) (node (lf 1026932878448541828) (lf 9298140896832749518900) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8389533805) (lf 1022425978204897318) (lf 8389533805) (lf 8389533805)) (node (lf 3277145) (lf 114361961513022) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1253511) (lf 10604290160) (lf 1253511) (lf 1253511)) (node (lf 3154485291) (lf 102258474074156) (lf 3154485291) (lf 3154485291)) (node (lf 14027391120) (lf 981886980865081402) (lf 14027391120) (lf 14027391120)) (node (lf 17114783927) (lf 103365905317900) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161191059) (lf 1035927978913873974) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1144031961552699436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610379350219) (lf 1144034160575987796) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162371) (lf 855780696290476054) (lf 3162371) (lf 3162371))) (node (node (lf 12550627475) (lf 1135024762163740679) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 1144031961552699438) (lf 16980091067) (lf 16980091067)) (node (lf 9003074083391570215076) (lf 103364025933844) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473717) (lf 855785096081817656) (lf 3473717) (lf 3473717))) (node (node (lf 1318945) (lf 98966650617908) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 837769593765707830) (lf 4899528773) (lf 4899528773)) (node (lf 7584211023) (lf 15235514544) (lf 7584211023) (lf 7584211023)) (node (lf 3457381) (lf 8191237178713918963774) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1812045835) (lf 125353386082348) (lf 1812045835) (lf 1812045835)) (node (lf 11142328850567594852390) (lf 1026919677798285356) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12544182333624451366932) (lf 112157702914124) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1153056760913527000) (lf 103365905334286) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1237015) (lf 1026922978548154426) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 98961684070446) (lf 105015777091735) (lf 105015777091735)) (node (lf 16980353229) (lf 1144031961552912470) (lf 16980353229) (lf 16980353229)) (node (lf 3195149) (lf 855780696558911514) (lf 3195149) (lf 3195149))) (node (node (lf 10403094669) (lf 1135032459349426276) (lf 10403094669) (lf 10403094669)) (node (lf 140200551866551) (lf 8486322028001467220020) (lf 140200551866551) (lf 140200551866551)) (node (lf 62129454227497) (lf 1022405086678351898) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375425) (lf 114361961414718) (lf 3375425) (lf 3375425))) (node (node (lf 8338730055520019054755) (lf 963872585442574394) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8560262142083443769540) (lf 100063075008566) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 958547) (lf 108864268427334) (lf 958547) (lf 958547)) (node (lf 3457393) (lf 999917878491463768) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 548875) (lf 3391859) (lf 1044957173300133982) (lf 548875)) (node (lf 55528894341157) (lf 1135009371282964538) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107553867) (lf 8486484158687564480566) (lf 6107553867) (lf 6107553867)) (node (lf 811091) (lf 15235514556) (lf 811091) (lf 811091))) (node (node (lf 11476770955) (lf 139647037456428) (lf 11476770955) (lf 11476770955)) (node (lf 11879645328) (lf 837769590141796396) (lf 11879645328) (lf 11879645328)) (node (lf 52232775721043) (lf 8486466156383682871372) (lf 52232775721043) (lf 52232775721043)) (node (lf 1153055660596461752) (lf 855787292823371790) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 100615985504407) (lf 1135009369605242938) (lf 100615985504407) (lf 100615985504407)) (node (lf 100617327796375) (lf 98963563118638) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523604059) (lf 9371981937213971415130) (lf 8523604059) (lf 8523604059)) (node (lf 3211535) (lf 114361827016730) (lf 3211535) (lf 3211535))) (node (node (lf 14832607387) (lf 126451354222599) (lf 14832607387) (lf 14832607387)) (node (lf 139650796044446) (lf 837768491972378676) (lf 139650796044446) (lf 139650796044446)) (node (lf 15638241449) (lf 1022435873004388378) (lf 15638241449) (lf 15638241449)) (node (lf 3178821) (lf 140750240481342) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 139648580960334) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121509793849541) (lf 8043699252721969889338) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224480056518695862450) (lf 14765654115) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9961593089371192508422) (lf 138546786975751) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550856883) (lf 1135009369000722476) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415255) (lf 138546787287118) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224719037) (lf 7969714097152671875092) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5972893719) (lf 119855827861582) (lf 5972893719) (lf 5972893719)) (node (lf 12416639157) (lf 981886979388424238) (lf 12416639157) (lf 12416639157)) (node (lf 139652943757470) (lf 1022407284762116108) (lf 139652943757470) (lf 139652943757470)) (node (lf 3162395) (lf 120958896832544) (lf 3162395) (lf 3162395))) (node (node (lf 990895282853150860) (lf 112160789856300) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1613893) (lf 1144013269854961716) (lf 1613893) (lf 1613893)) (node (lf 1941707) (lf 103365099675684) (lf 1941707) (lf 1941707)) (node (lf 3440975) (lf 140751985311832) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1368199) (lf 112160790339660) (lf 1368199) (lf 1368199)) (node (lf 11879653543) (lf 1144034162723766362) (lf 11879653543) (lf 11879653543)) (node (lf 8707854107422429315212) (lf 102262098264122) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800663) (lf 140753059471464) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879587985) (lf 1144013269854748677) (lf 11879587985) (lf 11879587985)) (node (lf 103915996995749) (lf 117653516222508) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384969) (lf 138546787516494) (lf 14564384969) (lf 14564384969)) (node (lf 141304358953151) (lf 8191210134026410508308) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14564139161) (lf 138547391594580) (lf 14564139161) (lf 14564139161)) (node (lf 103916399648939) (lf 7516831790) (lf 103916399648939) (lf 103916399648939)) (node (lf 107598678076773038304280644) (lf 1022408384407977998) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440941) (lf 103365905530918) (lf 3440941) (lf 3440941))) (node (node (lf 122608365592731) (lf 117658348077102) (lf 122608365592731) (lf 122608365592731)) (node (lf 98530627489893313900199942) (lf 9298194940028278063156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693613) (lf 124806919225400) (lf 7315693613) (lf 7315693613)) (node (lf 3473755) (lf 972886383780364358) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1384581) (lf 8925855788) (lf 1384581) (lf 1384581)) (node (lf 3959775267) (lf 125351036829740) (lf 3959775267) (lf 3959775267)) (node (lf 6107619411) (lf 1035930176393625658) (lf 6107619411) (lf 6107619411)) (node (lf 17249001689) (lf 140749300662284) (lf 17249001689) (lf 17249001689))) (node (node (lf 14161240211) (lf 1135007169977434119) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930803) (lf 125351842578476) (lf 34638441930803) (lf 34638441930803)) (node (lf 122610245066907) (lf 1135033558256894036) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 891816090379272214) (lf 3482023) (lf 3482023))) (node (node (lf 102815008776339) (lf 1035947770123173978) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341807) (lf 1135032458745249838) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563847118798886) (lf 1022439171136667668) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277113) (lf 999900284157935672) (lf 3277113) (lf 3277113))) (node (node (lf 88521290481808) (lf 100066162016310) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047159881) (lf 918834387058524214) (lf 7047159881) (lf 7047159881)) (node (lf 8523735119) (lf 17181311099) (lf 8523735119) (lf 8523735119)) (node (lf 3211625) (lf 990910678028714046) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 810740302977712260) (lf 963882481047224396) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13758980291) (lf 8486529194683838267446) (lf 13758980291) (lf 13758980291)) (node (lf 2023669) (lf 17181409379) (lf 2023669) (lf 2023669))) (node (node (lf 11476885643) (lf 112159112134702) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 1026920777309929516) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 981896876469731404) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007675) (lf 140750105985038) (lf 1007675) (lf 1007675))) (node (node (lf 118208171532435) (lf 112159246368844) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 918834384642424878) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909938767) (lf 1135032458745348196) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326223) (lf 792724804620042272) (lf 3326223) (lf 3326223))) (node (node (lf 12684894349) (lf 1135033558995271782) (lf 12684894349) (lf 12684894349)) (node (lf 175926021652512) (lf 8412553066105004310580) (lf 175926021652512) (lf 175926021652512)) (node (lf 893003) (lf 124806382223392) (lf 893003) (lf 893003)) (node (lf 3342661) (lf 1044942877501489220) (lf 3342661) (lf 3342661)))) (node (node (node (lf 303109) (lf 3473791) (lf 303109) (lf 303109)) (node (lf 1035920284480454790) (lf 10604118100) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323589) (lf 9298077849736501100602) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389566517) (lf 124809469624414) (lf 8389566517) (lf 8389566517))) (node (node (lf 86871016292486) (lf 918833288956182580) (lf 86871016292486) (lf 86871016292486)) (node (lf 12550824083) (lf 963882476215304236) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 117655261069390) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664395965) (lf 103365905383444) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3825475609) (lf 138547391594574) (lf 3825475609) (lf 3825475609)) (node (lf 12416622745) (lf 1135009369000722478) (lf 12416622745) (lf 12416622745)) (node (lf 23623090208) (lf 103363489062924) (lf 23623090208) (lf 23623090208)) (node (lf 3424547) (lf 828759099465728036) (lf 3424547) (lf 3424547))) (node (node (lf 122606352326811) (lf 119857371365420) (lf 122606352326811) (lf 122606352326811)) (node (lf 97926681079912863791333380) (lf 1135006070466052148) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958059) (lf 1044959919126413348) (lf 1958059) (lf 1958059)) (node (lf 3424597) (lf 140752387965022) (lf 3424597) (lf 3424597)))) (node (node (node (lf 204817) (lf 10603888647) (lf 204817) (lf 204817)) (node (lf 12416524453) (lf 126454441312358) (lf 12416524453) (lf 12416524453)) (node (lf 52232104501263) (lf 8412679170193105797178) (lf 52232104501263) (lf 52232104501263)) (node (lf 7986667575) (lf 792714907673067532) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 918834388467810358) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 138546787287084) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232909840411) (lf 1026938369496236116) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310257855) (lf 792721505414021142) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1270064574753816586) (lf 139646433132551) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224227824150620029098) (lf 125351037141038) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 134705812644005) (lf 124807187382286) (lf 134705812644005) (lf 134705812644005)) (node (lf 3359023) (lf 1044931881714122790) (lf 3359023) (lf 3359023))) (node (node (lf 122608365592719) (lf 138549069316142) (lf 122608365592719) (lf 122608365592719)) (node (lf 127008023044291) (lf 9372080995515052818484) (lf 127008023044291) (lf 127008023044291)) (node (lf 16980484325) (lf 124807321878590) (lf 16980484325) (lf 16980484325)) (node (lf 3375457) (lf 122059750867038) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1646737) (lf 102258474057733) (lf 1646737) (lf 1646737)) (node (lf 102266058326154) (lf 819754091852234796) (lf 102266058326154) (lf 102266058326154)) (node (lf 14430134467) (lf 1144016568390123578) (lf 14430134467) (lf 14430134467)) (node (lf 17248985305) (lf 114361826902028) (lf 17248985305) (lf 17248985305))) (node (node (lf 10182836929063844724740) (lf 1144014369970962486) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930775) (lf 1135033558256893996) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956933029675162) (lf 1144052852273938516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 999902481436360726) (lf 3178761) (lf 3178761))) (node (node (lf 120409073901723) (lf 1135026961187028999) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 1144040757645852718) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394278) (lf 124806382141462) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391803) (lf 107764757430340) (lf 3391803) (lf 3391803))) (node (node (lf 87650737709102135901454371) (lf 1035927980457377846) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15638012103) (lf 981884780365332534) (lf 15638012103) (lf 15638012103)) (node (lf 1657386792662171752) (lf 1022421581366280248) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3391851) (lf 972891881875374148) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 1026919682362613892) (lf 1135019266887614540) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14698504331) (lf 1035927977370370102) (lf 14698504331) (lf 14698504331)) (node (lf 2007219) (lf 1044959920871243838) (lf 2007219) (lf 2007219))) (node (node (lf 42334217707533) (lf 117656670355502) (lf 42334217707533) (lf 42334217707533)) (node (lf 3557187603) (lf 918836583665713196) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038389123694614) (lf 9371972922318135263308) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056379) (lf 140751448162318) (lf 2056379) (lf 2056379))) (node (node (lf 7895918115861830975622) (lf 963882479503720524) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 1026920777309929518) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202699612375) (lf 9372081023002843512934) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277077) (lf 891809493980594208) (lf 3277077) (lf 3277077))) (node (node (lf 14832279693) (lf 139646903238768) (lf 14832279693) (lf 14832279693)) (node (lf 4765294659) (lf 7896125296833490157620) (lf 4765294659) (lf 4765294659)) (node (lf 909355) (lf 1022424878290599968) (lf 909355) (lf 909355)) (node (lf 3260743) (lf 1044943977013116998) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1351813) (lf 10604306476) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 1035945572643422294) (lf 1384489) (lf 1384489)) (node (lf 130306960629957) (lf 981886979388588090) (lf 130306960629957) (lf 130306960629957)) (node (lf 2072821) (lf 120960775381080) (lf 2072821) (lf 2072821))) (node (node (lf 2214731789) (lf 963869285364187188) (lf 2214731789) (lf 2214731789)) (node (lf 31339638464533) (lf 1144026463994478636) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 1135026961187029070) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9335178535360133824700) (lf 972874286468104212) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10805780631) (lf 117656804573268) (lf 10805780631) (lf 10805780631)) (node (lf 32439015923739) (lf 963882476215304238) (lf 32439015923739) (lf 32439015923739)) (node (lf 811075) (lf 1022425976460066828) (lf 811075) (lf 811075)) (node (lf 3309861) (lf 114361021792292) (lf 3309861) (lf 3309861))) (node (node (lf 105014166282383) (lf 138549069316140) (lf 105014166282383) (lf 105014166282383)) (node (lf 918844288368394372) (lf 9298122882434240004148) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9224444023323630321834) (lf 103365233893414) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3424599) (lf 8191246182614638837816) (lf 3424599) (lf 3424599)))) (node (node (node (lf 598041) (lf 125354929856612) (lf 598041) (lf 598041)) (node (lf 15637881001) (lf 1144052854421438588) (lf 15637881001) (lf 15637881001)) (node (lf 114912656949392) (lf 9371909862027747311674) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023607) (lf 1153006176397639692) (lf 2023607) (lf 2023607))) (node (node (lf 10134659219) (lf 963870384875814966) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 1035945568885194796) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696388194831515674) (lf 1026940568519524436) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9408965512754617893054) (lf 936839992024809494) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671579275) (lf 117656670568534) (lf 10671579275) (lf 10671579275)) (node (lf 9224227823600260169882) (lf 981902372551442478) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074085041039229092) (lf 1044959917650018318) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375413) (lf 8191246172719034187814) (lf 3375413) (lf 3375413))) (node (node (lf 8191210140627843104910) (lf 963869286907691060) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1035945575462789254) (lf 7896044233139708969014) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1957999) (lf 15235416240) (lf 1957999) (lf 1957999)) (node (lf 3514795) (lf 122060556173406) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7379454317793767374980) (lf 125351036813317) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637770743823) (lf 98961684070444) (lf 34637770743823) (lf 34637770743823)) (node (lf 981902380672499858) (lf 1144026463994495052) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17248886969) (lf 792721504877150222) (lf 17248886969) (lf 17248886969))) (node (node (lf 12147925139) (lf 102263507550266) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407855654) (lf 819754091852234798) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103053766861) (lf 1035945569556414550) (lf 139103053766861) (lf 139103053766861)) (node (lf 3293449) (lf 999913476552638486) (lf 3293449) (lf 3293449))) (node (node (lf 10805797013) (lf 1035953267681312868) (lf 10805797013) (lf 10805797013)) (node (lf 69823216672815) (lf 819754093462863924) (lf 69823216672815) (lf 69823216672815)) (node (lf 62129454243941) (lf 124808529625110) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522875) (lf 122058408591454) (lf 3522875) (lf 3522875))) (node (node (lf 11476983971) (lf 918836589168787514) (lf 11476983971) (lf 11476983971)) (node (lf 14564335817) (lf 981884780365381686) (lf 14564335817) (lf 14564335817)) (node (lf 202317723697256) (lf 104466221916222) (lf 202317723697256) (lf 202317723697256)) (node (lf 3375473) (lf 120960239321158) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 56628003266595) (lf 119857371365454) (lf 56628003266595) (lf 56628003266595)) (node (lf 1495254455082893324) (lf 1144014369366868022) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2056419) (lf 124808530018374) (lf 2056419) (lf 2056419))) (node (node (lf 13758505101) (lf 126452763508782) (lf 13758505101) (lf 13758505101)) (node (lf 12282405043) (lf 981886979388424236) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 1144026463994773580) (lf 122610110881991) (lf 122610110881991)) (node (lf 208915598884980) (lf 7969669061156398088212) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1253401) (lf 1135019265209892940) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 918836583665713198) (lf 3825655833) (lf 3825655833)) (node (lf 139652943790294) (lf 1022398488668962828) (lf 139652943790294) (lf 139652943790294)) (node (lf 3227927) (lf 999895885037682720) (lf 3227927) (lf 3227927))) (node (node (lf 990879889287708812) (lf 10603577388) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 13624729795) (lf 98961684283444) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176133264657432618) (lf 1044959918857977888) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440973) (lf 122059750768734) (lf 3440973) (lf 3440973)))) (node (node (node (lf 319495) (lf 100066162434102) (lf 319495) (lf 319495)) (node (lf 3825541157) (lf 1026940572411920474) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898132676) (lf 1144016568389845050) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980549813) (lf 124809469722718) (lf 16980549813) (lf 16980549813))) (node (node (lf 14026940559) (lf 98963563118597) (lf 14026940559) (lf 14026940559)) (node (lf 11363716796102272647188) (lf 125351037091884) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1777753) (lf 1144039658134208590) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902398014) (lf 114361826967572) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416393365) (lf 126452897726548) (lf 12416393365) (lf 12416393365)) (node (lf 11585104749883086422042) (lf 117653516173358) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859779) (lf 1022439170599796748) (lf 1859779) (lf 1859779)) (node (lf 3309863) (lf 114361827098660) (lf 3309863) (lf 3309863))) (node (node (lf 105014032031895) (lf 102265185058862) (lf 105014032031895) (lf 105014032031895)) (node (lf 1026932878649892996) (lf 9371927873127721943092) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7584194637) (lf 124808529756198) (lf 7584194637) (lf 7584194637)) (node (lf 3342681) (lf 120959031279678) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1384583) (lf 10604306544) (lf 1384583) (lf 1384583)) (node (lf 3959791659) (lf 5234868268) (lf 3959791659) (lf 3959791659)) (node (lf 114912656949392) (lf 9298140900131284402234) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577781975) (lf 855780695619387404) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403111059) (lf 100064484524086) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 1026940568519524396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610379350171) (lf 125351842578516) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195139) (lf 114361021677590) (lf 3195139) (lf 3195139))) (node (node (lf 14698111123) (lf 1135024762902249558) (lf 14698111123) (lf 14698111123)) (node (lf 16980091061) (lf 119854284357678) (lf 16980091061) (lf 16980091061)) (node (lf 1892455) (lf 124807187431444) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 882806693846089784) (lf 3408183) (lf 3408183))) (node (node (lf 270361) (lf 1135006072748081204) (lf 270361) (lf 270361)) (node (lf 5973286983) (lf 9297996782744185028662) (lf 5973286983) (lf 5973286983)) (node (lf 7584210991) (lf 124809469362270) (lf 7584210991) (lf 7584210991)) (node (lf 3506533) (lf 990900782423916606) (lf 3506533) (lf 3506533)))) (node (node (node (lf 5033271307) (lf 8926396460) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 1035926877187244076) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12544308436063486623764) (lf 1135019264605585484) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1153056760913526968) (lf 882802293517877262) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10256632912558071889926) (lf 1035930177802911802) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107859607) (lf 963869282075574318) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553297944780) (lf 1026940569324912730) (lf 138553297944780) (lf 138553297944780)) (node (lf 3244301) (lf 882802294323183642) (lf 3244301) (lf 3244301))) (node (node (lf 12684845205) (lf 1144039658134208517) (lf 12684845205) (lf 12684845205)) (node (lf 140200551866527) (lf 819754095744565300) (lf 140200551866527) (lf 140200551866527)) (node (lf 13282128667113555558440) (lf 124806382174234) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408193) (lf 972881984928546878) (lf 3408193) (lf 3408193))) (node (node (lf 1351717) (lf 981886983952089146) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1135007169977679926) (lf 1663051) (lf 1663051)) (node (lf 958515) (lf 13960183907) (lf 958515) (lf 958515)) (node (lf 3482023) (lf 1044953874765250648) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286739) (lf 3424627) (lf 140752388227166) (lf 286739)) (node (lf 88253503491431971867082756) (lf 1144016570537721914) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302214667) (lf 981884781841825846) (lf 5302214667) (lf 5302214667)) (node (lf 811059) (lf 122058407960670) (lf 811059) (lf 811059))) (node (node (lf 13624254603) (lf 98964972404782) (lf 13624254603) (lf 13624254603)) (node (lf 1450128) (lf 918834384642424876) (lf 1450128) (lf 1450128)) (node (lf 52232775721031) (lf 963882477960216652) (lf 52232775721031) (lf 52232775721031)) (node (lf 1024123) (lf 882808890587643918) (lf 1024123) (lf 1024123))) (node (node (lf 118208171548823) (lf 1135009369000722439) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015642742935) (lf 1135006070465789998) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376054863) (lf 1135026961187209306) (lf 6376054863) (lf 6376054863)) (node (lf 3244303) (lf 999913476821073946) (lf 3244303) (lf 3244303))) (node (node (lf 10805747853) (lf 126452897808486) (lf 10805747853) (lf 10805747853)) (node (lf 139650796011678) (lf 837768492375031860) (lf 139650796011678) (lf 139650796011678)) (node (lf 1049465172316979368) (lf 1022439171539320858) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3195205) (lf 891820490170613828) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 119857371365460) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112713566560397) (lf 8412634134196832010298) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 15235514576) (lf 2007157) (lf 2007157))) (node (node (lf 711647915559436422) (lf 139646903238702) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12282388643) (lf 1144016568389681196) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 139646433132622) (lf 122609976631495) (lf 122609976631495)) (node (lf 141304224653533) (lf 846766899831537684) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2214797333) (lf 126452897726542) (lf 2214797333) (lf 2214797333)) (node (lf 12416639145) (lf 1026922976333217838) (lf 12416639145) (lf 12416639145)) (node (lf 6376071201) (lf 1022408384273760268) (lf 6376071201) (lf 6376071201)) (node (lf 3195163) (lf 936853186835628064) (lf 3195163) (lf 3195163))) (node (node (lf 88521357615255) (lf 10603839532) (lf 88521357615255) (lf 88521357615255)) (node (lf 55531042021443) (lf 981883680853753908) (lf 55531042021443) (lf 55531042021443)) (node (lf 1941675) (lf 124807187562532) (lf 1941675) (lf 1941675)) (node (lf 3457359) (lf 122060556075102) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1630343) (lf 10604306510) (lf 1630343) (lf 1630343)) (node (lf 12416524455) (lf 1035953269224816740) (lf 12416524455) (lf 12416524455)) (node (lf 8707854109071898083468) (lf 1135009369000935482) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523800631) (lf 792711609138135052) (lf 8523800631) (lf 8523800631))) (node (node (lf 14027071633) (lf 1144013270325116980) (lf 14027071633) (lf 14027071633)) (node (lf 103915996995733) (lf 119852807913516) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564384921) (lf 139646433361998) (lf 14564384921) (lf 14564384921)) (node (lf 141304358887647) (lf 999913476418420756) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1269787) (lf 138546787287047) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 138546787237934) (lf 103916399648923) (lf 103916399648923)) (node (lf 107598678076773038304280612) (lf 124806382075918) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457325) (lf 882802295128490022) (lf 3457325) (lf 3457325))) (node (node (lf 105014031999119) (lf 125354929586222) (lf 105014031999119) (lf 105014031999119)) (node (lf 98531217785703672605851654) (lf 9371981916323250487348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501005) (lf 12617908323) (lf 8389501005) (lf 8389501005)) (node (lf 3490139) (lf 999907981544636486) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1646725) (lf 98959536521221) (lf 1646725) (lf 1646725)) (node (lf 3959775243) (lf 7516569644) (lf 3959775243) (lf 3959775243)) (node (lf 6107586627) (lf 9298194943326812946490) (lf 6107586627) (lf 6107586627)) (node (lf 17249001657) (lf 846777894411108364) (lf 17249001657) (lf 17249001657))) (node (node (lf 7748434236364146507923) (lf 1135007170716205110) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 1135032458745249836) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610245001371) (lf 1144040757645852756) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 114361826983958) (lf 3514795) (lf 3514795))) (node (node (lf 120407194820755) (lf 119855693824090) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341883) (lf 1144039658134208558) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563297027211302) (lf 1044959918052671508) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309881) (lf 1044936280431722552) (lf 3309881) (lf 3309881))) (node (node (lf 2617548835) (lf 963870386419318838) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 9298077847537477845046) (lf 13490512069) (lf 13490512069)) (node (lf 8523735087) (lf 17181925552) (lf 8523735087) (lf 8523735087)) (node (lf 3309929) (lf 8191327250706466537534) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 1026913085091496068) (lf 1026932875830526028) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698520779) (lf 1026920778115612726) (lf 14698520779) (lf 14698520779)) (node (lf 2056437) (lf 114361960783934) (lf 2056437) (lf 2056437))) (node (node (lf 13624369291) (lf 8926117934) (lf 13624369291) (lf 13624369291)) (node (lf 3691421747) (lf 100063074762796) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 9298140910026889052236) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072827) (lf 936856484162600974) (lf 2072827) (lf 2072827))) (node (node (lf 118209782145171) (lf 112159112200268) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 100060793061422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451415) (lf 1144039658134306916) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178773) (lf 828759099197292576) (lf 3178773) (lf 3178773))) (node (node (lf 14832377997) (lf 1144040758115811430) (lf 14832377997) (lf 14832377997)) (node (lf 21475344416) (lf 837768494254080052) (lf 21475344416) (lf 21475344416)) (node (lf 892971) (lf 1022418281220735008) (lf 892971) (lf 892971)) (node (lf 3162439) (lf 140750643134532) (lf 3162439) (lf 3162439)))) (node (node (node (lf 565253) (lf 3506559) (lf 565253) (lf 565253)) (node (lf 8486322021408760414342) (lf 138549069316180) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724033677) (lf 9371864826031473524794) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852564565) (lf 127558584238184) (lf 7852564565) (lf 7852564565))) (node (node (lf 1187857) (lf 98965106835508) (lf 1187857) (lf 1187857)) (node (lf 6863008549520194945170) (lf 981896874993221676) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653068439) (lf 1135024762163740750) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445872513900345131228) (lf 855780696156258324) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5972959257) (lf 138547525812302) (lf 5972959257) (lf 5972959257)) (node (lf 833265998702641304) (lf 1144016568389681198) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 23623041056) (lf 124807187365900) (lf 23623041056) (lf 23623041056)) (node (lf 3178789) (lf 103365905514532) (lf 3178789) (lf 3178789))) (node (node (lf 88521357582479) (lf 125354929586220) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681115941660810297348) (lf 1144013269855010868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859787) (lf 140752723410980) (lf 1859787) (lf 1859787)) (node (lf 3473749) (lf 140753059053672) (lf 3473749) (lf 3473749)))) (node (node (node (lf 335889) (lf 10604306516) (lf 335889) (lf 335889)) (node (lf 15637749925) (lf 1135033560538775654) (lf 15637749925) (lf 15637749925)) (node (lf 12322920488879339946054) (lf 8486466146488078221370) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2089207) (lf 7231790286609372577804) (lf 2089207) (lf 2089207))) (node (node (lf 1543675923) (lf 918834388602028086) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 139646433132588) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696389844703002698) (lf 117655261069396) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9445881521099734106334) (lf 6789122477532624715798) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1270064576834265106) (lf 139647037456468) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9224227824150620029082) (lf 7516880942) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 128108474179749) (lf 1022425976594284558) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408175) (lf 140749300875302) (lf 3408175) (lf 3408175))) (node (node (lf 7010483411371519295630) (lf 139648580960302) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 963880284776317062) (lf 7527109351664846848054) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676941) (lf 124807724531780) (lf 15906676941) (lf 15906676941)) (node (lf 3408225) (lf 127557309005928) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1384601) (lf 102263507337260) (lf 1384601) (lf 1384601)) (node (lf 1351139264859291684) (lf 837768490630152236) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 14430134419) (lf 112155823816780) (lf 14430134419) (lf 14430134419)) (node (lf 17248985273) (lf 140750105968652) (lf 17248985273) (lf 17248985273))) (node (node (lf 10182981044251920580612) (lf 918836587491065914) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 65425170178103) (lf 1144040757645852716) (lf 65425170178103) (lf 65425170178103)) (node (lf 9224371956933029609626) (lf 981902374027870294) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211529) (lf 936853186164539414) (lf 3211529) (lf 3211529))) (node (node (lf 120409073868947) (lf 1135026961925505114) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576148527) (lf 138546787516462) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076843046387410583718) (lf 103364160151574) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440955) (lf 13960183984) (lf 3440955) (lf 3440955))) (node (node (lf 11208532131) (lf 100066162245686) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 1026920777310126134) (lf 14027399365) (lf 14027399365)) (node (lf 1657386792662171752) (lf 124808529903672) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3457387) (lf 120960239304772) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 1144026466142371916) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 9298194941127789690934) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 1022435875822960708) (lf 2023651) (lf 2023651))) (node (node (lf 9887652990688889487364) (lf 117656804573230) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959873587) (lf 102259816349740) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 1035940071998275660) (lf 122610110882003) (lf 122610110882003)) (node (lf 2072701) (lf 5903633724897170210836) (lf 2072701) (lf 2072701))) (node (node (lf 7896026202252887867526) (lf 981896878013235276) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 100063074762798) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245099679) (lf 1144052852273938544) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326229) (lf 114361021759520) (lf 3326229) (lf 3326229))) (node (node (lf 14832607381) (lf 139647037456496) (lf 14832607381) (lf 14832607381)) (node (lf 13356277955) (lf 918833287546896436) (lf 13356277955) (lf 13356277955)) (node (lf 811083) (lf 124808529707040) (lf 811083) (lf 811083)) (node (lf 3293511) (lf 140750777352262) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1613957) (lf 10604290094) (lf 1613957) (lf 1613957)) (node (lf 2751782949) (lf 117658348290134) (lf 2751782949) (lf 2751782949)) (node (lf 121509793800333) (lf 1035930175722340410) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007269) (lf 124809335472216) (lf 2007269) (lf 2007269))) (node (node (lf 9731956877) (lf 981883683873701940) (lf 9731956877) (lf 9731956877)) (node (lf 64324987297813) (lf 5637783596) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076770979996205891734) (lf 1144034160575987790) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 120958091427860) (lf 2089087) (lf 2089087))) (node (node (lf 12416393367) (lf 119855827861588) (lf 12416393367) (lf 12416393367)) (node (lf 11585104751532957909034) (lf 1135019264605519918) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 811043) (lf 124808529543180) (lf 811043) (lf 811043)) (node (lf 3162407) (lf 120958091558948) (lf 3162407) (lf 3162407))) (node (node (lf 122606352326799) (lf 139648580960300) (lf 122606352326799) (lf 122606352326799)) (node (lf 8412634141899923931268) (lf 9371909858729212428340) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941613) (lf 124807187578918) (lf 1941613) (lf 1941613)) (node (lf 3473751) (lf 999913478834339896) (lf 3473751) (lf 3473751)))) (node (node (node (lf 79791760605869320014184452) (lf 125354929872996) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8560118009301034123428) (lf 98959536537644) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912656949392) (lf 8412697184591615311930) (lf 114912656949392) (lf 114912656949392)) (node (lf 17114783975) (lf 792721504742932492) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094675) (lf 981884783385329718) (lf 10403094675) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 117655261069356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 104576584825607806998102042) (lf 119854284357716) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249067261) (lf 828759098526203926) (lf 17249067261) (lf 17249067261))) (node (node (lf 12550660251) (lf 117656804786262) (lf 12550660251) (lf 12550660251)) (node (lf 12685107381) (lf 1035945568885194798) (lf 12685107381) (lf 12685107381)) (node (lf 8707908163813707907236) (lf 1022405086275698708) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3391797) (lf 999913477626380326) (lf 3391797) (lf 3391797))) (node (node (lf 8191210140627843072142) (lf 1026919681690992692) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1035945575395639430) (lf 8043618185729653817398) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211047) (lf 13960085627) (lf 7584211047) (lf 7584211047)) (node (lf 3375461) (lf 140753059151976) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1138699) (lf 125353251864620) (lf 1138699) (lf 1138699)) (node (lf 34637770711055) (lf 963869282075574316) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972254741) (lf 963882476215369804) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248755897) (lf 846767998940528654) (lf 17248755897) (lf 17248755897))) (node (node (lf 12147957909) (lf 963872583899070522) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407855638) (lf 837768490630152238) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832853197) (lf 9298194958719975735382) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 140751448227862) (lf 3326217) (lf 3326217))) (node (node (lf 12684894363) (lf 125353251962980) (lf 12684894363) (lf 12684894363)) (node (lf 11732696719070832541742) (lf 819754093865517108) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 62129454243913) (lf 1022435872735952918) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277119) (lf 17181409456) (lf 3277119) (lf 3277119))) (node (node (lf 12013854883) (lf 102265185222714) (lf 12013854883) (lf 12013854883)) (node (lf 15638077641) (lf 1026920777310175286) (lf 15638077641) (lf 15638077641)) (node (lf 974965) (lf 124807321976894) (lf 974965) (lf 974965)) (node (lf 3408241) (lf 999913479773864006) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 126454441230414) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124496039062568972) (lf 9372080996614564446262) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1859795) (lf 1022435875957178438) (lf 1859795) (lf 1859795))) (node (node (lf 918813498284261508) (lf 8926396462) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550840499) (lf 1026922976333217836) (lf 12550840499) (lf 12550840499)) (node (lf 135804653084887) (lf 9372081008709192351820) (lf 135804653084887) (lf 135804653084887)) (node (lf 208915598884972) (lf 792718206744870932) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1677910037) (lf 1144026464598868044) (lf 1677910037) (lf 1677910037)) (node (lf 3825639449) (lf 102259816349742) (lf 3825639449) (lf 3825639449)) (node (lf 122610177982622) (lf 1022399588180606988) (lf 122610177982622) (lf 122610177982622)) (node (lf 3277079) (lf 140749300826144) (lf 3277079) (lf 3277079))) (node (node (lf 990895282853200020) (lf 98966650126380) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 14161600707) (lf 1035926877187457076) (lf 14161600707) (lf 14161600707)) (node (lf 1958125) (lf 1022408385884373028) (lf 1958125) (lf 1958125)) (node (lf 3457357) (lf 127557308907624) (lf 3457357) (lf 3457357)))) (node (node (node (lf 581639) (lf 102265185673274) (lf 581639) (lf 581639)) (node (lf 7046766629) (lf 1035947771666677850) (lf 7046766629) (lf 7046766629)) (node (lf 8117504253868195217548) (lf 963872580610719802) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443547829) (lf 127558584336488) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805715085) (lf 98964972896308) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447603) (lf 7516831788) (lf 103916265447603) (lf 103916265447603)) (node (lf 5973401685) (lf 126451354222670) (lf 5973401685) (lf 5973401685)) (node (lf 14093884496544365527102) (lf 972880883537870868) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14563877013) (lf 8926396500) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559987) (lf 119852807864366) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859747) (lf 1044959917515800588) (lf 1859747) (lf 1859747)) (node (lf 3326247) (lf 140750106165284) (lf 3326247) (lf 3326247))) (node (node (lf 122606218076311) (lf 112160789856302) (lf 122606218076311) (lf 122606218076311)) (node (lf 1630279) (lf 1026919678603984948) (lf 1630279) (lf 1630279)) (node (lf 7584194605) (lf 124809335062566) (lf 7584194605) (lf 7584194605)) (node (lf 3359067) (lf 999903583498125374) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1646727) (lf 138549069389948) (lf 1646727) (lf 1646727)) (node (lf 3154468899) (lf 5637521452) (lf 3154468899) (lf 3154468899)) (node (lf 1728595) (lf 9371927876426256826426) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 114361021595660) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 100064618741814) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 119854284357676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510733439179) (lf 1135032458745249876) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260675) (lf 120958091444246) (lf 3260675) (lf 3260675))) (node (node (lf 12550627467) (lf 1144031962157006934) (lf 12550627467) (lf 12550627467)) (node (lf 138551150198964) (lf 1135026961187029038) (lf 138551150198964) (lf 138551150198964)) (node (lf 65427989127239) (lf 124808529608724) (lf 65427989127239) (lf 65427989127239)) (node (lf 3424567) (lf 114361558761528) (lf 3424567) (lf 3424567))) (node (node (lf 270353) (lf 1144013272002838580) (lf 270353) (lf 270353)) (node (lf 7047028807) (lf 9371783759039157452854) (lf 7047028807) (lf 7047028807)) (node (lf 8523735143) (lf 127558583976040) (lf 8523735143) (lf 8523735143)) (node (lf 3424615) (lf 972891881472720958) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1812062219) (lf 9060614188) (lf 1812062219) (lf 1812062219)) (node (lf 11142328850567594819598) (lf 98963563118636) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12544308434414017740820) (lf 1144026463994544204) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153056760913395896) (lf 114361021612046) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10256777027746147745798) (lf 102263507779642) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135802102669463) (lf 981883680853491758) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 9298185953719744233562) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 114361021710362) (lf 3260685) (lf 3260685))) (node (node (lf 14832328853) (lf 1144039658604183652) (lf 14832328853) (lf 14832328853)) (node (lf 140200551833759) (lf 9297978767246163886132) (lf 140200551833759) (lf 140200551833759)) (node (lf 13282160193960214593576) (lf 828747000475746330) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3473729) (lf 120959031181374) (lf 3473729) (lf 3473729))) (node (node (lf 29140078338083) (lf 1026922980225876026) (lf 29140078338083) (lf 29140078338083)) (node (lf 5302231115) (lf 1144014369366638646) (lf 5302231115) (lf 5302231115)) (node (lf 974947) (lf 15235416252) (lf 974947) (lf 974947)) (node (lf 3506545) (lf 140751985573976) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p27811 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c3ba50f78ec21f863fe87e0a0ff1a341b8907e8d7f0d9c35f4825904a1dac35dc6890d76180c19b50f58f9e14aa879ceeb102d43c630c86d48b47168c2cf837f201d43be346836320fd43b62328501099d43ae039828aa1d3206c3e745678a66159a873c6430bbe1ae2872c5af0c3e13c2871c3f300e9438634a901306a6405415582ad21511c964098724a0d341a402b50138d2a16cc134826b20251d9e3e58766a1bf119424946eb8dd61d0286ec5d90d711fbe3f7859ca1b7196436750a78d2a188c15582ad214e13ca86cc69509da188c1aa46e38dc6206286bc2a5211143560ab90c0a1a7209c3df4c158d2a05c420a8c15219d434634486bea19f1a54135817106a543362f286be9d171a5474550cb871e432640c881b0ef91e8e64b87a28fa7191c35e46e78dce1f4a863c0dd023543162ec86470d71420634a82a52101430e25f8492a1831a541528379069d0a1e34a837d0da90a0e143806b050542fe34a816d213d42f63308111062d42ee3df86eb09731fd42f844b38972186425950b98bce1a2432383750d7542de34486430bbe1aea85ac5c70d4718ac35150b38492090c2aa5025a04a1ae23f5c6eb0fd616723f6c59d04f61fb440d874ea16314ec29f822c8f8f1b9c3e350918d2a4242857c5c7215b144434490ab0d32205c37587bf104a410a855c511080a179434485f70bf61ae422c84ce8f83206c3e050a9882a429e2098026881b10442068026a14b1ae422cc4590f810e8604783a101ca009a851c5bf104a1bac3fa85eea14314f429f8026a13f11ac28b84f2a13b191428986b88f3f1ff43cf509b82ca05a401350998bde425e40c881b0fed425680e87f4a12716fc84285ef0e9a209c3fa509186b61ad2847c5d9211b1a2435d508b8a7218ec2e68554a11319840888310a10f41c441247518ea21f7e40887dea10b096c13d5023a04616722b3c3c30acd420e06082888ea716743e287fd0fdd1b96360882d0dca1d4c13d508186f20d3283fc297066d41f62c785f0a0f71184248507988d6198428b811109751ae634486b8a0ef1efc413879aa0eb098413d50738f7e41c64138816a0df1ff43a9506d8ea61ff4416506b81aa03e2115c045045541a63f986f2a0cf0e5c1e85065806a090c0f7821085c30bec19742d785ae18541704151808a0914115414f88d613b2001c1510006053a06dc0db01b21892831c29f0699418608986610229417e14e8310893f186c31184b0892f125c24f8624a0bb07bc107820d0c7e0b6a82dc1ef041d416631c82daa0af0f9c1f4843c895701141238074894f12ac2538624a0ab011c1f68074a0a714ec34886570c49414631c82dea09f0b2c1974731902a1cc2824c243209141360a081e4a09301140f7822e8f1f204c3c750478dd61a8640b86a08d631a3c2e6863b0d6141061fb80748b17162c35088170dd61dac40183370b32182a2c5c58b0b1e182c19b903f900e20443b7503b80d21322817c7a10b3a1b9c3f8502988c212fc248416b8ca61314258416782ce05ac013501188d61a4c279841307a13bae413876a99eb40f42944c97904e1f3222cc6e31051114e229806d08b1305631184f2978740442794aeb8d120dcc2f382610d7e40dc19d4a4d8a6218c42e2902e930b0a7c16f476d95d640ec68890470dd61f346898a4d207e1db468184f902b21a3c5e1851713092f0e276846b130b338c67a8781897e14a23b6caeb207634445268d130d1214145e1876d0f021f043718829130a0d8481486be930b1e043e086e310521a3c60a8c6504ba1f1c37387730f821b8c4148c968aa714e42a9476d9a262bac81d8d110a0a2f0c3478a4d0eda31940ab898506c23a2e1a783510c2a169c35a4985949a055c689903b1a2214145e1868f208e1bac3a08fd51f7a06e40d08b69012618d412d86b50b6e09c23b6cd13149a2bac81d8d11208220a437187c10eda14145e18689130a097482483611faa0cdc19d81b9039a072c3048297053605247928e8b1dd6133c059812101fa1014052904b8e3a203c38350499a262bac1b38d13207634442828bc31f7941163308624982b1a2460a9048a08314148224c9786ce41025e1c68906b60d746328bc304ba0d9c14883370eda1dcc37186e710521f1c35e86bf0c02325a81dc5c91a26411c37588170d1240ec34d50479a26209481f9046a093055c1a750479a26411634490290d7e0db45b450438d12179420286b90c02133a820c689066e180c35e903f8a1632fa80cc68f0ba2103c35a861309e1325e2c984ce8f031a2427c8d030a0a406464b46e98dd21e0281ed01d0f99325e27c84fb1a06325c20084cea07718ac67150398762009a819c62d0b921a6a816c68920661bac40b902d0eda1b8c41486bd0d7e17dc2c4869aa05b0ce42fe902ca06f20a481ac81b0ed940ce344876b104a0ce430186bca0630a4419b502f840a1522816c33b0b1e1a6a815c6890f7e1f0437586e3102e20a434c85890d7140a62f38b68a04f1a2435e88290dc61f0420085cb204e181426750278d12179c12d86bb204b1674414902390361fb2810c68b08c6133a80fc77b203b209c412501b8b921a7a80cc46319c530561528c150c8e1af41ba8b68a02f1b9c417501589e2188c1a9501389e240462388473004d403e32d86d4a01b141c1ff83c3089d402e034806f0515) (q (ReplayFast.packedGroup 6 0x403623584ea8f4b1e943da84909787096c3f448278802408240dc687225520562f4907c8dcb1a24372458b8d0e162a34cc6870d31204e3498bc2902300d482e480f808e4042406c6952029202e28890429013178480648038d1a40c23fec03b224d1fee128911a8fe71a248a64207805a081a3f8c68d22151fbe34590ec8fab1a1c80d42e1826e0b823e9c6890fa51e56126904e86771a3419d45458a621512076c02b01d908260168208875b00bc1d643ab805e0eaa1d7c02f075d025e0148096813300a404c41018076040207fc03b01fd040e01d810281fb00ec07e40f1805603c2051c0390145029601c80a4844700f41114225807a0892110c03d044108a601e822881e700ac0794227807a089a077c02b01dd0f1e01f83c6879300fc1e443c5807e0f121e5c03f07951af634486bc8acb14cc2b2474390361d0a37ac8270de91b7e3f986de8dff1fcc37f47098fe61c223c9c7f30f291e2640787888e77203c39d471d901e1c72389c80f0e251e0e40787928e971e0c3a547b18faa1ec23d0c7d50f411fa63fe87ee8fb31ff43fd41ed902207b23acc8110eb11eb640887ac8f1b20443ec47798ef21e323f3c7790fd11ef63bc87bc8f331de43cc47cb8f961f9a39ec7cb0e791cd63e587348dbb205436e4787902a1e1a393c8150e4d1b6e40986da8e6f204c39b460b901a182a396c80b0c151bde404860a8deb200c305459d8fe216720f6c72d03d9015e37b80568ddf1bd402b46ed8dde015a370c6ed00ad002637080088dbf1b7c00446dd8dba00228bcc8310d81433634490cc866f1a3419b43398d1a0ce219ec68d06791a7e343869e8d831a2436044d38d16134a26bc68b09ad133e34584ce89a31a2c26844d58d1613522a3c5310a8d15262988548873b011c1ce512580864492883c047220d436e34890daa0c3010c8305177848608aa859c539216541ae019906aa0cf011c83350c78086431a84ec5e52139427e349909e829f1a4c0a750638d2a418a82dc24320b508b6022822c845f01141174233808a08ca1e9c04707a50f5e02383d687a3011c1e843cf808e0f3a1eac04707a91b4e34886d28da31a4436846cf8d221b3a36ac6910da9403e348900e84630114118420f806a083a277c69309dd13b634984ec86ab1a541aa44f38d2613ca275c69309d513c634984f0a03313d480c46b38d1e1aca0fdc53f03f50e8e29e83a28153010405440ad808202b22b8c53b0ae104560218114822f010c08b411b8086046a08cc043023102ae02080aa814f0104053409f8062027a07cc03301f1044e02181128aab14e42aa45598a7215622b7c53b0add15b629d856c8ad714ec2b5420d806a083210ac0350429084601a8210842700d410943b7806e0eda1dac03707690eee01b83ba877300dc1dc43bd806e0ef21a6c69506990d3e34a834e86a31a541a843538d2a0d4a819c6872065155e29c85568ab714e42ad46b58d1e1ad2357c68f0d5d459e3439166a1cb1a4c87250b1808a42c236dc6db001145d67b482f11dc145ce1e9853d073e18928b8c62501ce45aa8b7c5b104d609a4312916d88da11bc013516b8b6216bc04890a0a02f0c3c0e583129e8b3d147ac82f11db11ea680b87a8873b0e741e851698c22185c33d51678d161a3462e51658c6e14e42aa867d049a457a8b1c5c5040a09ba85ec2a506f242f28b0c047096545761ff84508d0b0ca48ae46838d061834342515f8cf619f40a2832ea2bb0c9c03a50e98086011418b50b78caa0ca408283108eeb1dd43c190b6a08f1a1c82350718a66178c3259070903343a440c5071843e15923b5c68720e11bae375876a8d431a1c350515b8c52170434dc6870d3545663ad87478ffa1d1a8abc405204145561ab9153806600d431c8984a2a319342c5514f84c243ba34ec6870d3940c61309030a29b119428784d0a0e31a6c412d07110491e9e3fe87a6a297143c35c5047a08e1daa8a4c8230dd20e2a89fc205227d451e1578624a26f18e489b50b7906242da8a2d0f72275450e14f835705bd1f6e3ed87fd0eb5450612e90eea27f18c429885c504b6151c137913d8fb220443a2513b851e0c6c17a5139a0de1dc281fd03f0c1544de0198035053a44da3a6c8270e9944de19282dc9b8308dc6e051359dd61dea3dfc7bf104e1f342945133a0ee106a898c2a5061d44be0308065050144b63fe87da8de3203c3788056a25718a42e0853105ba07f42a3869b0fb2204440e5129893a128c0eb471990261c6288dc1412235201640d88050c151bce37980568e2320543885127819e03fa679c5010a0614146584cb799e6141c65b4ca98a12142c65451258272044a3afc8110ebd448e31888079022201c305475790361d5a381c8130e05448612e907e8df7205437d511f82220c4a88ec1432237031403a511987ea19ea88bc0c700e9258e37d88150e3525864b1896100e91bce37980ef0fe61c5288ac0c92227094414051118e0e1cce4078732a21f02f403a501fa03e0e2a886c14500e9442e12e833aa213048c09884928d334084315858d0d31441e235839f079d43c634984ef09da16ac8785105818e0794038845aa2071dd43c187c8a2031a4432b85eb0da1325e34683710fa5099664b87be840f097413282068d7f1a2c28286bea1ff03140f247b590221ed287ec7d50f5143ee0648074a1f3) (ReplayFast.packedGroup 6 0x16d2959c2a1054e0cba957c2ab04d20d4a8bac3db072a03bc8fd83aaa1d70b3c07c4fff8c7e156a784c7990e4539562f586d497bf0db41b2836917bd1a0e341900721d63eb2341c6831e1239548ba91c107aa4a8422d80c9017a3cae7cb844d1d05395634191751caa105c78484531e563e842938fff20161322784c06d00e60a2478f8fa10a4e0fd47d24e718192117272ac68322ea395473885271e124abc036807307ea4ac61448fa0a55f1324037806905123eac7d092ad88661172784c2831f493bde061845a9d930a2474ac07300de132272ac6831caa077c738cf1f21d63caa72ac2830d06399478f85271f423e941fa92791d0602f422d4caba3f603ba341c683018a4a92341c64f0d9e17543698cab22ea1a0c25e814303ca06ac0d881b5200e3a5472a8fab051201cc2644e559e1201fc77b81db031e06440c5852f1ce23b243e8811f0fb23954283850324f539560588e55255716f42f84e55a55649e472a52aba4aa01fc38286fb013239ba341ccab1f420a2412882530d054aa62cf85ab088547ee3bc8716995747ec063845b07ea0fa41fb9105254e45d48e081b506fe43ac1188caa96ab2d542808507167d2d565aa8503167932ae7d78f971f4a3a0c7d68f4f0ac6121c2268caaa54f01cc94ec06b08b545d632c86d309064704950845321d6105c7d6929d1f4a0fd422d806b015e031c05e80c31e3e3a0c73281dd00f2026437e86f90e3a1c0c05280a3089a3e5c1e884a3004a3b84116917502054a967d592a383223dda950c2831f414a7e1ef86f0a2eb114c20b90eb1e9e00f410c929d1f4a0fd422d80af018e02f40618f1f1d0639940ee8079005202647d586fd08561bc47c783e307b63ebc7cb84a30cf245d294ec4bd0a4e3c7c88280c70362116c1f484b2a1d70324875845aa53716ec94cc62d0d35499614e9264a52f1f643bf43158c7a1ad2186c3150c360c32080c12b019e1234080529584a60a12931c0b724c5038e0718624a527033c07752918b9e4a3e31b8554a51b0bfc17c8624a51710ac1da528981a203ba943c4ad079d4a1638d92838e2203ba940c2090e5f089439b872ea4ff0bc40f38224a4f301e493c527d8df61c1291ec0ed247a03fa93cc0a524f21c1293dc0d3029a03fc38e8728a4f31bec04c52778e4a1be293ac081016e029a35dd01d1dd61aea3bdc77d0ef640d480e86baa4e7188430b8312a4e31a3493787e90ee220b435d526f8bfe181c936d08d24d740dc19b5269849a083a933c28f06360ae2932c655061d438e01b90e2a4c7020404f526188d612d292fc4750c494976232846119b1496e3018336a4b3034c07e525781663c5a92ac07f0149494e06091128aff1bbc3e5857ea4a3188c25a524f84c209f2926c3b908790a0605d8280a49701b41405249a1a240f429652478d2a0a94822524588c211f2921c1350231490605c80aaa47f03b491ec7110e350aee3ac82baa3e30a3c8f8523b854a0c4291cc23f20d148de3159188a4530a941bd9227245148d6152837b069d48362e1920ca4671bfc38a5231a2de0d3290ac655242948be06e8114a45b18042c984ce85ef0c6c14782f6a4570c9490e52298cb60dec36852278b5a0d52912c2a50c49485631c9214a44318cc91046e58bce1b92910d2211755488e10286310a8d48863178bbea43f180c360521d853a4162335c66b0ad5486e3e38821243318ac34e5217854e08b290ac3250cfd484e14e832505b148462e085c915c9483e23184d0a41b0ea42a4520b86ae47ba904c29f22de418a903c3470c49481634d90870d79480e8b78352a40318fc2a951b78c6e46da8ffc597099d47f61aa8185069947ee32786d2a3f319442b851f78266044a8fac21f04f547ce2e48acaa1ef43dc17a51f18a66192c40351ef853e0d3a5e1c5e9178547b61358350a3d715cc2b64435886a16d28f4c6f5102d430e23090c2a3cf04e408c51e5848e08c28f1c5730aa947861418fa6a3bf01a422e51dd853e0b6a8edc1350225476638886eca3af173c1dc51d58c56449c8398826a3a7163434d51d182c643828e7c163239b103c27b84f0a3970a7c31251c9903214aa8e3c6290d3502b627d86b48117022c05651c5877e12c28dbc651236d470e1cd83b4a383195c2f586cea05740ac267858d0b2646fe34d90870d7146f63198806a377407426785930d7146e62b983bf0ad546de2c091aea36b1f1c26851af8ad615bc2cf90b3235e08aa8d9d0870d3546c60f9820ca35f07bc2aa51ad872e0f3a83ed12720fa20828d5c5c3097e18bc23091a9875211e420d879f0f5d469e2f5865707d60fe42b551a5849208aa8d1c7c1099d46862e6863b0d5d0ece2e783b30aa5467e4028828a33b1f1c39651818b9a46028cdc63520b9466612a8586a1eb1a6487a519786ae0d4a8cac5ad06a1464e128832ea32312443da87c2a31f0a4419c518d8b0e19ea8c5c089015940468088826a313172434d46998f821b8c34c5187875212fc230862f08f1461636e8704a307040438c86e0a30318ec2a9517f8112029a8bec64f0d9d45ee25e8682a29b10043f7426584ca14aa895c4790f621f72893c5c70d35446e2e884f50d5d442e05e80aaa1db1e9c3e2507d8dce14a282ec5d109f61aba827c401099d410e1258214a06318d433e501b84a6161a80ac405099d404623c87ad0f85))) (q (q (ReplayFast.packedGroup 6 0x4c6a3c4c0350f11445e0219116a70704a49c15385824a4e12a0ec12701dd49e60589278a3f304948fc41ed8a6e07b2a06c6572819129609c84a4a7df0d749f750eb827a43aa932c32524c94a1e1f49286a837092c10752118b7648423fec11f0ff94cbe1f3932ea6b302dc9ac541987e24d2272ac6571ca945de0f79176a0cf0f9c833505b806a416a97bc37125ee41faa0bd14925354fee15193faa82b0d9496f938c83c743e4411869c83c3078c0f08074a8273bac19b5411881e13dc277540f8b12163c936540d8a363952886c2512219502e1db801f013d5026125820c894b129408b475d900a1d7417a53c9876a4f241dc5407837645faa02c65d0add48061069201041d500e328856aa80302f40e1917e8f13416c9c9863f0765000601787890de200041d553ff8ca612ea9e7c0c3279d41061299040a7fb023c04685b4a16742cc11653fb8542009a9fcc0c905094fde012820ea7eb0e5c94553f3817a11529f8c5c70802106a88bc135222d472e34a91caa7df13ec18a53ed82be056c85053eb87fe106a9f4d189212f425c2f853e787d20f429f2c5dd04f94f8e1bc920aa7c314cc2eb87eaa66b173499a53df906243429eec4ef09e211ac29251d7a3ae110a967c5b9259d4f6e235851509d54c86311930d26414f661028f2ea01b145c80653d78a321b4a9eac14d0e4a1c3a942c0cf25094a4e08f9292a7a704dc17d8112a7a31bec9d453cf885e027a9a2d3450af9038e07280e2a79701e49e553cd8162396a9e5c0b101314f262e78554a78f079c11053c587d601d29e1c6690ce2036a9e0c79900ad4efe1f7842f07694ef67b582ed1eb14eee20b8098a773105c22953b78cda199495d53b59e120f229d9c4c325061ee29d8c3e9079d4ebe1f983b8a75b0e5c1f383b4a7570fc426453a980f602629b3c25500e94a1608f928526cd4e9e17e93a5848e0cba917c1a7245d06b60d681e4a74701e405880a4a7434aec08a430986060c24312539f87d60f3a82ac24f20a94e7632d86d2a53f00fc94f42d183e60aba160c2d1058218929c7c1bf271d4cc61fa9330a7370fdc22e42d381f20b0c1698624a733049c9444087810a021c2da538f89424e3a9cbc3f502721284264539584ee028a9c9c24326554e460358073013e007c1da46f380561bca9c7c139245d4e361b28802a7170d9c12e86baa713191c1b5831b203e42329c3c39b07754e1624680fea707034415a80ec8a9b153483253818272128408a537f807a0f7c2b186ef0e7a08929bec02d024a00ec1f2923881c312a40708114a6f7007c054503b80da40ea9bcc23703ce08228d6c3e7235941060649040a6ef00740545375805e0f84834528b87de4a2a733c07f0145390e73383891cd138ee71d85271c854dce04490a0a60f118c9835371a6e2281c1b189f2a6e30d9c1b589e0a6df010c06e90a102aa044a9b6c0b31aa14dae6ab812b1b314da608f9367819e03f26e0c7d90f89367e6cf8dc11b59358609781271ac14d9605a936380f6025a6cfc23f0476367a9b0c0b51a6d4d7e21b83baa6bb1c1c052535b859e08429acc08101514d5e6cb93559c46149c71653538e3e03fa9a8c7e90ee20cf2108c5390a7e08429a7ceeb0ea94d3609080fe9ae700fc01d8d72a697185c30f853b0a7a0f4425b4d959b2a11dc6cc44d18a02119426853498a7214f41dc53478a7214ec80d8de2a68b1f2c3775343a06a0cda9a0c31907154516325836920e2087c8a2533f88560fbc1db4d679b5a359c15a8df2a67b0fbc061842f08b94cee414903506714ab606192aca23308b41894d8f8c2e18441fb9118842309341084d8b9b1e362c15a8d56a6730914116533787ee032422d53358c761ad20aec16102ba009a3ddc3dd072a11dc1e484c30f261eea999c1390946045a998c0c708a94cbe1cb83b8a65b091c117506b826641aa995c1ef04192c06316862916014ca61558269069946962b891a50ad547b62ad824f0aa505c60b891ec8cd719443358624a64f199c3378624a1c3058c27b90e0a64b010c02081d8a64705b4853932182da4c7c1aa50a78c46429a98fc5b304d209ac409531d86f6403a2a2c3a90a894c6e323908ca633103c2755317849a085298ac65506214c4e322846520554c46232930aa61f04d408a530d8c461364272901306a94c2e34d9309a0e64052983c7bf20294c168c4909725d54c0e147864d0de94c0628a86d4a23718d436b911aa14f13cc20a90a6a5ff11ac258514b8c8a452a97ec4e521c14bee32a9224a5f342fc0b685b306a9489634a9224a5ef43e4418908ca5eb103c84f52f386d64232978c5750bae4baa977d08d0b2a0cda976c2a506994bae2df85ee8a8b15143eec41b0f421f72974c24f04294b9e2ec836724e14b961b3825d24d94b8e2c08680a5c340543e388210d3d4b7e89a838aa5bb1a4432d92db853a189296cc25d066d4b5e06381e4a5ab1d2c40052d3854603d416d52d18b9e10f42228553018616142c18074a59f15d42a252cd8c321a02965c655064a417a964d0950d714b1e09f84c8a58b058c961c46b2399482634a9208a58304541bf8116a57f09dc11052bd822e4aee07080df0c491c361e287990e194ae600e92b7817206bc05352b58272128c08a51f988ee033c07844478b3e16ac220443fa3f2161a21dc4470b4a10fa214c43b0852) (ReplayFast.packedGroup 6 0x5142aa1c4ff03a949b61b985e704c249b2923c46b248d0c561ae8314a9471464a515541a06a4b62a9fc5e907fe1faa98cc4f7263154f6311947f082613caa9dd45707620e8aa29c161082a13ca8e9c7c10dc6474ca295299a65208b28f4c29123d24a62839d073241d54e62dc87e887f70eec1fd55378cc211ac0888517096951fe153947e829f05640a7439987324e1c279552faa5e540c0ac9534a05b0d9c81646d38da6540c1a195358b5652baa99c16d029d54c632c8624aa5f0e04369552da7161d020a7c517029d54862e5952084173ffc105552b858a1892a94c37f2945549681a8607204551b6275818509e53a2e12d91f48d67058c27c8e8b28da1b2c35986130c2a5492a57c46b0a2a13ca976c2a5219e48d41bd865b295e4bb2a93d01d0e8154960b184f906a6548e2d984f085bf00d401982deaa4317941ff9270a1934324a6753018cb24c02a1bc133286d547e1b694108fdb14cc2f1821f0fd942968528826aa3b1f1c413551b8a22455aa8cc4f50d69182e344860aaa2f0d6c86a55158b7e17c2a7ec68d206a53f2a08c5e721194bbe0b194108b331dbc2cc460b8b22182c40390f90b3320ac97745918b3216420f1c1e31005544e2e491b2a7c7055c9f143f387e64d22a88c4b5096611b41e8550fa6b20742a41c533080a520aa86c1632415542e28c94f48da7196428a86d2a7af196c1bf93d6aa13146c369550782ae147aa82c1632025540e28a90da887314641be816d087154061a485b4a9ff1b2c1aa54fd8c0e2012a7dc6590a360a1aa7cc51929ef0564a0854f586fe403aa79c3ef077953c62ed946aa9df073c36581d084cb140c13294daa47f033c08f923ea9db050c0f24323853a03dc19182daa9d717ac2b554e986fe3daaa73c3f1077940be81793eaa917117ca4554e58c7617342ad54e38a361b52a70c5030f7e209aa6fc5dd0be13ffe01b80350ab5082e1058ffea9bb0df4a6554db8a06455a0ebc37f0222146c0eb54d98bba42eaa6bc059004d53562078442a9a704f407c52df8b92462412d92df103d53460b183570341043e087846f01cd447e330911ea99f0da41c5543f8c2e0a941bc943f02d243a40b290a0a99b19848b754cb82ae482a8a8c68706c60a5c8a854c98546531e2d786248b170a5c315858aa98b4e345b854c38ca618e414f916f232d0a8e15082a2a9830a0ca4454bfa7f61892303c5990c0e0cda380c3210e0202622c5c4610b1552f61b289ce8df31b6c37c54b98ae652e2244c489100d52ee32a8639064a1a02a5cc3190d015226a448f62a96f150c1d654b598160da45b054b38c6e47b2966c6132599465e14f9196a963184c27854af82de13948509224a95b096c137476782da50fa380c7670e0152ae30a861b0d0152a618d838aa94f14348ab54a5a1e64622a51c15921e1162e326858a8ae301140238570a943100420e5489a9123dfaa4fc1ef04594bfe32c92fea93b45248c4549b8b9e154a91fd23f01f9526606880ec8aaf173c2ab5227854a0dec913931ca92f18fc901549586f64bb2a49c5730d01524629986490de9523e2ed85eea28f008c0129146a07f1a3414b91410c9a40fa909c6392425523633382d2a91703a423e548987123c6aa43c36504c20cea3d8c4790e5b1ec4396548588d61892a41c5e10fd5520601283b123d951fe1548026a7df17449f752df8e8e09c23a8d2df25b1159613d87510ac947ae3b8906f0fb209ec2f7821723d551f613092df066d51ee2f586570ad951e61f883b4a8974b7c8774173a89605caa3bc77d07153ffe7ff855507e60ed2a3ac0e302e50306060809ea8e7172c3f453d381ba4f4a789c4771e2551c62ed85f0a8df4c7c8538352a8db13b427786230b660d4a81cc63f207110e61aa85ad0b661b5430c84f2884f109c21c85b4a8d71f642f8546988c6100426a54678b3e16ac21e439987320eeaa32c3f10771518e2ee85eea8c31604a2fc6510ad940e62e7855320721552105c20b004d51468f69451076951761cc83b4a8b715542ac83e7072e173c1da47578eae1df2a2cc13f01f1515e02383cd004d5156123822c9ec316ac2794f199ec20e2478c545388c6135286cd0d90b6613baa28d1ed00e60fcc1068554a5db4bb42d6900ea89f27c41b489cca89b16fc138544b803e11d2a24c3891d41511e98e85ad288b055ca1f5443a63e429c1aa5039841640e28f6c55b23da0832a20cfa31d6e11dc7c5543f854a0de41aa531b86d64c6a8d1d14b08ca143c8d18828a87b4bac3b0c7eb0fe90bd61308297043e0bd413d906f0ec150eea1d836706c62ffaa1dcc4906d62f4aa1cc5730bdd50de06a81148a8f17043148546a153103c27742a38c460a8c85484f2a5fb177497e5435a8620574a19c4ed09de11cc20a8026a86311c420984eaa6a31a349a8542f8b72509437592d8a85b17649c4542b84b6458aa14c26122b643cc87754278c9e1b42a12c20504ba09baa09c8170b2a504aa11c15909e5508612d903322c6507e3a58822a36746cc84652d985224b62968c63725a1480e34a9202a4631a5491853b382564eca9bfc23b26fd0b4e09e82d28cd714ec33552e18a064b828b7c69522dd45ce0239172a5ef191c97b53e98b764fa297ec5bb0bdd1eee09587baa4df136497e45918b2249ba808c4632021424e2ee90929023090c408531b8bb2)) (q (ReplayFast.packedGroup 6 0x518aaead5d5102d49ae40f912d24451dae3b595f50bfa49aaafad08d0bee1daa8e3c5c3238d57263e3882f0f9243e4ae455f386de453c10f913904f557c631c91770456091c16c55ef849e083a155c2ab04d20d528f1c31b21911fb612d87ec8acf17842b345ef8d52478c2f7541786d2505a041c083004d52162f3836d0d81504e3499484a367182430085fb06ce503c8d994130d3557b631c803500660b72af5c157232d32de6798cb6a63f4c7c8cb456d8cae17ac2b694eaabd3172c137545ba52e0e3a2b6d45b0ad9579e2808507196940be298902eabcb3d8436a55e38c12135a1a5c34b263d432e8659188abc3055c51855d18a625742a39c68d28e55776aee843cabbf1704ada55dd83321102aedc5b3087957667c785431e7541e61df94ea901f54dc83c83eb101d575e2858c34abab407485c55d38a5a02d413851bba1a646ea804d4db08b24022372c3730dc957462e28bc2ab9f17942f38b1eaa47058ca9191968dcb098437255cd8bb2179c5a755cb86d61f4aae4c36724b5571e2f3836d21a1571684390d0a48b12fc92255c38c8a547a92dd0d10d7a165492d502f8752170c81755bd88c256f2380c1592399077605a81dd0e01570623183a908fd56fe87c8831219956f625f8478a43f1a242f283ff0fd21dc4416921f066d56ee2dc83a92b0b561485a55b98b720ea42009133104d56de2ec90d0ab6b118c98546a38d4620643c055b3ab4e449a839d0730d4555fe2ba957eab6316e4ad3915aab5f0a0c7bb55a388c6140c9855475a8ea1b52864d0c92311567ea8585191ec1529ea85851928eb05647b053fd8b761a8a9b3c367211a421c90c50098bca144435c4b29880a2ca2634c5db0bba2d2262cc81f0fb24bf2500c3ff23551ea63d48a00989f194c3404c43a7fa51d261bc0c5051530a61fb9366965317948d147a9986e30a43d48c4f165231648a690d30f9a310a594c7a9189e2ca428c8c69213a20bc3738c439886319e2838780965330a43d48c4f0a0e105c5948c43097e14a43e6901d213a31a436b8453200d31962838417097e4024800903b2b1930a66148c6721a631943d48c4f203a566c6348b290f52313c88d8c59294e310aacdc5090c8a4372a53d4a7186d319e61487a9189e310c25f87cd18ce3164857c5010a51319e3d48c4f29f231a4284852897b316ec29488190d352ca66338c650b76568c5944aa186fe4e723d4caa118ce30dcacd959f18d2142c3d484bd215e31648068c2907fe55743e887cd0f4e407422786b9077e191c83c8bd8a15f1ea425e8c43186e567c63494db21a61f34aae47a9988630dcacf8c690a161ea42358c5929b61f1c41790cd06da2ca23d4cc43186e194cacf8c690a16566c3d48c59080a536c3e287c70f4e20bc35c864717b2044425b83bf089d1ea661b8aa118ce567c634850b2b36145c8069537096230a45ec83bf07fe191c22787a90d712a8661b90af1852567c6348aa1102e434c80e880b18b247162358517263142be857959f18d142be61b90af18b2145c235850b07fe171cacd865318861a8c315881f20fa1e9c25e91c5089d56b614786331009429628290a4ab571414868869910514bce32392f2ab531b8c34f559f9652319428d959f18ce16ecad1d5a32b4f207cad2c7d929bd568e2dd86a3188556862fd869aab3f3194acec6d70d052a863ea8aa0ab3731942ee8b2883eb07d411555998c9e1b52051c0790145565e08c81130ca64aeaacacfa51d7611dc7c740f1825603440785505901a13e4a8255938dbe1cac0a5559188ca143480a558f8fb21dc2379c0cf0de55296a529140a2a311948a85581a1164e4c2b654838d16520aa5bc3e3296d52062e79480a6271414989555b8c8a556a906c62f2419542632c9508a87f16c4a1f52238b8a488a406c4f906b6058c1a986152b0220329a8c3ff26a14fae2e193eaab1b0fd422a54eb8cae53aaa2dd17728b54d462ed9350a7b70e749ed558b86de272aac4c5cd1ffd561ea8185ab09f24f6a9f5c3a927d5561640f879f27d5560e3758336a05f0ffc81755818b4a1ad2a47c7d9291d43ce879914eaaff175c2f6557d80fe49eaabdc6910cb2189425d849f02724aec0895579874a15cc8c05577a1a6536a91ec11f019e48f2abad0352ae7098419b55718b7a51c2ab7c4b307d254425d9cc8727de2ecaab6c50519ad55ae27c814eaad314146835567872e0edaab2c605209d558e2ec85eca40b141490255618b561112aafc5c5177d47661f286f081e34764078555d8a1614a2aacc25d2ab1556e2f285130d8155662ec92f6aaaf1bac13855558b4a13ba3d8c53107521ec2a9dc5d90bca28828b6d16d081a54ec01355358266045a31fd5352a05082e31f820aa367503c8d9555384c2411aaa8c65d235d525e14f9496a08f411c19b5237852e48da954c59f2551553e2dd869aa5534aa422283ef08b502b62e880ac82df0ab40b7834e85770aec40e51af8aa64eb48d7554d84ba4bdaaa5c3ff237317b48dc844ea3ff207440b880721a647faa39c2612a7d4bfe28a92fea46f097491b90f3066d1ace1ad86b2a01b103c27a900ca5f30ffca39514b82da145c85392f88fe71fcc22c914a8c7b18f41ac9208aa9317648a55547a0b60c4a89ed13d22c51f6e3ed82bcaa331744a8c534f85220974102833d269e0af2aa2c0230042) (ReplayFast.packedGroup 6 0x8145354bcd8cae14e40b48bc10a762f1c5e585751be63714454d4cd2529195e16d853b0cae0c6c5e346578a720c6c1ad865685b737dc16d924b0705195e5c98a83178245043b88bcb0fb24bc216dc1691bd622a492582db0636231ca9942db8c4216c41a98deb115214ec30895ed05b20b6c0b290490cad22a602180452c29195e8fb9614870f492c1c383831bee14ec29f924b04660e1c1c18db9043e05a46f6831b178e195c1ae8d148caf14ec925853f04660e1c1c18db90a72087c68594292c190e1e1c388a9288e195c10f853b0a72342c31085b106a605a41ab8bc715de263e18d82051b45195e31085b111520d4c29d853f249608cc0b485391b660c6c1ad835715062f1c5e08bcd04b6178c13d86570e9d22a629d853f249608cc4548db9068636da454d24b0a7622a410f898f27d90e1e925853b1b6222a410f898f2c2e05941c38dccac2f14ec10f924b02d216c43108355070e371418d95eb178d36c629d853f249608cc6d856159ae20bc46db560d8f52087c59742f58c96178c1b782f4a2d301c4039832e82d345a40b4924b2c1a01c4039832f0a7214f49f783baac27583c70e560da69205a28b4c1692832583436c9168ac2338bc1f28e22a67f14e429e933eac1f38bc2b18dbca4d314e429e84f70775084616582109c2f0f8c1f28e16a29704f48a54e458a7614fc9964e1b8a7614f49f395dc9a6734cc69c84771a3926460cb8e3e915323b44c8821f115105a629f853924d205a46d7cdc9222a37fa0b4c1691b5e370e35586d89b5f389c88a8dda9b2b36546ab41699bc614ec925853f04a208bcb0685391c8a386c6d78dc30a86342c609821f16cd05960b281692141583612a8675299a0a2c6f15347a68e3762a19cd0f28662f2aa99c5b10c4254cab05c1b52099426e92585b10c4214fc29e88a7163622a41b18b2f21360d52b04c4fb0889535e29f853d00c2535ab03cda10a86373ab01c53b0a7e4ce2af2d3ed06a9560e1f79348a29345248ad5533a7da0d4aa2dc1971bb549ce29d853f267249ca0aec53f0a7a0572a2bc5d70bb6330a925d24b28b61b629a3cd5908ee373a925d24b064e378c14580c91c65492e30b861128ae4d1c36c95330d56492a0d5c6170c3e188430e8611036206ac8b8524ba4963722a99d24b1bb5533629c853b291f01b40358586a49714ec29c945704a6492c80d54578c2e184433e945728b70a0c6e486ab1bb505760ae90e4a8af185c30886d90cf9511e29c853f283550ce1028af0a68f19fc1fc9346a7ff097414883892b06458a9b9c35d0db14c8e148863104ba08148b19159057138666d585431c314c7e2d785390b4214f41f7844388860eea97ac27f16e14a6606e9372a3e70fd422d510f8c720b7c90450d7818a444a85ec3f5221d42b62dd90ac9f170db47c24349869207641bc90d702220a9485e82470cc243a40ab82ab06aa3e2ca66826b0c2619bc33884b728ae0a0c0879081832e3eaa1a4c1d90cc20a941bc90e921ae0444860908124620d243098671096d3e2e155822c869305940b481d9217a0de486b8247069209a4a2b92988f7719c424b456b8a36511a0ecc15700c2002c00790bd06f2435c12382a5022219842418695069e0d54858822d23e616b48898191015207642b584a70cde3eaa2b5c061222615742b58679006600dc7d18f931d6e1eec7c551f380c2002c05481cea2970b341975045a8fe411289dc047008611ac9ff50bf8cb211aca3a505580be016c2644c718b82439c2ba948f1059195e371915a8ae317ac32b857082cf50c40b394328fdb516ca6f4767806a4152356c24704551976284850519dd186e12d827c8697191c1b5913a82db0d2c30d91f302da19743568cf90a263312356c35b02c613fc284895512ae51ba0b6c16d0cbb345c4cb89952a0905b634484ff263e142c85f85b30ece0ff40b692f52a6611ac4948cc5125631c45f886ad229619741b08b45157e1db42e587eca3e70d2c8f99322a8eb010c02384baa64b24ac4948026a647294c98fc50b144147ce30d834b09fe47ccb038379183a13fc5b8931f179618b418d90c915e14c7e4cb816d132a4c7a8f9c61b02da13fc8f993252646142c49451f38c360de4a3a88290dc647caa3ac50b17e242e45a25185a30a02928f9c69d0d3e18ac8f9461b869631b42858c388697186c1a5837d1872141c62894752ad631aaa3ac61b06960df461c850718a21964595837f17b611ac359890111fe104ca5f8b8f063618b48648aa28adb18dc2c0856c8d67056484f434b9406186c27f89cb06f61acc516885d10b60d2c4f78a510c56058c8cb90a793b6478c4d946ada8de429c35694c68c37186ca3a95e502c6580aaf2ca210a0e28daa3aca030c3713fc30d864f28e9186e27f843908d631442838c38887305b421c861b0c465792b03cc6d14a6265c4ca9322a3ef03548fb53c5808e4f123d8c62f0f61581628384531ff5580ea5785ab26013b067e18ec108ee3f42b00c829206a57fe1b392d884ff4e34375942a84f309fc2ca82788ebb0a3c319831b0eb957ce2f195f2abfb09741b9876b8bce1daaafdc3e907a5159e3248566a97f18e434985af082a52faa63c693298e13caa64c6390d2611ac28a8659299252baafcc4610c8a182a8dec463237954e62989538abef0d947c255f581864e6aac7d38d2b1e)))) (q (q (q (ReplayFast.packedGroup 6 0x18444b9806707f20facb098b632c1607942218e11062e06dca6382f30cee38b425d86cf19e630125b1cdd52c0636f46ba80c5074a16bc2d084410a7214ec6f7927305e230345f183a917f125ceb018dbd0082050c6ba80c50a7214ec29e83d112e6443403a8def24e6092c12982f11b5238bcb098543181925ce00580a885b70fd4057845a81130fa49a540819a76014469181911a5d014602880c5016a02cc16d808126c2346c4e796031a7e349c68a8d35072a158c5b18d1f01123484069897316e60f24784934c96e7345469a8483091a34e41fa92c692e7020405a8b631a3e01449b080b31a360b6cb018d27139e34fc68a8d350ac625cc0628395008202bc310853b0c2234745b9848d1a720fd488694471a560b749398d25056a0bc45bd4089818a345469a83950112500468e8d3d091e2dce9da87fc96c702d404082db26c2273c69f80b31a36580c6938d151a6a158c4b9804125322d8a4b9c0c50a7214ec01a89730a8634925b1c081016a0b6c0598d1b2c06349c9b089cf1a7e345469a8563018a14e429d94471a4a150c5b181c7148d2d8e30b85a90b62188429c853b1a620d543d48a4703921b546d18b6292eb122c07f408181024db406283a5179a37fa040c08105b6273c05791131b9d020605980811a2a353c06282db139e355429f85392836350c2a18031015e14ec1fa8d371a822dcc6a2856312ea44349398d4905e2303269bc3f5018a02cc0408d151a9e0e5416d89cf1aaa14fc29c941b1a86150c01880af008604e403a82451a8a158c694878b296e105c22b4d2980a2013c3e5857c96e701145b9910d24e5020604080af0151345629d853d27cd273e1fb8dcc85b70b6c6948dd51bb610cc93143f3846a08fc68a41ab816a4e6491993a8818b273ca0c89cf07e603140d580c5046a42c268ac5390a7e083c6d043bba0964da20d5c2350a7214fc1078d9e818b273c062934900da01cc1458dd8818b03140ef80c51b9e273c6a9933f2c2234545cf8dad025e14e429e8d6700561bb437d83bb139e354c99f8d15018a4d5409780370c2e187c20b84371a6e06ac9e584dd1aa2010494c81c3096e147a6b3c0c51b9e273c6a9933f2c2234545cf812f063214e429e935f0776360c6b38d37082e35ce9e886ec9acf00ac01680291ace34725cfcb9f1b6e35ca6d6c9cf1aa64cfc7174d839abe05fc6c14d159b5a273a0d5c0c5139e354c99f80b51b0606ac03d80290a7214f494f86fd1a2936e629c853b0b0d35de12a90e29acf34949ad8d2a9aa7273cac18e269a5302d46944d4d825e04846bb4b9f807e00f46dd41018036042c05340c5939e36e4062810126922e7c0c3931e973f00dc9a4931f173e49d2080cdb9139e4cfc062817902024d2403880b90c2e16a40f281b5035e06dc36a8d671c5903166dc80c51aa606446a64db99b72273a6f5c2b120d534569dd83ba973f14fc29e80410102009c30f8621035e06a40734101a4d24392062c9cf018a36e44e7934907de14ec8338d151c5a14f429c93af00e201b402f9419077602844e78101006e185c30886810c2e187c310861d0c22413422181b322e2039c04d90a0888723b40f240c5818a273cac1844291db054c4764443939e06ae29c932f1c3903164e78db92b060314080c1870316110a062c3f32b060efc29d8d5f035638445cf81411baa031408096131b7a09dc5a14101806e12ac5b983f105c60bf47118d7502021c6c37d8dea973f37546f78d5f006e185c310853b0c22511c6d482dd056a2e7c457960f048a1a041f8911c8357357c05086210a7614fc3088dd52672584c0d58def288e36a416e82b5173d06ae29d8927018a00dc6d981ab209937ae29c853d0776389c20b8437279634da6e7c6170c221a02379c11f0de51c2e39e870a9b9b14e429d901a9b73560c6cb4db785fa39126d9c18f031a3812221c5af0a72168429e84429b631b2c2914dad8a724cba6d1c37302c9359e0b286170c3e14ec83384bb19e632a26a3c135245d020e02180dd010534562268e1c812f49f404b4d0b81a603fa044c041011131c629d853d2bf5307e37d9362810714fc29e8031010530660cc8dc8932303444c84bcd8b5e16840cc843d24c52e0624187fc814702c40514b0b835e07924f9c081015e029a4e7c2831b9d264609380ec91db0554850481b86d62c2a2a3c6310c5a2b9a16dc0b31a8d05a62858c7082cb05940b4836902d20d8484d89ce82cb492c58d924b11d223b40b483610b6218845ef835502ca27ca0b4d24b0a720b6c6098bcd183e206c2b9899122b6207c896854703fa05a43108611152622a49118b8128b60b725e6c9912496206c16d8539182614fc54995ef11522f346d04991a4960b6c47488ed2a66492c1c18df69037492c16d853b183214e4609881b0aea307240dd24b05b614e46098e151036307c5498e0b132236b45e6c20506ba2e024c8c5390a7e084c1ac83829037492c16d85391826382c8ad881f225a151c0fe8991249614e460981690c4218446b3881b17012dce29d853f048a08ba4c7d5ed118d000600086fc8caf49ac8ad4089806614fc29e808901ae009a1c3c29704ba411a16dc38705b6195c1ab8a6b0a722d9c0b4853f0426263c5844657870e195c5b9853916ce18a459794a514d5195e16d835d070e05a429c853f0426195c6d18bcd16ce) (ReplayFast.packedGroup 6 0xade2268f90850b172c12d806100ca0a142f483ff00ce105c22b86a900c600cc01a8dd71d663cd46e982b720464be43fb881f0be21a6c4c9484b80c621f4425888084eb16f413a95712a7e1fd2425c5bd0d5218b434d85bd0bd2425a41fc5b3088120de018899500c6266445386a92536207c3ec92fd0ae600d401b88371b0625fa41cc1851f5520de01888a700c6266494d881f0e8e50ac4414775856a3c2a354c8bf110e018c46185bb29be1fdc37193fd1161106632d837b2261018e03080650512018c7bb86d70831018e1ae80628b0f0984af9406386b6106432786d70c6a25cc031806500ce161c3ba837f2202542435448338bba47aa3bac83912e620fc41b883304fe2152354c4c92319161e20c86d70c9e18d40328063065e19fc8af800f001a0abc4b980670b0e106432786d70c6a1a3c007801100ce14ec2f591c1234a125c1e74419806225cc4bf88a700c2019c441912f0d52106410288c727de1dd48a9845d07062f7c7bd46a98062220c4b9897f114e0d741ad88c704fe242220cd12f006a3cba1fed3eb20ee536a04ac0951d1d0b7e2e28be283b310143a994da80630b7c01886a903b20ff489b84191ace21a42dc876ba71a56943b8441985be00c435485e70b7e4e2c3fa94de87fb00c419882df0d520db40308065051222544b985e703b21adc01a803707063cc47bc83fd0fea106443b954d11b110662dc854328c50ff601882df0bce40749c5876a80630b7c354836d00c2019414488950bce076435b8035006e00c46979137181a21bc1c188cb1e623de485c8543214500c601882df06da01840328289112a179c434886f271221ac1ad8f6b06f220ca018c6a90b7e0b7c12d806100ca0a2444a85e70d1200c401a803710963cbc72d8f6d1b8e22ac1028543287a0ff420c88ad0ba25822455c89500c2019414482df0d52212c1b68f6b12e6076460688b9285a23641bc8854909722540ec88ab10960d6c60648ab91562252425c2df00c201941448895006a00dc89f820510965762354c06100ca0a2444a897305be179c3448031006a00dc4bb88d311fe34bc45f887d04b6171489f82052bb239647998f2f17c61aac354841907fa111448c48d3912a25cc4bb82df11a622fc13f887c91a70b7c2f3913710fa553446e489591a6018401a80650512225479d48d3912a076447788c311a62202477c06100ca0a2416f8f8b0d6e44dc8aa838291a722540ec899305be179c3448061006200dc032825b0b7e0814142897b1f1e39946f08637119a35643fb891d0832408a466c035006e3ffc2ac85b72871225635b86d891270a4493642df912a0764451889f0bb2219416f83591116553444942df912a219444f85d90c7200cc01a82df130a2224aa6888a912b221c0ec88a312e6226c030803500ca0a2443282051e763cbc425c6ab1e6d189e9f488648aaf00d401b855683b325542dd85d903b2189c421d0972a9d189e313862b0c52356449c476b90ca42e443541d992aa16ec2ec884303b2212c446876b11dd212e4aa85d91086076442585bb212e42d2449d1371111212e4aa85bb112623d43b5c3730ed5210e2dd8035006e20b441487d90dc64ff44879127238e17b43138c0483b32554acd8843112a20dc0ec8889218a142c447484392aa566c2dd8843126636a4489484392aa42e446685bb0692212c6d48842919b16ec46688d31b5318acad94da18c8a36826d1d13711951dae130876a92ab255449f4da18a121ae24aacda1113e23746d18817203a3baca8f864512aa44dc45f8da911fe076442d4da986e6200a6d1cda111ba44dc45f903310f9368644f85e706ea191c315951310f9365e843954e9b27113493c4d838c6e15626bac97716e624626b6c82d0fb2558a6b3c88112e621da6afc3192291356601a80370b9e156a6aad01f21a1354e2b98d518bb24baa1c3c371070d1bce01d86f29a9f425498d4d498bb216ec8df48ab86b622aa6a2c4012345350e01d91828c03180486e4d418a62448a69dc5b70b8216ec7ff89769a6f16ec34f4d318b761a8a697c35922a5263e463829d131d34ae91f84929a4f19649304d218c564542351c5070d45347e1e1907a9a370d7c0cd4c0d91f625cc48248d991b225cc4714c058ae6156449c4bf98b82172443b4be38a621fac3a0916296e7173c5b94bcda27a488a5b9c6371ffd2d8e3308639053a504a4b9c63b2b111dd61ae82de8d9f1dd496c42df8c720a7416f4545808a010c3118619062d0f9e423851110a50b6e1f39566836f02f41f4937b07a104ee2e18544812b3fc42268fea810302040288095027606646c9413b80a2366a04acdb30103014402680c5074a020416d813b011231c40db8dd11b1a35b46ec848d1bb6062c6ac9347019e45d404a8ac4888711dc94241b7836e02bc88941b78276273c16d8dce8113185c30f8089096d04ee16d80810162014405780c50c4218446cb8d751aa2375471196031b7a1b3c6f7927305e206dc09d8d5f288e0b7423b8da9056a2dda0dbce231aea185c2d4861f0b6218840f281b7036a06a471684b50daa110c70846cfac0636f47118d750c2e16a430f85b10c420504b0581e51c220c5c0db81a905e638b425a86d508870d542458bd506ce059216dc2db010237540588d512c0636f402080511b2e050c6ba80af0c2e16a430f86210a76)) (q (ReplayFast.packedGroup 6 0x59e00581669307002c8e8497f801654124bdc00b22d925de005949692e7002ca374967801651fa4aac00b2a7918f6005863c928b002c976493f8016530a49cc00b287d24ce0059038925b002ca1a42a380160a8a494c00b222d247600593fa9233002c886491380164c82487c00b21c124260059040920b002c9b748ff80164c3247ec00b25a123ee005926e91eb002c90148ef801648c2474c00b22dd238e005917091bb002c8b543a180160e82342c00b0d091fee00587fa91b3002c809440d80161032409c00b102512ae00584aa804f002c0134075801601d2469c6912a6123362c785952b8a1a6a465c47108d60f5a35cc5e50c8a141c35c903d18cd231e2f5822c9187002c1fa90fa917f048c07e48b9882e5812458c501262122b634591bc91570a7c88748a78c5e577a451c48318c9227e31595b4913b18acad1489b8b8a50923f0c03f0fc118a6a0c8628912b0fdc6dc480f8a2e203a447c62f2b81223631591d281db047c076401187d60042445c237278d222628a8d26910f02cc733443986fa10e2154c5d918d1043e154810e864718e419148838c724772440c639239521f631c92dc85b318e416c48778a2a42fa307c60f0c22184c30682d290d316ac95448638d1647fa42bc631269d078e31681e2908b16fc13748418a0a40aa41ec00b07f2094c88e40ed819e03b241dc39b275d15a62b491728a9b18e42a64005823e033c247800526a520d6aea91268d6b002c2d895e48d47002c32a8639064a0d5ca65832325a64b2c9048114887f18d484843b78c6a1ad21c3c35b266905a643183870032017c42b8169108a0edc42783e787523fba0b4c38710ae211c1f3883510c2170442e816910b210fc42886a3109d10fe2078047008a006402e805f280a10fc2cf924c906b0f9c00c805f081e17449264387908e0e1c1f38845081e173ca6a93dd03023f2a1c3c50b070e21dc1f390010a4a20ec316907d097a21a21c3c84710fa21dc29c83e70a162104427862b200220d429285c9070e2d8c41e487d908e0f9c28590010a4a11aca91487790ee21bc430487787ce211c285886110ee14948004877a342011c021846b0ca612dc339887690d3011c021846b10d121de31d80170032017402f9181041a4f22437c5cd062921a632984b690cb4684339918090bf12347fd43e78a46217c1f3900090bf148c4b889310a06400242dd14d21da2022181c3030c490b7631c82dc8e0701fc059870f0e061c9492a85030299046605c904c81c304dc070928d0226046425792ba9097142c2818a44906f002c61447e187be01823c9c0291ae500163848793014a00141e246a9872a0f6c1d74669805202c43704629827e0fc426486710cd219e49e182d321d611b49e4456b8caa1a022abc30d242e0c42240c3f51ce111ee05a93a887a7176c3ec87a72a950eae2df94ac850b338413f8b5280cf09745e6406587c20eaa031c1bd27a501860169238806f049407f4035890217ec23d4031831205f40e7401189464ccc01183d2801f0974aab914e8017018c0058639006a00dc007888b00c22224008889b0ab2219444f91410b021dc444e87d90bae2332008c063001e222c0308889002218a4a528864801f003c1b2801104c2002c31c8d3b0aae456c34d85fd0c5655cc3b887d9127e24e42ee88cc801f003c031886e801f018c005800f06ca0da46d1400f80ce004401880630016003c032828511f618a48a483192bda0a7411588ff0bba4c142b9947b1095155e005881710463bac374833707160a3418c95ec850b096c00885c900160a14a4e869b0632205caf68eeb051a0cda142c067002218ac314893880cf0a141b28066850b002c31c80110b92018c47f85dd119a56a43fb4067801600442e48067050a529434d88dd10460a7437493412bd90a1601a8037001618e42ac85730bfa55cc3b891370b021f8446e90711305019e01a8037001618e42ac8573050a0042018c0630022002c31c8031006a00dc453890906ca220c033897f0ab226542b982858bba233498287f70bfa55d2033c031114e018c48483650022002c15880671abe263a033c01100c600c448488a7285223a2031d155001500ce7398ea904ee3aba008c00b0c7200cc01a914300c6241403088e300ca003c11588a3006226642c3898928f61604008899280c344dc005401180c201941448063001644dc4bd801100c60184019803700ce251422d8f891d663e8423b86731f31004603188e300ca003c11588a300622664a3d89890aea087c7a6400b80c6003c008806500ce1aa441b828510d215cc00588a3132624742ab897b110215d413f8989120a53aca3d83cf045615ac42f400b850a002c48c888d0b76216c354400b90d215cc354855717f2002c43e886510b7569c94d400b8d5218b4005889f111e176c9f4400b8d0e21a42b9855717f21aa400585dd001b18b49f4400b84b621a42b98557106e002c354800d001e004499289770bd22f8c202896729f2216a434c2850d5221a443b887d227e35d243bc869050a1aa4031886b123a220489f8b7312f521ae62c929a90d31aa403188a3113e223c31685db260a219242ac59f0da1212e47e857511f50a16142888f12521774031892d0b8e1aa484b929a8c4f105c22bc4571f410a16142889f0bb61aa403188a30c5a189a142c2851095) (ReplayFast.packedGroup 6 0x14142848ad0953f2b8c2808ada951b153c9744a7b808601141864a6580360aba522c045049201d2519ccf52b6d28460f98212935f17742ed85d7168521ee317863317810a165d78acf050a312243cc879148a140451d48798a12141451948758ca21604ac048358a16142450d457f99e615fa011c023004a0aba351c50b0a0a28722bfcca9196d0e462a183e30afd053e5648db715d2053c1b086a315ba2ec45588391153e118c282877d0f8e133c2c995ab15ce200e2e884fb087d1a8e1c88a9f1b6e2ba43518ab110062b9c9628da890070e446dc46a387222a7c43d86a312fe2b9a351c391153e36dc57490b50c56205c80e8dad151a20d45324391935e36dc57483911592053c1b086a314f64fbc5588bb115ba55ac56986b915791a8e4d78db715d20e440a783611ba22b4cab58add1b7a20a481a880314c90e461c88ae68a8f4994133d05b1b45053e0a78ae704ce0e4454f4267829e2b9c6db8ae904ce21ec3518a7b0a8e1a746d98816872336dc57483671bae36dc5748ded0a162af20a7c39106ba29ec1ad8a9f052236dc5748367029e2b742828ded2b9220a481a8ac9066e118c2cd84ce829f36dc574839106b62a7c1b3835d14f6374456984f9029e26ba1c8c39115621d7e31a80ac87232b2420b8db715d22b942ec85bd07222b7428290bb104d0e466db8ae910f625fc27c8a9f06ce114c7f0434b8542083a17bc8ad0f85099e5728db715d22a34323836b211e20c43748829206a20ac3af85d906962a7c1c88a7b1ba2284418d82f720fe0e34133812124f6165c564439195922a7c1c88ae71b6e2ba4323836b1b6e2ba42ec93ef06ba2ac48528add09f23ef21c8cdb715d2191c2ec936715910d2e6db8ae9151a191c1b5908f10521b8c1a5839115ce4ff456443919b6e2ba42ec887b159225fc9f78add214a2ac21a5cdb715d22a341b58a7b06360d2c1418f5a86972a3453d8def0cee19d46db8ae906d6191c847882b0ebe0bdc18d834b10621ba443a887914ca0a0c10f821907223df47c181df02420f949a24def9b6e2ba453282831f1536e654f887b12fd36de6db86d715ce2b946dc8ad3157a34c45644db99b72146c4d74db79b6e29923aec4630eb937b68668abc9b532b4c6d48dd790521b8c90c8ac89ba3191428486bd105240d49c68a649b9b0a4419b4dbd8a0a357cae58367151a26bc1a48a9e9b77104c4c94db995ca1a0c36b8ae72422299456495a7243136de572830f05063e84573919b08a536ce80e8dad935e0d245698da9a13a2af2034c069065d368e14e832505b9360e0bf88829aeb07f418c82d89ae716f42fa47dd88020ea43ee920c9acf0ea4895920c96f717645abd38b09712b5631982912bf1293e03891de947f093c12a82dc946b172c2f84a2b9b2e566a50fc2911a8128461b3908d206e463a1dcc39b0771276666482d9054208aa4e4c0b126c525de2de946a927f194c4bb488d81a6053230dc04503de24b2100c5390c6e18920ffc6450c8607fc1a482012a2e33da13cc77d0a0a46d2100c6430c8a07fc1a4837916f60a9432085f715aa462440f8817104641bc80e86e904022d5c2f390cb21a2076c13c95428403055c0ffc6431422293c44689c90bce191451a885916f6191c2ff85f70d1224fc4d889d90b92462412d90cb25be207c40b87eb016a01f43a3906f203a09bc842861b21a208040ff822508961cec9ae4a118c8622343228a3510b20a94320863506b623d2446c64316f6058c51f8a2b111a293c1ad8a10911b190c51581470bee2234414869d102e434c4058a1e942318d40568a1117631df4282951c96f719143218b7b06920db45ab4b7b8c860db44e449d996f62ec44ec4d5f8a0a1df435e90d10f8e48b25d8c3491761332614e82d8998704fc9d54975894206cca1b46c181a625d22cbc6470efa1f1c282868908c6133c2c985970d8256b4414477d8a0a20bc3be90d0997b19442c086370cf91df6282882f2b6e17943be497b87d24fca3bec5e7168912c612e85d92a5a513216dc2db270e539c25844cd8bfa553a153c4ff0a060a9c26685eb238253d44e086d71446197e1878a20899b13fc15385031686287c5508cbf061e1b5c66042a7854e14142818cc28553090ca4f42a79a76140c2828cc90c6a141428184ff19e628946af8cc7055233243478349187a0d9408889310cbe0594266874f0efa1fdc83a838f0716085c0ed831903a217c418980e302aa16e42de82a7197a25ec63a4d5f814214142818cf3144a33241a48c3d06ca098466393e50e9e133681a82a906ca098428185051006181c5d294870a06141434584cd20464fbc2de8c74999333241878cc6812f4e8c03c8096810f021c04f4d59871e44d44014d3b8a0614145a44d2fa7fe4c8a693c8870e160882187c5bb2b4e1a7a13cc0a1071609e418c82170626071c1874c698cca219a632c5cf0d2a16d41359481004d3166327867e98530934197486d86ca51f2433c0db28b11f6e016802b10ce21d4436863105221f6c606c02d005e18c42a44c05857a45641394bf98cea46025f1c0d302952f36178923e87a308c41198073004a0f42476c64907861784286840508ca1e94227400b801623b25b9c00b2179266600593ec82bb002c0ae4995801653224c9c00b297d078600581e0931f002c9e24989801641124c2c00b2885))) (q (q (ReplayFast.packedGroup 6 0x40ec8f981ad001a566433b86650dae3a54145820f045e395422383f1099204e42ab81d3022908be6e8818f088d083eacc85ab0b3e40ec8f9843d1ba252220d6d03b1d2a0a2c8f98f6f001a19cc33b86650cda1b5c0d6820f0d9213f481d8e95051647cc82a8199045e0d7c15882a305ba531c30f84711c3a51e49cf87e9015653aca7a90491d3908be81d81ad0332003433986650cda1b5c10784fd1d2a0a2c8f9922706fa0d1c8f38f2d015611c41f594790fd1083e0d6903b1d2a0a2c33b91f31ede064473941ada0763a5414591f31f35037e1af8eac801b003481d81ad1d2a0a2c33b91f30d9639ca04dc1632a0d003636b866d0cee19cc81d91f30d861b2c348800d01be04fc66184c9234e274463480db0136045c93287892426064c0cb843a81374b2c81d91f31986274409f84c907660f6474a898f082e0a2c04d81950316065c27b8e89041e0b641178db31c5e3c4476b8e430f263be2107c0db0592083c312802508e9026e9658cc320763a5414591f30876026c0c38193015208c40e78f45045527465da81951b71037e00686cb0d8619cc33b866d0dae037c81d8e9523e60a2c739434ba6b2066a06fd03b1d2a47cc25e8dd1159253b40d991a7076653e41a5819101bd26862088090869710ec0c680df85ae155c11882151e9a0d2a006d03b1d2a0a2c8f9800d01be065c7b740dfa0763a5482a800d027e13248d386d70cda19dc8f986cb0d22037c28c815d286e31a49658115845608c417540dfa0763a5400680df05161b5c33b86cb1d51037e8f9818b03123f2a006c6cb0ce619dc33686d71f12415474a903b1f1613f428c800d02724e0408a801b01be50646f7809f0d6a346a006cf8b0dae13f428c86cb0d8619cc33b8f8920763a5414591f31d6200341af92cb16fe08ae4f889e313ce34c44f2400da4163b54155822b1e5a0bac4d789d113e200344d04f8b8d9619dc36b8f8920763a5414594889f1340ec74a828b23e653b428c84fd1f353e1e824822f05b90ade15b8e7e976b16842d7843c96f316842d7844485af0b5c82c4affa32a56621a5d47b061a0bac5da8b792b622bfa16bc34b05ad3d2e13b8f4a9ecf114c7b74f6181aa54d2799cedf1d6e3d8c5e68f4a835b050c0d64f2da34e53aca3d83cf004a08aa754c4fd2911231e0f788c6948f3ccc796823f1ecd15de2bb8579148d3a8e09c8114868f0d1c31085a9298e0d0cacc43478d22189419f83471ec256623f4cea91f3a3acc73f8e5f1f221fa476e49ed93da15d44f541158d2204548f3865b25751b163628ea287d70fac1ea4e1d827238727c1cf8107123c72797c5d928ad2c0e58194ea9d5b3cbc7ac82b51d593b561bd923a9ce353ac76a8b03893a395257fcb0315fe2be44768afc96ff39c476e4af595ea2dfa7b6d3bd1db12bd61878af49ebf0c6c1b48f5a9ea73cf47e785431f813ac678b8eb11f6139ce7398f169ea30c140fb82329e9b3ec475e82b51e791dd675087751e1d3cd67598f5f056a3cd2777c5bb21324a6a5dacba3178a2eec4768bb49cf300fc01e80391cf1393e015802f0052393a758c3891f753a8e7588e9702463a8a771c235046236ca76bc121025a3b5a725c02b005a00a47254ed5a8f6414c0fb8301055d0bae1758fb31dde0bc47a942eb9e9a3b8c1758ed49e9b0bb41798f509da3169caed453d8a7a451a717c03b1da11b160938e2e867f1a44362833f0c493d0e93b814a9e733ce47c683db1f293ce61f183df1f0d3cce7858eda9e632844109853f0c493c2e11a932b1b653b6e11e82411e713b4e1ef8b809da300fc01e8ed29d9f1cc41044eb9808a091403a4b0b817204d45854eb18252049c08f8ece9d57034438189909d3b3a747594ea99f3e0f8c7c44e9d9ebe3b745e68f489d333e7c1208f5e9d1f3a0c93c8e649d133c5c05a8e5e9caf39d493c8e569c5b38b473a80b11cad39167228eaa9ce73d7c1c48f7a9ce33d7c1768f7a9cb33d9c1c48f829c9b3b5c1c48eda9c8b0e247574e2f825a048474c47e1a4ae39fa079c0f30fc21c52716c0b50166391a2faceb91c9a39cc6c98eb08be73aaca248eae8b1317d42c485f29c473da478f83891f0937de0938df69c3b1a4496086c52575385609b82fd022d37de095811f1da137ce090812f1d3937be29f85a10c42480416e4deda76e045208dc4ad0235375e31b8552970300ec01586e10e322e042644dd182864eaa6dec6910d1e1b6269dcd3b16c136e62d085af088136de31c82c90c4936ce6d98f4304763d9a6d9c23904823d320a8c1ef02a11aa68fd86a89b5b118c13c4ae9804a47b2181c49b060500162268004836b06d492047e9889a2ba2375c23d1e75181634682610bba1d84a6f45fb84ba450437588448bf3172412d8687080a17a42fc87e90f8a207c80a85fb231117e630285f9261536a62dd92e09ab30fbc22e4cf581663a22679c465232256422f6c5bd0fb21e7c20d95790bd920de0a080c7106d32de31c952a99531724afe4b738d1610042f887f70f8255948114b4380822dca574c0b100092b9e0f8820c95cb153c82d4adda5764c3a569c48d019e4eca564c1430991156e34391e889270d946ac438da2120e34090812f0925008629c855b296600840f9925e957b12fcacd850919e920161e188050f6641ea532c01d14c908be0fb822e956316843574a9f953e) (ReplayFast.packedGroup 6 0x39947708f0301a64d3438d86fb277211ea089c005032206a43368677000a131c262819916f6044c157810d0936044425188d329d63d44739804306fa071c06582c500e90b46069934c82272dec34881a90cda19dc2638653055e044c73942af835200140cc81970cee131c26282af0d8a3a2474c83d0855f2dec00286ab0cee19b40d481971ce6120c24c833f06be0ac476e923d1d6508be24c8047070207e6a298954835300140c88b7b03f200140cb84c50cda19dc329848308a6116c9538431085602bc1178b03055e0ac443e905f1f0e17cc0d48446855f2c0c3368553000a1a440c281970cee1aac26384c505a20d7c10a82ab045a1064acb86c50be6199472c8e4d0aee2e02117c005032e114c215866d0862154c2118b7b0d2207e433b865306061b242da822f06820014355835e83f300140c281970cda19dc2628b7b0a361a44956845308b6054c20b8431084610ac02c80af03a20f340eb810d0936128c1be86c90746234ca7585b51ea23b8c0fc8e79004e0abc03b82b11c9e37442fa8f39024e1bc483486fd0e2a02644c88e5296f7370c0024ab1818a0e9477b8b7908a5268603d927a9097054c77b89a108a50c0e32c86910272044e95d830302251a8e42586a314491b0609786c093c316fca3149958b7a2dea334c0390cd1264e11b927e9313196c76a48c7824e37ca35ac6210d6920fe43b89948f27090c46344398a3210e22f7c63b0bdd03c601580f0858f02d43c941f788a63bdc70e4005907e3eac7cd8453000a064c20b80050cda194c7178e1d0db21a4463482c70c4a125c24c81531b25023e2358653286244ec275899309da023c2d78693098a19cc33686d901c607dc4c48e7127b655ea002c0051f35258e97d9596870b0da41b289e0800b3eac2628ef71bb6114c00284c725ae067433686530906105c1c281f70936054c4b14385882e0e1436c80050cda120c0a9835f10fa258a1c2c4c7000a4b5c1ad86d7070a522243ec691098e565c24d887c800b001441fc6771f5500160028f9a87a33b747598f911da63e7a002c83f000a3e6a08ac611156100162298fab07a2001471786530cda06240a986d90d2253bc02180d520d6126c46e81149c5f1a3c329822b1c3b50645bc4dbd8a36436a65bc65929c5284608f8b8087a30f445088f9a948f470c9d684ba94230fd421dc0c708b50f46002819c879b073c25081d4800b00147d543019f5a3cac74741a9a47a3932002c00503520704a444153817a47ca002c17702fa194c33681811c3a19cc065843b098e1314a448dbd037a07143f081530932470c00242d19e16291a0a9c1bd06860714a3a84bb05a2002c03a862502a60f341e8837f06020a7436c8257230228421e8c023196e0f4412b443b8302131c33984c51c3a52246de81bd038a032c21d82d10932105c0e28d9285a351d425d8075072e054a0fbc695240d054e02e815302aa002c013862503ee07cc12b42c584ae0b141684e1d890638749cb845307ea3bdc20b89629c3b114c20b83f51dee120c70e81bd12c7398c76f8e811d6e4f2c4b187fc9c3b105c8948d929a7734ec2858505167d374673a8f1d1e2a113472b4d939cc63e9c7408d931f2500167408eb71dbe3e9c7c98f390009223603f888c9b730db41b38b1c9b673e0c7b24d219ada423a68dd2c90be130662dc85bf029d2f3605e917e95cf2b9c7fa4bb58866114a5bfcd211245210e2dd884295eb10ac0d24ae7889a3a424e8c44d1cfd263e89c924e8aa32b9c2a885b490cf0514264483f87ea3bda0b9c4e502e51fa6035832e8f130e6c23a400da07647cc006477588f6391a332c775088d155e18d87131321109e2138fae888f3b347878f0d179a3a82006c00d20763a5495844358c22188430f88e2884f3d3c2b18f96884b167cab043eb84723d3a133c31b282908c612691b0845718d41ae886683e33a047a58f7e835b3de41c48f5c822b0b1c312400d9d2a40ec00691f305163dbc0cb8f9a81bf0a2c7cd400da07600348f98e9505163dbc81d8e95051647cc0c28f9a801b40ec74a828b0cda47cc0d681150456003470e9419183236e2006c22b20763a5414591f3001a06647b7400d8cee003433986650cda1b5c0d681150d92037c81d82310156003433986770cca19b436b81ad022a1b2406f822b046240ec74a828b23e607c4a4d826685af3bfc7598e7f1d563e72164c5a7107d099e0cd822f06be489c79683eb0fd108be1ab83811b460a74aa341f183363a543488425235a08bca75834106be0e040f8829d003a4462118d03b23e63a5414594f5050e3cb4118819b06be0ac474e422fa83210d2115c115035a19b481d91f304563874a0c8bb48457003433986770cca19b436b81ad022a1b2406f903b23e608bc9ac94ef0592526c768819f20763a54145822b0562465c7998267070108ae81d8e9505160d7c913822b1e5a08c4799831b1ec50b263489419084e02140cf834106be07c6136838103e2368a117c00d0ce619dc332866d0dae06b408a86c901be0672107c0a903a1074e21d801f0822475a06fd03b1d2a0a2c6e88ac929da06c4a4d91a729ea0a1c11881d303220b5c10a80df1e8a2bd20e9c28b23e610ec0c68f72822b06b481d8e9505161b5c33686650cee47cc00695991caa16a4107822f022a4d640ea8ea30aae08ac0cc8f6c822b)) (q (ReplayFast.packedGroup 6 0xabc51685ff011e16a48be86770ce60d7c26293490b5e16840cb8301254e37ba157c4c5011e4d242d4861f0ca600142bb851b28ea56646ed800b03320f3415743f9a1f24f7a1a3c0d11e850c0e6228b4f19ba50a45fd410f86ce00144128bb907f22b7a047c283011e0d6c08742658aa61264511410f811e043c002828704ca0c0c33b8a2d19ae146c1be8349169e328c5fd850306d236cc0c88fe88607044c51642878ca611ac28a86d30cda0d1a132c08f021e194c00284bd060619dc117851b06fa0a1c1a48e550baa125c6d981db04ca341c8e4921884cb43d41328cc4892f125c6838b5d180e340c90c8369103e41bc7458ade892f140c6628b4517e232fc90c8369103e41bc7458abe8607023c0878005022608be0f18a511482288490d915683c729042818a2082270df4a84408f8226043c04786d7000a561c65186d719ae140c516851b1f59044e087808f0dae561c087808f0d2218d4002811303c6125c1468a03148208bc1b289ca845f28844e594db220655ca0f1c6d7148212ec51041138dae194c28d8dbd15425424089859f0baa0d840f1822f16ba301c2c38d02845f0d74181822f052e0a445be43038ae60c0c25dc5031f590c0e5a28bf11742451465f422f88c640c48b28319244208bca6d8b4517e20bd465f422f8d1a1f0c3e490f90c0e55cc4038b690c962c5a0f1cc5b18721ea45958bdb29b61f1483789d6811f00140f1808f0faa28b2047c10f0ca611ac28a81a90b56540c980866d011e504c1818185045e12ea3eac1e312aa486440b80050faa29024aac00514a11f5686994db1441078e087800512aa33a46228b4f06ca078c5d58a0915962fec87987d492ab043c4aa835f1547056441f4955821e00144aa49d79d162a8a4aac9551412275a575cc5b16ba453c60349d793ae331461c8abf17e218aca524a0986fe108a4ebc51b13ae18ac90c881f102e208c83790d30dd2536c62d8adf16ba52941b285e9249e0e3c60389ed8142076c0eb49d798d62dbc683836529b6140c3e48f8121f20dfc8a78c1a92ab255490c881721a63bac4eb94db18722d149c68ba093af316c5dc938d16b925566358b6f1a0e33145e488dda71a440ca6d487da58a28c45178a1913a6282c285887c91a70d9c1b689bc919b190c85248a78d12190c8cf90e68d8b0d94ab9442382224b2a19fd1bb0f99043e00284bd021e0cfc198835b06ae1b642fa816d08461b1419c8ce918f62eac43ec62d20f91b1628b8fac8847345c6758c9d0c5641f219fc10f000a0cfc36c93730d561b14ab58a5314060d9c50989db1366108c510433f821e0cfa432c3672bfe212e81b8d5e8be728b419cca5114262884315850b20f9043e32980050be619b436c93730d560d6c362956b021e4b0ca0984ff028e0a345298a0306ce2bac19c90f9106243345a246c5800a1b14420cceb2ada31145658bab06ce57fc87c8831219a328a362c0050d8a00144128c5b15be2ee41b383f9abfe43e44188cb307f24332412c505104a57241b394db1abe2afcb008ba0904b30e4a6d87c70d321df2362cc6d1a122bc45e584630d8a1dbca6246c58c6612f43d6847916e20e9413f88651a1d17ce002919b0be60d5c96285f58d8a29445168a53148217d41b689ca8d8b0d24362882519d6335c5658bab17f61724316864706d64812412c349104a0d2490c881721a6407442083f92b96301a420c62b08c62104a6d864717e120963158af11796307418d90c916e11b1668b8ce91a0e2f2460d866586d6165a2f9d19b000a17cc8e2810f258613fc0a38a5114a640b450145ff94a229045298a0306ce17d22f9d19b000a15de2f985768beb141433245f38be633ac651956d188a335c20291b32b92133a2f9c5ff0d8a17cc1b38c5a8be717cc1b384630bea30e2362c5ff0c561b1462d8cb307f248642f288cd10491b162f986648bff17fc684469986ce0db459546658d3220a46af45ff8be6118c66385f5a61248622f9c5050a06331a1fcc3f91a1115de68b8ce918d6341cab484632b9240546624553a3aa28244538a0e893328541fe8a4a8847142c211444783fa4a3a211c5e50b96097496c921f21f217fc8bc44118b92227a1fcc50b19650f469e5927d01450b5e20880a8835311aca36410f88d6103ca3640cb8b76425c69b40058506001406585a10c3e16bca0c81a90d561b6408783010a2a51b2087c005030a0014065861f0c42065c08780e781ce0b5a087c153019600140d484c5255a16a435586d90c2e128436a83cd0086065c33b94190ce62374087838106ae377c30f861d0c2214e430b8f310a7627b4b038dc50636275a1e6c043021a071c46e4301abba13f216bc3f50b62116c42594d6855f185c30f86210c22531c27e86170b5e187c2d08e1b097506a66f180cb800a064406541138a364702065c005033200140c281130ce63c7c1578301035200140cb84a10086044c33c84c707f2114c0658075049e0b5a180c2af0352128c25081130ce60c021a0c39507b60f2216bcf3505ad0c0620b8300855f044c0a982ae867f114c7d042c58a064c1a0d4c1130ce63c7c0898673058a00140cc818503510b1608982af8ce63e82089c00503220b1422984c5000a0b149568113082e0abc25184a102a60c02162c1131f410abe002818502263c7c0898005098a3e8495681a98906) (ReplayFast.packedGroup 6 0x10fc08a800b0422022403181651c25084643c85211c7901461088051068619d41af80c5005e14ec29f82b1065a0c9499689051b3e02246b58c711aba1bb438880c51c6e358c8fc8d78879b44546e440f39ae2445400081851b91000600080f30c2e1844550819c81e7376c000c0011ae22ed40cd4001800213ec29d85391ae2185c30886ab050e19ea000cd710002066c21984531ae100066b886170c222ac40cc8d7104ae031430f8d610cea26642298417239a03cc6cc8d7b1b2a367469183e127520fcc00040f3882e19d406283a501e638ec70b83f30356149c6c28d39058e34545cf41ab818a359471c8d87035634f2079c4170cea16c4310853b0a7e0f341aa835f05620c94165932d1b3e34545cf8d5d01e60b1c6be40f3818a0e946928d331a3a34d40798d3e9ac314e430b86110cf614ec6b08d70835711dc0d543cd8d96147429183cd011135c67138d711c664d5c26e8dff1b1f03141d285af0b4239326b8ce331bfe4d5c06283a50b5e16c431085a10d561b6418086cb0a3238441aa8d709b1b03141d285a10a7e09349004d7186be0c941c2499980a236321a1c3431331064e0c98e049ad307444284d619b1e46626aece1f01891bce04080c5074a382c6ae8da71ae23b0411f86f29a9b35346b4499986ae266402e805b065d0d0e30b862113320d0c87442579ac24daa0b2c165018a14e41b382569b2b03141d28d949c9b1aac1804e49886657d26b4cd99024a35a26b5c03d007635aa22ec05f00b211726dccdb916720d946174e478cc217d4254905e895f12bc7b044bb93de562c50143eb87d63da2188c4bb0621390e1f492ac9c8352c43574e1f87b60f8470f4e2f800a003270dc661062518360e58e2284fb179c13e44b5896a183431188f49bc73f246f18fcc96071a54a8048c7918e2c0a306c60d0c2612d20b5d2cd02d537de0888107065d2a869298aa121052c0e6fb8b03024a3a5a6a1ce1b1ffa0f8c7f64441819e350a16bd06705ae1104036839c9c3b00ac0168ea69be719846f942d785ae110270dc3e107ca3fca70cc5811bad37ce0889251211137c601e80391ced37be323900890370d9c40d4de38a4e3c8a6efcfd3091a3bb2034c06b00d137760958e9a89130da46034485890a12223d1cc670f46202268fd0e70ed90fe63248d1e85ef0bdc8ab437386e60fe4ab9486388ca140443145838d12179c12d9024876718dc2c183b29ba3121c2478ee89a0b2d84682821f181537161b6941120da42126dfc21728c12c4e1b6836b162536f61b48f809b671724a5640218c6e0082533c25d04c2299a6c9d03f17d12ae64ca8ab8872319141b383912ab531a62888c689adb19442c091ae87230e4441448a78a66229a681c36715a931a62028c6899bb09841b99270999f09841b293e4997f04dc95e481b86da206a634d5c92bc62dc25edcfc71f8a122c77246079dd60d94303947297031fe4a3145678c9a087c1b490f70acd24e618d941692270e946eb44bba8aa0c5a1bcc379127212ec2a2891287a716f41e9439188c20e425becf7908ee3aba2adc62d0ab52dee328863725c50e46319839096f3193414b880696e30d9c99d90d096d3075417081d089eb13d48544b03918e37dc75249bb9a6e48645164385870a26f41b189ba812309ac048417391fe13c2072c0e502e51fa68b48a4f0fd21172574c24d04192ac69fc91151543094c340402195d2008250fc5450d09275e1f7945c92ab031c82648e38caa17d2186c30d0caa4c5452286150d0121f678c8f7c908303449ea94988183030400e9408904b199c337813727410366a4680d9264d0bb617688be8fab01fc03d8e488da73a1493c8e688d6b3e9c7d185271e3517ce2f98fe88cdb103c22945ff9ada56da2fac63925b517ce7f285271e5116a660184bf17f9091e1f783e9074507d612381f48aef0c94909905b202d154e298862f207d12ee31a92fa892f125c8614499958a26546674497a47e49121c8c29129f90ce63468a1e863b17643f942af82b213c2143d48f2735099614e832524261954aa3425793f227fc1d489f484673f4479285271fa908be0ac84ee83ef402c8c941a9a1564c4a0aec4bf1ff5043e3e3877c81cf0fd49f9408f898a194c047861f2692039c0ae9475021e21dc28b84f903510576073808f021e045627c815c821f023c262934903ee039c08a86d702ca00141ae867306b6210430f86530a7218743088f311c7e38640878c6083ef039c355808f0506378a0d4d0e502ba060402c816916f21152073c0e7011e16bc00284bd03520994143816506ae4b1419c887c8353039c04785a90c3e187429c8611098e194c262800506ae3cc42fa94fb03523904339867703ee36c435a822f128107de2d494fb018a00bc30f853b0a7e51d498e89ef050608cc771825700ea02bc6d58dbf1c7e37c401e831d072106a6073808f0b52001426283570c3e194c30e86110bea53ec9a485af0b6218842d08197030a06641808355050606a436581e31bb906a686d91f302a6128402c88e281cf023c2d780e7098a001425e81f70a2a06a2132c517035107de0b285af0352145c0fb84f70be507de558816902b9039e14184c5011e4d242d785390b4200141578a2d092e13fc25080e703ee57741328a4081cf16bc30f86210b42065c0c280e70601125e0478ddb000a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x354a1b82ff05f2183c24d83728ad718e431e88f506c215aa30bc92f11a224944798b7f1241025604a8ec708ee3fea305c08f189d17be88384ec8bc7034c17980fc87770bcc1dd93948acb178c10f85648b2f09144cc451d8b924624a0f826e898b010c8b04231a75a291c26284b28403080431b855929560b04118450f86ca263c36244d78ca614fa16ec19705b90cd619a84d689e316fc3a387d90bdd0f4699a814e85033ddc14090831d1a0f44737436b88d636ec84f432386460a5426685090d6e0a0c28e84531f390a5640684f90b4e10fa149c2950526564a191c597137e1aec1b584cd18f60c8c1588645191a2acc287825d0d7a20ac41487ad0f6a40d48a089148647133463d84610d760d741b5868f09f20c5443785a519262acc298862f207e2f9419184f109fe13bc0ac8a1289e32acc26684610c8a324c317860b051a14c481f8be50d7a20a481a87f1028e13c427786190aee185a4dfc36b099a1914847882d0fb226fc4bf8aaa937f2af426646bb8d7613341b58b970c8a423c41687d914e225fe2ec9514922b11f42fe83368d770dac2668ad50c8a224c5994597899a2c743228509290a20b43ec8a95185616fca6f456b828e36b21b5c6b706d60db46dc835b137e435458644cd941a1aec6458597166a0db42668c8906ba321c2b58c232bd60a7c9f185ad04d22f8455695f10c8e16fc0b98d21043e15cca2f8c84899b1a5c59a84cd06da57ac14f835704b22ab42e489d915a5165e2cb8c8b0d772b7459a45978b2e13342cb8c89172a2ab48198817203a1aec5f090b916691aee5068aad2066205c80e881f20de1d1ca228b3504b216b41b6951f0bce50ac0ff827b1b7e320a2cbcb95141a165c61186bb191615ae2b58ab08b2f24544bf951719022f8459a86bb06d2322c2cb8c7695bb1aec6448b0315ba2e52581cc870bba18b44214add8d2e1334a6e8a0c8d771b5c56e456b8662133459a8c870c6a15ac64586d7001a485462c8b95063250522b5c56b0b7e2ab22b5c3650bba098435d84b8899b2cd464484cd190656c464344cd99122c0c6118b35099a15ac18c8325282a2e52266c573190e4bf43fb90350dc61334362456b8c6e15ac5888c8b19522ab2588c00d190d2c0e6118b3504c22f8487787710fb2321c2ee85bb0be12b7622992a095632f845588aac95a7486463b4ab1aab2321a4ecc8230dd2207c3a3826f1aea0e2a23ec50108ca430c25f923f08f922c62dd88b090372f7c40d4999a2ee276215dc2910c5a0aec94d47eb8bb61faa2f7c84503fa17ba40dc81b13312a861b6899c94930d8c2c546178caa18e430b8264947f470c10049d796722e6c64a942b1569273e1b5836d1621266658d8363165d258e7f38fdb08ee3b1248cc9af019524165a595c31995238e1878b4a916752540c2922691530c3c59948819102209a44ac5812aa122063e3882f2b6d020e102808290831a3c2e68020904b16f42e58af08f772f6c6e88dde8003000472346f380022c0a33fc001197d0c2600083088cfb00044124625800236da310c00111c517d600085f48c3f000499340d98002036230ec00112c5185e00093a08aa300042a8422b800208aa308c0011bd916d60008adc810f000404345b180023192070c00101c116be0008b628b4300043dd453f8002504a29dc0012b2d14e60008c42894f0004923445d80022202071c00101c5111e00093b68583000416042d380020b4a21ac001244910a600092fa8843000421440db8002036a1f9c001094d0f3600085b486e700043124343872a0f22143c573088d095e1b58a58849f007c0128413102507e60fc94c684230c3c59f41ab80020a7c993888283270fb4883418d8bce33720bec5e706e505ce2f38dc482cb05cc86c41538192356204bc0b1012d02262ee8088822b10844eb40f38b7a2dca078c50d19e503161ee8ad281130d9483a40838c5e359a040c0c907ea2462031c07b1081000600082831b91000600080c5074a16bc2d08063031a0644222845280c700040c88e2680030a0c0008dc8801740ec76440018506376c0cb8199030a0004005808f07ea054c031400b801603141d286170b5e187c2d08611010219f43558185011203141d285af0b42020400086170c22002c33e8083011e0034aee80c50a72363c28c8a2d14260ea4524408989e60c02041c0810c2e18440058dc30cf9020600086731c65018e30b861d0992415409c84348017000400583f500a3023c433400b800219dc719400180c6002c0008dcf030a389c44a83f72539002e0008dcf00a2273c0058dda80a3389c005c0511b92065c00580639b92014600088a91b9d002e0008dcf0c22185c33f80c50c421aac0058895139e392411a824f147e26640288d991aae35ec6ca8d8b07c222cc07840519b9e14ec29c8287082e22544e78621147e184430b867f00a206ac2d8862106be53fc36c40518a4e3762005c0011b9e22a46ea40018002002c0be8dae8017002c02881a1001635c4000935b027a0b3483580f9011203346388b9f1ac219d46ae8d4d010238dc6d58e3f1af23884030871f2709014600581930001002e0008d71032e0f32000c0f31b36358407980011ae2095c00581a51ac219d46c68d71000203cc6b082570016020c0448c711aba19d4379400b818a0e942d785a10302111402886d708ba) (ReplayFast.packedGroup 6 0x4e6c1f783631f5e3e3c221806104763aec79d81eb1e9d0046008813d800e4d647414011802203ec7d292a51e3e001c7418e230a4e07347d64011a54a3c7c732871b01f63e940528ee1000e3a0c00885271f5a070c0e68f031f0a3ddc0dd807b05c60d8c8a5813c81f703ec7d0413d97c604f439440fba54a001c7418011168604fc0a28f691c463aec0528ee1000e3a0c9528f1f038207347818fad1f5603ec4bd84170866399423d813d0df903ee0038e83017a029477080111f2e123c91e82b1056a3cec9bb820c814b001c74192a51e3e07247d681c70022388c29381371f4a2d0c7d0405183323eaa003c051090e001c03f92a51e3e3aec06880a51dc203ec38787030e4a3eb40a581cb2bed03ee0528ee11d7603449528f1f024e001ca4c82b101f6072c7d68f770a4e3e847d283950272023c26440fba54a00447c28e2304ee04dc7a782fd065d029675d80d1254a3c7c093800700fe02cc09e87070e5202940a5814d01f61c6c388939911ba526207dc00704c217a40a380a1254a03ec0e7836101a23c7c093802b00fe02cc01c82d103760a5c13389910e2a074483a93430e9d07462418219043641a436f83d907820e4c1e78f96827b4a9478f8ebb024e1c4c38e939929320b440dd84bf05620c6c24182e31f4a3da40a291690991001e0a392a51e3e02846f28de1110e1c1c38287130e3a1c9c003821703ce3b840e7812105a206ec1b0864d027a3aec9cc94990eba223209ec13d1ed24a9478f88870e0a001c7bb81eb0dd63cec0f38ee10e0e1c740dd82e905a219340a380a1039e0d840e884ff01a60484393807f016600e4446814b063611940f441eb85aa4e4a0f4c4830e6600b410386f1066e13043b78fa50f6a330c24883db1f1d04f69528f1f110e1c1c38e81e71dc206ec171813d059a3dda0f3c487000e4a9478f88870e0e1c4c75d812729320ac40f38e23026e4e9a0f3d2a51e3e221c75d81270e0e1c4ca4c82b1000e004418382e11ed24e0c79d9065197a41220dec2f10375001e9528f1f00fe221c0038f4f037a3cec383873b046e079c111864b090e07a209ec13d00220cba0f4c7050e4e1c1c38992a51e3e37946f08ebb024e03449cc94992706052c0a684632b5a0d8ca3b41bda54a3c7c44387050e4e1c1c389807f03fa06f475d812701a24e64a4c814b052218cc18d836307161d5c15c41bd837a0b547bb41bd85c641ac77082f11ed204f461440079e9e4a9478f88870e0e1cec38e888b1e7606ec77081eb037a001c06882211d7607a41f541eba54a3c7c44387070e3a06ec770873b11163cec093812d1d763da40f4c2cf20d506f69528f1f110e1c14393807f0e0e1cec7a7888b1e7605340a5871d03763b8437d8713028e02840de836103aa13fc71183891eee0ccc165906b1d764e64a4c84630c663eac15c81990eaa3994869904f08f506f69528f1f110e1c1c38e81bb1dc21cec7a7888b1e763e140de83eb1a4e07a40f58f77254a3c7c44387050e4e1bec03f814b1f560cdc0cc87711cca1d1c23d95e926c906f609b82fb0f2a3dda0ddc12124b1004600880519e0620e47bb40118376004418c8fa500a23b849528f1f0a4e06f2028cfa504aa105c9528f1f04861bec23d8e6500a23eaa121c011254a3c7c069803b026208d438d86c105da22fc7d68f8505e207347a78e830492090c0598faf1e760f9401686ec84ab01ac0398456837b18347d641bb9d2a040e0478f7680a310cc7d040119f42004403992ad1f5500467b492a51e3e01ac039806f09563d3c01e82551f5e3994008805102063eb40e28f0303760f941f183df0c1d06ee11a806b00e6189c16341039ed24a9478f82551f5e149c7d2810307c60f7c7c78f97072e095412680730ce24f22081c2351ed201ac039806f09563d3c01e824d1e7600b49528f1f1cca02d42938fa5002201441b090690dda1c5439586fb1f56040c78181bd02fe3b845088eba8207399403d93651eee065c75d80d113221d440a540518aba3c7a008d2a51e3e39941268f3b005a01ac039806f09563d3c0f382551f5e08d47c283c51d0600440288ee1039206ec7d68f030a4e3e94179855d02050bce1f183df1f1e3e5c1cb84a3273d040e1e28e83016a3d3c01e86e1058e1cdc20b8369044a3e844bd842680a308d4035807300de12ac12a824d1e763d3c0f3802d254a3c7c7328f85078a3a0c05a8faf02420bcc0288fa526fa1c7c08185e309163c0c0e18fac80a301cc0288f7680233e149528f1f1cca02d41268f3b005a01ac039806f09563d3c0f3803d04aa3ebc11a8de700223b8409082f304421cdc39e86e10e420f941f193691f4a3e3c3148eba80234a9478f8e65002215760938ebb090f42047bb4011846a01ac039806f095609541268f3b1e9e079c01692a51e3e3e141e28e8303763c0c0e48fad016a3ebc00886fd08f6149c20b8fa52b1a3e82008c03d0e761bc494f822104460f947cb82e30aba00447d243c5816a3d3c01e8faf00f209dc9ca87070e764afc11182e305e615742138ee100223e9409791d8872b3aec1ec83f507de0fa47d28f8f2b2a3e5c0958395089a121c1e292830f2123d658994b4901b126c16946bb87ee291231ed2a31e3d183e7d28f971f1e12748d642ff87c20f747c78f97072e4a1a17ccde7025e04b409081271f4a3da47708ebb23ee)) (q (ReplayFast.packedGroup 6 0x544c38969008a255a00ac0150032017c2dd847506e60b0415f93c904023d4c0ff4043812a004c365851b006219bc361857100b2010c02f8047125623444928927124616ec9658a1f086a14cc3248465115e156c4794047812a13fc00986cb0a3600c433783190d8615c402c80470086017c06f896911ae25944a88d312596287c21a83c3116e23e477992850575037e2b8804301be261c4a988db11624b2c31688ba81bf0c6402c804300be011446a92cb143e10d445a88f7282a225a022c3c30bc21014ac887c50f4e113a018ca7b0062237c46a88d111ae11946d44031808a010c1754017a53618b414788628027025427f80150026005c00c82890dae00c44cb932505b2006400b8013002a4c9402c805d01be246c4cb801900be13e4353896912820ed41fe900912f2190c70c876c85b313ec2e893ef087e2304480887f2bfe0d9cadf40318dae00c20b4c7f5255500c604a84ff02d20b740188931121a21cc2ec8995146a23cc3fa9517203a4314468403185ba02540b482d900620b9c2ed809509fe0d9c866897710590b9e2ed88710b7e4e2c020c7f528e100c627f804100b2004c02e828b013e00c2020c32311e2145ca8b8911122e37bc4674031808a010402195710fea3b7473f8f491cbe407405880792b6e0eec1b08f6f00623aca16cc05900ba247c14582d912160d6c7b742d98d1a0ffc2de85db00b2017414588852ae2097416c42dd89f6016402e80de8513025436c8571131a0a244b788610a3624bc4ae88ed097e2522144c51910c105a60b484f90a4507fe02d805900ba017c49d889f12c106a60ff87a882bb4e2c3fa8d50812b0254144892f11220c3c4954095812a0a24023804302ba06a416e850705fe14cc17384b312a22574a7c8439126a133447b862b0b8e449c40b9473112d0b9e2838307001a21dc4b7830f11310b7604a815d03520b741738e2f1f990b9e0238ff700823a4c0218ef509663fec092848d12a255f40ac8f0685bb016c02f896910ee13241798ffa835315c4023885310b221dc428850707863fda0aec503012a15c4023815d1ff63fdc1628673127a0e4c802415d812a05740238043097a12cc4ab804700820a2402184bd0966257416e8ef50b763fdc44f80c51d8e065c7e6415d808e010c77a848302ba003442f8ff682bb119424185712b221f0c3da8987078619241798490812b0a241ca809505ce0be40d4850d0906016c02f84c902ba253a17cc289012a0b9c1ca82f912be140c26284bd129e18ac5ec899685f30a2404a82e7072a0be4856895685f30254144839505ce144402380450086131485586730ca619dca02947508be188c81583130c8e190c46d42e7872a25244cd82e729b640244ae86530f8e191ca3a877d05f2239a173cb291335025614482e712de0e5402380411292025416e42e785ce0f1489d8936878b0b9c144839500b6011c021805f129e24d4264850b1ff63bd42468ff685cf0a241ca805b008e010402f862b05ba02544b8850b05ce2544264815c85cf011c0228043098a194c339867728ea5014802845f0c46259470d88a70726235c7aa82e71f69025600c805f09ee0ed489d80950a16141c4af409580be016c26480470082010c7fd8095097e062c0bf8d68872b24bc498892b124218ac1ca8a2b0a0a248c89d8924872b176431593fd1456205c6a48923203a190432390d128ea234417cc3610a890a2617c8288872701142b18f5685130a2436b893085130164023804100ba0a24199cf9113a23e72183c95710ee25a217fc57112a621dc4b242f9808e010c17c89211256176418384b305fe12fc49143078c6a248402380450ce641540479405227602b44938925119a243217fc047008612cc49185091ff50be6285805900ba0a2c7ce42f392ae12fc4a042f18b8e5612176c50320290ba62e78dd685bb2b9c80042d99ba61d8216ac3630ea10b2e879869c84430884a5c82f4858f18e448e837284ab16f4121c4010c09088e26086e08443192c83885650fbe163c5c0421b8b7a1daa106c2dd05b1081e03881a283d7176c8ae41e98a9a0dca0f3c463080246a20e8c5d7290612e20e7c771105a496a0e6c5050f8a20b430084ce838f17640e0c5bf16ad068e0cf81a3037702fc0f2414d90aa1aba0a5c7c5105a202a0a2c25b09e104f635b81038db203fe141800681f703748ed40ef8a9e20ec31240bd81aa045c252880c814b1aa4077406180b20174144800680a3023c81d40079f5618f47bb800710723c0a003cf7700a2121c0308fa5000e03fc0308fa5014a219a003cf691d76399400380fb1dc202f49d484171f42040c0308fa5014a293c26440bd8dfa02f438e81ba81f7051c0308fa503b604e407d810380c23e9407fc3f51f4103ee264808f033502f62ab86fc814b01840818fa480c301847bb4007816a399400380b313e63a0a030c0511cca20e4781807b00c2001c7d581971d7603447d080a527321c3c38b87190e4a1ef40a684cb017a120c28f40bd80c2001c17c84c301fe0bfc77040a5897a5654215845280231c3492a4007a54a3c7c0038e8301f63e940088f03038601862938fac8023001c7418fa1017a4a9478f813d1cca02d401480110e4e1bec07d8fa5014a3b84090803b01a601ec23d814b082e25ec7cb83dd270a1c7c29390691f5a07349f98f771f0a) (ReplayFast.packedGroup 6 0x2b0a04bc5c3072d005600a834d156a08142e28631012e327c1ad8c9d05662fa4933875b0fb251c463a42b3a1aa285a04bcab5069a1504819881f0e8e275a00ac34d09960054049cacf063a33b4819881f0e8e50ac5a94015802a0ea42e18401226651a200ac4c3069a170c3ee84d515e60d6c1d484630b86100431885410a621a2c00a841f0f3a1e6c3d690d3111e11e441382b309fe22b4242864115b60b6c7e18e6b031e149c7904015828e1354579835b0752170c20086310a8214c43458093002a106c25e879d0f361eb4869888f104e03a415984ff033622b4242864115b6121c16d83fd1616025c74344d58752170c318869b103e1e7c9f844c38b860d341cbc2050fb904ee09d834d167244fc55a413b869a18c4200813b072e0d34265854108ae33b44358b52872f0d341cb84c319da195c56744c3872e1504265845781e60a121cbcc9d069a18c4200813a869b2e6c5d783fd174909e6231825d05220cf43b987c709a9056e20084c281e7155c079815b0c720d6416f831d169e0db41a690c1159655b45fd864704f10d360ab82de863b0b7c0ad80f329ba33aa16fc0f31459056e079815b19d628b45d595172b9a4e245fd4279815a409c2b5415b86b61b5cad740f38a9e0b7c2ab815b19c217640a78635169a096c28280f304f1056e31a855702b6057c13cc6270ad5082e355800682bf1764200855d0399056eaf08acf02b616fc2e686350aae0d6c05692af18fe51448f68401074a0e5c1cd841b08521e848db87ff19ce175c955415b8aae0d6414f8279063a056c22b835319a609642808b530bba0d320adc359266a1ac42e6868f27de056c0af817f0416220c0d5839b17f10d3607993ef18fd0c761ac829f0bb2141418e81470bfe0d841a689cf04b203cc9f785648bff14143be87c727de17fa18ec5050bb20d6414f831c84f3155c16f829f06b233842ec850504f2051c18ec35304b203cc9f7856a84f30a7c1ac8639063a3334329845d05b2117c1b0827885bf153c2ab8611159e2d4c2ee825b0c5231fc9f78acf04b617743458baf05be101465346298b7214c434584010ec24aaa308c6110aad189e1ad80ac8c231844416835b0bb21f6431a92ab015a15aa308c5052b6e571c4e19517139d0bc62828a3c82972cac3148b230ca626f41788b2f02962c94590863d15ee55ac8e28159165a2c7484f8b1f2536189c2d5850b103e190c308463d82962c943148b230ca60dac4de414b85e22cbc52d85bf163e53c40a5462985e22cbc595959b105a1f6452d85bf28e22c7a178cb1f05e22c9459094db0f8a1f6459585db2a2a296a178cb1f164226f428c8b2b05e22c8cace8d3116590bc658f8b2b1642176c235851526322c74314883f295e18fc57b85a50dae2cb477795bb05e215cc4898b268c5305644de46278c5635242858b1e8c2f118429986491009090e1218b528bff483c26984010ad511a66a792aa88cf086c5b04263a9b63704a38425f8b7a537c3fb87c10bba1004079904f09a6097c131846708d2564a261c5bd0bb2468c2828bb10efa28cc92485ff0f8e1e8409783e50986077c26994a1183e1ee2308c3d30f51183e34785f529164872306c6610be9180632e8d090a0233ea2fbc323193903e606d80f88bc313c4416456b98f62aac2df856b105a1f64a388c6e8ad7178463f8b3306da31ec2b595b68bc71a5c08145e18bc2153c63e45e1915231ea1b5c15906d516c60ac880e8ae30d5c1e242bb8c720a7c15d95ea8ad7142c637415d8bb205722b2d5171415157620085ec8ab7335c2ab88e319b1155e5638cd70a9e336c28681c7188114362ab850d0a9e336a286cb4b19ae17742ab850d0c6a02b463c92ab0fea407485c8bf521aa289a2abcb4b158e096c66c8cd70bba155c5d3862d20665084982851d103e33544bb857303fa4a4463c45578aae1b64a6e8a268aaf56bc286cb4b0aae336c2f3835b06ae33645d38ac727122fd42868a268aaf335c2a78cd916961774421862d06ae2e9a2a7c6d701fd15162fe85f725c914462ed95148a1b40cc40b901d1dd657fc62083491209131609c8426897307f442244b5811e12ce09c861082fb0a440be44ab852e0cda163c0db29a5004e00982c68923004c2b5436b80260daa0fcc01303f1093e009824e8103004c040448f802620da243c01309690596009816488af004c49f4443802635da21ac0130b61109e00988c2881b004c41e43eb802636ea0f0c01303c10f66009898482cf004c0b343c58026260a1d0c01312e50e5600989668417004c10543938026251219fc01312650c1e009892c8547004c15142ff8026243a17cc01312110bce00988fe85d7004c45542e7802623f216ec01311f50b6600988ee8577004c474428b80260e82144c0130d0907fe00987fa83cf004c46c40df8026103204ac0131025009e009802680eb004c03a40619fc6149c7ef40178c9a005a02fc7bf229901761b28363161d016e2ec8d1a80b3142435b959b1a3d011e2dc957e808b0cfc29440438fea5452018d5410fed00661458f36802b170c0f340138026016402f845a8027018400986970db2004c04a80150a32145442e884710a234c4427401580260054423885d0b76214c44e884e802b025436186cb0ae21a44009869709fe016c02e851b006219bc33b867500860b8c19794dd0c2e))) (q (q (ReplayFast.packedGroup 6 0x36d417180110a6e14cc23b80bf0f161de439e8717045209dc6e38d4b0176501c02940ef80aa36d40248e0105c614dc2998de90472089439c878701de356c07d8df902130f8405f40fb9bd201546da823905c614dc29982250e721cc40778d5b020a369490e80491c021cfc3f380fb151a3822082c5370a620ad410440ef809238046f482e30a6e14cc02a8db50472089439f87e701f6382468c81011bf241ac664865501dd040617185370a6601546da82250e6e00f40248e01002200bc1f086e11c06062c0ca8d91016a34b207dc5330a6209041f2857c80ab0bf46f483050092380417180110a6614c402a8e0904820f942be87e70ed20c84158906b1ab60ad44088da4817f14d42988477075d01566e380bf0212015205fc0bf05fa37a4185830505c6004468c85370a6203ec1b985f50a9a41ac6d28d5b056a08243988763064103ee18583051a32184c08080fb1bf60fb42b441019bfa02bc12483f712521aec6c88105016a02cc69692751a9503ee0248e0107ba00fc05f82fd1bd2004429b853101f637e45728cc91b4a41ac0168d5b0dda0ad476740fb809238041ee803f05c6004429a8531005e4dd402b87650ef20ebc23b83211bd6356a05fc2fd1bd208f46d28dc7060a2044099805585f237f2024c049017e03ec6da82fd1bd2487402a8241047a184c7048da520ca07bc572854b1c3242ca07dc0bf047208ec6f486791c1102fe05f813901bb37f41fa84c8817f037417185370a6602fc6da82250e7e1e6402485350906128408884a31c0e37ec1e58dfd089a352c93a8bcd0335037617185370a6602fc6da82250e7e1e6429a80dd0906128408884a31c0e37ec1e58dfd089a442c6a540dd85c614dc29980bf1b6a089439c803d0092356c01585351a8e360406886dd00ee01fc95b8d4a817f04e405340bd894637ec01f8011009a0f7c9e040a79bfa371c122842680ab346411c8241047a36d47048da5060a0c2c0f44053a5123602026c5350a66120c2518dfb07be0f22024d06b0092332409c8dc70496012e2138dfc80930bec17e926520d5004629b853300a600446c88127025a04846ad8de91ade012417182fd20d636d439780dc809300446c881211ade049c6ad812d1bd204bc700811d1a3202f2008c0a70022006c6b7811f02ea356a00dc1a701f50046053804d00aa14d46c0801b1bd204c409481231c02356c6b7897523ee3d8470381af0906128c6a58dfb089a004200dcd810172356c08f8d6f02563804068804b0092014c29b8535020234b405f82510fc61cdc36d807f1a9606bc115801b1b69094633c8e0900aa014c29985310af904066c080b91ab604ac70086791c120344025804900aa014c29b85350a6614c403d86dd0fca15f206ec5370a620402053c0a71c0204ac06e410185620b3c08040a7814e35bc08f80dc820308246d240a785c6013402985370a66029c0d381b1035e36046fa8d4b00fe04046da82250e164e52080c2fd1bd204a406ecd5b0173062c70140a785c6012c02480530a6e14d429980b91a96029c06680dd01aa36046ad807f02521b746f4873905fa08946da40a785c60154029811d1a3214dc29a8533261e4ad48308483093637ec2fa83c90f2e1cf411280a681730154029811d1a3214d429980b902024c3c95a90610906126c6fd85f507921e5c39e801b014f36d417e8de920d604a46ad401b8a6e14cc11282e3014e006c892422b85fa4ae4356422786120e02000c325000108162de94f083db1b5c80141d98b3613c2075c29f0921024e1b3825d2a41019ea3880190fe9001600280150206019c08180eb0b8a001404980150a62200c59785dd04b630f434581d881d7001455380151006178c579406789f6174421f8c6c80331a2c20287ea800b0014541825d002a024c11385b90a621a2c5d2840529b6176c3a94005802a024c11385b90bc60064579868f0ba213ec002806706320c6c15a8a930c6a0edc32a828314d63adcac7822b2925019e148886d14d5001600a80930bc600645798291044e16e4198854110f603ac15e80050a92019c3eb40eb8eaa019e7758051a71a29aa002c47709f609442e883b700a2001200cc291002a024c11385b90662118c2a0887b082e081444d8d2f04fe019c99185fb0e8a1d242bc85750af60c7c3c687ad0eb21b9c6068a4d057a11dc00c80af01d623ac153852a8033105c2a0800503da1d7c36c400586be13ec00c8251000a3a52128cfa320863d0200cc2150031089e2f1854110f6132c5e58af12866345c14885c504ba34bc03385d109f615cc13793230e8a1d2418c878d0eb21b9c31a83b7149a0af430584770c0214aa0f6c541000e0a04821825304a23cfc7eb854322f611e2049c5410996025c0498c49175e18c42e0829116a60d94aa94093975e132c049413b8812102c36d409788ae33b200ac13b069a150400a8285012e2ad4617825d22c60a4410285c508c618c43a287410e921e343ac83391dd61b9c2a482bd05724b6423b82ef17d234bc64e852b0aea0a9a075c25d052208142e284630c621bc437086fd0e6e0acc075827904e61d143a0878d0eb20ce477582b9067a4b640a482ef04fe089c2a481ed074e1b6a113c561044d09e613c80988567097414882050b8a18c442b8c050292026213cc07b081609e204bc541002a0a141a6809707fa) (ReplayFast.packedGroup 6 0x9ac01340b9865a03dc44140b78dae466a05ac46110120f0c25f87a481671b2c9ee8db0816334240028d0e815f28fc1de40a7a97a281a052ce9f1e0211dc77e40a3828230a2030c0611e4d025604a8cb30a0232b204ac5070a0633ba040c015192901fe1eb83fa80f70bcc22e407786be56ba038c4d90129015e9e68e7a80ab11c41d140538d1a2de2027c6530461013634a81aa807b06dc01e404b8ca6131c03881072a21012632a8576807b4d6416b403985120c3201bc551042900be06f8434805b1a5430e402b9fba3f947788ec31fb211dc062401f8a0a575a00dc19d059a0682008d43723ee18348354009801235bc0168d5b019e00447008049006e1c6c29a8537001235bc0168d5b019e00ac01d86dd003637e46fe83ef267a34b403c8e031a9610ac9f94011805a37f401780111a96007c00d8df915ea039a017c01b1bf237f4998842b1c05004629a8537001235bc0168d5b019e00ac01d801f1a5a01e436e871b0e0a1b6c01c8dfb1bfa004401787fd26d2028c1e082e30cd208646da91771b4a08f46e380811bd100be0048d6f005a356c067802b0076007c0178d2c8073006c6fc803d1bf900be05880790099007e00d8df91bfa4efc00f8dfd00364f3c6fc402d803637e46fe83ef005e04fc0168d2d085e030c9c88074805b00e400d8df91bfa00b470483df1bf600f69fa8e02805b00b40174039807a1cdc6e3802f027e006c6fc8dfd07de00246b78533010203242138eb9049600e201ec03d005e00ac0048d6f0076004429985310fc61b8405a8d911b8e103407d403d805e04fc6fe8235084e371a017cdfd003637e40048d6f1c02012470193f51bf60f74025818b0f32364439182d1007900ae0158029005e356a026c5370a6a4612024c01b1bf200246b78483091a0122025c5350a6612341e4401b9bfa012c700801b1c0604246ad80091ade14cc0bf8d8101a601340278dfa809b4e14784804c809f006c0258e010a6a14c41f083ad082e0fa422a80c91b8d012e6fe801b0a6a14c40258417075a0f8c70493371b8d012e0528dfc807b05fc6c0402f9a5a0654701402d8ce6383200dcdc700360f8c70493371bf9006e00d8d910f0a1c640048d6f005a38040278d5b027e00bc053803d1b8e37f46da8d81010206f46f4402f9b8e00246b7803b00221de40178057046a00b4700804f1ab604fc025404f805e1de40168e010f0a1c640048d6f0076004402780571b8e014c6f480811bf9014e0048d6f26d20b8c11e82391b4a05446da404f803636443bc87170f161cd40048d6f009e02d46e38d2d1bfa02040768de90562380c082843301823692016c01b1b221de438b80091ade00b46ad80cf08ee5072026c48d068100f605a817b1a5900b60178785005a36040bf8e02805b00246b7803b0a6e14d406986db00ee01fc03d8d4b1a5a02dc054401b8f0a00bc016803d1c0211dc00d8d5a807b37f40a1878b0e7a01343c2878f0f9600246b785330a62031c1fa8075159208d4241857d068238246fd848f148a00f2026c0091ade14cc1f083e307b638046fe8e091bf6050c06386bb091e00f63b380399b6a37a44c98da4805b1de438b80091ade00b49498d5a805b1e14017801b801235bc01d85370a6a061c0ba8d2d1b0201ec06986da801300246ad80b90059002601e802d0036360409a804d1bf200bc29b853501a2014c0d78d4b007201fc36d87850212380406e804d1bf214d4017803d005a006c6c080d100a606bc6a580390a6e01fc36d87850212380400487990a66120c25183411bf5014e01e802d00363604068804d1bf2004429992430906014c3c883411bf6128c700847719560422029c03d005a006c6c080d1009a37e401785370a6a1e1c0848e01094637ec01f8e030dba01ec0c78d2c805b01346fc802f0a6e14d46c88053005a356c02a8e070392072c0df8d4b1bea360401c80b300fe0344ac986dd0e0a0d94733405580aa364401e8d190a4e38047068139088e045a02ac0531b2201346fc803d0a6a14cc2988483021a015470385271bfa38049998dfb07b60d0c3c88787075a105c052c4811b8d01560168d5b00a601346fc80110a6212840df84ad1c0236046fd847701a20292016c0531b2201346fc803d1a3214cc06a8f61090600b470384a10392072c0df84af095212b47008d4b1bea36046fd83e1016601fc1a187830e0e4e546e38db520d60b4c2cb402d807a3d8424180d51b2201346fc802f0022346429985271bfa38047068e032666129424d8dfb05a641ac3398195007e0f6c1a18de90c4a34b43c7802d1db602d437040539b2200f48fb8d5b009a37e429980531c020f842938477017e381c3c287790f1e1c5c9cc941d1b020334863811b09060d0c6fd4053807a34640299124809b01346e34053888e3832026cdfd1c0610ac0a9402d8272131417c8235049638246d2802d0a6614c402680bd1a521e5a024d1ad1bf500f602a8db501de04dc01e823b00a500f607781370092380401e83e500a737f470482f91b8d00f617185370a6601546da82250a6203bc05d873f0fce1cf46ad802b00a637e409b803d00221bbc057844301f715f470440bb81de01546da82e30a6e14cc29880d520d643ac1588da5046e4a02029c0ef00aa36d40298d5b01aa040411b90eb1b49014e0248e0107c203bc17d8df500aa)) (q (ReplayFast.packedGroup 6 0x2efc582827d089257420c3c00b017e061c14a86b91889061e00580bf0c8a142424190dd105a1f640c395710645061e01887010c324fbc00585090c8a437441587b5105a1f6405f82950a222a6425f83f920521ea41df811b183205d6a6f814a817f0a5400586450a1202fc54b8c390b7e016a05fc0bf27de002c0ba8186817f13e414a800b0c8a14242418323032a21bc05f83670d7a20ac3d68187157a461c65c4187830e002a0cac00b052a02fc0ba8187956e071c6514175957a340c5d040bf98622af461c40a7aad600c2024d297299d002e018800b27de55ac14a80a700922b6c62a8bb719f616fc3b58b5a809300c40ac84f9001617442078e41014e012438084710c3240649f784f52ad60a5405f8baf18922b3c1428ceb025e2d4a05fd3ef017e2a0c46488c517262f2c0238365161102fe25f84ff27de05d45538c6d0a221fe43fb87b50e860fe43d480bf2762046c098942b029505d631984bf09fe1a34148861702ea061c57785bf0ed62db20c3d3ef017e4ec408d8c190ed629ac0ca8b6682eb4fbc5788d13017e4ec408d8107a5ea343a05fd3ef0ba210f48d6811b28ca01ce1418f988093002c9f78295014e2b0c61e8ba5198e16fc3b58b48801700c4ab584f9014e01246538cb1097e114c7fc800b1f350126018956b09f20a54053804915b63154266825d0b961a341ff845319f638942ed8174809300c4ab584f9052a029c02480bf00e6114c0c385f7020e2ad45cd8c95032b226c96a8510830f0ffc8d588251c523894687814f18c6176c12e81758ec21442039c0bf009200c4ab580a700e6035e328812280e7035c3d387d902ea14440398ab482eb32744048d1281af1f4463340bf80920a540538baf0ad63124675821b16a50126018956b09f20a54053835d01ae0c5443785a5055e117c3118049017e05d44a6894b19d63124567943b008d05d6298862f1402041c6c98ab4817f343c05f814f12fa318c4c08363008d05a61b18fba80e72b3c5618adb0f462bba037c65500e601bc2c283270d02182c2644153a0021b2c7f0414d89be0faa018c031014f446c22984f903d9011e12e868d0bb654542df87f7100240d43a195250dd21fc419b944d07fe100c203838f05360a6437c847a8063011c1ae8295014e00c40a689f71442071c4d3414d814e0a54023835d0062142c8668829206a05344d98a0325b2276a0a6c0a7052a011c1ae80310a16433441687d92a7654544d1899f05222dc40a9814708d6473410289a4806328944db8a0714a6277c2ed80312a29011e27c8635076e54642d2804709d611ac0a68a25142e28c44518a3a829b114c41a9000808f13e41db85a527ba051c2db859f0c6a546499a8295014e13fc292814d0ca60a340b4953b21a220b441487d9206a05d44d389a51366053c1e98047136105d6a8a87f1140505a651289b7140e294c50b825d00124d420a6c63509ad029e05383610c6a1b5c32784f90299029e14a80a680a71184317805282a70d9c4d58ad51351017602e814b06d22f4205dc2ab01760d5209fc2a9223d04f609c835b027e052c03ec5bf0bb20974258815d132a1dec97392f7285e01f42bd838b03ba0e3a00fc13d12fe18d409c815306da17643fb87f50e8640749c5942b211e56dc0b486450c6a007c35b857f18660de441a401f8d6e05d45c285af003d05d61a484a70d4505a61b687f5203a423c32295b70bb24bcc09c87f70e8650ac9c5815317a22dd45f58505053e135c5f6415384b60db429885bf0bb21a24a6f87f70fea408c80e874d2b6e112c9f24139827a010e2ec81c1008604e40a98169052a435414186350caa0bc415281390d6e3dd429082d905be0d844408a3c82d3054c2ec92ab13fe1fd43ec901d2b363134ab58c57080207320a9c043027218d40568323184e0d2450741518fb2545209cc13d06b616fc0e38139189a050e322850900b504e609c835b01fe1a940e3814b02861764ab58c570a0a571c6aa882d06321f646a9860a8287050c1b68b6506da04fe1b3813e8087010c98d882d0fb225fa0a1c697027904fe1ad814a82730d6c0a781c713fd04c6098880318c504ce07f854f0256153c098c5bf0ed62d9a095c12f024e09742df86ab0ba20ac41418b61025607445a4412f84ba4e342ee84f10ee104ae5b08b1b16da1954153811b1c323e9c08e91ac8253175c9f08168824f0c6c16a41238b9a046c9d68e18824319d4845411d8ca618d434785810236422c1f9849d03e62ba45bd411b8b0215bc9c9908a822f0dc489090370fa504360798c488213547c0a54107864630ba082c4650d1640749818be92a922f92080c499187d03ee1b3836d029503de13f8b6081df0d9c12e827d20ea09c413793a322224de2076c6450a26016a073c29501e5037e1b386ce81bb071c5c640d7862a0564aaa40c78dae2ef203ac3f7018e01d206ac5e518d1034e8f281fa814f234c05340d18c720afc1b940cf8cea500a066c14f000a2b8a064c0d705a50316326919d09a1030e5af8503168d030662e8503187502fe60789eb0086304c05f854f182102fe05f80431826146c6008bef1a622fda05fc04318261a0c05f86d7182102fe1878b148087053c2ec8043203a02fc1b68b14817f56dc2858bee80e30a7c86786390d2a0d3c1a992af074216cc03886cd06e502f690090508177) (ReplayFast.packedGroup 6 0x2c079810d17a6037636b921480b300ec02280350ad603dc1ae914d0f8a1d1c02c86d704ba037207bd14d0f9243e43e287a7001603cc5d78a75170e1b5c8a08b7713a62e741bf880922022ea207ac0450ad6453486987cd215e011206ecbff19d612e4909403589f603748d093ef0c76520401d8483016e0ecc0538bc701262ebc1d28034814f19441e7811a806b13ec06e91a1097e00ec022838727de2e4c541825d014e4cd423285010c92175c27887710f5e1edc8a08d2b006903769f7803b01ba02dc5e040dda7de00ec02280b70009029e9f7803b016e2f2a022c00b008a029c9f780c7016e2ef2063c00b1006466c36b8ae31a0203dc62f40a781fe011400586d71a122b8c6488d010ab6461c8d587af0b26054202cc35d2b5d0116022805900ca03fc36b800b1922119c68440658c76150400580ad20ba1b5c57181331a11016631d800b00b24fbc063905c80b3120c02280ff00161a3c36b8d0915c632445de825d06ba0164605922b2426188407a81fd0f1221148c0874b0ae620046b9405984ba43bc2fd877103fa1f6484585731ae5011601f84830016011407984bf00160d6c35886d71922342457185cb0c7617345b085dd29be1fd43ff874d0dce14a443c951711ea42146b68d04808b002c2a78c5e807f18ec00584fb20ba0e1c36b8c5e8077002c01d863b007e0114032805909f602b482e8387153a03f462d405980ca002c2ad8abd08c21adc34480d701062ee45208c5b00b218cca8b882b23e2301a032c63b0906019405384fb015a41741c38093074a03746228a9901fb1764acd882d028a052a06ec4650c8a142431991bb0f5656f2053c6b709060c8c200815f2346177c041c0d70ed90196241806501ae0c8c02c84592299019631d8803015a41745c78a6f0bb2566c41681d92345011601f8367008a019468181a880cb191428483670d7a20a481a8065112657fc52f406594ea071c5d540458016156c01f800b1a06020c5dc403f8076120c9f78323001600fc2ad95cd1a8900fe24193ef0646191428484bf08c22af401f904f0f8e20bc032813c807f1adc0058adf1482011462d829f2a2e57ac01f8b5d22ee301c2d6817328c2087c3b6404586ba002c56f836704ba1af408b882b1052301c3d69035064a195419b85fd0c1d00ee02286450a12120c005803b06b6200c19180a7037a050c53f8bb9001210042c18b04814f002c0538abd01e5029e241880306461914284800b00ca20ac41487ad0f8245340c38cfc80cb547c35e83612996272a01dc0450c8a00ec0848483001620ac41487ad0f8201949f78323024245340c3406590521f0431a85090906002c5378b8b08ca413c19180ad014e2e3a01dc0450c8a142424183670d7a20a43e09035032a1194827832327de019401d9141229e295a01dc03b0bb2179c5824065829e03745df403b86ce191428486bd105240d43e084650b221a24415882d0fb206ac40381b7067606f4a928409080a052414c829b03521ed441886e9071a00ec827882f0dce1d1c89681bf12fe1f6c09d86dd0f0a1e4438d80fd21be12542608065259e0f1a0dfc40908ca00ec45e8a7f02761b74ae9871b04de03f4101822321bd06f660c955f14fd06de2cd8334835717f42a286c514ad06a632285090d7a20a481a87c110561ed43d687ef0b36164c97b8914832b020c322850906ce1af441587ad0906002c67e8bb927de0c8c0c3d1870ab5020e0058abd0ab5011632285090d12002c022808305220d9c2cc86bd105240d4aff814f1a8211942ad4083808a002c04180f30016156c09ec50908ca413c3e380fb0ef9020e2418323017e200c09095cf0a1219142328083007646ec3eb86891b42468c3f9882b0b1a10242058c0d05263502090c14f00863182041c7b30f6a1f0441587ef0b263682022c6450a12120c25f84611a06020c1918045017f13ec2e8800b10060edc54e8c5b014f007c09e408388c212fc3228509157a01140058adf010633f2049c00b1082198c8c0403f86ba1ac44378121041900ee01f803b0929016e18d8fb680633c447ac83891ed5002e02d80a70016024c05f8031052a4fbca7b84ff030e16fc0e38c3328e21fd480e95c70295061e54d8a77020305f4530405b814e024c05f800b0062114c266829509f2016c18a886f02021694157938707ce04e40a7405b801602fc04980a7099a0a540ca805b030d065655c8c32830f13e42298fca80b7002c2858093017e029c26682950b7a061c54d8b890a2250b43fa805b17aa407432086430352571c091813c830f02fc05384cd0016142c0498367040a073a049c295012602fc018956b18a1024e04980bf006255ac56b4093817e002c0188187032a024cab58cac832b02fc018956b0999061e0058367017e00c420b900d176632b4aff850b2b7d02fe0058187032a071c0188483001606ac19187010c324fbc2848645032a437441587b5105a1f640c380bf036e29d425f83f9205229f41df811b183251c20dbc509072206be0be8a5e8357002c2848645032a437441687d92ae202fa0cac0bf0906002c0ca8323030e1ae40498aca832b061c05f800b27de42744149035032a2b2c0d3d5ff1755065600580bf213a20ac3da882d20de00c4380861927de061c14a86450a121adc34484bf07f240a43b683bf0236299c34c8ad514fe)))) (q (q (q (ReplayFast.packedGroup 6 0x40d46e6858f008100fe00593ef155e010c01f882c8087002cadb850b157500fe2ec89768073005401c8505000a00fc0218803153206bc53a40438ad600140738acb000a056c1b38a98807f005401c80350ca600149f782bb0ad62a64565836702b500e601a8015000a00e401f834901f6118c282877d1abe1f1c41494db099e40d42cd834914e6373454b403f88c61414002803f06ce1df46af87c71052133c81a859b1b9a12ac536403f800a00fc5d8804310062a143328a6e80872a1c3328a70807f00141b6825680730054002865300724fbc0408a9515520d9c08794da80730d640754035800a26a4002800b135a00540028035134a2a845d840358a0a4fbc401899f134605f44ce401f82be56e40a74015800a26dc002800b15c6008456d8acf0c6a005425e808f015a2ad4a708ac2802b00140108adb002a044400f835d29760a74192921304ca160409f401f800a008456d8acf002a2bc41a48aa7022218d40058ae308c60334541829101fe016401a84fb015a0ecc01f84ff023a2b0c7978aef29b6101429987c5003e1e9c3ec844f0abe162201acaf100162b8c55a804f0802209427f8082802b001400a84fb156a2a4c0108adb0ca618d4567800b15c62bc401a82bb154e00e4577805114d6053c2ee82610c5100e60028a9300422b6c3298acf002a13ec01a82bb154e0d8c5788635044229aa01acab5104a2bc40058ae30802118c34580cd1506048c319828f01ee2bbc299864b0ded00560028a9300422b6c329800b15c629ac14183691efe0e0c1ad8803057600541e8401f800a002c5718acf29b6140c3e282f7040a2a0c9f78ab4800b001400f854f007200d41ae93ef0016156c2b5800919d6172c12140398042001400f854f006a0974346800b0d2e334c04b8baf0c76194c07f8ceb0b7e00e409580ac8073002c2ad856b024610040948ce6806b002c086401f800a007c01a80390016156c1b3884b034d00e600580f3188900d6002801f27de31ec2e5800b0ab610040798c45031a2d3a00fc0050bb2002c00f93ef0ab615ac20081510399007e00f803501ce2e1a01ac03506ce01f4021403584ba17649c5815d0e8215cc049401f8bb2007c12e938b06ce0574a1787410ae6024c09c401f81ce002c2ad803502be15ac27d800b0ab614148d0801f26690016022802100ca031c01c800527de200c27d8635015a071c2df80a7285a002c0588c4b017e2f5c04783b300de078400f84ff01bf0a0c35a40b18a0a007e0a585d904b6007c2f095c6814f002c5c58263170900e602280c7004201940028803001600e405380b118b63184282814b2856549cae340b186ce57fc87c8831016257fc87c8831001609fc2f386bf19f902c60058d5f16b9029e02293ef018e008403280051006002c5c78bb90a0a572404ed4db174100e602293ef018e008403280050c6a02b440184fb0dae002c2a09481076602741b3803917721df423185050f8e073ca6d84cf0e8e41bc2c6859301de2c1204ec00b18b63144282809d0eda190c8048c38813b04748f040398c6a002caff836701be43e43b6883110ea160405385d50c16434418c94151a75001631a80ad10064fbc27d86d7001600145e58c6d0162342467d863304ba0a441d984630ca6023c07e8c1d022201bc01f805903c204741d29067198e12dca6d86230f861f243d690f908fe0cdc19e80e906c2051c0ce90b7013a00e207ec127179500fe047863500de0a0c0f086b4800b4fbc36b800b007e4fbc36b85bf0c6a02b4401800b000a098c5d281331879031e8cd804480cb01148cd804510064fbc36b800b00ca03f401fcbbd007e031a07ec00b13fa071c520406590064fbc36b806501fa276c4328a0281fb16fc0e3826313ed019631a80ad10064fbc005800513be281c0998a52807f019401f40d786ca011a022c4530089024e25c908a8107133c07b87c4810303ec5d840598caa1734a5994e5230207cc0f78675062501462e68894808b0a0c7cd820b1edd00ee78b8f9d0a4e3e6201ac01f0295008601a82b100760114005854f0042014402f845680a300ec01a854f00420ac40228081007600d42a78021056201144018051000a04c40a7405195e2041c636402185620114232868b090618ec07f8021100652041d980ad014e024c02883a519d631b468986332b7a0a4402c405189060ac40058093074a0144086812b159d014631995bd0f5e1eac8698eeb0fde166c2c984f100a22a9a010c02101fe18ec2e682b1008a120c00585f7010630bc1ad80f30012551404986330f120e9421495bd020a1eaa041c2b1008a119434584830522020c004856b01ae024c3198c99074a192439695bc81072ad40978b38804301148a687c30f8a209420084170b9a0ac423285010d16120c005868f01ee03f425f86332022020c8f883a5183a195401040fd808a1004412914d0f8a33ac07bc7470f3e0ac42f6841b0b2a17542eb83a510ea2bbc25c94e481bb09740334059a9221eaa01ac03b006a016407f86d701b9017e25f850100bd03d65bd90b281bb011425f84650a02120c29487d10f9e1f643e0904f0fde2ad42fb85932a29016601d8045006a15ac8a687c921f21f143ec800b01e6016406e85cb2282052ca6f8c4481bb153c56740598076011401a856b01ee03d425e80fd00b22b3c06e8a8881fb) (ReplayFast.packedGroup 6 0x579a0ecc0050b5107460028300839f0014a2741cd800a49720e5c00522cd071e002898a8383001445041bf800a25b20dec00512d506de00288a48363001447241af800a23820d5c005128d06a60028c16834f00145ee41a3800a30220d0c0051805067e0028b5e832b00145b5418d800a2c1a0c3c005147105f60028b5882e700144ad4171800a25620b7c005187505860028cae82bf0014511415d800a2e8a0adc0051399054600289f0829300146294145800a2e420a1c005120d05060028902827f0014521413d800a317209dc00519e104e60028bc8826f00146764133800a28ba098c00516a104be0028b18825700145f94127800a2812092c0051981048e0028b468243001467b411f800a33e208ec0051835046e0028d0c822f00146624111800a2dba087c005193d04360028d16821300146354107800a32d2082c0051a0d040e0028d10820300141af40fd800a277207dc005177503de0028a8081e700145e240ef800a13f2075c00518e5039e0028c9a81cb001459b40db800a2852069c005191d03360028be6819300145cc40c7800a30b205fc00514d102de0028ae08163001456c40ad800a2b02055c005136902a60028aa4814f001457640a3800a33fa04fc0051495025e0028b648127001465d4083800a2ff2040c00519bd01fe0028ce880f300146724077800a3342037c005175901960028acc80b300146234057800a329202ac0051285008e002835f004500de00289f9140a280c4fb8d3113f500b6002802306be1a4c33780370cfa04dc235802c806f058c03e8005006e27344e186771112272c4e28d311381010e0f382ab02ca0d542098415055a009a01bc66f0cce1a4c16380230cee19d4021807d111200dc8d682ab07b253ac1799455085201a48b481f7209a02ac22d81f10fc206640198e5f1cfe3dec76e8f4900f20eea021c00500461a4c333866f0cee19d436c803707b21b1c17984290c3e0804034916903ee0d1422d91cf1f36174c26d83cc806f001436c837b0d9601a48b481f7209a116c01d40238cea00dc03e8023008601540a0805721fe25547cd405780ae05640b384ed0bde13bc878862329d616cc1bf80d280af54a48b440558046010c33b8232808719bc03e85190d26008c33382c70126058427284e70c3e010c0a090ff220a3dba021c1a51f963bdc123839522d1008e33786670d260b1c03e8037008613dc01184dd09b2146407084530c3e01540348a65209a027c0cd40558cee19d4171832900a243fc7b74051809e38740cd92751dce3c8c79e8fcf1d7a3f2467a823f07ca4a1425f8440804713dc333866f0cee014401181f908a605e46f1402380fa01441938329006e19bc33a80230ab213dc333867708d611c42708055031e015ca8581e108a617ac03f40578d26132c87f89550b6a01167ba80451db10156270846b00a20c9c33786670d260b1c02186770632066c9ac8b690cfa01946f18e430f75014627b866f0cce1a4c16380430cee1fa402a805708d6138433f804f1bc61a4c33f84f70fd245a4265818f03fe014477f8ed91342396a02bc66f0cce010c02a80230cee19d403e84f70fd2350c8b48069006e1a4c1638e1d28a601640a08179031e41340ff93a5065e13cc054947b1be208d42d58057073a566497f81b100a2013c8348eff1db21c7c685405989ee1fa46f140558d2611c429e402389ee00dc02186930cce19bc33a805522d24f2401180ae80ab19d4337803700fa01543338693058e01640ac837f0101016603e867709ee4eb497f869300860c6433e806e80ab13dc0bc824f07324f242aa806d22d2168c8264051a2d219fc1e787ba806f001436c869300b2093402a86670d2619bc02c80e321d60164349824d006e139402840378cde19dc02c81590d26199ca1883070c3607cc30f853f09d219f4119824d0146255461b904d02320c5c03686c9079e00dc3dd8f751d820adc65040598cce19bc02c8077010601f428c8093833e05040d140838d26036c875407780ee01f600286d880ef0164277867509da11cc87584150b4a42a4878807d262e375c10391c280b3001412680430d26199c33786770cea0c6436c805923624e4c30f853f28f6020c33e807681072ba400e9317049e0a0c03e95990b3e375c9458f6e81030d2c0ea407d849a0b841bf80690146083a03bc8cb00df1eec032c9c513f650544ea4059849a1a4c26c80508087010c02c92af15d101661e28043049a1a4c02ac4e100a346c430f4043878a0014028916900d2016433786750db210e4826816307424abc36584db0a2a05bc1a880270b4e07d42aa947b07aa015417f940b008501660028171182a1b2c36c4051800a19bc1c986d8809f013c774811f1d7d013e0928ddc808b3dc4092848b1e0a2684736404387420b7434980d9033500fe0028a508073128425940358342069407280c880432a3c52c8005061e2a4200fc00500ed00560028a548017040c002c045016e00d40028021007229dc00a800b153e2b1400f835b02022a6a00fc6350016001401a8a9f00422b4400a80ad15ae007c19140398016001401a8a9f00422b4400a93ef06462b5c00f8ac4806b0014005803915be0054002800b007200d4021803f1539010e2ec800b1006545c5578469151500fe002800b06ce00fc53c8abb0083142c8668829203a)) (q (ReplayFast.packedGroup 6 0x2ee2019c5eb220219d4a2f40018506001c031837b054a0a0c17183310d221adc04286c70086000491a920b06aa41ac01c8cb7087242dc08581b3039202ec035819901de105c043803307621e2430f80ae806738b405280330faa3ad47308347013100ce716806d16fa022c0198e150135022e1bb87770e121bfc7338774806700cc23b8f791cfa09dc7a3408789924e5c1f882c880d706cc85b85a720d6067403584c9272e40ec1f88ed1010d01ae0d9906b0506530430f839b288100e6152837b00020d542d380630086482c83582ab246a021436382830d2200e404584190122030c09a81e5032201aca2040c386f6000415582a506aa169c348808500c600e404584190122482c021906b050621f404d9489015f39cc21594f2813701b47228477035901b67898ea080d74cbc036806b077219ac11640918c6e03d2000c043010a1b1c031837b0506193c34881570122055c000938f054a0a0c04d94411f364cf408a83ef034a1bcc21680ae800341ac00094368087010c0ab80a3826628b418789c2813705dc7b9404381360214363837b054a010c90583550a1a09642d380a309fe32dc061409b810a1b1c27f806306f60a94141809b24160d5412c85a7014632dc21c850d0187030c5658ca3169e17e403f40c38186015c03280770bb656446e09514818716ec69b881f0fb251c405ec30f1675028e51689a91386274c099942110d618b428e82871451026e1bd869102ae02460bc81850062022e33780e0810b018c1418691292a22cc913817702ae12d435a406386f60a0c4c48063273a525445992270cee05dc35a406386f64b2c152864f062e4e4c4c4832905060b8c348808506921684031800709060a0c33a861f0cde11bc23682d901f202ec0bb8181030a231c7168e4b1f463b7c7d48eb71e6e0f9411f8440810b26240428677131202143378691054a187c00986c706520dec965828305c6193c048944521aa169c2d9826901f20c4406791ad073e4ec40e8808a8123262404280130a3d022ea208edf250a3ada042c09b2451018e045918b06a90176615856b018e01746178063099a18ac6108d972139018e61080c70c560174617954f10421b9c40b90d300c62f3ca8d8c2513ea54dc25e955c80c70174617814b06ea30842f28647018e423441486e30ad618ac8c48a9480bb27d4028c0c700a2309402e865908d6052c0ac836b2b3e2e0c5e789391855017626680c718563084698856a80a330ac61080c70b7622742b5404d8d02004c33d4045827e140c0af402b82de01740928123044204aa00dc01b09fe004c333866f0cea051c0e281c300fa1a4428d80e301de05fca6581850306055419f802a806b042414b811c8057004c0e5841706560c9400e861f051a00ac01a804500fe016402b80650012306406e4045a41e1f143e487d921f20114026404f897e0b12022c045021214440b7404d88c600840a780b10a6218bc062404584ba0cf201ac55b016e04ec051813d034607342a9402b864a484434f881721a6207c3ec802b20e6134c2688405194100ae2ad862b00562b7c62d94a5180d00ae01586d3186a0d8c5f6402b9a621444568401d8c4611d49fb90508037004c29186cb00360cb487f8325032205e48f783851ed5006e33786cb0d220cac00986670cea006c00e83570c46418c8f7932905d6169c071817f0f1202f200ec0130036117c19284ff0632007409380ab02a209741b1944a803b00742dd89bb103e205c41187d921a61ba41c5802b099e164c2f8402b93d20d8c4fe401d93de28b401f8a03136612ec91b401b8cde0c9436386cb0d2213fc009866708ba187c06882c3003600740cd81470a7216dc2188fbb00560d8c4f4815120e62792015c9fd024e41cc4fc401d85421084042826c803703bc009c01b09ee114c337866700460c9400e802b00361a4c26c80d909ba004c06882c108ba19dc33a807d0a321b2c28a805102d200da015c69301c2145c33f401d803613dc009867708a60a0c01d401b8cee008c03e8693065a0c9433786670026006c29d8889065615c406f86cb003a420c1c28f7e80370cac19683250d2614640b392b30a7e19fc0ac950f02b2006a012c30300fd007634994d1006a0b3406884e50339004e333802300260fac2718045029a16ac192857100fa0e04acc401380460c94022802b002600740128571070900964aa8fe0803b00ac0098023008a0c942b883808027199c011832d004a1a4c00e8013064a0114270818b037625540c892af009d00ae0228023065a0c9401581bb12aa06440c58179009a013e1c0804e809b013416e83a0809f3eec3498023065a0c94337853b0562132c33b836123de4dc4444804f006e018c75e8363247d00ae0118325008a199c015845d070a008c0228307065a43fc03e86cb1efd00ae0228023060e19dc19681e500da255408c90ff03761a4c192866f0a7611ac239847109ca009c04881d3076a0e041e78385005606247b54045808a030c11780450cda435c7cd40c38a3201f2022c02306560c943498667186e011428c84d903721174068881b1ed50116061866700460cac0a68c37008a508a061d4f708a50116337866700460644349832508d619fc27086770996063c02240639d363b2c0318e508047008c016843900f9001600280c28183001406041dd800a) (ReplayFast.packedGroup 6 0xcc4005802d0c561a7440b8eeb29f201141b18a67095501160118bf1162e01145f2402d811653e404c4003805a051c005805b02da000c50189cb004626ec41086e700a214543c08a3680a3008c31580710741000e02d800b005a008c315843902961a7440f87a70f3e10e461c85e90a3205b426580230d0e000ca7c872b00a2114c37f85c722ba0ffc20e8e2b1786272202dc0230c56016c62d869d187255dc40b405b801600b40a3808f000202941ab80230c561a7440b90d300b602745dc405b804618ac34e88230dd2205c86980ab08c60bb45a2805b17e102ae603805b16b90296011862b0d3a205c869881d06fa1a1c0048aff23de0d3c27f851b01560a340528c0719de118498140a588c60bb44568cad0c9a2fc2047c023148226ec231881721a601fe17680ba80e3008c0008357214e27ba01fc46305da2fc2016c00b005a00fc0b680230c5610e434e88210dce01c43c08c5080e314640b68159238a114c783406188d6529a016c03f02da008c50189cb1376205c411901d0dd2571c529864f005a11ac22e89db00b600044f7405b8636533a016c0231376205c3158687146e1184000816300e227bc4ed9303063636240168d7e807f00fc011805b1376205c86980c7241d016e01f8463004618ac02d869d102e434c1768c3880b7118c011862b0d3a205c869806105da016c5a240618002002a02dc463004618ac34e881721a60bb400594dd17422afc8f18bf0807f290462d8b5d02ae0a0c07f807d06fa00042448efa806b058c0b24023804600fa019c0ef2001008e019805b0212008c08280cf06fe045c088811d01b2453a019c03f019e030c01a8033016a146c7df808f00fe3fa40c8819700c202944b140cf80b6042401a8023020a0434ae480cf022d030e01f80b5028e016c08480350046041401980c30a36043406a811681873efc0c28177011e17ca05ac05b02120d94088405b807e00cc1a4811d0046041402d851b021a045c323900900fd016e0198349023a00d402d807d06fa04441418dbc80b700cc089800a806b008c0828503022d008e01f803308d6145c01a91c502b2114c05a883f0c7e567c09c802300b6047205ac0330a2e00d48e28453018500d60b68033006a044413081170bd21a3423591c502b22a8c03f80e72b3e04e4817811d0636046c17a856d020500d6086850b022d00ce029810d006a04140198103022e01fc08f85070c9202d407394f9007d00ce01a810500660474029810d0bd6542c01f4035807e00d408481170222034409c938d01b31dcc3e380ce81a3014c0868117022217a401a810904c20d94019811d06fe499410b827b0e9e1f04067d4db00fd00d6029810d0066000408e4033823e00d401f8053021a0df408b82e302ae53741558139051e0c6c08882830ace0da47ad81030d5a00ca029c6b7001500d608f8035021a0424067882b0f6a142432682e300fe40a402983bf023646dc0888103043e1b92067c10d0a12325c0844035823e00d425f807e806b00d408b8109023e0414202864d05c601fc3f788ed01e21f0c08183bf00a646dc08d4035807e045c08f850702121a3417180350c9a0564a7c851900fe093c073845308c212fc3d880b51ff6046c081939f236d031e0b681e281572e845828a7f177217e409c40158022005204dc09b0155027e2b180a6808b171c30386a08023011400887d9007e056c2ee92ab01b6173c3a380ab13c215cc94781fd0755011600887d9007e056c2ee809f0b7217c2008c77f0022011400080d1027e01c406780fc808b00443b880c70089034628180ba818f049c06880c7030e141c05d40c782b616bc06340d1824e056c8a78150819f05440e794a88023004409387d10f8a04cc29484bf030e0344067813e81a3193c01f851508d6117407e868300024b1401681510636114c7db40678b7e019a008c011027e1f1409980cfa9b602ea063d38d01f900463e887710a5212f4198815b0d2204cc25f81870a2a11ac44492ff00220d949c6931901fa4eb431c822712c50316265850301de01b2061c07d200d02ee0af865f138102be2f58036814b4a2c215824f01dd026e4d9830f133901c60b1857106ae01c204cc10101230a0c7b34087810e022e9eb80132a160dfc14e92650f260834a514087850610e408094f91ecd021656f830f14c50076441832b003901b60a9900280d71f0437195a105d9006e00d8d8280a714c4029406386de20cc255404393de00fc5168a370976162a01bd59909fe018c036803700c6566427f930109ee010c0358133030e036c63382050fa101aeacc84ff260201ac021c15f143628643c0881927f900de0319427010a4c04009800d010e00dc0af8a1b14321a1c25f864d08c218ac9fe8fb91fca38d440b82e50de900de03180852602021c006808b0266061c25f803708a63fe201bd59900c602149808087011602ac28887f7206a4504021803681174c042dd808b10922134a3887f70dc64a6c4e9950d006e0d8c02389a8811716ec9fe94f1103d021e4f289e313ce34c40a8408580c6566427f806d80da057c099813f015616fc131406d80d6286450e93fd102e434c8108593019501ae2ed80ca80c7566427f89ef007e28845168063148210444d94063807e28b431584ff260228dc25f8a4920fa00dc509804385e6473a01ccc5b0522))) (q (q (ReplayFast.packedGroup 6 0x4e00794ca800f002c002c011002a001400c8453005a008428c803709fe196c2de8013033e00cc003802f00521f12009c015000a006422980210a32004c01b84ff0b7a008a019c17d229a067a017c17d10b60652011c365004500b6010851902c2041c02f805680430dfc006900f0baa00840b78123005e0d947ef40219caa003401081490f5200b442d813c80430ffc72a800d0b7a00840be81210a661812010c8b90a0e12fc7158fe302621a341ff85bd04c209d42ce90fd03d5006600c8005001a00540108149002200b628c816f00b212fc45c4021800a003400a85bd08a601cc0ec802f07fe0d8c01084bf0a0e008c098402182e205cc02380b080330064002813b03ba068c010813c804718147188e0f0d9638aa00cc005003214040114019800a00640a480210341006600c812f003200840a54019802a16f4a6c914c802700b40a5400588a6004c00c80110a360dfca0685b1000900660088019002600541bf940d0b6200b200cc01308a6005400883650436282403080fb018a0572009c0110032114c009851b007600160028032807700642298013002a00b400c84530026005401b84530b7a18140778e248073011c05b403787fe1004083402d8286050409e80c104bd004ea97801300222a8c0808fb080430d8c01640198632006400884530042069c1bf80368043004401c836106fe06bc0d8812b008e008201cc68d0022114c00a85bd281a00dc095812f03520ffc1308128806f32dc2d586b30a3637cc0778e2f1f95006618d80150b7a004428d8453003203bc7129001000a030412a860507fe041a00cc65915461acc0a2818d0b5609842c3806301e50056008800300a600640878037099a000402e80e50bba00e40648291282a124c28789ed002900e60298019021e114c0758037099a0394000805d06ca2a8c06280d2806f0064029810f002203ac01b851901a6013c2b540378032014c087800301d6141c2298483001a3fec25f856a8033000c00c85db0ad618ac4214035a54e01d2017c057097e0582016c0ef08a601b2014c5db0f4e1f648dc40278bb651c42c4858d0ae641e422740238a06058200bc08100b20ce4037400f801600441bf83610c72005c07f86cb0d92003c0118aa30019008e14194f908a63dbc01d81911f35003e000864f001e02a401080ad017e02dc0328263058a306425e856d0046029a007c5bf001e05bc09e826300b1003e013800f035e06c4023812a804f070409181b7008d003e12e85bf001e161c0318029038e011c092401780220dfc0008017004b006c2dd8d37103e1f640ba801d9a6e205c775830f14ba4504587401b8b7651c43fb86e300d64ff42ad40178a32193c141863902b22a8ca7c82a3001a531c02681930ae6005c00c80bd216a207c3ec858880330c3c598401788a60ccc0da803a8023026c05180112432207c3ec80110b92006a008c01100150056066831b0191002600580018d6e000400a8002800300640008439081e4bbc27b8163006a02cc07f40018072000c0008123033e02fc2df82630261000600185bb1a6e207c3ec801b000634dc40f87d9007200041be94dd001216eca388b3f167a2c3c00b8af88037007400140098506006c004845300063dec00081cf019602bc4d7401b801200662298439050603bc7cd40098002002465b8036801300240018e2f0b3e16b42ea85eb003206440c291fd000e127c01e81d50059001e14186c7000d006614185eb0b5a000400180091c5e193c34a801906aa185431182ad0036127c25b851b0d8e03848ed8e22803716ac2cf905720ce109477b946680330a0c00483570002000c7178177030221a403486b50d8e388a004d3290072000c048801b004a0d441a7828304b216b430a82ad005e084c0138cb7007e10e40048123026205f4027819e8013000c60c8d371602207c40b80090e8e006452e9163168100662ed801927d2021201fc18d15fa2be46988afa804f26e44ce93d9138d009635b800302ae005600a85bb1a6e207c3ec801da8e202ea00dd3290c9e1a5431c845d05d6418c8f780e30516169c2d6808d0da21b54013807b0736006c222817b004a0b9c00e4039850600e4187800280731adc00a837d0872537400080030bba00e409580ad02ba545418d80488073000c01c806922d2116c7bd8dd306d2068c01f8020807300e402180210b7e098c041404386d2372c7ad831b01ee00fe12d80668073068c7af80fa805b1adc0658014804b0d5c05c402386ca0882001c003004600946518b4f0a0617e456540258006156c01c800b005a000c1718439169e0094622856d0b0e338a01cc0390006156a01cc00317f6014c0018ceb010e00b65168003804618ac001802d1376205c8698eeb0072272c36282cb271a18244f789db0b5e01fc5204039804600b44dd88171dd620743d6881f0e8e000c198862b146e010c92280e90046272c9c689db1b4607f46d989b2805b002c016804516ba01140119219102e3bac40e87b50f5a00fc171802d00060cc431586c5271a180c01c8a0919de025424b40458046486440b8eeb21a620743da87ad007e0dfc17180030c56118c1768b450d8a4e343018ba108fa108c656403f805a008c90c881721a6011401f8c06808b008c90c88171dd6434c0168003066218ac1658aeb29b62d12016c0230006) (ReplayFast.packedGroup 4 0xa5c287400d84c606f40df80388013067c04b85b904c5001e009801500de015c2ed801b00ee002402c868d0522007409b800729f200342ad8405002e192403c8131271a098443687712a720c645bd8080802f015c037801b00ee016400e8007026e53e42ad8405039a0034283813100de016414885db00aa4e34436826709261dc43b78319025a077c83787a70fb2005c5bd8089089e162403c821d26fd0076148864506ce503c076401b803601640008137069250b4041401b8bb60a4400d81370262099c249850f13da020a00dc3670081004e00a8057002a0194009805903560154023836502610066004814a802b002c00c800102020a0c00e95af002a16ec00f801b06c21b2c7ba8f7116aa149c3f6401b804213fc00a85bb0d3e032c40b801b0b261774869821120422cea010ce551231007e00e864f0032146c00f83611caa012c0108f6f254e37dcab740219ede00c421d803507d205aa00fc001002a53a4012401dab5e000400a85bb097a19dc34f88210dce14bc0ed828300620dfc01240198002005400d821100322824012401980320c3c5aa4019861e297459d85bb0d3e205c869862b2042164c9f440158b760064005800129f2022c00a869f103e1f64a6f814b0b761a7c40f87d92ae2007200cc009003e040403e94f90121)) (q (ReplayFast.packedGroup 3 0x536c02787c521a6052483787a70fb21f34228852d003202840ed881503ae009c0d387a906d247d2004c015000e002400680ad0b7e000431b864f02460a0c07f8365001e15cc2c086732b1e424c015815d042e0dfc932400f86ca16fc0008005082e0ba494881fd295a17ec3a0812b0e9a0dfc6678f7f24f210dc72e400d80020014a7c85db001a536c202850304c61f142df906f0f4e1f6405f8089089e1624013809e801b06f40df819f01ae02da004c007002a000400294f9001a002400a8122801b3064003801500020014a7c84170bba0d94141800d015a024ca17815d001e3dfc7b58199032e39742a392790256) (ReplayFast.packedGroup 0 0x30022002c003801500020014a7c800902de04f42ed84050182))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27811 : (runProg 6 (evenMask 217) (s27811,get4 s27811 0) p27811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h24 h30 h32 h40 h46 h48 h64 h78 h86 h87 h96 h103 h106 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27811 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3832,(R (R Z7837 u40 40) u46 46),(R u1 Z11 1)⟩,⟨Z875,(R Z4974 u15 15),Z875,Z875⟩,⟨(R u53 Z1879 53),Z5475,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2921 57),(R Z6549 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4182 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R Z5086 u86 86),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R Z2162 u46 46),Z5672,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 Z3102 124),(R (R Z6978 u24 24) u46 46),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z517,(R Z4408 u120 120),Z517,Z517⟩,⟨Z1378,(R Z5202 u87 87),Z1378,Z1378⟩,⟨(R u48 Z2402 48),Z5827,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3378,(R Z7338 u24 24),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z686 78),Z4691,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1600 u87 87) u96 96),Z5326,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u124 Z2694 124),(R Z6253 u30 30),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3619,(R Z7657 u24 24),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z938,(R (R (R Z5008 u15 15) u103 103) u120 120),Z938,Z938⟩,⟨Z1951,(R Z5521 u103 103),Z1951,Z1951⟩,⟨(R u121 Z2943 121),(R Z6638 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z281,(R Z4245 u87 87),Z281,Z281⟩,⟨(R u121 Z1270 121),(R Z5110 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2222,(R (R Z5708 u103 103) u106 106),Z2222,Z2222⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7070 u24 24),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4516 u103 103) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1418 u60 60),(R (R Z5225 u87 87) u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2450 u112 112),Z5966,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3428,(R Z7445 u30 30),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4906 u15 15) u86 86),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u65 Z1703 65),(R (R Z5369 u103 103) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2738 117),(R Z6354 u24 24),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3677,(R (R (R Z7677 u24 24) u40 40) u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4068 u15 15),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z5032 u15 15) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1973,(R Z5543 u106 106),Z1973,Z1973⟩,⟨Z2999,(R (R Z6698 u46 46) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z372 68),(R Z4300 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1316,(R (R Z5146 u86 86) u103 103),Z1316,Z1316⟩,⟨(R u48 Z2247 48),(R Z5745 u103 103),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3237,(R (R Z7133 u30 30) u46 46),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4576 u106 106) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1475,(R (R Z5262 u87 87) u103 103),Z1475,Z1475⟩,⟨Z2560,Z6034,Z2560,Z2560⟩,⟨Z3527,(R Z7557 u46 46),Z3527,Z3527⟩⟩,⟨⟨Z745,(R (R (R Z4926 u15 15) u87 87) u103 103),Z745,Z745⟩,⟨Z1770,Z5407,Z1770,Z1770⟩,⟨(R u53 Z2758 53),Z6442,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3735,(R (R Z7742 u30 30) u40 40),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4116 u15 15),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),(R (R Z5064 u86 86) u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2086 57),(R Z5573 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3041 121),(R Z6824 u24 24),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4361,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1340,(R Z5170 u86 86),Z1340,Z1340⟩,⟨Z2328,(R Z5778 u106 106),Z2328,Z2328⟩,⟨Z3327,(R (R Z7237 u24 24) u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z634 78),Z4626,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1553,(R Z5291 u87 87),Z1553,Z1553⟩,⟨Z2622,Z6150,Z2622,Z2622⟩,⟨Z3577,(R Z7638 u24 24),Z3577,Z3577⟩⟩,⟨⟨(R u78 Z785 78),(R Z4952 u15 15),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u4 Z1833 4),Z5445,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2818 53),(R (R Z6489 u24 24) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3789,(R (R Z7783 u40 40) u46 46),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3839,(R Z7843 u46 46),(R u1 Z18 1)⟩,⟨Z888,(R (R Z4991 u15 15) u103 103),Z888,Z888⟩,⟨(R u53 Z1888 53),Z5486,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2928 57),(R Z6561 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4194 u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R Z5092 u86 86) u106 106),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2195,Z5678,Z2195,Z2195⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6995 u30 30) u40 40),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z529,Z4418,Z529,Z529⟩,⟨Z1386,(R Z5207 u87 87),Z1386,Z1386⟩,⟨(R u48 Z2407 48),(R Z5834 u120 120),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3386,(R (R Z7387 u40 40) u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z690 78),Z4702,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1612 32),Z5331,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2721 53),(R Z6289 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3635,(R (R Z7661 u24 24) u40 40),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3882,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z943,(R (R Z5015 u15 15) u106 106),Z943,Z943⟩,⟨Z1959,Z5527,Z1959,Z1959⟩,⟨(R u57 Z2951 57),(R (R Z6659 u40 40) u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R Z4252 u87 87),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨(R u121 Z1277 121),(R (R Z5127 u86 86) u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2228,(R Z5717 u103 103),Z2228,Z2228⟩,⟨Z3199,(R Z7095 u24 24),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4538 u103 103) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u124 Z1430 124),(R Z5230 u87 87),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),(R Z5982 u24 24),(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64)⟩,⟨Z3445,(R Z7457 u46 46),Z3445,Z3445⟩⟩,⟨⟨Z733,(R (R (R Z4911 u15 15) u86 86) u106 106),Z733,Z733⟩,⟨Z1729,(R Z5377 u106 106),Z1729,Z1729⟩,⟨(R u117 Z2742 117),(R Z6378 u40 40),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3686,(R (R Z7683 u24 24) u46 46),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4081 u15 15) u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1006 68),(R (R Z5043 u15 15) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1990,(R Z5550 u106 106),Z1990,Z1990⟩,⟨(R u57 Z3013 57),Z6726,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4311,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1322,(R (R Z5151 u86 86) u106 106),Z1322,Z1322⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z5752 u103 103),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3246,(R (R Z7162 u40 40) u64 64),Z3246,Z3246⟩⟩,⟨⟨Z619,(R Z4584 u106 106),Z619,Z619⟩,⟨Z1481,(R (R Z5267 u87 87) u103 103),Z1481,Z1481⟩,⟨Z2585,Z6058,Z2585,Z2585⟩,⟨Z3533,(R (R Z7572 u24 24) u40 40),Z3533,Z3533⟩⟩,⟨⟨Z749,(R (R Z4932 u15 15) u87 87),Z749,Z749⟩,⟨Z1789,(R Z5413 u120 120),Z1789,Z1789⟩,⟨(R u53 Z2762 53),(R (R Z6454 u24 24) u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3741,(R (R Z7754 u30 30) u40 40),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4126 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R (R Z5071 u86 86) u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2102 57),Z5580,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 Z3088 124),(R Z6839 u30 30),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z440,Z4366,Z440,Z440⟩,⟨Z1344,(R Z5182 u86 86),Z1344,Z1344⟩,⟨Z2339,(R (R Z5784 u106 106) u120 120),Z2339,Z2339⟩,⟨Z3339,(R Z7252 u30 30),Z3339,Z3339⟩⟩,⟨⟨Z639,(R Z4636 u120 120),Z639,Z639⟩,⟨(R u32 Z1558 32),(R (R Z5303 u87 87) u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2649,Z6174,Z2649,Z2649⟩,⟨Z3587,(R (R Z7642 u24 24) u64 64),Z3587,Z3587⟩⟩,⟨⟨(R u1 Z823 1),(R Z4958 u15 15),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1851 68),Z5453,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2822 53),(R Z6493 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3800,(R Z7791 u46 46),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z914,(R Z4997 u15 15),Z914,Z914⟩,⟨(R u117 Z1907 117),Z5497,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2932 121),(R Z6578 u40 40),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z225,(R (R Z4212 u87 87) u103 103),Z225,Z225⟩,⟨(R u57 Z1242 57),(R Z5100 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,Z5686,Z2210,Z2210⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7023 u40 40) u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z538,(R Z4476 u106 106),Z538,Z538⟩,⟨Z1390,(R (R Z5212 u87 87) u106 106),Z1390,Z1390⟩,⟨Z2415,(R Z5864 u120 120),Z2415,Z2415⟩,⟨Z3413,(R (R Z7424 u24 24) u30 30),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z694 78),Z4708,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R (R u32 (R Z1631 u24 24) 32) u64 64),Z5338,(R (R u32 (R Z1631 u24 24) 32) u64 64),(R (R u32 (R Z1631 u24 24) 32) u64 64)⟩,⟨(R u53 Z2726 53),(R Z6309 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3644,(R (R Z7667 u24 24) u40 40),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z968 u87 87),(R (R Z5020 u15 15) u106 106),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1964,(R (R Z5532 u103 103) u106 106),Z1964,Z1964⟩,⟨(R u57 Z2955 57),(R (R Z6669 u40 40) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4274 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,(R Z5132 u86 86),Z1288,Z1288⟩,⟨Z2236,(R Z5724 u103 103),Z2236,Z2236⟩,⟨Z3206,(R Z7111 u24 24),Z3206,Z3206⟩⟩,⟨⟨(R u4 Z566 4),(R Z4552 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1447,(R (R Z5247 u87 87) u103 103),Z1447,Z1447⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5994,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3489,(R Z7503 u24 24),Z3489,Z3489⟩⟩,⟨⟨Z737,(R (R Z4916 u15 15) u86 86),Z737,Z737⟩,⟨Z1744,Z5385,Z1744,Z1744⟩,⟨(R u117 Z2748 117),(R Z6402 u24 24),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3713,(R (R Z7691 u30 30) u40 40),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4088 u15 15),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),(R (R Z5052 u15 15) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2001 u40 40),(R Z5555 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6754 u30 30),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4328 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1329,(R Z5157 u86 86),Z1329,Z1329⟩,⟨(R Z2318 u46 46),(R Z5759 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3259,Z7197,Z3259,Z3259⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4592,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1497,(R (R Z5275 u87 87) u106 106),Z1497,Z1497⟩,⟨Z2605,(R Z6078 u40 40),Z2605,Z2605⟩,⟨Z3539,(R Z7582 u40 40),Z3539,Z3539⟩⟩,⟨⟨Z753,(R Z4937 u15 15),Z753,Z753⟩,⟨(R Z1814 u103 103),(R Z5420 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2787 117),(R Z6466 u24 24),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3761,(R (R Z7759 u30 30) u46 46),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4144 u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5076 u86 86),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u121 Z2126 121),(R (R Z5659 u103 103) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 Z3094 124),(R (R Z6873 u40 40) u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z464,Z4376,Z464,Z464⟩,⟨Z1349,(R (R Z5189 u86 86) u120 120),Z1349,Z1349⟩,⟨Z2346,Z5794,Z2346,Z2346⟩,⟨Z3353,(R Z7261 u46 46),Z3353,Z3353⟩⟩,⟨⟨Z645,Z4648,Z645,Z645⟩,⟨Z1566,(R (R Z5309 u87 87) u120 120),Z1566,Z1566⟩,⟨Z2665,(R Z6194 u30 30),Z2665,Z2665⟩,⟨Z3594,(R (R Z7647 u24 24) u30 30),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z843 65),(R Z4964 u15 15),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1859 68),(R (R Z5460 u103 103) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R (R Z2883 u24 24) u40 40) u64 64),(R Z6518 u46 46),(R (R (R Z2883 u24 24) u40 40) u64 64),(R (R (R Z2883 u24 24) u40 40) u64 64)⟩,⟨Z3808,(R Z7805 u40 40),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,(R (R (R Z5002 u15 15) u103 103) u106 106),Z922,Z922⟩,⟨Z1931,Z5502,Z1931,Z1931⟩,⟨(R u121 Z2937 121),(R Z6614 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4224 u87 87),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1253 57),(R (R Z5105 u86 86) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2217,Z5701,Z2217,Z2217⟩,⟨(R (R Z3179 u46 46) u64 64),Z7042,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z544,(R Z4498 u120 120),Z544,Z544⟩,⟨Z1394,(R Z5220 u87 87),Z1394,Z1394⟩,⟨Z2443,(R Z5914 u30 30),Z2443,Z2443⟩,⟨Z3422,(R Z7429 u24 24),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z698 78),Z4730,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u65 Z1692 65),Z5361,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2732 53),Z6330,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3651,(R (R Z7673 u24 24) u40 40),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4058 u15 15),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),(R Z5027 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1969,(R (R Z5538 u103 103) u120 120),Z1969,Z1969⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6678,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z365 68),Z4290,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1310 u30 30),(R (R Z5139 u86 86) u103 103),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2240,(R (R Z5739 u103 103) u120 120),Z2240,Z2240⟩,⟨(R Z3232 u64 64),(R Z7115 u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4566 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1470 u30 30),(R Z5257 u87 87),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6010,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3500,(R Z7510 u24 24),Z3500,Z3500⟩⟩,⟨⟨Z741,(R (R Z4921 u15 15) u87 87),Z741,Z741⟩,⟨(R Z1762 u106 106),(R Z5393 u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2754 53),Z6414,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3726,(R Z7723 u46 46),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4104 u15 15),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1023,(R (R Z5058 u86 86) u87 87),Z1023,Z1023⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z5561,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u121 Z3037 121),(R Z6794 u24 24),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4346,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,(R Z5163 u86 86),Z1336,Z1336⟩,⟨Z2322,(R Z5766 u106 106),Z2322,Z2322⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z7228 u24 24) u30 30),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u78 Z629 78),Z4613,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1533,(R Z5283 u87 87),Z1533,Z1533⟩,⟨Z2610,(R Z6122 u24 24),Z2610,Z2610⟩,⟨Z3566,(R (R Z7633 u24 24) u30 30),Z3566,Z3566⟩⟩,⟨⟨Z757,(R Z4947 u15 15),Z757,Z757⟩,⟨Z1818,Z5426,Z1818,Z1818⟩,⟨(R u53 Z2808 53),(R Z6474 u24 24),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3778,(R Z7772 u46 46),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4167 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1150 u24 24),(R Z5080 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2157 u46 46),(R Z5664 u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3098 124),Z6964,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z490 u106 106),Z4392,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1370,(R (R Z5197 u87 87) u103 103),Z1370,Z1370⟩,⟨(R u78 Z2384 78),(R Z5812 u120 120),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3372,(R (R Z7333 u24 24) u30 30),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z682 78),(R Z4680 u120 120),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1591,Z5321,Z1591,Z1591⟩,⟨Z2678,(R Z6218 u46 46),Z2678,Z2678⟩,⟨Z3613,(R Z7652 u24 24),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4969 u15 15) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1864 68),(R Z5468 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2916 57),(R Z6537 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3828,(R (R Z7833 u40 40) u46 46),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R (R (R Z7839 u40 40) u46 46) u64 64),(R u1 Z12 1)⟩,⟨Z877,(R (R Z4975 u15 15) u120 120),Z877,Z877⟩,⟨(R u53 Z1883 53),Z5479,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u57 Z2922 57),(R (R Z6553 u30 30) u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4186 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R Z5087 u86 86),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120)⟩,⟨Z2189,Z5674,Z2189,Z2189⟩,⟨(R u124 Z3103 124),(R (R Z6981 u24 24) u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z518 u15 15),Z4413,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1379,(R Z5203 u87 87),Z1379,Z1379⟩,⟨(R u48 Z2403 48),(R Z5828 u120 120),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3382,(R (R Z7342 u24 24) u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z687 78),(R Z4694 u120 120),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5328,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u124 Z2706 124),(R Z6270 u40 40),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3620,(R Z7658 u24 24),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,(R (R Z5010 u15 15) u103 103),Z940,Z940⟩,⟨Z1952,Z5523,Z1952,Z1952⟩,⟨(R u121 Z2944 121),(R Z6654 u40 40),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4246 u87 87),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1271 121),(R (R Z5111 u86 86) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,(R (R (R Z5713 u103 103) u106 106) u120 120),Z2224,Z2224⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z7071,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4520 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1423,(R Z5226 u87 87),Z1423,Z1423⟩,⟨(R (R Z2451 u103 103) u112 112),Z5970,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3430,(R (R Z7447 u30 30) u40 40),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4907 u15 15) u86 86),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1706,(R Z5371 u103 103),Z1706,Z1706⟩,⟨(R u117 Z2739 117),Z6358,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3680,(R (R Z7678 u24 24) u46 46),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4074 u15 15),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),(R Z5034 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1974,(R Z5546 u106 106),Z1974,Z1974⟩,⟨(R u57 Z3010 57),Z6702,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4306,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1317,(R (R Z5147 u86 86) u103 103),Z1317,Z1317⟩,⟨(R Z2266 u60 60),(R Z5746 u103 103),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3243,(R Z7141 u46 46),Z3243,Z3243⟩⟩,⟨⟨(R u68 Z590 68),(R Z4581 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1476,(R (R Z5263 u87 87) u103 103),Z1476,Z1476⟩,⟨Z2576,Z6046,Z2576,Z2576⟩,⟨Z3528,(R Z7567 u24 24),Z3528,Z3528⟩⟩,⟨⟨Z746,(R (R (R Z4927 u15 15) u87 87) u106 106),Z746,Z746⟩,⟨Z1782,(R Z5408 u120 120),Z1782,Z1782⟩,⟨(R u53 Z2759 53),(R Z6446 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3737,(R (R Z7744 u30 30) u46 46),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4120 u15 15),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1039 53),(R (R Z5065 u86 86) u87 87),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u57 Z2089 57),Z5576,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 Z3083 124),(R (R Z6825 u24 24) u46 46),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u65 Z430 65),Z4362,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R Z5171 u86 86),Z1341,Z1341⟩,⟨Z2332,(R (R Z5779 u106 106) u120 120),Z2332,Z2332⟩,⟨Z3331,(R Z7242 u40 40),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z635 78),Z4628,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1554 32),(R Z5298 u87 87),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2623,(R Z6154 u46 46),Z2623,Z2623⟩,⟨Z3582,(R (R Z7639 u24 24) u46 46),Z3582,Z3582⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4955 u15 15) u103 103),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u4 Z1834 4),Z5449,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2819 53),(R (R Z6490 u24 24) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3793,(R Z7784 u40 40),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z899,(R (R Z4992 u15 15) u106 106),Z899,Z899⟩,⟨(R u53 Z1891 53),Z5487,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2929 57),(R Z6562 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4198 u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5094 u86 86),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2196,Z5679,Z2196,Z2196⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6997 u30 30) u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z531,Z4420,Z531,Z531⟩,⟨Z1387,(R Z5208 u87 87),Z1387,Z1387⟩,⟨(R u48 Z2409 48),Z5856,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3388,(R Z7399 u24 24),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z691 78),Z4703,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R u32 (R (R Z1628 u24 24) u30 30) 32) u64 64),Z5332,(R (R u32 (R (R Z1628 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u30 30) 32) u64 64)⟩,⟨(R u53 Z2722 53),Z6294,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3639,(R (R Z7663 u24 24) u46 46),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3883,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u87 87),(R (R Z5016 u15 15) u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1961,(R Z5528 u120 120),Z1961,Z1961⟩,⟨(R u57 Z2952 57),(R Z6661 u40 40),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z332 u87 87) u103 103),Z4258,(R (R Z332 u87 87) u103 103),(R (R Z332 u87 87) u103 103)⟩,⟨(R u121 Z1279 121),(R (R Z5128 u86 86) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2232,(R Z5720 u103 103),Z2232,Z2232⟩,⟨Z3200,(R Z7107 u24 24),Z3200,Z3200⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4540 u103 103) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u124 Z1435 124),(R (R Z5231 u87 87) u120 120),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z5986,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3446,(R (R Z7478 u40 40) u64 64),Z3446,Z3446⟩⟩,⟨⟨Z734,(R (R Z4912 u15 15) u86 86),Z734,Z734⟩,⟨Z1734,(R (R Z5378 u106 106) u120 120),Z1734,Z1734⟩,⟨(R u117 Z2744 117),(R Z6386 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3707,(R (R (R Z7684 u24 24) u46 46) u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4082 u15 15) u106 106),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u68 Z1008 68),(R Z5045 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1992,Z5551,Z1992,Z1992⟩,⟨(R u57 Z3014 57),Z6734,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z384,Z4314,Z384,Z384⟩,⟨Z1325,(R (R (R Z5153 u86 86) u106 106) u120 120),Z1325,Z1325⟩,⟨Z2295,(R Z5753 u106 106),Z2295,Z2295⟩,⟨Z3247,(R Z7178 u30 30),Z3247,Z3247⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4585 u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1487,(R (R Z5269 u87 87) u106 106),Z1487,Z1487⟩,⟨Z2599,(R Z6061 u30 30),Z2599,Z2599⟩,⟨Z3534,(R (R Z7574 u24 24) u46 46),Z3534,Z3534⟩⟩,⟨⟨Z750,(R (R (R Z4933 u15 15) u87 87) u120 120),Z750,Z750⟩,⟨Z1791,(R Z5414 u120 120),Z1791,Z1791⟩,⟨(R u53 Z2763 53),(R Z6457 u24 24),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3756,(R (R (R Z7755 u30 30) u40 40) u46 46),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4130 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),(R (R Z5072 u86 86) u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2121 121),(R Z5582 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 Z3089 124),(R Z6840 u30 30),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z450,Z4367,Z450,Z450⟩,⟨Z1346,(R (R Z5183 u86 86) u120 120),Z1346,Z1346⟩,⟨Z2342,(R (R Z5785 u106 106) u120 120),Z2342,Z2342⟩,⟨Z3341,(R (R Z7253 u30 30) u46 46),Z3341,Z3341⟩⟩,⟨⟨Z640,Z4641,Z640,Z640⟩,⟨(R u32 Z1560 32),(R Z5305 u87 87),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2660,Z6182,Z2660,Z2660⟩,⟨Z3589,(R (R Z7643 u24 24) u30 30),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z825 1),(R Z4960 u15 15),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u68 Z1853 68),(R Z5455 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2843 117),(R Z6494 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3801,(R Z7797 u40 40),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z915 u86 86),(R (R Z4998 u15 15) u120 120),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u117 Z1914 117),Z5498,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2933 121),(R Z6586 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z228,(R (R Z4214 u87 87) u106 106),Z228,Z228⟩,⟨(R u57 Z1244 57),(R Z5101 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2212,(R Z5694 u120 120),Z2212,Z2212⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7024 u40 40),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z540,Z4478,Z540,Z540⟩,⟨Z1391,(R Z5214 u87 87),Z1391,Z1391⟩,⟨Z2418,(R Z5865 u120 120),Z2418,Z2418⟩,⟨Z3415,(R Z7426 u24 24),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z695 78),(R Z4714 u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1659,Z5339,Z1659,Z1659⟩,⟨(R u53 Z2728 53),(R Z6310 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3645,(R (R Z7669 u24 24) u46 46),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4050 u15 15) u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z969 u87 87),(R Z5021 u15 15),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1965,(R Z5533 u103 103),Z1965,Z1965⟩,⟨(R u57 Z2956 57),(R (R Z6670 u40 40) u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4275 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1296,(R (R Z5134 u86 86) u120 120),Z1296,Z1296⟩,⟨Z2237,(R (R Z5728 u103 103) u120 120),Z2237,Z2237⟩,⟨Z3207,(R (R Z7112 u24 24) u40 40),Z3207,Z3207⟩⟩,⟨⟨(R u68 Z574 68),(R Z4554 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1459,(R (R Z5248 u87 87) u106 106),Z1459,Z1459⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5998,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3491,(R Z7504 u24 24),Z3491,Z3491⟩⟩,⟨⟨Z738,(R (R (R Z4917 u15 15) u86 86) u120 120),Z738,Z738⟩,⟨Z1750,(R Z5386 u120 120),Z1750,Z1750⟩,⟨(R u117 Z2751 117),Z6406,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3718,(R Z7699 u40 40),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4092 u15 15),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1015 68),(R (R Z5053 u15 15) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z5557,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6767 u24 24),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4330 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1330,(R Z5159 u86 86),Z1330,Z1330⟩,⟨(R Z2319 u46 46),(R Z5760 u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3260,Z7220,Z3260,Z3260⟩⟩,⟨⟨(R u78 Z626 78),Z4604,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1498,(R (R Z5276 u87 87) u106 106),Z1498,Z1498⟩,⟨Z2607,(R Z6086 u46 46),Z2607,Z2607⟩,⟨Z3540,(R Z7599 u40 40),Z3540,Z3540⟩⟩,⟨⟨Z754,(R (R Z4942 u15 15) u106 106),Z754,Z754⟩,⟨Z1815,(R Z5421 u106 106),Z1815,Z1815⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z6469 u24 24) u40 40),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,⟨Z3762,(R Z7760 u30 30),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4148 u86 86) u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1101 u30 30),(R (R Z5077 u86 86) u103 103),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2128 121),(R Z5661 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 Z3095 124),(R Z6889 u24 24),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4380 u103 103),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1358,(R Z5192 u86 86),Z1358,Z1358⟩,⟨Z2347,Z5795,Z2347,Z2347⟩,⟨Z3355,(R Z7272 u40 40),Z3355,Z3355⟩⟩,⟨⟨Z651,Z4674,Z651,Z651⟩,⟨Z1568,(R Z5312 u87 87),Z1568,Z1568⟩,⟨Z2666,Z6206,Z2666,Z2666⟩,⟨Z3595,(R (R (R Z7648 u24 24) u30 30) u46 46),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z845 65),(R Z4965 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1860 68),(R Z5462 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R (R Z2884 u24 24) u40 40) u64 64),Z6526,(R (R (R Z2884 u24 24) u40 40) u64 64),(R (R (R Z2884 u24 24) u40 40) u64 64)⟩,⟨Z3823,(R Z7806 u40 40),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z928,(R (R Z5003 u15 15) u103 103),Z928,Z928⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5504 u120 120),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u121 Z2938 121),(R Z6626 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4230 u87 87),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1254 57),(R Z5106 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2219,(R Z5703 u120 120),Z2219,Z2219⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7043 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z545,(R Z4500 u120 120),Z545,Z545⟩,⟨(R u32 Z1395 32),(R Z5221 u87 87),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2446,Z5954,Z2446,Z2446⟩,⟨Z3424,(R (R Z7430 u24 24) u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z699 78),Z4732,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1694 65),Z5362,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2735 53),(R Z6334 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3671,(R (R (R Z7674 u24 24) u40 40) u46 46),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4060 u15 15),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),(R Z5028 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1970,(R Z5540 u103 103),Z1970,Z1970⟩,⟨(R u121 Z2977 121),Z6682,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4296,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1311 u30 30),(R (R Z5140 u86 86) u103 103),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2241,(R Z5741 u103 103),Z2241,Z2241⟩,⟨(R Z3233 u64 64),(R (R Z7117 u24 24) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4568 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1471 u30 30),(R (R (R Z5258 u87 87) u103 103) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6014 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3501,(R (R Z7511 u24 24) u64 64),Z3501,Z3501⟩⟩,⟨⟨Z742,(R (R Z4922 u15 15) u87 87),Z742,Z742⟩,⟨(R Z1763 u106 106),Z5395,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2755 53),Z6422,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3729,(R (R Z7735 u30 30) u40 40),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4106 u15 15) u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1027 53),(R (R Z5059 u86 86) u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z5562 u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u121 Z3038 121),(R (R Z6819 u24 24) u30 30),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4352,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,(R Z5164 u86 86),Z1337,Z1337⟩,⟨Z2323,(R Z5767 u106 106),Z2323,Z2323⟩,⟨Z3317,(R Z7229 u24 24),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z631 78),Z4615,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u78 Z1536 78),(R Z5284 u87 87),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2611,(R Z6129 u30 30),Z2611,Z2611⟩,⟨Z3568,(R Z7634 u24 24),Z3568,Z3568⟩⟩,⟨⟨Z758,(R (R Z4948 u15 15) u120 120),Z758,Z758⟩,⟨(R u4 Z1822 4),(R Z5427 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2809 53),(R (R Z6478 u24 24) u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3780,Z7773,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4168 u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1151 u24 24),(R Z5082 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2158 u46 46),(R (R Z5668 u106 106) u120 120),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3099 124),(R (R Z6972 u24 24) u30 30),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z493,Z4398,Z493,Z493⟩,⟨Z1373,(R (R Z5198 u87 87) u106 106),Z1373,Z1373⟩,⟨(R u78 Z2394 78),(R Z5813 u120 120),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3373,(R Z7334 u24 24),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z683 78),Z4686,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1592,Z5322,Z1592,Z1592⟩,⟨Z2679,Z6234,Z2679,Z2679⟩,⟨Z3614,(R (R Z7654 u24 24) u40 40),Z3614,Z3614⟩⟩,⟨⟨Z859,(R Z4970 u15 15),Z859,Z859⟩,⟨Z1865,(R (R Z5469 u106 106) u120 120),Z1865,Z1865⟩,⟨(R u57 Z2917 57),(R Z6541 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3829,(R Z7834 u40 40),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R Z7840 u40 40),(R u1 Z14 1)⟩,⟨Z882,(R Z4977 u15 15),Z882,Z882⟩,⟨(R u53 Z1885 53),Z5483,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2926 57),(R (R Z6554 u30 30) u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4188 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R (R Z1231 u86 86) u87 87) u120 120),(R Z5088 u86 86),(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R (R Z1231 u86 86) u87 87) u120 120)⟩,⟨Z2190,Z5675,Z2190,Z2190⟩,⟨(R u124 Z3104 124),(R Z6992 u30 30),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z525,Z4414,Z525,Z525⟩,⟨Z1381,(R (R Z5204 u87 87) u120 120),Z1381,Z1381⟩,⟨(R u48 Z2404 48),Z5831,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3384,(R (R Z7356 u30 30) u40 40),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z688 78),(R Z4695 u120 120),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5329 u103 103),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u124 Z2707 124),Z6274,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3632,(R (R Z7659 u24 24) u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z941,(R (R Z5011 u15 15) u103 103),Z941,Z941⟩,⟨Z1955,Z5524,Z1955,Z1955⟩,⟨(R u121 Z2945 121),(R (R Z6657 u40 40) u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4247 u87 87),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1274 121),(R Z5113 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2225,(R (R Z5715 u103 103) u106 106),Z2225,Z2225⟩,⟨Z3197,Z7077,Z3197,Z3197⟩⟩,⟨⟨(R u4 Z555 4),(R Z4524 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 Z1424 124),(R Z5227 u87 87),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z2452 u103 103) u112 112),Z5974,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3441,(R (R Z7449 u30 30) u46 46),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4909 u15 15) u86 86),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1712,(R Z5372 u103 103),Z1712,Z1712⟩,⟨(R u117 Z2740 117),(R Z6361 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3683,(R (R Z7681 u24 24) u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4076 u15 15),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5035 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1975,(R (R Z5547 u106 106) u120 120),Z1975,Z1975⟩,⟨(R u57 Z3011 57),(R Z6710 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4309,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1319,(R (R Z5148 u86 86) u106 106),Z1319,Z1319⟩,⟨(R u124 Z2276 124),(R (R Z5748 u103 103) u120 120),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3244,Z7142,Z3244,Z3244⟩⟩,⟨⟨(R u68 Z592 68),(R Z4582 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1478,(R (R (R Z5264 u87 87) u103 103) u120 120),Z1478,Z1478⟩,⟨Z2581,Z6050,Z2581,Z2581⟩,⟨Z3530,(R (R Z7568 u24 24) u30 30),Z3530,Z3530⟩⟩,⟨⟨Z747,(R (R Z4928 u15 15) u87 87),Z747,Z747⟩,⟨Z1787,Z5410,Z1787,Z1787⟩,⟨(R u53 Z2760 53),(R Z6450 u24 24),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3738,(R Z7749 u30 30),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4122 u86 86) u87 87),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1041 53),(R (R Z5067 u86 86) u87 87),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u57 Z2095 57),(R Z5577 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3084 124),(R (R Z6828 u24 24) u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u65 Z431 65),Z4363,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1342,(R (R Z5179 u86 86) u120 120),Z1342,Z1342⟩,⟨Z2334,(R Z5781 u106 106),Z2334,Z2334⟩,⟨Z3335,(R Z7250 u30 30),Z3335,Z3335⟩⟩,⟨⟨Z637,Z4632,Z637,Z637⟩,⟨(R u32 Z1555 32),(R Z5301 u87 87),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2635,Z6158,Z2635,Z2635⟩,⟨Z3585,(R Z7640 u24 24),Z3585,Z3585⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4956 u15 15) u106 106),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1838 4),(R Z5450 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2820 53),(R (R Z6491 u24 24) u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3794,(R Z7787 u46 46),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z911 u86 86),(R Z4993 u15 15),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 Z1903 117),Z5494,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2930 121),(R (R Z6565 u30 30) u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4206 u87 87),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1235,(R Z5096 u86 86),Z1235,Z1235⟩,⟨Z2198,(R Z5683 u120 120),Z2198,Z2198⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7000 u30 30) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z532,(R Z4472 u103 103),Z532,Z532⟩,⟨Z1388,(R Z5210 u87 87),Z1388,Z1388⟩,⟨Z2412,(R Z5858 u120 120),Z2412,Z2412⟩,⟨Z3390,(R Z7411 u24 24),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z692 78),Z4704,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5334,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u53 Z2724 53),(R Z6302 u24 24),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3641,(R Z7665 u24 24),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3884,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z966 u87 87),(R (R (R Z5017 u15 15) u106 106) u120 120),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1962,Z5530,Z1962,Z1962⟩,⟨(R u57 Z2953 57),(R Z6662 u40 40),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z333 u87 87) u103 103),Z4266,(R (R Z333 u87 87) u103 103),(R (R Z333 u87 87) u103 103)⟩,⟨(R u121 Z1280 121),(R Z5129 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,(R (R Z5721 u103 103) u120 120),Z2233,Z2233⟩,⟨Z3203,(R (R Z7108 u24 24) u30 30),Z3203,Z3203⟩⟩,⟨⟨(R u4 Z563 4),(R Z4546 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u124 Z1436 124),(R Z5233 u87 87),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64),(R Z5989 u30 30),(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64)⟩,⟨Z3481,(R Z7501 u24 24),Z3481,Z3481⟩⟩,⟨⟨Z735,(R (R Z4913 u15 15) u86 86),Z735,Z735⟩,⟨Z1735,(R Z5380 u106 106),Z1735,Z1735⟩,⟨(R u117 Z2745 117),Z6394,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3710,(R (R Z7686 u24 24) u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4083 u15 15) u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),(R (R Z5047 u15 15) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1995,Z5553,Z1995,Z1995⟩,⟨(R u57 Z3015 57),(R Z6736 u24 24),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z387,Z4322,Z387,Z387⟩,⟨Z1326,(R (R Z5155 u86 86) u106 106),Z1326,Z1326⟩,⟨Z2310,(R Z5755 u106 106),Z2310,Z2310⟩,⟨Z3256,(R Z7190 u24 24),Z3256,Z3256⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4587 u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1495,(R (R Z5271 u87 87) u106 106),Z1495,Z1495⟩,⟨Z2601,(R Z6062 u30 30),Z2601,Z2601⟩,⟨Z3536,(R Z7576 u24 24),Z3536,Z3536⟩⟩,⟨⟨Z751,(R (R Z4935 u15 15) u87 87),Z751,Z751⟩,⟨Z1805,Z5417,Z1805,Z1805⟩,⟨(R u117 Z2784 117),(R Z6458 u24 24),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3758,(R (R Z7756 u30 30) u40 40),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4133 u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5073 u86 86),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u121 Z2123 121),(R Z5583 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3090 124),(R (R Z6842 u30 30) u40 40),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z461 u14 14),Z4368,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1347,(R Z5185 u86 86),Z1347,Z1347⟩,⟨Z2344,(R Z5788 u106 106),Z2344,Z2344⟩,⟨Z3351,(R Z7254 u30 30),Z3351,Z3351⟩⟩,⟨⟨Z641,Z4643,Z641,Z641⟩,⟨(R u32 Z1562 32),(R Z5306 u87 87),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2661,(R Z6186 u24 24),Z2661,Z2661⟩,⟨Z3591,(R (R Z7644 u24 24) u30 30),Z3591,Z3591⟩⟩,⟨⟨Z833,(R Z4961 u15 15),Z833,Z833⟩,⟨(R u68 Z1854 68),(R Z5456 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2880 u40 40) u64 64),Z6498,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩,⟨Z3803,(R Z7803 u40 40),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z916 u86 86),(R Z5000 u15 15),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 Z1917 117),(R Z5499 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2934 121),Z6594,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z244,(R Z4218 u87 87),Z244,Z244⟩,⟨(R u57 Z1245 57),(R Z5103 u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2215,Z5697,Z2215,Z2215⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7026 u40 40) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z541,Z4480,Z541,Z541⟩,⟨Z1392,(R Z5216 u87 87),Z1392,Z1392⟩,⟨Z2439,Z5868,Z2439,Z2439⟩,⟨Z3417,(R Z7427 u24 24),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z696 78),(R Z4718 u120 120),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u1 Z1663 1),Z5354,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2729 53),Z6318,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3647,(R Z7671 u24 24),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4052 u15 15) u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,(R Z5024 u15 15),Z970,Z970⟩,⟨Z1967,(R Z5534 u103 103),Z1967,Z1967⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6673 u46 46),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u4 Z345 4),Z4280,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1302,(R Z5137 u86 86),Z1302,Z1302⟩,⟨Z2238,(R Z5730 u103 103),Z2238,Z2238⟩,⟨Z3209,(R Z7113 u24 24),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z577 68),(R Z4556 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1464,(R Z5249 u87 87),Z1464,Z1464⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6002,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3495,(R (R Z7506 u24 24) u40 40),Z3495,Z3495⟩⟩,⟨⟨Z739,(R (R Z4919 u15 15) u86 86),Z739,Z739⟩,⟨(R Z1760 u106 106),Z5388,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2752 117),(R Z6409 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3719,Z7715,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4098 u15 15),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),(R Z5056 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2078 u103 103) u112 112),Z5558,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z6778 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u65 Z415 65),Z4336,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,(R Z5160 u86 86),Z1331,Z1331⟩,⟨(R Z2320 u46 46),(R Z5762 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3263,(R Z7221 u40 40),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z627 78),(R Z4606 u120 120),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1499,(R Z5277 u87 87),Z1499,Z1499⟩,⟨Z2608,Z6094,Z2608,Z2608⟩,⟨Z3563,Z7615,Z3563,Z3563⟩⟩,⟨⟨Z755,(R Z4943 u15 15),Z755,Z755⟩,⟨(R Z1816 u103 103),Z5422,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2806,(R (R Z6470 u24 24) u40 40),Z2806,Z2806⟩,⟨Z3763,(R (R Z7763 u30 30) u46 46),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4165 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1143,(R (R Z5078 u86 86) u106 106),Z1143,Z1143⟩,⟨(R Z2131 u106 106),(R Z5662 u103 103),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z3096 124),(R Z6934 u24 24),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4382 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1363,(R Z5193 u87 87),Z1363,Z1363⟩,⟨Z2382,(R Z5807 u120 120),Z2382,Z2382⟩,⟨Z3357,(R Z7280 u40 40),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z679 78),Z4676,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1571,(R Z5316 u103 103),Z1571,Z1571⟩,⟨Z2667,(R Z6210 u40 40),Z2667,Z2667⟩,⟨Z3596,(R (R Z7649 u24 24) u30 30),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z849 65),(R Z4967 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1862 68),(R Z5465 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u64 64),(R Z6533 u30 30),(R (R (R Z2885 u24 24) u40 40) u64 64),(R (R (R Z2885 u24 24) u40 40) u64 64)⟩,⟨Z3826,(R (R Z7819 u40 40) u46 46),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z930,(R (R Z5004 u15 15) u103 103),Z930,Z930⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5505 u120 120),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u121 Z2939 121),(R Z6630 u40 40),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4234 u87 87),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1265 121),(R Z5107 u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2220,(R Z5704 u120 120),Z2220,Z2220⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7048,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z546,Z4506,Z546,Z546⟩,⟨(R u32 Z1400 32),(R Z5223 u87 87),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2448 u103 103) u112 112),Z5958,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3425,(R Z7431 u24 24),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z700 78),(R (R (R Z4904 u15 15) u86 86) u87 87),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u65 Z1698 65),(R (R Z5363 u103 103) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2736 53),Z6342,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3674,(R (R Z7675 u24 24) u40 40),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4064 u15 15),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),(R Z5030 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1971,(R Z5541 u103 103),Z1971,Z1971⟩,⟨(R u121 Z2979 121),(R Z6690 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4297 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1313 u30 30),(R (R Z5142 u86 86) u103 103),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2242,(R Z5742 u103 103),Z2242,Z2242⟩,⟨(R Z3234 u64 64),(R (R Z7131 u30 30) u40 40),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4572 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1472 u30 30),(R (R Z5259 u87 87) u103 103),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6018,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3505,(R (R Z7525 u30 30) u40 40),Z3505,Z3505⟩⟩,⟨⟨Z743,(R (R Z4923 u15 15) u87 87),Z743,Z743⟩,⟨(R Z1764 u106 106),Z5396,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2756 53),(R Z6426 u40 40),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3732,(R (R Z7737 u30 30) u46 46),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4108 u15 15) u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z5062 u86 86) u87 87) u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2082 u112 112) u120 120),Z5564,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z3039 121),(R Z6820 u24 24),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4354 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,(R Z5166 u86 86),Z1338,Z1338⟩,⟨Z2325,(R (R Z5775 u106 106) u120 120),Z2325,Z2325⟩,⟨Z3319,(R (R Z7232 u24 24) u40 40),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z632 78),Z4616,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1545 78),(R (R Z5288 u87 87) u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2613,(R Z6130 u30 30),Z2613,Z2613⟩,⟨Z3574,(R Z7635 u24 24),Z3574,Z3574⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z4950 u15 15),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u4 Z1827 4),Z5429,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2810 53),(R Z6482 u24 24),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3782,(R Z7778 u46 46),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4174 u86 86) u120 120),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1153 u24 24),(R Z5083 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2159 u46 46),(R Z5670 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3100 124),(R Z6974 u24 24),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z514 u15 15),Z4402,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1375,(R Z5199 u87 87),Z1375,Z1375⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z5824 u120 120),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3375,(R Z7335 u24 24),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z684 78),Z4689,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1595,(R Z5323 u120 120),Z1595,Z1595⟩,⟨(R Z2690 u60 60),(R Z6246 u24 24),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3615,(R Z7655 u24 24),Z3615,Z3615⟩⟩,⟨⟨Z864,(R Z4971 u15 15),Z864,Z864⟩,⟨Z1871,(R Z5471 u106 106),Z1871,Z1871⟩,⟨(R u57 Z2918 57),(R (R Z6545 u30 30) u40 40),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3830,(R Z7835 u40 40),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R (R Z7841 u40 40) u64 64),(R u1 Z15 1)⟩,⟨Z885,(R Z4978 u15 15),Z885,Z885⟩,⟨(R u53 Z1887 53),(R Z5484 u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u57 Z2927 57),(R Z6557 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4190 u87 87),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R Z5090 u86 86),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120)⟩,⟨Z2194,(R Z5676 u120 120),Z2194,Z2194⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6993 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z526,Z4415,Z526,Z526⟩,⟨Z1384,(R Z5206 u87 87),Z1384,Z1384⟩,⟨(R u48 Z2406 48),(R Z5833 u120 120),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3385,(R Z7385 u40 40),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z689 78),(R Z4696 u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5330 u106 106),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R Z2715 u120 120),Z6282,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3633,(R Z7660 u24 24),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z942,(R (R Z5013 u15 15) u106 106),Z942,Z942⟩,⟨Z1957,Z5526,Z1957,Z1957⟩,⟨Z2946,(R (R Z6658 u40 40) u46 46),Z2946,Z2946⟩⟩,⟨⟨(R Z329 u103 103),(R Z4250 u87 87),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u121 Z1276 121),(R Z5114 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,(R (R Z5716 u103 103) u106 106),Z2226,Z2226⟩,⟨Z3198,(R Z7085 u30 30),Z3198,Z3198⟩⟩,⟨⟨(R u4 Z557 4),(R Z4536 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u124 Z1429 124),(R Z5229 u87 87),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u48 Z2461 48),Z5978,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3443,(R Z7455 u40 40),Z3443,Z3443⟩⟩,⟨⟨Z732,(R (R (R Z4910 u15 15) u86 86) u103 103),Z732,Z732⟩,⟨Z1720,(R Z5374 u106 106),Z1720,Z1720⟩,⟨(R u117 Z2741 117),(R Z6362 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3684,(R (R Z7682 u24 24) u46 46),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4080 u15 15) u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5042 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1976,(R Z5549 u106 106),Z1976,Z1976⟩,⟨(R u57 Z3012 57),(R Z6719 u24 24),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4310,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1320,(R (R Z5149 u86 86) u106 106),Z1320,Z1320⟩,⟨(R u124 Z2278 124),(R (R Z5749 u103 103) u120 120),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3245,(R Z7160 u40 40),Z3245,Z3245⟩⟩,⟨⟨Z599,(R Z4583 u106 106),Z599,Z599⟩,⟨Z1479,(R (R Z5266 u87 87) u103 103),Z1479,Z1479⟩,⟨Z2582,(R Z6054 u24 24),Z2582,Z2582⟩,⟨Z3531,(R Z7570 u24 24),Z3531,Z3531⟩⟩,⟨⟨Z748,(R (R Z4931 u15 15) u87 87),Z748,Z748⟩,⟨Z1788,Z5411,Z1788,Z1788⟩,⟨(R u53 Z2761 53),(R (R Z6453 u24 24) u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3739,(R Z7751 u30 30),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4125 u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z5069 u86 86) u87 87) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u57 Z2100 57),Z5579,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 Z3085 124),(R Z6829 u30 30),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z436,Z4364,Z436,Z436⟩,⟨Z1343,(R Z5181 u86 86),Z1343,Z1343⟩,⟨Z2336,(R Z5782 u106 106),Z2336,Z2336⟩,⟨Z3337,(R (R Z7251 u30 30) u40 40),Z3337,Z3337⟩⟩,⟨⟨Z638,(R Z4634 u120 120),Z638,Z638⟩,⟨(R u32 Z1557 32),(R Z5302 u87 87),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2639,Z6162,Z2639,Z2639⟩,⟨Z3586,(R Z7641 u24 24),Z3586,Z3586⟩⟩,⟨⟨(R u1 Z814 1),(R Z4957 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),Z5452,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2821 53),(R (R Z6492 u24 24) u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3799,Z7788,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z913 u86 86),(R Z4996 u15 15),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1905 117),(R Z5495 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2931 121),(R Z6577 u40 40),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4210 u87 87) u103 103),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1239 57),(R (R Z5098 u86 86) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z5685,Z2207,Z2207⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7010 u40 40),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z535,(R Z4474 u106 106),Z535,Z535⟩,⟨Z1389,(R (R Z5211 u87 87) u103 103),Z1389,Z1389⟩,⟨Z2413,(R Z5859 u120 120),Z2413,Z2413⟩,⟨Z3412,(R Z7423 u24 24),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z693 78),Z4706,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),(R Z5336 u120 120),(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64)⟩,⟨(R u53 Z2725 53),Z6306,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3642,(R (R Z7666 u24 24) u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3885,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z967,(R (R Z5019 u15 15) u106 106),Z967,Z967⟩,⟨Z1963,Z5531,Z1963,Z1963⟩,⟨(R u57 Z2954 57),(R Z6666 u40 40),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z334,(R Z4272 u103 103),Z334,Z334⟩,⟨Z1282,(R Z5130 u86 86),Z1282,Z1282⟩,⟨Z2234,(R Z5723 u103 103),Z2234,Z2234⟩,⟨Z3205,(R Z7109 u24 24),Z3205,Z3205⟩⟩,⟨⟨(R u4 Z564 4),(R Z4548 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1441 u96 96),(R Z5234 u87 87),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R u48 (R (R Z2480 u40 40) u46 46) 48) u64 64),(R Z5990 u30 30),(R (R u48 (R (R Z2480 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u40 40) u46 46) 48) u64 64)⟩,⟨Z3488,(R (R Z7502 u24 24) u30 30),Z3488,Z3488⟩⟩,⟨⟨Z736,(R (R Z4915 u15 15) u86 86),Z736,Z736⟩,⟨Z1736,(R Z5381 u106 106),Z1736,Z1736⟩,⟨(R u117 Z2747 117),(R Z6398 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3712,(R (R Z7687 u24 24) u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4084 u15 15) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),(R Z5049 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1998 u40 40),Z5554,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6740,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u1 Z389 1),Z4324,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,(R (R Z5156 u86 86) u106 106),Z1328,Z1328⟩,⟨(R Z2316 u46 46),(R (R Z5757 u106 106) u120 120),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3258,Z7191,Z3258,Z3258⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4588 u106 106),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1496,(R (R (R Z5273 u87 87) u106 106) u120 120),Z1496,Z1496⟩,⟨Z2602,Z6074,Z2602,Z2602⟩,⟨Z3538,(R (R Z7577 u24 24) u64 64),Z3538,Z3538⟩⟩,⟨⟨Z752,(R (R Z4936 u15 15) u87 87),Z752,Z752⟩,⟨(R Z1813 u103 103),Z5419,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2785 117),(R Z6462 u24 24),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3759,(R (R Z7757 u30 30) u40 40),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4134 u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5074 u86 86),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u121 Z2125 121),(R (R Z5653 u103 103) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3091 124),(R (R Z6847 u30 30) u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z462 u14 14),Z4374,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1348,(R Z5186 u86 86),Z1348,Z1348⟩,⟨Z2345,(R Z5792 u120 120),Z2345,Z2345⟩,⟨Z3352,(R Z7259 u40 40),Z3352,Z3352⟩⟩,⟨⟨Z644,Z4644,Z644,Z644⟩,⟨Z1564,(R (R Z5308 u87 87) u120 120),Z1564,Z1564⟩,⟨Z2663,(R Z6193 u30 30),Z2663,Z2663⟩,⟨Z3593,(R (R (R Z7646 u24 24) u30 30) u40 40),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4962 u15 15) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1857 68),(R Z5458 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2881 u24 24) u64 64),(R Z6510 u40 40),(R (R Z2881 u24 24) u64 64),(R (R Z2881 u24 24) u64 64)⟩,⟨Z3806,(R (R Z7804 u40 40) u46 46),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R Z5001 u15 15),Z917,Z917⟩,⟨Z1924,Z5501,Z1924,Z1924⟩,⟨(R u121 Z2936 121),Z6610,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4220 u87 87),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1248 57),(R (R Z5104 u86 86) u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,(R Z5698 u120 120),Z2216,Z2216⟩,⟨Z3158,Z7038,Z3158,Z3158⟩⟩,⟨⟨Z543,Z4484,Z543,Z543⟩,⟨Z1393,(R (R Z5218 u87 87) u120 120),Z1393,Z1393⟩,⟨Z2440,(R Z5871 u120 120),Z2440,Z2440⟩,⟨Z3420,(R (R Z7428 u24 24) u40 40),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z697 78),(R Z4720 u120 120),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u65 Z1689 65),(R Z5359 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2731 53),(R Z6326 u40 40),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3649,(R (R Z7672 u24 24) u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4054 u15 15) u87 87),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z5025 u15 15) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1968,(R Z5537 u103 103),Z1968,Z1968⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6674 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z361 68),Z4284,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1308,(R (R (R Z5138 u86 86) u103 103) u106 106),Z1308,Z1308⟩,⟨Z2239,(R Z5731 u103 103),Z2239,Z2239⟩,⟨Z3211,(R (R Z7114 u24 24) u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z580 68),(R Z4560 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1469 u30 30),(R Z5256 u87 87),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6006 u40 40),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3498,(R (R Z7508 u24 24) u46 46),Z3498,Z3498⟩⟩,⟨⟨Z740,(R (R Z4920 u15 15) u86 86),Z740,Z740⟩,⟨Z1761,Z5389,Z1761,Z1761⟩,⟨Z2753,(R Z6410 u30 30),Z2753,Z2753⟩,⟨Z3721,(R Z7720 u40 40),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4100 u15 15),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1018,(R (R Z5057 u86 86) u87 87),Z1018,Z1018⟩,⟨(R (R Z2079 u103 103) u120 120),Z5560,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z3036 121),(R Z6781 u24 24),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4340,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1335,(R (R Z5161 u86 86) u120 120),Z1335,Z1335⟩,⟨Z2321,(R (R Z5764 u106 106) u120 120),Z2321,Z2321⟩,⟨(R u124 Z3291 124),(R Z7227 u24 24),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4608 u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u78 Z1532 78),(R Z5280 u87 87),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2609,Z6110,Z2609,Z2609⟩,⟨Z3564,(R Z7620 u40 40),Z3564,Z3564⟩⟩,⟨⟨Z756,(R Z4946 u15 15),Z756,Z756⟩,⟨(R Z1817 u103 103),Z5423,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2807 53),(R (R Z6471 u24 24) u40 40),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3775,(R (R Z7768 u30 30) u64 64),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z175,(R Z4166 u86 86),Z175,Z175⟩,⟨Z1146,(R Z5079 u86 86),Z1146,Z1146⟩,⟨Z2151,(R Z5663 u106 106),Z2151,Z2151⟩,⟨(R u124 Z3097 124),(R Z6961 u30 30),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z478 78),Z4388,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1364,(R Z5194 u87 87),Z1364,Z1364⟩,⟨(R u78 Z2383 78),Z5809,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3359,(R (R Z7282 u40 40) u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z681 78),(R Z4678 u120 120),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1579 u15 15),(R Z5317 u106 106),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2672,Z6214,Z2672,Z2672⟩,⟨Z3610,(R (R (R Z7651 u24 24) u30 30) u64 64),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4968 u15 15) u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1863 68),(R Z5467 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2914 57),(R Z6534 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3827,(R Z7820 u40 40),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,(R (R Z5007 u15 15) u103 103),Z935,Z935⟩,⟨(R Z1949 u46 46),Z5508,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2942 121),Z6634,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4238 u87 87) u120 120),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 Z1268 121),(R Z5109 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2221,Z5707,Z2221,Z2221⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7056 u24 24),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4512,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1406 32),(R (R Z5224 u87 87) u103 103),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2449 u103 103) u112 112),Z5962,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3427,(R (R Z7433 u24 24) u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4905 u15 15) u86 86),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u65 Z1700 65),(R Z5368 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2737 117),Z6350,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3675,(R (R Z7676 u24 24) u40 40),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4066 u15 15),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),(R Z5031 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1972,(R Z5542 u106 106),Z1972,Z1972⟩,⟨(R u121 Z2981 121),(R Z6694 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4298 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1315,(R (R (R Z5144 u86 86) u103 103) u120 120),Z1315,Z1315⟩,⟨(R u48 Z2243 48),(R (R Z5743 u103 103) u120 120),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3235 u64 64),(R Z7132 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4574 u106 106) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1474,(R (R Z5260 u87 87) u103 103),Z1474,Z1474⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6022,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3506,(R (R Z7530 u30 30) u64 64),Z3506,Z3506⟩⟩,⟨⟨Z744,(R (R Z4925 u15 15) u87 87),Z744,Z744⟩,⟨Z1765,(R Z5404 u120 120),Z1765,Z1765⟩,⟨(R u53 Z2757 53),(R Z6434 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3733,(R Z7738 u30 30),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4114 u15 15),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1036 53),(R (R (R Z5063 u86 86) u87 87) u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2083,Z5565,Z2083,Z2083⟩,⟨(R u121 Z3040 121),(R (R Z6823 u24 24) u40 40),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4356 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1339,(R (R Z5168 u86 86) u120 120),Z1339,Z1339⟩,⟨Z2326,(R Z5777 u106 106),Z2326,Z2326⟩,⟨Z3323,(R (R Z7234 u24 24) u46 46),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z633 78),Z4620,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5290 u87 87),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2621,(R Z6146 u40 40),Z2621,Z2621⟩,⟨Z3575,(R (R Z7637 u24 24) u40 40),Z3575,Z3575⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z4951 u15 15),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u4 Z1828 4),Z5430,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2817 53),(R Z6486 u24 24),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3787,(R Z7782 u40 40),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4176 u86 86) u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1154 u24 24),(R (R Z5084 u86 86) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2161 u46 46),(R Z5671 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3101 124),(R (R Z6976 u24 24) u40 40),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4406 u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1377,(R Z5200 u87 87),Z1377,Z1377⟩,⟨Z2401,Z5826,Z2401,Z2401⟩,⟨Z3376,(R (R Z7337 u24 24) u40 40),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z685 78),Z4690,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1598,Z5325,Z1598,Z1598⟩,⟨(R Z2692 u60 60),Z6249,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3617,(R (R Z7656 u24 24) u46 46),Z3617,Z3617⟩⟩,⟨⟨Z869,(R Z4973 u15 15),Z869,Z869⟩,⟨(R u53 Z1874 53),(R Z5472 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2920 57),(R (R Z6546 u30 30) u40 40),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3831,(R (R Z7836 u40 40) u64 64),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27811 ok27811)
