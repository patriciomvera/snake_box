import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s37692 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309875) (lf 846773496901402644) (lf 90117)) (node (lf 11476967587) (lf 1035941173053407310) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705591) (lf 8486484157588052852788) (lf 69823216705591) (lf 69823216705591)) (node (lf 827491) (lf 124804502618132) (lf 827491) (lf 827491))) (node (node (lf 1646737) (lf 3490139) (lf 82469681070102) (lf 1646737)) (node (lf 11611234467) (lf 139647037456496) (lf 11611234467) (lf 11611234467)) (node (lf 127008023109831) (lf 918836586081779770) (lf 127008023109831) (lf 127008023109831)) (node (lf 1663147) (lf 828759096714264624) (lf 1663147) (lf 1663147))) (node (node (lf 14027071633) (lf 9060614149) (lf 882795693092667428) (lf 14027071633)) (node (lf 11879678096) (lf 1144027565653999694) (lf 11879678096) (lf 11879678096)) (node (lf 52232104501263) (lf 9372081008709192351820) (lf 52232104501263) (lf 52232104501263)) (node (lf 974935) (lf 124808529166416) (lf 974935) (lf 974935))) (node (node (lf 12416458905) (lf 837769595174993974) (lf 882806688208945208) (lf 12416458905)) (node (lf 100617327796375) (lf 981879282807242796) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 9372081016405773746266) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3514795) (lf 6789077437138304417806) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 3522875) (lf 828743701605318676) (lf 1335431)) (node (lf 125906229436579) (lf 8926396500) (lf 125906229436579) (lf 125906229436579)) (node (lf 3825606689) (lf 8412553067204515938358) (lf 3825606689) (lf 3825606689)) (node (lf 1062975421309026468) (lf 1022405086678351898) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 13624254603) (lf 3457383) (lf 1153035864151556122) (lf 13624254603)) (node (lf 95119232770189) (lf 1144008873956327468) (lf 95119232770189) (lf 95119232770189)) (node (lf 729161) (lf 963872582355566650) (lf 729161) (lf 729161)) (node (lf 16980484301) (lf 124806381682736) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013756563) (lf 119857371365383) (lf 7231952435987167510576) (lf 12013756563)) (node (lf 12282388643) (lf 1135026963469008986) (lf 12282388643) (lf 12282388643)) (node (lf 1071971074416623758) (lf 1026933972255146062) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 729145) (lf 5903624713299868942348) (lf 729145) (lf 729145))) (node (node (lf 12550627467) (lf 927843786880041018) (lf 140750777450566) (lf 12550627467)) (node (lf 3825639449) (lf 9298194935630231552044) (lf 3825639449) (lf 3825639449)) (node (lf 1108003719927611542) (lf 1022401787203895308) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211535) (lf 747675609777618958) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1351813) (lf 3211591) (lf 6493974572352735019030) (lf 1351813)) (node (lf 127005875298467) (lf 1026940570868416602) (lf 127005875298467) (lf 127005875298467)) (node (lf 1613893) (lf 927841586313281590) (lf 1613893) (lf 1613893)) (node (lf 843849) (lf 1022418281220735008) (lf 843849) (lf 843849))) (node (node (lf 11611021453) (lf 3391859) (lf 7674674284960909033504) (lf 11611021453)) (node (lf 8707709976289488437388) (lf 100066162016310) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198019) (lf 1144016568390123578) (lf 13893198019) (lf 13893198019)) (node (lf 17114718415) (lf 140749837197368) (lf 17114718415) (lf 17114718415))) (node (node (lf 84023517546404981246148614) (lf 810742499986800684) (lf 855780692532379696) (lf 84023517546404981246148614)) (node (lf 103915996995733) (lf 810742496564248620) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107603027) (lf 1135026961187029076) (lf 6107603027) (lf 6107603027)) (node (lf 208915598770268) (lf 6789194529629104635916) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 12684894349) (lf 1135009369000722437) (lf 891820484667686980) (lf 12684894349)) (node (lf 11585104751532957843482) (lf 7600896326860307644468) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357961290) (lf 1022398488803180558) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195163) (lf 855762000834707470) (lf 3195163) (lf 3195163)))) (node (node (node (lf 335889) (lf 3375445) (lf 792716003963699222) (lf 335889)) (node (lf 466985) (lf 1135032458745249799) (lf 466985) (lf 466985)) (node (lf 1630279) (lf 8486529194683838267446) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 936838889090973732) (lf 909355) (lf 909355))) (node (node (lf 3288473615) (lf 3391869) (lf 7674737335355692335136) (lf 3288473615)) (node (lf 1450033) (lf 1144016570537721914) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 963882477960216652) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 17181925564) (lf 2007219) (lf 2007219))) (node (node (lf 1677910037) (lf 98961684070405) (lf 96763332231216) (lf 1677910037)) (node (lf 34638441930791) (lf 8043618180232095678508) (lf 34638441930791) (lf 34638441930791)) (node (lf 51133264076869) (lf 1026938370301657174) (lf 51133264076869) (lf 51133264076869)) (node (lf 141304358887615) (lf 882782498953134092) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 105014032031887) (lf 1035940073541779532) (lf 114355518275664) (lf 105014032031887)) (node (lf 12685107373) (lf 9371864822732938641460) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451407) (lf 124804099981326) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162407) (lf 78071634558990) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548871) (lf 3473717) (lf 7674638249566820237332) (lf 548871)) (node (lf 8338730055520019054755) (lf 1135020364855738446) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551866551) (lf 8486529193584326639668) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876195) (lf 1022405086409916438) (lf 1876195) (lf 1876195))) (node (node (lf 7379454317793767374980) (lf 3244383) (lf 7231844337501482516506) (lf 7379454317793767374980)) (node (lf 12550758539) (lf 810742501530304556) (lf 12550758539) (lf 12550758539)) (node (lf 8486466157489772093574) (lf 8486430117691059191866) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389533805) (lf 1022421580829409328) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812111379) (lf 98966650806324) (lf 1153018272770555942) (lf 1812111379)) (node (lf 3691421747) (lf 126454441230420) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644899552838074382) (lf 1035941170838667342) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523800631) (lf 140752723837016) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738707987) (lf 1026920779524898870) (lf 936849883871707192) (lf 50031738707987)) (node (lf 9076653869361651925158) (lf 1144008871808499756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 1135032458745348196) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211529) (lf 1153003977508569102) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3440961) (lf 140750106034196) (lf 1597579)) (node (lf 125906229502117) (lf 138546787287047) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441185969377509408) (lf 9371783759039157452854) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 7986864231) (lf 1022413882771505178) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476885643) (lf 3359083) (lf 1153012774809681952) (lf 11476885643)) (node (lf 103915728511117) (lf 927840489888661556) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 8486484160886587736122) (lf 14027399365) (lf 14027399365)) (node (lf 7584211047) (lf 140754334122032) (lf 7584211047) (lf 7584211047))) (node (node (lf 46732801122323) (lf 10604290160) (lf 828759094768107568) (lf 46732801122323)) (node (lf 6863008549520194945170) (lf 1135032461027147876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434569) (lf 1135020364117442638) (lf 62127843434569) (lf 62127843434569)) (node (lf 1007707) (lf 7674512144379207122956) (lf 1007707) (lf 1007707))) (node (node (lf 120407194820755) (lf 981886982274367546) (lf 17181409372) (lf 120407194820755)) (node (lf 101717107974313) (lf 6863008549512073887796) (lf 101717107974313) (lf 101717107974313)) (node (lf 5973385241) (lf 1022413881831981068) (lf 5973385241) (lf 5973385241)) (node (lf 3178773) (lf 7674638246268285353998) (lf 3178773) (lf 3178773)))) (node (node (node (lf 188423) (lf 3342663) (lf 6493992586751244533782) (lf 188423)) (node (lf 1035927981128999046) (lf 119855693824090) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 55531042086981) (lf 1035927976699134006) (lf 55531042086981) (lf 55531042086981)) (node (lf 827465) (lf 1022425977802244128) (lf 827465) (lf 827465))) (node (node (lf 5301739535) (lf 3539315) (lf 855787294031331360) (lf 5301739535)) (node (lf 4228259879) (lf 1035927980457377846) (lf 4228259879) (lf 4228259879)) (node (lf 14698504331) (lf 8486430127586663841868) (lf 14698504331) (lf 14698504331)) (node (lf 1007735) (lf 124807724630084) (lf 1007735) (lf 1007735))) (node (node (lf 118208171548823) (lf 1026915282100977708) (lf 882802290162434096) (lf 118208171548823)) (node (lf 134702859493557) (lf 810742498443296812) (lf 134702859493557) (lf 134702859493557)) (node (lf 6107586627) (lf 1135032458745249876) (lf 6107586627) (lf 6107586627)) (node (lf 9445872513900345131196) (lf 7969786150348663422988) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103364831690900) (lf 1144016568389681157) (lf 140750642446404) (lf 103364831690900)) (node (lf 105016045559963) (lf 8412553066105004310580) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825607806998102042) (lf 1022407284896333838) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211553) (lf 882783598598979598) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598057) (lf 3490133) (lf 7969822184643240591382) (lf 598057)) (node (lf 11879653541) (lf 126451354222597) (lf 11879653541) (lf 11879653541)) (node (lf 56630687883331) (lf 1035927977370370102) (lf 56630687883331) (lf 56630687883331)) (node (lf 614443) (lf 1022413883576811558) (lf 614443) (lf 614443))) (node (node (lf 5435957261) (lf 3506557) (lf 140748226527264) (lf 5435957261)) (node (lf 7583703081) (lf 1026932875830526028) (lf 7583703081) (lf 7583703081)) (node (lf 936861435992506508) (lf 8486484170782192386124) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056419) (lf 1022425980218163268) (lf 2056419) (lf 2056419))) (node (node (lf 2214797333) (lf 981883683873701940) (lf 882808893406216248) (lf 2214797333)) (node (lf 34638307581975) (lf 9371783753541599313964) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544200349672429731908) (lf 9298194958719975735382) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1153061709118619838) (lf 1153035863212032012) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 855771900802187406) (lf 1135019265344110668) (lf 140751984640088) (lf 855771900802187406)) (node (lf 139100905971885) (lf 9298086853637220974644) (lf 139100905971885) (lf 139100905971885)) (node (lf 1576329145188302926) (lf 1022401787740766228) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3309863) (lf 6051207677487115059220) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548899) (lf 3424567) (lf 1153018271562596372) (lf 548899)) (node (lf 55528894341157) (lf 119852807913479) (lf 55528894341157) (lf 55528894341157)) (node (lf 139650796044470) (lf 9298194940028278063156) (lf 139650796044470) (lf 139650796044470)) (node (lf 1876069) (lf 103364160151574) (lf 1876069) (lf 1876069))) (node (node (lf 2885787659) (lf 3514795) (lf 7010555466210603302938) (lf 2885787659)) (node (lf 11068262641749675245580) (lf 927836091842150444) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436416071) (lf 981886979388637242) (lf 5436416071) (lf 5436416071)) (node (lf 7315693645) (lf 1022425978875985968) (lf 7315693645) (lf 7315693645))) (node (node (lf 3422773267) (lf 113260301967438) (lf 140750106181670) (lf 3422773267)) (node (lf 3959840803) (lf 981902377114878038) (lf 3959840803) (lf 3959840803)) (node (lf 114912858267791) (lf 8412679181188222074958) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114783975) (lf 17181728860) (lf 17114783975) (lf 17114783975))) (node (node (lf 1270064576834265106) (lf 1035927976698888199) (lf 140749837140024) (lf 1270064576834265106)) (node (lf 9076653868811560468630) (lf 8412697176895033917484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 1144040757645934694) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326217) (lf 7305631307199385174030) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3359043) (lf 891794096388620308) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 139646433132551) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97322144410151951708749891) (lf 8043699250522946633782) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407143297191) (lf 1022425977399590938) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42334217707533) (lf 3285391) (lf 7231916398394055458848) (lf 42334217707533)) (node (lf 130304812884133) (lf 1026919681690992692) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302231115) (lf 8486529196882861523002) (lf 5302231115) (lf 5302231115)) (node (lf 8523735143) (lf 882806688678707256) (lf 8523735143) (lf 8523735143))) (node (node (lf 83418980840614172431630340) (lf 138549069389948) (lf 891816092124102704) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 1144040759793533030) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716465226540187664) (lf 1026938369496236116) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056411) (lf 6051207673089068548108) (lf 2056411) (lf 2056411))) (node (node (lf 10805797013) (lf 1035930175722176517) (lf 1153030369009254462) (lf 10805797013)) (node (lf 101717040857240) (lf 7896026217641687826484) (lf 101717040857240) (lf 101717040857240)) (node (lf 119311374549144) (lf 1022424876948422668) (lf 119311374549144) (lf 119311374549144)) (node (lf 3293461) (lf 7305739393590442262542) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1237127) (lf 3490125) (lf 6494001593950499291158) (lf 1237127)) (node (lf 3288670247) (lf 1144034161180262490) (lf 3288670247) (lf 3288670247)) (node (lf 97926681115943860034904068) (lf 963870383332311094) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13282160192310947151912) (lf 124805307940896) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 711647915559436422) (lf 3424633) (lf 140750106132512) (lf 711647915559436422)) (node (lf 4228210703) (lf 918836589168787514) (lf 4228210703) (lf 4228210703)) (node (lf 44535388921869) (lf 981896874993287244) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 124808529936464) (lf 811091) (lf 811091))) (node (node (lf 118209782145171) (lf 1135001673023848492) (lf 891809489551409200) (lf 118209782145171)) (node (lf 103915996881045) (lf 8043600165833586163756) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 1144040757645852756) (lf 14430134419) (lf 14430134419)) (node (lf 2089087) (lf 7674674273965792755724) (lf 2089087) (lf 2089087))) (node (node (lf 88521357615255) (lf 112159112200268) (lf 936857580453101638) (lf 88521357615255)) (node (lf 9224227824150620029098) (lf 9371783757939645825076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126020317460381850) (lf 103363623280654) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326241) (lf 891790797719519246) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1384583) (lf 3211609) (lf 140750106050582) (lf 1384583)) (node (lf 1400875) (lf 1135033558861054054) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 1144014369366868022) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056429) (lf 1022424878693253158) (lf 2056429) (lf 2056429))) (node (node (lf 9731956877) (lf 3408255) (lf 846773497975144484) (lf 9731956877)) (node (lf 3288703017) (lf 1144026466142371916) (lf 3288703017) (lf 3288703017)) (node (lf 1062963875027648652) (lf 8486529206778466173004) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9224480056518695862450) (lf 124807723860036) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972959257) (lf 98964972896308) (lf 140750106329144) (lf 5972959257)) (node (lf 93696104730988573316399126) (lf 8043699245025388494892) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 8486529214475047567450) (lf 1761367) (lf 1761367)) (node (lf 17249059068) (lf 6493920524759159963662) (lf 17249059068) (lf 17249059068))) (node (node (lf 1319071) (lf 1144026464598868044) (lf 1319071) (lf 1319071)) (node (lf 1564735) (lf 1035926877187506228) (lf 1564735) (lf 1564735)) (node (lf 17248755873) (lf 1022413882368851988) (lf 17248755873) (lf 17248755873)) (node (lf 3457325) (lf 7674521155976508391444) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 7305739396888977145876) (lf 1335429)) (node (lf 99517145063587) (lf 126450682986501) (lf 99517145063587) (lf 99517145063587)) (node (lf 1144019321196298398) (lf 9372080995515052818484) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 13134568224772871192612) (lf 1022431474689376278) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 5033385995) (lf 3506533) (lf 792718202986954778) (lf 5033385995)) (node (lf 11068532857727317475340) (lf 1026915283644481580) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5973286981) (lf 1135009369000935482) (lf 5973286981) (lf 5973286981)) (node (lf 7315497005) (lf 1022435874480783408) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161191059) (lf 117658348077061) (lf 891803991993270310) (lf 14161191059)) (node (lf 12550840499) (lf 1144031963700510806) (lf 12550840499) (lf 12550840499)) (node (lf 1071971074416656582) (lf 8486484171881704013902) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16577781943) (lf 7305550241306580729868) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550660251) (lf 100064618741814) (lf 140750240579646) (lf 12550660251)) (node (lf 3825655861) (lf 1026915280557473836) (lf 3825655861) (lf 3825655861)) (node (lf 972895731106496662) (lf 124807724097604) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3260685) (lf 7674584203072756809742) (lf 3260685) (lf 3260685)))) (node (node (node (lf 303109) (lf 3260741) (lf 140747421237268) (lf 303109)) (node (lf 56628540153895) (lf 117656670568534) (lf 56628540153895) (lf 56628540153895)) (node (lf 13624729795) (lf 9298077847537477845046) (lf 13624729795) (lf 13624729795)) (node (lf 1108012517094375590) (lf 1022407286104293408) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 9887797121270128132100) (lf 3457393) (lf 792721501656055840) (lf 9887797121270128132100)) (node (lf 8707709976289488486564) (lf 1144013272002838580) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893214411) (lf 1035930176393625658) (lf 13893214411) (lf 13893214411)) (node (lf 1040495) (lf 1022431476971077688) (lf 1040495) (lf 1040495))) (node (node (lf 810731505810817156) (lf 139648581017726) (lf 140750106263600) (lf 810731505810817156)) (node (lf 11363446580124630417428) (lf 6715425585324827770924) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14027432081) (lf 1144031961552699476) (lf 14027432081) (lf 14027432081)) (node (lf 208915598884972) (lf 7231844329804901122060) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 12684845205) (lf 102262098051077) (lf 104459913625662) (lf 12684845205)) (node (lf 1531963) (lf 819754095744565300) (lf 1531963) (lf 1531963)) (node (lf 52233044189211) (lf 124803965747212) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227927) (lf 855787292823371790) (lf 3227927) (lf 3227927)))) (node (node (node (lf 204807) (lf 3211601) (lf 6789194535126662774806) (lf 204807)) (node (lf 3825541157) (lf 125353251962980) (lf 3825541157) (lf 3825541157)) (node (lf 8412634141899923931268) (lf 8486484158687564480566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893003) (lf 124807187562532) (lf 893003) (lf 893003))) (node (node (lf 927828394254614662) (lf 3539321) (lf 1153025968949411872) (lf 927828394254614662)) (node (lf 11142328842870677880846) (lf 1026922980225876026) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 51132458639373) (lf 1135019264605585484) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023669) (lf 15235252316) (lf 2023669) (lf 2023669))) (node (node (lf 7896026202252887867526) (lf 1144008872412823596) (lf 936845485825196080) (lf 7896026202252887867526)) (node (lf 9002839869819446395028) (lf 7527109346167288709164) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51133264076883) (lf 981902374027870294) (lf 51133264076883) (lf 51133264076883)) (node (lf 14093884496544365527102) (lf 7674701295563557027852) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 105014166282391) (lf 1026932874152804428) (lf 108857960136774) (lf 105014166282391)) (node (lf 9224227823600260169882) (lf 8043699249423435006004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 936826794463068174) (lf 68725718605901) (lf 68725718605901)) (node (lf 3195173) (lf 936826794127523854) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384581) (lf 3359067) (lf 7674737329858134196246) (lf 1384581)) (node (lf 483371) (lf 138547391594608) (lf 483371) (lf 483371)) (node (lf 127008023060679) (lf 7896125300132025040954) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958091) (lf 1022435873809694758) (lf 1958091) (lf 1958091))) (node (node (lf 10805715085) (lf 3539327) (lf 1153018272636338212) (lf 10805715085)) (node (lf 7583703057) (lf 1026933975342153806) (lf 7583703057) (lf 7583703057)) (node (lf 44535523106831) (lf 1035940071998275660) (lf 44535523106831) (lf 44535523106831)) (node (lf 138554908639412) (lf 124807858061382) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 12416393367) (lf 1135006071070359604) (lf 855785090578890808) (lf 12416393367)) (node (lf 105015777091735) (lf 9298077842039919706156) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232775720983) (lf 1035947768579670106) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227907) (lf 1153002877996924942) (lf 3227907) (lf 3227907))) (node (node (lf 2617548835) (lf 113258758045774) (lf 2617548835) (lf 2617548835)) (node (lf 516151) (lf 963869283820683316) (lf 516151) (lf 516151)) (node (lf 17181638816) (lf 1022425976996937748) (lf 17181638816) (lf 17181638816)) (node (lf 3457327) (lf 6789122476433113088020) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 7010555462912068419604) (lf 155653)) (node (lf 12013838499) (lf 113258624057422) (lf 12013838499) (lf 12013838499)) (node (lf 8523341883) (lf 981883682330198068) (lf 8523341883) (lf 8523341883)) (node (lf 843875) (lf 124804502634516) (lf 843875) (lf 843875))) (node (node (lf 1384601) (lf 3539291) (lf 140747555438614) (lf 1384601)) (node (lf 12550774955) (lf 1144052852743716988) (lf 12550774955) (lf 12550774955)) (node (lf 7896134315035445444742) (lf 9298077849736501100602) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9224444023323630321834) (lf 103365904982064) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14027202705) (lf 94568603549701) (lf 1153040262869221412) (lf 14027202705)) (node (lf 11879645328) (lf 117658348077140) (lf 11879645328) (lf 11879645328)) (node (lf 100949364644900102929465414) (lf 963883575726997582) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974903) (lf 140752723771472) (lf 974903) (lf 974903))) (node (node (lf 14563942553) (lf 918834388602028086) (lf 7674737348549831868472) (lf 14563942553)) (node (lf 105015642742935) (lf 1026915279752036396) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 1035953266137808996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 7305586271203111387150) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3350935) (lf 882808890990297108) (lf 1597575)) (node (lf 99517413531813) (lf 7516880903) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926021652528) (lf 8486340043499488362550) (lf 175926021652528) (lf 175926021652528)) (node (lf 1099004218327990436) (lf 1022407285701640218) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10403045515) (lf 3539303) (lf 140747823874074) (lf 10403045515)) (node (lf 103915460059277) (lf 819754098831573044) (lf 103915460059277) (lf 103915460059277)) (node (lf 13490512069) (lf 9298122885732774887482) (lf 13490512069) (lf 13490512069)) (node (lf 16980484269) (lf 140749300326448) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161240211) (lf 119857371734106) (lf 7674674293757002055728) (lf 14161240211)) (node (lf 12282388627) (lf 1144034162723766362) (lf 12282388627) (lf 12282388627)) (node (lf 1071970524325265550) (lf 9298185947122674466894) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 206716105588792) (lf 6051198665889813790732) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 14698111115) (lf 102263641767994) (lf 140751448539216) (lf 14698111115)) (node (lf 466997) (lf 1135001672419770412) (lf 466997) (lf 466997)) (node (lf 1777753) (lf 1022405085738827788) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 1153012773601722382) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1613957) (lf 3227975) (lf 6789122477532624715798) (lf 1613957)) (node (lf 819747502366670982) (lf 1035947767908483077) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 46734412128323) (lf 9298086854736732602422) (lf 46734412128323) (lf 46734412128323)) (node (lf 925797) (lf 103364831240224) (lf 925797) (lf 925797))) (node (node (lf 13758734477) (lf 3424627) (lf 7969822190140798730272) (lf 13758734477)) (node (lf 3288686631) (lf 963870386419318838) (lf 3288686631) (lf 3288686631)) (node (lf 14698537163) (lf 9372080998813587701818) (lf 14698537163) (lf 14698537163)) (node (lf 7584211025) (lf 140749837393976) (lf 7584211025) (lf 7584211025))) (node (node (lf 10256777044238889312262) (lf 837764097616855084) (lf 1153025970023153712) (lf 10256777044238889312262)) (node (lf 99517816152213) (lf 7896017206044386557996) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933443) (lf 1144034160575987796) (lf 5704933443) (lf 5704933443)) (node (lf 141304224719037) (lf 7010555458514021908492) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12684796045) (lf 1135009369605242938) (lf 936856480941473860) (lf 12684796045)) (node (lf 11585104749883086422042) (lf 837768492375031860) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357961242) (lf 1022399588314824718) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244315) (lf 1153025967741452302) (lf 3244315) (lf 3244315)))) (node (node (node (lf 598033) (lf 3391829) (lf 1153018271696814102) (lf 598033)) (node (lf 11342766245) (lf 1135032459483644004) (lf 11342766245) (lf 11342766245)) (node (lf 47834058006599) (lf 1026920778115612726) (lf 47834058006599) (lf 47834058006599)) (node (lf 811083) (lf 1022431475628900388) (lf 811083) (lf 811083))) (node (node (lf 5435957263) (lf 3416479) (lf 891800693458386976) (lf 5435957263)) (node (lf 401453) (lf 112160789921868) (lf 401453) (lf 401453)) (node (lf 114912724033677) (lf 9298122895628379537484) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 1022424880303865918) (lf 2023651) (lf 2023651))) (node (node (lf 2214797335) (lf 98964972666932) (lf 140749300269104) (lf 2214797335)) (node (lf 34638441930775) (lf 8412553061706957799468) (lf 34638441930775) (lf 34638441930775)) (node (lf 51133264076821) (lf 9298185951520720978006) (lf 51133264076821) (lf 51133264076821)) (node (lf 140204310388927) (lf 882782499087351820) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 105014031999119) (lf 112159112429644) (lf 140751447752784) (lf 105014031999119)) (node (lf 139100906021037) (lf 8412643138097551884340) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364418639) (lf 140752723230734) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211559) (lf 140747018567694) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155659) (lf 3506485) (lf 7969786154746709934100) (lf 155659)) (node (lf 1351717) (lf 1144027564110495822) (lf 1351717) (lf 1351717)) (node (lf 140200551866527) (lf 1026919678603984948) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892579) (lf 1022407285433204758) (lf 1892579) (lf 1892579))) (node (node (lf 1138699) (lf 3277151) (lf 7674566195271317061658) (lf 1138699)) (node (lf 837764100167843978) (lf 819749700785061932) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8486466157489704943750) (lf 927843785336537146) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194637) (lf 855780694478536752) (lf 7584194637) (lf 7584194637))) (node (node (lf 3422724115) (lf 102265185689658) (lf 846777896155938854) (lf 3422724115)) (node (lf 3959857203) (lf 10604118100) (lf 3959857203) (lf 3959857203)) (node (lf 114912858300615) (lf 113257214541902) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986798679) (lf 15234482268) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738707979) (lf 1026920777309929479) (lf 1153035866164822072) (lf 50031738707979)) (node (lf 9076653869361651925142) (lf 8412679162496524402732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 1144039658134306916) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227913) (lf 1153006176531857422) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3473729) (lf 7305766418486741418004) (lf 1335443)) (node (lf 6641602578041397330052) (lf 138547525812308) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175925618933792) (lf 7600977392753112088630) (lf 175925618933792) (lf 175925618933792)) (node (lf 7986798663) (lf 103364428587034) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624369291) (lf 3391851) (lf 6789194540624220913696) (lf 13624369291)) (node (lf 130304812916909) (lf 98966650388532) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564270277) (lf 981886980865081402) (lf 14564270277) (lf 14564270277)) (node (lf 8523751535) (lf 103366441852984) (lf 8523751535) (lf 8523751535))) (node (node (lf 46732801155093) (lf 10604118023) (lf 1153022671488221232) (lf 46732801155093)) (node (lf 1482805) (lf 1144039660281905252) (lf 1482805) (lf 1482805)) (node (lf 62127843434513) (lf 1144027563506401358) (lf 62127843434513) (lf 62127843434513)) (node (lf 1007675) (lf 7969660049559096819724) (lf 1007675) (lf 1007675))) (node (node (lf 120407194820747) (lf 981886982408585274) (lf 17181409374) (lf 120407194820747)) (node (lf 101717107974297) (lf 7527091336166825705524) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691760790363645214744) (lf 103363489062924) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195157) (lf 792711606051405838) (lf 3195157) (lf 3195157)))) (node (node (node (lf 319495) (lf 3375437) (lf 6789140491931134230550) (lf 319495)) (node (lf 1035927981061849222) (lf 119854284357639) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926090784102505085681668) (lf 100063075008566) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827433) (lf 1022431475360464928) (lf 827433) (lf 827433))) (node (node (lf 9961593089371192508422) (lf 3252619) (lf 936852087324147744) (lf 9961593089371192508422)) (node (lf 3288653839) (lf 100066162245686) (lf 3288653839) (lf 3288653839)) (node (lf 8043708269824413548682) (lf 927853680941187148) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974947) (lf 108864268427334) (lf 974947) (lf 974947))) (node (node (lf 118209782161559) (lf 1035922479140667397) (lf 882802290296651824) (lf 118209782161559)) (node (lf 101716973625493) (lf 9371756731943835041836) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586579) (lf 1144039658134208596) (lf 6107586579) (lf 6107586579)) (node (lf 1153060609606975676) (lf 792710506405560332) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103364831690892) (lf 1144016568860000314) (lf 140750642462788) (lf 103364831690892)) (node (lf 103916399583387) (lf 8486340042399976734772) (lf 103916399583387) (lf 103916399583387)) (node (lf 137453652033738) (lf 1022408384407977998) (lf 137453652033738) (lf 137453652033738)) (node (lf 3244321) (lf 1153029266276384782) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79791760605869320014184452) (lf 3539285) (lf 828744800982728726) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 126452763590758) (lf 12416524453) (lf 12416524453)) (node (lf 56630687948871) (lf 9298194941127789690934) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 1022418281623388198) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288604689) (lf 3539325) (lf 140748226543648) (lf 3288604689)) (node (lf 401425) (lf 1035940075085283404) (lf 401425) (lf 401425)) (node (lf 8707800064226900869260) (lf 981896876469731404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859795) (lf 1022431477776384068) (lf 1859795) (lf 1859795))) (node (node (lf 3825410069) (lf 1026919680013271092) (lf 936852088934760504) (lf 3825410069)) (node (lf 93696104730989123407855654) (lf 7600977387255553949740) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544200349672429731860) (lf 1135024762163953750) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1153061709118554302) (lf 1153040261258608652) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 855771900802154638) (lf 1144026463994478597) (lf 17180639324) (lf 855771900802154638)) (node (lf 16980091061) (lf 9371873829932193398836) (lf 16980091061) (lf 16980091061)) (node (lf 1576329145188270158) (lf 1022405086275698708) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3326247) (lf 6124994653782087483412) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473719) (lf 846777894947979284) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 119855827861588) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1144019321196298398) (lf 9371981916323250487348) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7315693637) (lf 124807187447830) (lf 7315693637) (lf 7315693637))) (node (node (lf 1812062219) (lf 3375461) (lf 7231916395095520575514) (lf 1812062219)) (node (lf 11068532859376786292772) (lf 94568603877420) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5973286983) (lf 1026922976333430842) (lf 5973286983) (lf 5973286983)) (node (lf 7315693613) (lf 936845486160740400) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659219) (lf 10603888645) (lf 7674701309857208188966) (lf 10134659219)) (node (lf 3959840787) (lf 1026938373388664918) (lf 3959840787) (lf 3959840787)) (node (lf 131405666967695) (lf 8486466157483194499150) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114783959) (lf 17180680286) (lf 17114783959) (lf 17114783959))) (node (node (lf 1270064576834265098) (lf 1035927978913873974) (lf 140749837156408) (lf 1270064576834265098)) (node (lf 1515577) (lf 981879284283686956) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 9372081023002843512934) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 7674566188674247294990) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3178821) (lf 936830092662407188) (lf 1089541)) (node (lf 8412526040113757855876) (lf 139647037456468) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13356277955) (lf 8412634131997808754742) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 1022431474957811738) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887652990688889487364) (lf 3375473) (lf 7674638256163890004000) (lf 9887652990688889487364)) (node (lf 130303739076749) (lf 1035926880945750068) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107537483) (lf 1026922977138868282) (lf 6107537483) (lf 6107537483)) (node (lf 7449927759) (lf 1022424879901212728) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182981059645284720644) (lf 138549069316103) (lf 936852088397889584) (lf 10182981059645284720644)) (node (lf 11363446580124630417428) (lf 138549069316208) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12396716465226405969936) (lf 1035945568885194836) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056379) (lf 6493929530858903093260) (lf 2056379) (lf 2056379))) (node (node (lf 10805797005) (lf 1035930177802911802) (lf 936853182406590526) (lf 10805797005)) (node (lf 833265998702641304) (lf 8043600170231632674868) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1794139) (lf 1022425976460066828) (lf 1794139) (lf 1794139)) (node (lf 3326229) (lf 7674674275065304383502) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1368199) (lf 3408207) (lf 7305658333195195957270) (lf 1368199)) (node (lf 3825541159) (lf 1035953265466703877) (lf 3825541159) (lf 3825541159)) (node (lf 125907840311491) (lf 9298122883533751631926) (lf 125907840311491) (lf 125907840311491)) (node (lf 909421) (lf 140752723378208) (lf 909421) (lf 909421))) (node (node (lf 7600770206283894702214) (lf 3449251) (lf 7305766425083811184672) (lf 7600770206283894702214)) (node (lf 4228177935) (lf 927843788423544890) (lf 4228177935) (lf 4228177935)) (node (lf 51132727140421) (lf 1026932871938080844) (lf 51132727140421) (lf 51132727140421)) (node (lf 811059) (lf 118759873077336) (lf 811059) (lf 811059))) (node (node (lf 118209782210711) (lf 1144008871808172037) (lf 1153030368069730352) (lf 118209782210711)) (node (lf 6936804533563976614036) (lf 8412535047308448284716) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569923) (lf 138546787516500) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902529118) (lf 1153022669072302092) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88521357615247) (lf 112155823800327) (lf 1153035867104346182) (lf 88521357615247)) (node (lf 9224227824150620029082) (lf 7600977391653600460852) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126020317460381850) (lf 124807187382286) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3359011) (lf 891790797853736974) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1646727) (lf 3227993) (lf 7674701301061115166742) (lf 1646727)) (node (lf 368683) (lf 1135033558256893959) (lf 368683) (lf 368683)) (node (lf 98531217821735768226848774) (lf 9372080996614564446262) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941707) (lf 1022425978204897318) (lf 1941707) (lf 1941707))) (node (node (lf 10805715087) (lf 3441023) (lf 7231916400593078714404) (lf 10805715087)) (node (lf 7583703085) (lf 113260301549646) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 1026932872743518284) (lf 1695823) (lf 1695823)) (node (lf 16980549861) (lf 140752723673156) (lf 16980549861) (lf 16980549861))) (node (node (lf 5973155865) (lf 98963563118599) (lf 7231979461982978293816) (lf 5973155865)) (node (lf 105015777091763) (lf 8412634126500250615852) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106587159) (lf 1026940569324912730) (lf 48934106587159) (lf 48934106587159)) (node (lf 3162371) (lf 7010429358823966933006) (lf 3162371) (lf 3162371))) (node (node (lf 1319065) (lf 113255335444485) (lf 1319065) (lf 1319065)) (node (lf 4228341815) (lf 98963563380788) (lf 4228341815) (lf 4228341815)) (node (lf 17248690337) (lf 103364025933844) (lf 17248690337) (lf 17248690337)) (node (lf 3522861) (lf 6493947549655459119124) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 7674674278363839266836) (lf 1597573)) (node (lf 125905424130211) (lf 126450682986503) (lf 125905424130211) (lf 125905424130211)) (node (lf 4228325425) (lf 7527109351664846848054) (lf 4228325425) (lf 4228325425)) (node (lf 134705543946405) (lf 1022435872735952918) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 9597722763) (lf 3539301) (lf 792718203121172506) (lf 9597722763)) (node (lf 11068532859376786243596) (lf 1035922482899238956) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 598085) (lf 1144016568389894202) (lf 598085) (lf 598085)) (node (lf 16980484325) (lf 96763667775536) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403111059) (lf 117658348077063) (lf 936839988267057190) (lf 10403111059)) (node (lf 12148170915) (lf 1026940572411920474) (lf 12148170915) (lf 12148170915)) (node (lf 936862535504150670) (lf 981897975981359182) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16577650871) (lf 7674485122781442850828) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698143899) (lf 1135007170581987382) (lf 972885284268736580) (lf 14698143899)) (node (lf 466999) (lf 9298185928430976794668) (lf 466999) (lf 466999)) (node (lf 1108004270019068054) (lf 1022395190134030348) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3293453) (lf 1153011674090078222) (lf 3293453) (lf 3293453)))) (node (node (node (lf 565253) (lf 3293509) (lf 6051225692985136201750) (lf 565253)) (node (lf 6912663591) (lf 117656804786262) (lf 6912663591) (lf 6912663591)) (node (lf 14161600707) (lf 9371864823832450269238) (lf 14161600707) (lf 14161600707)) (node (lf 7584145509) (lf 1022408385615937568) (lf 7584145509) (lf 7584145509))) (node (node (lf 9887797121270329483268) (lf 3482023) (lf 1153018272367902752) (lf 9887797121270329483268)) (node (lf 8707655931444491223180) (lf 837769596852715574) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980291) (lf 9298194943326812946490) (lf 13758980291) (lf 13758980291)) (node (lf 909391) (lf 101161714286648) (lf 909391) (lf 909391))) (node (node (lf 1237015) (lf 139648580960263) (lf 7674701315354766327856) (lf 1237015)) (node (lf 1387137825643986964) (lf 6862999537914772619308) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 941365585509941392) (lf 1026940568519524436) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 208915598884956) (lf 7674566187574735667212) (lf 208915598884956) (lf 208915598884956))) (node (node (lf 12684845197) (lf 102263507779642) (lf 140750239793214) (lf 12684845197)) (node (lf 32439015923739) (lf 9297978767246163886132) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398212635) (lf 124803965763596) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277079) (lf 140750105985038) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598023) (lf 3244369) (lf 7010555464011580047382) (lf 598023)) (node (lf 335909) (lf 125353386180708) (lf 335909) (lf 335909)) (node (lf 1026930679425286276) (lf 981884781841825846) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 892971) (lf 1022421580024102948) (lf 892971) (lf 892971))) (node (node (lf 1187857) (lf 3187075) (lf 7674728328156437577760) (lf 1187857)) (node (lf 11142328850567661961230) (lf 1035930179480633402) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 100344827939109294114947140) (lf 1144026463994544204) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056437) (lf 12617277534) (lf 2056437) (lf 2056437))) (node (node (lf 7896026205551489900678) (lf 819754097153851444) (lf 1153035865627951152) (lf 7896026205551489900678)) (node (lf 9002857884217955877012) (lf 7600896322462261133356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972369477) (lf 9298140915524447191126) (lf 48933972369477) (lf 48933972369477)) (node (lf 115457101795695841518534718) (lf 855760901188861964) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 105014166282383) (lf 1026932871938015239) (lf 140750776664134) (lf 105014166282383)) (node (lf 103916399665325) (lf 8412634130898297126964) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725718556749) (lf 1022431474152505358) (lf 68725718556749) (lf 68725718556749)) (node (lf 3227941) (lf 1153035863346249742) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646725) (lf 3391835) (lf 891795195900248086) (lf 1646725)) (node (lf 352267) (lf 138546787516423) (lf 352267) (lf 352267)) (node (lf 118211393151171) (lf 8043699252721969889338) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958059) (lf 124805710594086) (lf 1958059) (lf 1958059))) (node (node (lf 11879456909) (lf 94566925828103) (lf 1153022670682914852) (lf 11879456909)) (node (lf 97318323159184) (lf 1035941174596911182) (lf 97318323159184) (lf 97318323159184)) (node (lf 61029271347279) (lf 9371981929517390020684) (lf 61029271347279) (lf 61029271347279)) (node (lf 2023543) (lf 124807858077766) (lf 2023543) (lf 2023543))) (node (node (lf 14563877015) (lf 1135006070465789959) (lf 1153025970560024632) (lf 14563877015)) (node (lf 135802505339063) (lf 9371864818334892130348) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106488855) (lf 9298194960918998990938) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 6051207674188580175886) (lf 3260675) (lf 3260675))) (node (node (lf 3422871587) (lf 963883579015348302) (lf 3422871587) (lf 3422871587)) (node (lf 8523341879) (lf 9298122882434240004148) (lf 8523341879) (lf 8523341879)) (node (lf 17181573280) (lf 936830092997951508) (lf 17181573280) (lf 17181573280)) (node (lf 3522863) (lf 7674566191972782178324) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 90119) (lf 3391797) (lf 7231916391796985692180) (lf 90119)) (node (lf 11476983971) (lf 113258758275150) (lf 11476983971) (lf 11476983971)) (node (lf 8523341879) (lf 9298140896832749518900) (lf 8523341879) (lf 8523341879)) (node (lf 811075) (lf 140752723279892) (lf 811075) (lf 811075))) (node (node (lf 1646745) (lf 3162463) (lf 140747555454998) (lf 1646745)) (node (lf 11611234443) (lf 1144052852273938439) (lf 11611234443) (lf 11611234443)) (node (lf 8486430125394151096454) (lf 9371864826031473524794) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 124807187660848) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 94568604295212) (lf 6789194543922755797030) (lf 1204243)) (node (lf 97318323159184) (lf 119857371365460) (lf 97318323159184) (lf 97318323159184)) (node (lf 100949364581849158054887438) (lf 981897974504915022) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523800679) (lf 124809066020952) (lf 8523800679) (lf 8523800679))) (node (node (lf 14564139161) (lf 981884783385329718) (lf 7969885253729721565240) (lf 14564139161)) (node (lf 135801968320663) (lf 94565516869676) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511405016791359471638) (lf 9298194966416557129828) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3383707) (lf 7674521152677973508110) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3375425) (lf 972880883537870868) (lf 1204363)) (node (lf 125905692598437) (lf 9060614228) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926021652512) (lf 837769593765707830) (lf 175926021652512) (lf 175926021652512)) (node (lf 9003074083391570215076) (lf 1022408385213284378) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11476787339) (lf 3260777) (lf 6494001599448057430048) (lf 11476787339)) (node (lf 103915728511141) (lf 837768497341087796) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399367) (lf 9371909862027747311674) (lf 14027399367) (lf 14027399367)) (node (lf 15906480301) (lf 140752723509296) (lf 15906480301) (lf 15906480301))) (node (node (lf 7748434236364146507923) (lf 126454441230341) (lf 7969822198936891752496) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 1035953269224816740) (lf 12550824099) (lf 12550824099)) (node (lf 1712209) (lf 9371972923417646891086) (lf 1712209) (lf 1712209)) (node (lf 1024123) (lf 6493920523659648335884) (lf 1024123) (lf 1024123))) (node (node (lf 14698373275) (lf 963872583764852794) (lf 118759873019992) (lf 14698373275)) (node (lf 466985) (lf 1144008871808729132) (lf 466985) (lf 466985)) (node (lf 5973401685) (lf 1022407284762116108) (lf 5973401685) (lf 5973401685)) (node (lf 3260687) (lf 6789194530728616263694) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1105927) (lf 3260743) (lf 7231844335302459260950) (lf 1105927)) (node (lf 1035920284480454790) (lf 1035947770123173978) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 55530505150531) (lf 981884780365381686) (lf 55530505150531) (lf 55530505150531)) (node (lf 7584129097) (lf 124807187529760) (lf 7584129097) (lf 7584129097))) (node (node (lf 7527046280383705464964) (lf 3473779) (lf 828750298675085344) (lf 7527046280383705464964)) (node (lf 4228259883) (lf 981884784928833590) (lf 4228259883) (lf 4228259883)) (node (lf 13893197963) (lf 927853679062138956) (lf 13893197963) (lf 13893197963)) (node (lf 7583965233) (lf 104466221916222) (lf 7583965233) (lf 7583965233))) (node (node (lf 10256777044238822162438) (lf 981879285827190828) (lf 7674728336952530599984) (lf 10256777044238822162438)) (node (lf 103916265447589) (lf 8412526040109193527340) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704933395) (lf 1035953265466703956) (lf 5704933395) (lf 5704933395)) (node (lf 141304224653501) (lf 7231916387398939181068) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 846764701211852940) (lf 1135009369000722439) (lf 1153035866970128452) (lf 846764701211852940)) (node (lf 94905178124557991190806554) (lf 7896044232040197341236) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357895706) (lf 1022401787338113038) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277083) (lf 7305793436785970806798) (lf 3277083) (lf 3277083)))) (node (node (node (lf 335897) (lf 3424597) (lf 7305739397988488773654) (lf 335897)) (node (lf 11879653543) (lf 1144039658604183652) (lf 11879653543) (lf 11879653543)) (node (lf 56630151028807) (lf 9298185933928534933558) (lf 56630151028807) (lf 56630151028807)) (node (lf 811051) (lf 936838890701586468) (lf 811051) (lf 811051))) (node (node (lf 2214731789) (lf 3441021) (lf 936836689597956128) (lf 2214731789)) (node (lf 7583703085) (lf 963882481047224396) (lf 7583703085) (lf 7583703085)) (node (lf 130306155323533) (lf 9371909871923351961676) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023635) (lf 936853182742134846) (lf 2023635) (lf 2023635))) (node (node (lf 3825410071) (lf 98961684070407) (lf 140749300285488) (lf 3825410071)) (node (lf 31339772698647) (lf 8486340038001930223660) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972254741) (lf 9371972927815693402198) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153061709118619886) (lf 1153029266142167052) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 720663361889681550) (lf 112159246647372) (lf 140751447769168) (lf 720663361889681550)) (node (lf 16980091067) (lf 8486430114392524308532) (lf 16980091067) (lf 16980091067)) (node (lf 1576312102422495310) (lf 140754333843470) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3227943) (lf 140747018584078) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548875) (lf 3522869) (lf 792714904452071444) (lf 548875)) (node (lf 55528894275619) (lf 117656804573268) (lf 55528894275619) (lf 55528894275619)) (node (lf 140200551833759) (lf 9371972909123995729972) (lf 140200551833759) (lf 140200551833759)) (node (lf 1859779) (lf 1022408384944848918) (lf 1859779) (lf 1859779))) (node (node (lf 1006739467) (lf 3318163) (lf 6789194537325686030362) (lf 1006739467)) (node (lf 1417261) (lf 837764099294576684) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 9298086856935755857978) (lf 1646665) (lf 1646665)) (node (lf 7584194605) (lf 1022424879364341808) (lf 7584194605) (lf 7584194605))) (node (node (lf 5570207763) (lf 112160790339660) (lf 7674674288259443916838) (lf 5570207763)) (node (lf 3959873587) (lf 138549069316180) (lf 3959873587) (lf 3959873587)) (node (lf 114912858300559) (lf 1135020364117213262) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986798647) (lf 16845095004) (lf 7986798647) (lf 7986798647))) (node (node (lf 1270046982567772170) (lf 1035927976698888197) (lf 972878680756518968) (lf 1270046982567772170)) (node (lf 9076626847213796245654) (lf 963864885774172204) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 9372081021903331885156) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260681) (lf 6493974567954688507918) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3522881) (lf 7674701299961603538964) (lf 1597587)) (node (lf 8412490009117514285188) (lf 139646433132549) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1597507) (lf 918834385179476022) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 1022421579353014298) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 3457387) (lf 846773497706709024) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 963869286907691060) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564335817) (lf 9298140900131284402234) (lf 14564335817) (lf 14564335817)) (node (lf 7584211023) (lf 124807187726392) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182836929063844724740) (lf 10604306544) (lf 855787295105073200) (lf 10182836929063844724740)) (node (lf 31339638579221) (lf 126454441312358) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843418129) (lf 9372081009808703979598) (lf 62127843418129) (lf 62127843418129)) (node (lf 2072827) (lf 666609716838957068) (lf 2072827) (lf 2072827))) (node (node (lf 120409073901723) (lf 1026922978548154426) (lf 891817185998585918) (lf 120409073901723)) (node (lf 833265998702641304) (lf 7600878312461798129716) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14564384969) (lf 124807187365900) (lf 14564384969) (lf 14564384969)) (node (lf 3227925) (lf 1153018271159943182) (lf 3227925) (lf 3227925)))) (node (node (node (lf 581639) (lf 3440973) (lf 7674584207470803320854) (lf 581639)) (node (lf 1384489) (lf 119855828041818) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 1135007169977679926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 925769) (lf 1022435873407041568) (lf 925769) (lf 925769))) (node (node (lf 113810124972175) (lf 3375481) (lf 103364831182880) (lf 113810124972175)) (node (lf 7449485351) (lf 1135007172259708982) (lf 7449485351) (lf 7449485351)) (node (lf 1679437) (lf 9371873843126332932172) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 124807858847814) (lf 974931) (lf 974931))) (node (node (lf 100615985488019) (lf 94566926385196) (lf 1153029268558086192) (lf 100615985488019)) (node (lf 134702591025317) (lf 6863008545114027376684) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698602707) (lf 126451354222676) (lf 14698602707) (lf 14698602707)) (node (lf 1153060609606910140) (lf 1153018271025725452) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 103364428988556) (lf 1144016568389681159) (lf 7969930297422576746566) (lf 103364428988556)) (node (lf 105015911276699) (lf 837768494254080052) (lf 105015911276699) (lf 105015911276699)) (node (lf 137453652033690) (lf 1022413881966198798) (lf 137453652033690) (lf 137453652033690)) (node (lf 3277089) (lf 7674737325460087685134) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1187975) (lf 3424599) (lf 828744801116946454) (lf 1187975)) (node (lf 12416589993) (lf 126452897808486) (lf 12416589993) (lf 12416589993)) (node (lf 98530627489893313900199942) (lf 9371981917422762115126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 103365233893414) (lf 1958125) (lf 1958125))) (node (node (lf 5436088337) (lf 3359103) (lf 7674593222366639472676) (lf 5436088337)) (node (lf 925745) (lf 112160790151244) (lf 925745) (lf 925745)) (node (lf 1062963875027697804) (lf 9298140910026889052236) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859763) (lf 1022435875822960708) (lf 1859763) (lf 1859763))) (node (node (lf 5972893717) (lf 1035926877187244037) (lf 103366441795640) (lf 5972893717)) (node (lf 93696104730989123407855638) (lf 918828887621337132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544182333624451366932) (lf 1144031961552912470) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1148555360443678910) (lf 76972122931212) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1318945) (lf 1144026464464650316) (lf 1318945) (lf 1318945)) (node (lf 16980091053) (lf 981883680853753908) (lf 16980091053) (lf 16980091053)) (node (lf 17248755921) (lf 1022407285298987028) (lf 17248755921) (lf 17248755921)) (node (lf 3375405) (lf 6493929535256949604372) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 7010591491709087449108) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 125351037140999) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650796044446) (lf 1135006070466281524) (lf 139650796044446) (lf 139650796044446)) (node (lf 7315693605) (lf 1022424877619511318) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885804043) (lf 3424613) (lf 7674638252865355120666) (lf 2885804043)) (node (lf 90673421184014633310388236) (lf 963864888861179948) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 598087) (lf 1035930175722389562) (lf 598087) (lf 598087)) (node (lf 8389501005) (lf 1022431476434206768) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403094675) (lf 10603888647) (lf 1153025969352065062) (lf 10403094675)) (node (lf 92484965266054652776169490) (lf 117658348290134) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 113813078204559) (lf 963883577471844430) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114783927) (lf 5903597691702104670220) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671579283) (lf 100064484524086) (lf 936853188714823742) (lf 10671579283)) (node (lf 3825655861) (lf 9371927868729675431980) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 1144052852273938544) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 720654012013346830) (lf 3195149) (lf 3195149)))) (node (node (node (lf 106501) (lf 3195205) (lf 1153035863748902932) (lf 106501)) (node (lf 1368103) (lf 981902375571374166) (lf 1368103) (lf 1368103)) (node (lf 13624713411) (lf 8486421108292781178934) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846534) (lf 1022435873004388378) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 9887797105876965343236) (lf 3408241) (lf 7969786161343779700768) (lf 9887797105876965343236)) (node (lf 130304812884109) (lf 98966650617908) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107553867) (lf 9298185936127558189114) (lf 6107553867) (lf 6107553867)) (node (lf 909415) (lf 1022425979412856888) (lf 909415) (lf 909415))) (node (node (lf 12147925139) (lf 138549069406332) (lf 103365904924720) (lf 12147925139)) (node (lf 1387139475112869924) (lf 139648580960368) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14027448525) (lf 117655261069396) (lf 14027448525) (lf 14027448525)) (node (lf 2072701) (lf 6789077436038792790028) (lf 2072701) (lf 2072701))) (node (node (lf 12684894363) (lf 1035930175722176519) (lf 1153035866567475262) (lf 12684894363)) (node (lf 101717040758936) (lf 8412535051706494795828) (lf 101717040758936) (lf 101717040758936)) (node (lf 52233044189267) (lf 1022431474018287628) (lf 52233044189267) (lf 52233044189267)) (node (lf 3162391) (lf 828740403070435342) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1630343) (lf 3457359) (lf 7674593214670058078230) (lf 1630343)) (node (lf 335911) (lf 1035953267547095140) (lf 335911) (lf 335911)) (node (lf 125907840344261) (lf 9371909859828724056118) (lf 125907840344261) (lf 125907840344261)) (node (lf 893027) (lf 1022408385884373028) (lf 893027) (lf 893027))) (node (node (lf 927820697673220230) (lf 3473785) (lf 7674701306558673305632) (lf 927820697673220230)) (node (lf 7449600039) (lf 102265185271866) (lf 7449600039) (lf 7449600039)) (node (lf 44535388872717) (lf 1035940071327039564) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 124809066807384) (lf 679987) (lf 679987))) (node (node (lf 6715326495144419672198) (lf 1144008872278605868) (lf 7969930285327948841008) (lf 6715326495144419672198)) (node (lf 9002857885867424759972) (lf 8486322023603420708908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569875) (lf 139646433362004) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529086) (lf 103363489005580) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 105014166282395) (lf 112159246417996) (lf 972886377472131142) (lf 105014166282395)) (node (lf 9224227824150619963546) (lf 918833285667848244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294605) (lf 1022424877082640398) (lf 51133398294605) (lf 51133398294605)) (node (lf 3457315) (lf 1153030365788028942) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1187973) (lf 3277145) (lf 855766398747000854) (lf 1187973)) (node (lf 3959791659) (lf 1144040757645852677) (lf 3959791659) (lf 3959791659)) (node (lf 98531217821735768159698950) (lf 7600977394952135344186) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941675) (lf 936839988602601510) (lf 1941675) (lf 1941675))) (node (node (lf 11879456911) (lf 3473791) (lf 7674638258362913259556) (lf 11879456911)) (node (lf 62125695672337) (lf 963883580558852174) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535523139599) (lf 9298185946023162839116) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980549813) (lf 1022431477910601798) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893333) (lf 98965107114036) (lf 7674701319752812838968) (lf 10268893333)) (node (lf 101717107957911) (lf 8486421102795223040044) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775721031) (lf 9298185953719744233562) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 7674512145478718750734) (lf 3187075) (lf 3187075))) (node (node (lf 1319057) (lf 113258623828046) (lf 1319057) (lf 1319057)) (node (lf 516155) (lf 1135006070466052148) (lf 516155) (lf 516155)) (node (lf 17181638864) (lf 124807187431444) (lf 17181638864) (lf 17181638864)) (node (lf 3359023) (lf 6789095454835348815892) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 7969822183543728963604) (lf 1138823)) (node (lf 99517413499043) (lf 126452897726548) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228325409) (lf 7600896327959819272246) (lf 4228325409) (lf 4228325409)) (node (lf 1099008066820260036) (lf 124804636835862) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 10403029131) (lf 3408231) (lf 1153018271965249562) (lf 10403029131)) (node (lf 97318390292621) (lf 94568604106796) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973352521) (lf 8412679170193105797178) (lf 5973352521) (lf 5973352521)) (node (lf 15906676941) (lf 124806381666352) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013723795) (lf 117658348478550) (lf 846777896827027504) (lf 12013723795)) (node (lf 12148170899) (lf 1035947771666677850) (lf 12148170899) (lf 12148170899)) (node (lf 8781587041621250719886) (lf 9298140911126400680014) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974937) (lf 639588119208902668) (lf 974937) (lf 974937))) (node (node (lf 12550627475) (lf 1135007170716205110) (lf 107764756742212) (lf 12550627475)) (node (lf 3825655833) (lf 9371972904725949218860) (lf 3825655833) (lf 3825655833)) (node (lf 9076770979996205891734) (lf 1022398488668962828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326221) (lf 7305658328797149446158) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1155205) (lf 3342661) (lf 6493947550754970746902) (lf 1155205)) (node (lf 88859811120682653817520134) (lf 1135024762902249558) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161633475) (lf 8043708257722201391158) (lf 14161633475) (lf 14161633475)) (node (lf 843877) (lf 1022413883174158368) (lf 843877) (lf 843877))) (node (node (lf 11610988683) (lf 3539313) (lf 846777895753285664) (lf 11610988683)) (node (lf 8707709976289488486540) (lf 918834390145531958) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698520779) (lf 9371981919621785370682) (lf 14698520779) (lf 14698520779)) (node (lf 17114718439) (lf 101163324899384) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256632912558071889926) (lf 139648581034110) (lf 7969849220534656024624) (lf 10256632912558071889926)) (node (lf 1387139475112755220) (lf 7527082324569524437036) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1728595) (lf 1035947767908483156) (lf 1728595) (lf 1728595)) (node (lf 1711436586065690716) (lf 7674584201973245181964) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10805747853) (lf 102262098051079) (lf 140750239809598) (lf 10805747853)) (node (lf 11585104751532957909034) (lf 9371765743541136310324) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909905947) (lf 140746884407308) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326231) (lf 7674701296663068655630) (lf 3326231) (lf 3326231)))) (node (node (node (lf 204805) (lf 3260753) (lf 7231916392896497319958) (lf 204805)) (node (lf 3825606697) (lf 1135032458745249797) (lf 3825606697) (lf 3825606697)) (node (lf 1026932878448541828) (lf 9298140897932261146678) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909411) (lf 1022424878559035428) (lf 909411) (lf 909411))) (node (node (lf 1140973581) (lf 3219847) (lf 882793494069411872) (lf 1140973581)) (node (lf 11142328850567661928462) (lf 102265185501242) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 100344827939109294114947084) (lf 8412679180088710447180) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007267) (lf 17181409379) (lf 2007267) (lf 2007267))) (node (node (lf 7896026205551422750854) (lf 837768495797583924) (lf 972874282710007856) (lf 7896026205551422750854)) (node (lf 9002857885867424645268) (lf 837764094328520748) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972369429) (lf 9371927891819419615318) (lf 48933972369429) (lf 48933972369429)) (node (lf 141304358953199) (lf 1153025967607234572) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 87421577519247) (lf 1035940071326973957) (lf 140750776680518) (lf 87421577519247)) (node (lf 12685107381) (lf 918833287546896436) (lf 12685107381) (lf 12685107381)) (node (lf 52232909938767) (lf 1022435872199081998) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260709) (lf 972855591146553358) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1253521) (lf 3440987) (lf 936831192174034966) (lf 1253521)) (node (lf 3959775267) (lf 138547525812336) (lf 3959775267) (lf 3959775267)) (node (lf 127007486173379) (lf 8412634134196832010298) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859787) (lf 140752723427366) (lf 1859787) (lf 1859787))) (node (node (lf 14026940557) (lf 9060384773) (lf 7674701308757696561188) (lf 14026940557)) (node (lf 11879678120) (lf 113260301779022) (lf 11879678120) (lf 11879678120)) (node (lf 52232238784527) (lf 1135019264605814860) (lf 52232238784527) (lf 52232238784527)) (node (lf 1040503) (lf 1022435876628267088) (lf 1040503) (lf 1040503))) (node (node (lf 12416393365) (lf 1144013270325116980) (lf 7674728341350577111096) (lf 12416393365)) (node (lf 101717107859607) (lf 8412643133699505373228) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427317907527) (lf 1135026961187209306) (lf 65427317907527) (lf 65427317907527)) (node (lf 3416479) (lf 6124994650483552600078) (lf 3416479) (lf 3416479))) (node (node (lf 87650737709102135901454371) (lf 981897977524863054) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1040447) (lf 9371909858729212428340) (lf 1040447) (lf 1040447)) (node (lf 140751985574048) (lf 1022431474555158548) (lf 140751985574048) (lf 140751985574048)) (node (lf 3227955) (lf 6493992585651732906004) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 155655) (lf 3424565) (lf 7305703368091958116372) (lf 155655)) (node (lf 12013854883) (lf 1135020364117164039) (lf 12013854883) (lf 12013854883)) (node (lf 105015911309471) (lf 9371927873127721943092) (lf 105015911309471) (lf 105015911309471)) (node (lf 811043) (lf 1022401787874983958) (lf 811043) (lf 811043))) (node (node (lf 1646761) (lf 3211615) (lf 6493974574551758274586) (lf 1646761)) (node (lf 12550758563) (lf 1144052852877934716) (lf 12550758563) (lf 12550758563)) (node (lf 8486466154191170060422) (lf 8412643141396086767674) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194661) (lf 855780692867924016) (lf 7584194661) (lf 7584194661))) (node (node (lf 1543675923) (lf 98966650789940) (lf 846773498109362214) (lf 1543675923)) (node (lf 1466419) (lf 125354929586260) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 1026933971449708622) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523800663) (lf 124809066037336) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269787) (lf 1026920777309929477) (lf 891813887597920312) (lf 1269787)) (node (lf 7010591510958326464662) (lf 1135001672419541036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038389123694614) (lf 9371981942711529554020) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3178761) (lf 675618015739559950) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3408193) (lf 103364025876500) (lf 1335435)) (node (lf 125906229469349) (lf 138546787287045) (lf 125906229469349) (lf 125906229469349)) (node (lf 175926021586976) (lf 9297996782744185028662) (lf 175926021586976) (lf 175926021586976)) (node (lf 1892455) (lf 792718203456716826) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3342697) (lf 7674593220167616217120) (lf 13624270987)) (node (lf 97318390243469) (lf 918833290633904180) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270279) (lf 8412697184591615311930) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 140749300523056) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 10604118021) (lf 828759094633889840) (lf 1220629)) (node (lf 12550824083) (lf 125354929684580) (lf 12550824083) (lf 12550824083)) (node (lf 62127843434573) (lf 1035941171509903438) (lf 62127843434573) (lf 62127843434573)) (node (lf 1040507) (lf 7231790286609372577804) (lf 1040507) (lf 1040507))) (node (node (lf 102815008776339) (lf 963872583899070522) (lf 140751985410136) (lf 102815008776339)) (node (lf 466969) (lf 9372080991117006307372) (lf 466969) (lf 466969)) (node (lf 5973385289) (lf 1022408384273760268) (lf 5973385289) (lf 5973385289)) (node (lf 3326223) (lf 846773496498749454) (lf 3326223) (lf 3326223)))) (node (node (node (lf 122887) (lf 3293511) (lf 7674566193072293806102) (lf 122887)) (node (lf 8486322021408760414342) (lf 119854284357637) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55531042021443) (lf 1026920777310175286) (lf 55531042021443) (lf 55531042021443)) (node (lf 7584129065) (lf 1022424878290599968) (lf 7584129065) (lf 7584129065))) (node (node (lf 1171471) (lf 3506547) (lf 1153022670414479392) (lf 1171471)) (node (lf 3288686607) (lf 1026920781202620470) (lf 3288686607) (lf 3288686607)) (node (lf 14698504387) (lf 8412643151291691417676) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510795824) (lf 107764756799556) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 100615985504407) (lf 1026915281966759980) (lf 7969876242132420296752) (lf 100615985504407)) (node (lf 103916265447573) (lf 8486313016404165951532) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107619411) (lf 125351842578516) (lf 6107619411) (lf 6107619411)) (node (lf 1153060609606975724) (lf 7674638245168773726220) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 87971266199692) (lf 1135009369739460666) (lf 107758448508996) (lf 87971266199692)) (node (lf 105016045559987) (lf 8043618184630142189620) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584816600607743361050) (lf 1022405085873045518) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178785) (lf 7674728318260832927758) (lf 3178785) (lf 3178785)))) (node (node (node (lf 598041) (lf 3473749) (lf 7674674279463350894614) (lf 598041)) (node (lf 12416524455) (lf 1144039658738401380) (lf 12416524455) (lf 12416524455)) (node (lf 56630151012419) (lf 9371972910223507357750) (lf 56630151012419) (lf 56630151012419)) (node (lf 1007659) (lf 124805576376356) (lf 1007659) (lf 1007659))) (node (node (lf 3288473613) (lf 3473789) (lf 936836689732173856) (lf 3288473613)) (node (lf 401449) (lf 981896879556739148) (lf 401449) (lf 401449)) (node (lf 1062963875027697860) (lf 8412697194487219961932) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023603) (lf 1022431477373730878) (lf 2023603) (lf 2023603))) (node (node (lf 5972893719) (lf 963869285364187188) (lf 855787295641944120) (lf 5972893719)) (node (lf 34638307680295) (lf 837764096207568940) (lf 34638307680295) (lf 34638307680295)) (node (lf 51132995510293) (lf 1035945569556414550) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445881521099734106302) (lf 936825694615896076) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 855771900802187414) (lf 1135019265209892940) (lf 140751984623704) (lf 855771900802187414)) (node (lf 12685058221) (lf 927840486801653812) (lf 12685058221) (lf 12685058221)) (node (lf 1576329145188302934) (lf 1022399588717477908) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3260711) (lf 5903633724897170210836) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286739) (lf 3408183) (lf 792714904586289172) (lf 286739)) (node (lf 55528894308389) (lf 119852807913477) (lf 55528894308389) (lf 55528894308389)) (node (lf 105015844192414) (lf 1035926877858742324) (lf 105015844192414) (lf 105015844192414)) (node (lf 1859747) (lf 1022413882503069718) (lf 1859747) (lf 1859747))) (node (node (lf 1812045835) (lf 3342687) (lf 846773497304055834) (lf 1812045835)) (node (lf 26941055082509) (lf 918828892587393068) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528773) (lf 9371873833230728282170) (lf 4899528773) (lf 4899528773)) (node (lf 8389501029) (lf 891809489886953520) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812127763) (lf 113260301500421) (lf 1153022670817132582) (lf 1812127763)) (node (lf 3691405331) (lf 139648580960340) (lf 3691405331) (lf 3691405331)) (node (lf 131405666967751) (lf 1144027563506171982) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986667575) (lf 17180680284) (lf 7986667575) (lf 7986667575))) (node (node (lf 1270064574753816586) (lf 1035927978779656246) (lf 972878680890736696) (lf 1270064574753816586)) (node (lf 9076653869361651826838) (lf 9371909854331165917228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 1135033558256975974) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293449) (lf 7010483402019495477262) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3547567) (lf 855765299235373076) (lf 1597603)) (node (lf 8412526037914533249156) (lf 139646903238740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4765294659) (lf 7896125297933001785398) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 1022424877887946778) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1155085) (lf 3539307) (lf 7010555469509138186272) (lf 1155085)) (node (lf 103915460010125) (lf 981883685417205812) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 9371927876426256826426) (lf 1663051) (lf 1663051)) (node (lf 925807) (lf 855785090914435128) (lf 925807) (lf 925807))) (node (node (lf 10182981044251920580612) (lf 138549069316101) (lf 882808892869345328) (lf 10182981044251920580612)) (node (lf 29140480991253) (lf 1135033560538775654) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396576851988690042896) (lf 981902372551442516) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2089211) (lf 1153002877862707212) (lf 2089211) (lf 2089211))) (node (node (lf 8043618172539877081226) (lf 1026922978682372154) (lf 891817186132803646) (lf 8043618172539877081226)) (node (lf 101717040857256) (lf 819754093865517108) (lf 101717040857256) (lf 101717040857256)) (node (lf 14564384921) (lf 1022421578413490188) (lf 14564384921) (lf 14564384921)) (node (lf 3277077) (lf 7010591488410552565774) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1171591) (lf 3457357) (lf 738672808435154966) (lf 1171591)) (node (lf 2751782949) (lf 1135026961925505114) (lf 2751782949) (lf 2751782949)) (node (lf 97926681115941660810297348) (lf 1144014369366638646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 925737) (lf 124805307924512) (lf 925737) (lf 925737))) (node (node (lf 113810124955787) (lf 3408249) (lf 103364831199264) (lf 113810124955787)) (node (lf 4228259855) (lf 1144014371514466358) (lf 4228259855) (lf 4228259855)) (node (lf 51132727140427) (lf 963882476215369804) (lf 51132727140427) (lf 51132727140427)) (node (lf 974899) (lf 114361826566224) (lf 974899) (lf 974899))) (node (node (lf 118208171532435) (lf 94567060602924) (lf 7674737344151785357360) (lf 118208171532435)) (node (lf 134702591025301) (lf 7527091331768779194412) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134467) (lf 1135033558256894036) (lf 14430134467) (lf 14430134467)) (node (lf 1139548161054703804) (lf 7010591487311040937996) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 103364831641740) (lf 1144016568994218042) (lf 936857580318883910) (lf 103364831641740)) (node (lf 105015911211163) (lf 9297996781644673400884) (lf 105015911211163) (lf 105015911211163)) (node (lf 137453651968154) (lf 1022418280012775438) (lf 137453651968154) (lf 137453651968154)) (node (lf 3293473) (lf 7969885230639977381902) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1253511) (lf 3178841) (lf 1153022669743390742) (lf 1253511)) (node (lf 828759099802173604) (lf 1135033558256893957) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 98531217785703672605851654) (lf 1135007169977909302) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941731) (lf 124807187578918) (lf 1941731) (lf 1941731))) (node (node (lf 5436219409) (lf 3383707) (lf 6789194542823244169252) (lf 5436219409)) (node (lf 7583703057) (lf 1135019266887614540) (lf 7583703057) (lf 7583703057)) (node (lf 1062962225558880396) (lf 9371927886321861476428) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1728691) (lf 124807723843652) (lf 1728691) (lf 1728691))) (node (node (lf 3825475609) (lf 98963563118597) (lf 103366441812024) (lf 3825475609)) (node (lf 93696104730989123407757334) (lf 7896125292435443646508) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544200348022960848916) (lf 9372081014206750490710) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17249067261) (lf 140746884349964) (lf 17249067261) (lf 17249067261))) (node (node (lf 158331889188880) (lf 1144026463994478599) (lf 158331889188880) (lf 158331889188880)) (node (lf 1135011022429913260) (lf 1026919677798547508) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14564335777) (lf 1022408384810631188) (lf 14564335777) (lf 14564335777)) (node (lf 3440941) (lf 6789077440436839301140) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 7231952420594004721684) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 125353386082388) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139650796011678) (lf 1144013269855240244) (lf 139650796011678) (lf 139650796011678)) (node (lf 6778560549) (lf 1022425977131155478) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885902347) (lf 3457381) (lf 7969786158045244817434) (lf 2885902347)) (node (lf 11068532859376786292748) (lf 981879287370694700) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436416069) (lf 102262098264122) (lf 5436416069) (lf 5436416069)) (node (lf 8389500973) (lf 936845487771353136) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013707411) (lf 10604306516) (lf 7674737338654227218470) (lf 12013707411)) (node (lf 12282405043) (lf 1135024764445753430) (lf 12282405043) (lf 12282405043)) (node (lf 131405532684431) (lf 9298122896727891165262) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577781975) (lf 6493893502061884063756) (lf 16577781975) (lf 16577781975))) (node (node (lf 10671579275) (lf 100063074762759) (lf 104466221858878) (lf 10671579275)) (node (lf 31339772813353) (lf 8486529189186280128556) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108004270019068102) (lf 16845865059) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3244301) (lf 1153009475066789902) (lf 3244301) (lf 3244301)))) (node (node (node (lf 172037) (lf 3227973) (lf 140747421220884) (lf 172037)) (node (lf 3691323431) (lf 1026938369496236039) (lf 3691323431) (lf 3691323431)) (node (lf 14161584323) (lf 918834387058524214) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846502) (lf 124804905287706) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81000834017446539126980612) (lf 3441009) (lf 792721501521838112) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 1135006072748081204) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107521091) (lf 9371972912422530613306) (lf 6107521091) (lf 6107521091)) (node (lf 8523735119) (lf 936849884207251512) (lf 8523735119) (lf 8523735119))) (node (node (lf 12147957909) (lf 139648580960261) (lf 103365904941104) (lf 12147957909)) (node (lf 1387139475112869908) (lf 1144052854421438588) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14027432137) (lf 1135024762163740756) (lf 14027432137) (lf 14027432137)) (node (lf 1711436586065690716) (lf 6493974566855176880140) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10403094669) (lf 1035930177937129530) (lf 1153040264614051902) (lf 10403094669)) (node (lf 101716906541208) (lf 8486322028001467220020) (lf 101716906541208) (lf 101716906541208)) (node (lf 52233044189259) (lf 1022435872064864268) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211543) (lf 1153022669206519822) (lf 3211543) (lf 3211543)))) (node (node (node (lf 139271) (lf 3178833) (lf 747680007824130070) (lf 139271)) (node (lf 3288670245) (lf 1035953267681312868) (lf 3288670245) (lf 3288670245)) (node (lf 918844288368394372) (lf 8412697182392592056374) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1007725) (lf 103365099675684) (lf 1007725) (lf 1007725))) (node (node (lf 927828394321764486) (lf 3506553) (lf 855771896305139744) (lf 927828394321764486)) (node (lf 11142328850567661961254) (lf 981886983952089146) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 51132727140365) (lf 112157702914124) (lf 51132727140365) (lf 51132727140365)) (node (lf 13651140118577370775602) (lf 12617277532) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 7895918115861830975622) (lf 1144008871808172039) (lf 936845485690978352) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 819749697698054188) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 981902380672499858) (lf 1144052852273938516) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 14093884496544902398014) (lf 140750105968652) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88521357582479) (lf 981896878013235276) (lf 1153040265150922822) (lf 88521357582479)) (node (lf 9224218816401005428890) (lf 7896125296833490157620) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725718605909) (lf 1022425976594284558) (lf 68725718605909) (lf 68725718605909)) (node (lf 3178789) (lf 936826793993306126) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253509) (lf 3342681) (lf 1153025968278323222) (lf 1253509)) (node (lf 352291) (lf 138546787516421) (lf 352291) (lf 352291)) (node (lf 127007486189767) (lf 918836584202731578) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958115) (lf 1022431475763118118) (lf 1958115) (lf 1958115))) (node (node (lf 14026940559) (lf 3506559) (lf 792723700545093668) (lf 14026940559)) (node (lf 7583703081) (lf 981897979068366926) (lf 7583703081) (lf 7583703081)) (node (lf 52232238784583) (lf 9371972922318135263308) (lf 52232238784583) (lf 52232238784583)) (node (lf 16443547829) (lf 1022435875957178438) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805780631) (lf 1135006070465789957) (lf 855785090444673080) (lf 10805780631)) (node (lf 105015777091751) (lf 918828889500385324) (lf 105015777091751) (lf 105015777091751)) (node (lf 65427317923927) (lf 9371972930014716657754) (lf 65427317923927) (lf 65427317923927)) (node (lf 3195139) (lf 666610816484802574) (lf 3195139) (lf 3195139))) (node (node (lf 1335331) (lf 113255335444487) (lf 1335331) (lf 1335331)) (node (lf 8523341883) (lf 1144013269855010868) (lf 8523341883) (lf 8523341883)) (node (lf 14497218720) (lf 1022424877485293588) (lf 14497218720) (lf 14497218720)) (node (lf 3408175) (lf 6493974571253223391252) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 828743701471100948) (lf 1204359)) (node (lf 125905692565667) (lf 7516880901) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228259873) (lf 8043618185729653817398) (lf 4228259873) (lf 4228259873)) (node (lf 1099008066820260004) (lf 124804636852246) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 11476770955) (lf 3424615) (lf 140750106083354) (lf 11476770955)) (node (lf 103915460059301) (lf 1135001674701570092) (lf 103915460059301) (lf 103915460059301)) (node (lf 663625) (lf 8486466146488078221370) (lf 663625) (lf 663625)) (node (lf 15906676909) (lf 96763667791920) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 119857371365381) (lf 7010591507102250238000) (lf 14161207443)) (node (lf 12550856883) (lf 119857371545690) (lf 12550856883) (lf 12550856883)) (node (lf 1071971074416656526) (lf 8486529207877977800782) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 974905) (lf 1152999579327774732) (lf 974905) (lf 974905))) (node (node (lf 14698111123) (lf 918836587625283642) (lf 140750643232836) (lf 14698111123)) (node (lf 3825639465) (lf 1035922479812231212) (lf 3825639465) (lf 3825639465)) (node (lf 1108004270018969750) (lf 1022399588180606988) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3162383) (lf 7674593210272011567118) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1220741) (lf 3162439) (lf 6789095455934860443670) (lf 1220741)) (node (lf 127005875314855) (lf 1026940570734198874) (lf 127005875314855) (lf 127005875314855)) (node (lf 8338874188302428700867) (lf 8412643139197063512118) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 925799) (lf 828750299010629664) (lf 925799) (lf 925799))) (node (node (lf 13758472331) (lf 3359091) (lf 7010591498306157215776) (lf 13758472331)) (node (lf 8707709974640019669132) (lf 927841589400289334) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 1135009369001164858) (lf 13758980235) (lf 13758980235)) (node (lf 16040911055) (lf 124806918553656) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777027746147745798) (lf 810742499852582956) (lf 855780692398161968) (lf 10256777027746147745798)) (node (lf 101716973740181) (lf 7600869300864496861228) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 119854284357716) (lf 5839167571) (lf 5839167571)) (node (lf 1711436586065690716) (lf 7674593209172499939340) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 12684894357) (lf 102263641997370) (lf 7674737355146901635140) (lf 12684894357)) (node (lf 11585104751532957909018) (lf 7527109350565335220276) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909840411) (lf 140752723214348) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 855762000700489742) (lf 3162395) (lf 3162395)))) (node (node (node (lf 204817) (lf 3342673) (lf 7969786155846221561878) (lf 204817)) (node (lf 401449) (lf 1135032459349426276) (lf 401449) (lf 401449)) (node (lf 1026932878649892996) (lf 9371927874227233570870) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 909387) (lf 1022425978070679588) (lf 909387) (lf 909387))) (node (node (lf 2214731791) (lf 3375485) (lf 882793494203629600) (lf 2214731791)) (node (lf 11142328850567259275278) (lf 1135009371282964538) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 100344827939107644646129676) (lf 8486466156383682871372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007251) (lf 17181409403) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 927840488210939956) (lf 1153040263674527792) (lf 1253401)) (node (lf 1499191) (lf 7896044227642150830124) (lf 1499191) (lf 1499191)) (node (lf 51132995624981) (lf 8486529212276024311894) (lf 51132995624981) (lf 51132995624981)) (node (lf 141304358953151) (lf 7674728317161321299980) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 105014032031895) (lf 1035940073407561804) (lf 972891875030270032) (lf 105014032031895)) (node (lf 139100906021045) (lf 9298077846437966217268) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364451415) (lf 124804099964942) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309861) (lf 1153040261392826382) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384593) (lf 3473755) (lf 1153035863883120662) (lf 1384593)) (node (lf 3959775243) (lf 139646903238768) (lf 3959775243) (lf 3959775243)) (node (lf 127008023044291) (lf 8486421110491804434490) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859755) (lf 828759095103651888) (lf 1859755) (lf 1859755))) (node (node (lf 11879587985) (lf 126452897726469) (lf 7674728330355460833316) (lf 11879587985)) (node (lf 97318323159184) (lf 1135020366399242318) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232104534031) (lf 1144026463994773580) (lf 52232104534031) (lf 52232104534031)) (node (lf 974951) (lf 124808529150032) (lf 974951) (lf 974951))) (node (node (lf 14563877013) (lf 1144013270459334708) (lf 7969876246530466807864) (lf 14563877013)) (node (lf 135802102669463) (lf 927836088755142700) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641372183) (lf 1144034160576168026) (lf 52232641372183) (lf 52232641372183)) (node (lf 3482023) (lf 6493929531958414721038) (lf 3482023) (lf 3482023))) (node (node (lf 11208532131) (lf 1035941170838618117) (lf 11208532131) (lf 11208532131)) (node (lf 4228341815) (lf 8412697181293080428596) (lf 4228341815) (lf 4228341815)) (node (lf 140751985574048) (lf 1022435872601735188) (lf 140751985574048) (lf 140751985574048)) (node (lf 3277107) (lf 6789194534027151147028) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p37692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2229a4c58f03d54d1e43787b591b61ed2998c1812661230647188c10dad1e363c6806aa68b07bc6adcd5b0f711eae46e87aaa68701ac0599341a66a1e2299fc107027d1e560bd81548327064c3ca533d890e148a99dc30b061a2eea408c8d31021230e46988c30dad20164718804a63b1f1c3cfc8db0f3d21ce4398d5b91961f2a68ecd1d263a356a68ec5df0bc6347299cc5d51a014cde42c933591ba1e52999c183266303fc044532f82020222996c79511ba1eda995ca41147e0222994c7d90f111e363c6812f11621eba935c06b24d621d2299c06b0a661e2c465885aa64f09b417d47db91961f6a992ca6514ce0222991c0f701114c868fc8422a63f0614044531d8bc2345a98dc16502e6160a39bc73723f94c661e093110b914c5e12b8212a60b1cc42e785cd0cf24c1298ac19924130f849045313864e0c9495d5311904220bc441530f8e5e1c4435e876690db234c436530d82060222985c82f1041228645d88a0a50f1cac2009286a6130b8c16d48ed91da205c3aac7270eaa1b3c1de5307a46a237a982c6e50ed919c6338866d081a47ba981c72b07e64a1a948c60325214c0607a80d2a5ff19f437585d0a5fb47b497dc26d076d4be61718426a5ef12e427352bf8e6647c41eb91f3064a0c9c95f52f58f8e1efe46d87bea5e749ac03551f18e661a04143828923e14bc62a385828f0b1e143f648ad915a19aa977c74b0dbe172a976c7130ec94af639287070ead174e39986ef064a0c9c95e85d291c31ccc47085cca5d71ccc0d285cf0b9a1a04470c6ef07b11df63be88e0a5d3149c36352838e521a5494152e78f0a237c39c52e58e6a1dc2971c19925314b7e35292dea5c30a0c1f092df81860af243cc8ef10f11d663938758a5bb1adc3ac52278e66489a96dc7250d2e0b8c39e842725b323844718826a5af1c243ab47378cb21cda96ac11b02b94a2e399831f25154a66399831f080e0f4a3fac73308161db2180d2750fe90bf6180807f05f9167e39992988b33167c3728598a5a71ae4968c7270e1210143aa52cf898a130401852cd8e4e1cdc965c7fb25931c9c38286b10ea918be301862e8e831a543a052c791561d4a454c785115219aa962c66b11be23bc45448818c16183c12247818f022202961c6950bb21784393873711be1e1443c88ed24454b06471887aa57f132495ec4c700614aee25f84bb00614ae63a99231a46221ea95bc3e30d460ae295ac60d0c1e00c2959c72707fa1d62958c7070bc61d4a427c8bb109d4abe350874ca55b238447188b48eeb1dd43cf80caa55747dc45952a98a8217542e0528391da1e1446f85d90e6d11de339860b2506187c23b86d90c694a9e35592a58e4e1d52941c6730972130494152a38d3a1a0a950c6090de61a6c30f529f8c121a7c927529d85ca1b1a94dc71b02a60e2a94cc1ad24054a5e06182ba8ff749d447647838f061fea3bfc7270efd227e469889ea52b09e416b529384e60b9416b43b1876219aa948c46b0c5d4a3e07d83028eff09cc1fe877ea51b1d6c93782d68ff319ac43f88bb11591dfe3ad88f50efe1fe417182d6a517101c1e8528981860afa943c30d07794a1632d86690d8e0b1c283528388ae1882940c279061a0f1293fc53f0b0149f62a6871b02a616823a9c7270ea549ee0c283b6a35f13e48d7527984f20bb416b527790f249d647788dea4e722ec3fc52718e4e09e420182df0eb649be3fc88bb11e949b608981388487014c121526b91621e32934c43309090d76020826303fe08ba1a9c3530dc20d72933c05304ca090a1bdc37b076949963d5819391ba1f220c8c54d0b9904660c9800b0321045e08c81170de1498e18c83d0a4c3055438d8156a4bf0c5c1c5450f894a143c29d525da012138c802525b84be09848555259807e05f404446318c1618c4341525783fe08b292ac055087212e4241428b80a60a041224205879e08141455253893e126c86d525189461294273524f8e660a0c341524d89721a0a925c00d0002159c225524980a6099c044524785520c12922c60b0e5e1c443785243836206d41ad47d991ba1f62920c26300a607fc1234005801a0014000806b08da1e1c41fc8db107d48fe29b8088a47b07c42fc47498e5a1a6c3798748a47748dc39f923991be1e1440b88bf077a199436b52378caa196c36b83bd2437230c469881a83571cc490d41a9835206ac01852058a9a1cc490285d3098e121291ac8ef102d48ce393830d0e120f149098754a4631df4478447b88f600c2917c72708061ae413c875924260f02907c6010d26483a916c395084948ae0a9859aa45321e42a084490f0a21842b4461d8c121872913c3d307aa1b8433a874ea44b1cc425e85d0a4471c9c35b84b50ea61b342e0522191f2109c416c7831059487e2298030a43b1cc42a6921b8986172a90cc7312409485e34b8738a42b1c9c3ac86530e71484e478881991c62062908c30b0779483e1088618a41b0f0432d8738a4171c9c43c887b0f0a1df446f88f10e6e194c3a9520985060f52903c31f082d481626192038a9a174a455c66b11e20ec647188aa875f0ec404183aea4031a5439c51ff87461c8a8fec7290a82175c2e051fb85c61ae41fe84230eaa47e641291f791de23b28fac6970e7947ce2e886ef07ad47c62e885530aaa00c28f7c7150ed947b603e80830609) (ReplayFast.packedGroup 6 0x4aa62a685caa5271a3c39e528d8d821d92944c86d0b014a1607a80d6a50309cc44a451b8cf2146a938d1930e4247a291dc433090d48de3b9877a914b12cc4525233806a4d62911c72b2631484635d9284a41b1c9c94652058e4a48ea8fdc04f272146be00e91ae8e6f1c9439b46578cae48da8fac725241947ce39391fa91df1cc4977477f8d721dfa23bc6bf08ed238e35c927091bb015490248db8e6647ca469c5e124452346200923291971c6c91548c98e564842463c049267d23161369330917f1c9c9b648bb80724c5a45cc72523e922c63579292915f1a9494448ad87fe4a02453c72725ad229639492a8912303ec92343c18e560f02096c0370259085601c8214842f00e410b42138072084a226c03b0899112e01d844a889f00ec22740b7806a02da05cc035017102ce01a80b2816b00d405a40bb806a02ea0a0c049028104fe024813e828b01240a241438092050a09ec049027904c601b81308197011c065423d809608f2099c0370265114601d8450825f00dc097446f809a11ba238c04d08e111b6026846c88eb013423a4473809a11ca3abc7270ead218e47188628fab23bc3ea443191de10c23c7c8ef0f1d004e4588012907322c441c47e791621f9a3eec8b10fb91e66458879890bb22c445247a591621e92422c8b110b9210e45888448f23232c3c8477991961de241bc8cb106d1f9646587e48f73232c3dc47ad91961eb2417c8cb108520564178814901b20bc40647f3905e1fca434c89110d121464488850912b22ec45641fd917607f2447c8bb1171223646988d0900f234c403486591a62192442c8d31129208e411888e907b208c41e48779046229a42fc82310ed2126411885e906b208c42447d3911a1f4a3f4c88d0fd11f7e44687de8eef23743bb483191ba20d23e0c8dd0f811dce46d87729003236c44247e191b61f8236bc8c90dad1ffe46386d68ffb231436b47d5917e1b5a335c8af0cd510c64188430862b1ffc18a47d390020c523c8c7fd062907f63ea81fc8f1f1f4c0fe406b8f2201aa3c4c78f00d51e1e3c4806a8ef71e1c03540138ef6004a3bcc77900251dde3bb8012a72f112434884df015e0afc105861890f723c4471887b0b914b7639392dc877b1cac1de43c58e560f121dfc72b077d0f0e39583c28e7b1c9439e52018e4a48023adc7270eb5171639485c48b931ca42e445c18e5217022e1c7290b85171e39485c68c33180430c537f80aa4dfa9bec04f26f940ce30690328f2b01443ca5301809e4c02970c6a525c148263999208a62b1ccc98a52ed8e5e4bb2930c05124c14e561318242a4db00fc936526980aa49a295bc283256d4b5602892d4a55f1cb495752b18d6e4ac2901c731240506463988190a4c71ccc931525784c6495a102c0a9040909160298244848f014c123424b80a6092a243c055090d122e02a848a890b0154242448380aa120a244c05509111da639787688ecf1cbc3b3476b8e5e1daa3b2c72f0ec91db6397876ca3df1cbc8f7424980a60922116c0410459173e39885ce8b9b1cc42e643d98e660f622e5c7310b95174639885d08e971cb43a542098c1e082221fc60d087d035602780d481b3013c06c415780a2055a0acc05102b10576028815c82b701440ad40d7809e035a068c04f01a1034e02780d2818b00f40624139807e04e20aac05102a9187e304861e8c47182431146398c1618e231bc60b0c6d18d63058634845701041154233808208ca117c041045d08c6020823088b3010c22c44578086115a22ec04308b9116e021845a88bf010c22f43d18e660f421e9c73307a50f5639983d487af1ccc1eb52178e4a485a310c6090c41189630486248e9f1cb43a7474d8e5a1d323a3c72d0e8d4e060279380a057010481552ff8e624bfa440c05311011dce3b98012a72713cc298539181a202940538682a71f01ac09687ab0f114e3617682e317454e2e243860d08761bc29c4c6f1024a02b22a8c67f05120a1c378854f8a9e154401840ad8cfe19f405692b4a70f43448b8842122714e16016802509954e0e0e781c9013a03129c0c0f70a1a4df29bfc43909094df605380d2a6f72bfc2f18b16a67b1a4c1088292a36701542cc51159f860b2c88a51af8052131499e50d385060f840d982bca067129c255843ea06312e428f502b80e200841174f739ee640b427c902a9eef40cc7bb84f920613f067e091af23653e3e8698f8f09f243529b2c05100a60e42410c821105e4d92973c72525cd4de68fb8892a4eb09e420186b9102f1c9493a47858f0a205a39fc68f0c021c94449880311be186419d85670e7d4dde34787398e4a1ce23f8c8bb0fe14dd625a91fca6e747e4212537184f24c0a39dc7250e75484613c9210a6df0b8c10890f8a6db151c2ef85c2a4eb1ce4476d27511d9215645d8854a6d7177c3a952e7a5ce205a9b4c8eb105a108a965c72525961ce22c4c5890de14d9e1858334a6cb23e49645363807e010418c83dd06b5225e44b88bb10114d8613a9302a6bf225446987eea6a70b8c9a9535d86120e541b5535ba4e6207290dd21b0dad4d069a0806aa6b301ac9a080ba85f701d403c82faa6af19ec15d5355a46a20929a9c27305ad4d461f082bea69f22ec44b4775808e1dd23c5c8cb0f1601aa3e8c85f03de208c3e8532980d64ca4109534d912a234c472534b82f2)) (q (ReplayFast.packedGroup 6 0x1662aaed2a50cc20ef2aadc807111a230c19b855d0e4522de44688b6aab30bcc149555787464d9aaaac31f07a10eee33283bb11811ff644a87fca91f523c9525553a7ca115c2198596aaa34d3c43f554f90a22262aa6c3090fa9552e355954987ee5332aa3c46b2562178c47a954590aa140aaa1c39b07e64d84aa0d355084554fe39787152a7b0c5c378553b85e6108aa9cc27507794bde29a92f6aa6f08a434f82b8aa6b47dc95255338fe622f2a98c13b24bd54be9558752aa5b1534912552b8d3e50d22a8c7330aa154a60ab840d02b153c6a788456aa4f0cc4109552582b2548e08f811d0de11e9e23688350f4d5486079951f83ae0342a8ec17b0b1e055a278c4f10ce613a23e8c0ed0fa214baa8dc325050e0f5a225c48f085e04bca80844aaa331a7c30f43b382f2099c1be83b2a49b116c22b869d2499545e01a80e90ef5545633a868109d9544e1a58138aa231bdc3124521906a1ef228dc51b0a41543e35e876caa1b0ff41fa83f9185151c60419470aa170a3417e5509aa0204baa83c26d060540c63609030aa0b19b433c84eca9af16e4a6b550382ca48caa80c83d0f6553fe4128424a9fb024c3ba54fb892a1e2aa7cc087060553de3448738a9eb127c36282d705ba09dc13d80e3246d53ce33986810571139635184e18dea1d3a1c7c4e109ca1a0a1c3c38f0dce0e1aa5dc0f1297553c629a8482a9df048437847b181ee144406a479b820e04ba101c203045d01a6033806300d2084c3ef87b10f3653b6096800b016553aea6c8212a9d31f7c3cd54e78f3204baa72c109025d538e3d2888aa9c31edc3d5812ea9bf002c05a54dd820e04bc3d487b5118d536e10b87d7847a1f843eb54d98fbe1ec23d0c08d0f41520634f86830542187a3e1c12d290204fa3d0c0cb29b21e823dcc10f031e04fc3dc87c2a9b34cd405a54d7811e02cca6ac18f0f7e1e4aa69c09b01e2034a3aad1f7246a1d52a68c827104a20648fb8754a99f1bb4371838ca99b1caca658895103a23d43aa54cb8d961b4ca64d2a524260ef2a63c4c30ba111ee2a794930b2e053c23d54c584d208baa3fd2cf28fd530e135822ca9830c241ca8334a97f058ca52810f297b1e8c3dc813ea977026c06240cd819a1052a5cc4b927c152de2a6859aa96b177c90554b38a8e14fc6a054b18ca64a9290dd21b119152be3ea88cca95b0c3490254ab8d9e0ef2a54c10f0279529e07080df2165529604980caa94703b40718f8ca94305f41ad549f9dee18b473c549d8ac604baa4dc7df0f1152661bc949782f20ed2a4ac8230f79524e2a7859aa92309e416d523b894648eaa47c88d11e552360fc8212a9170a9c11643d585060f52a44c6e107ad521e0bb815aa90b03cc06b5483825a52063d587b6a8ff1afc341547d900e0cdaa3dc67507ad51e618f838aa8ef096c9795475863e10241e9544f8d22513a3ccc7990f5d51ce18583bea8e301f4181546f8876155aa36c4b309bd51ae11a82dca8d3046c0ab5467872a0c241b6546585060f841e848e991ee23a43ac86530e791d9e38a84090ecd518e33d83d8a41b1ae490654618d7e1c5c2408634a8bf0c24461545d8d721d62a2dc78111d21ceaa2cc3210489515e32d873ca8ab1bdc37840bb81ca02eaa29c211066950c634a9430a8a31a3c34b8b98a89f112430c544d84520d6aa25c417285d51261ee9262a85f0f74a17455186321544931544784d20c0aa22c4b50d761422a21c39b0e454ebe37b93aea8831c5c37853e78a6a12e435f93e6a87f1a74a1ec6f70c3950ee04d8030a87316942c15425861a5092a1bc17502a950d6114861ea86708ec16b54318d2e2ddaa17c31907a54a0635d9280a85b12d42598ccaa8572234391542985c24b82a13c78b0f4550961848bcca8471a0415e5421861a0efaa0fc17b02b550761338248a8371b6437087670cf60f42a0cc2e30845505e0c083b4a82b0c641ab53bb87c24eeaa09c2b10d0550460bb8154a78f14fc9e3540f84521a7c312540d8d3a116aa05c6590e7950261ef874ea80f069495f5405897a4f82a01c1a52449500635193ff87da1d3a9fec27507814fee29f8568a7f30a0c1e853f786321bc29fac78111ee1d5a905c6fd24154fce478877d0e794fc605280d8a7df0a0c93153ed843a0ae29f5c54127b94fa625e85caa7cf120428c53e5886e115a9f1c7110d7a1d929f0c6a5018613b2905d20b0b82196432f873d0ff61d4a9eec5d70e6e482c2e088f127b94f7e417885aa7bb197c3a953db88c218d29ecc7fb0e714f5e101822aa7ab21a447453d38866120a9e8c739260e0efa9e7c4490ad2136c4278866a79b1af438884a70c694f2e08d9260a073159481c53c9a58217029e3c5a50b014f1634d86f30e8d4f0e34e84550c391ffe3c087fea7471a6c9d1531788924c5a9e0c0a301a14efe08d93bd82f205529ddc28307ad4ee61ee83d6a76f09b41d653b58b0221b443e45c5a75617129d9c0a301b14c5e2ea931711494ec629a85faa75f08a41aa53ad91e24b0445253aba4ee1cf239bd2c10efa1cda9d4c7770f414e9e0a093a58f6a1dea9d1c6f30c394e8605180d2a73f19cc3a3539d8a6a12e428c539b8ad221a444c539981ee035a9c8c6c125d94db63508746a6b312cc2e0533f8cf21d92998c541263312d42e053178ad2219443e52ef8236055296bc6972599) (q (ReplayFast.packedGroup 6 0x596e00f801709524cbaa2ac31728a910b6016842d02ae15c423656598866128c22b54e381c613f42dc80cb29c617a2b2bc08f016959560b4963eaca71c4cb0b563790b6216441793352c6e5946248846cac9f058c9a2813eabbb0584a7095dcac9b13f43d0564b83a251a2b24c08d2c8f03740655645aa46055ab21c185076959062538482ac7f041caf8563d8afe11b249ec7150ed124e649e8939011158ee360876aac7315fca6e5637801a02d2a7dc04d29f558d600b801f011158ce00a801d011158c624884f70a5d53b699a94ecac5f136405a562d91822274317562b82720cfc1a786f0ac5310cc91d84832c4f1afc31b40a182d2539204fc09f01421a0aac5c4fd0195098e131958aac4b13e4065562380fe021c062802908ad1e3601b878cac4310bc316846eac3f07849e040b7811a135405b561d82f651a2b0dc03d01f20222b0cc50d0a261a0ab0bc6c10ed9575628d84b90a325754a82561587ea2322b09c40d048558461fb82750ea9139638483fb072a4c8495243e987d21392b07c43708b94ce699c8d808a2f145428b8682ac1b159c225560b8af604fa14dc109066204b2148c2910cb60a6ab04c56310e707bc43985aaac0f020c043845b005a04e2b02c02f0056116c0428138ac07020403f845b005e08baa3bc03902ce01242509476ac03058c0879345027957fe084816d0ac6217e42f812eabfb046c3ca55fb80520352afcc245004e0342afbc24f03f2085aafac26b0c3d53760b094dcabe701f404085b08fff1ffc2e355f183de499409755ef8076126497955ed883e3a12756ce8508423ab2af5c0a3256952fe06f94beabd357a457083f3159d57a61fb83fb1575579e55283f7157137d66fa8eacabcb037c6ed55e38d8a392a9ffc6a30dba4ffaaf0c63f1a89577e0b095dd820e04f2aedc82d0851576630586430c7a33e42248d4cabaf03c4aeac09b01a1574e020803d057d574607295cf811e02caae6c6090c1e531272cc0ef01c2376a6facdf506623962a50c3af29420ed2ae5c49f09363baa994c1f92651571eae38786ab9303940768db4a9db1eaca7655c78f5604ca693c6770cfa14646938e02ab8b026c06a4e6984be095473455c38f7604fa693c60b1bfa37c46f786c51bf213dc3168d26ab8337e42bd8de6ab7f01fc03e83b6ab7b021404383b6ab7718243058d5f0c86359a681c4f70aea340aadcc5f30e8d56de2dc8e1cab6b335431e8cd2a68f04fc9a385aaab67064c0f755998c12183cacc55b1a46a200aad7c511090956b630b8e46ab57058c09f4d338c12182c699863d1a6156a637186eb0b35569e1d18bdaab4b1824306845aab470d94704552b807e54aaad0c8f12b3f20641df559d830a0224136826b0575566e122838cab3309ac11755978c2e0cd2783cefb1e0e15ec70f559584ca0912a95c115013a4ad2a4bc3ed24d71bcc3a74fcb8346067c0184fc38d8247ba6f2c6ab0dfa4a9223cc6f72a550d360558121035d002602480091f11081e93585aa82631a7c30e405b82f6163c0ac4009809a3f540048a371fbd00260258fa300120df4aca4009840e01347ea834d0b1e3f7c23c80091f96285437b8fc2801337947bc804d1faa0d342c78fdf0ae2012c7d1856500b62594004861106ba3e6c19883b31f6d016e2b28571000e016402d832b0262217e3d9885f0b5537960268fd5069a163c7ef820724da0d3caca4a158866116a23cc04d1faa0d342c78fdf0ae2012c7d18479094649047e58f9b0c2e00242b08fe28013002402c805b10eb16ac227883910e90d366f28fdf069a02140438721076a3eda1a6cde51fbe0d340ac81792b290d36103802d02263de47e186f708b63f2c2b28a150e42185c7db834d1f353f0e0258fa3076656526f2c04d1faa05ec3194207809a3f541038a3782f6163c319c4a70b610e16261851e840f0e147cb81771fbe012c7d1804d1faa37946f18a37040e18cca91815503b23f0ca4b94172b2b1c847db420780963e8c0268fd51bca378c103802d005604741239593010e121a103c17700963e8c0268fd51bca378c0ac81552b2607641038fc3048e525e13282671f5a106c7db4a37870a3e5c0258fa307060df47e18fb708363eb413280ff06050e160258fa3009a3f546f28de303da525cac98385146e0e0c1be8fc3083a3eda51bc04d1faa378ca4b8de500963e8c31995232b2628dc0ac8fb7084251c47d655938b261654378549780963e8cac98381040e5654a4b8fb6ab2b10849338facab27099413395919f5a10847db558f8f921eac0964a3782f20ecc0ac831d023e1bc21c2cfdf00963e8c0268fd51bca48ec7e5838524823e6c3118617142a169451b438580a20e141c0938b094a17f2ac6c267048d49b60ba926cab1707fc11543d184ca18e2192c325050e0f42ac4c69d08a61892ac3c6a5057d561607993c0ab0306b42e99580ab0712f42e75581835a47c41ec45d38dde174aabfc1872afb151c2e4542b87f6229c1cd942b11e555ee20491eea7bb15042f093dcaaf31c24952557784d608caabac7a50f8955ce2e4878111ee4ac2ab8d3d90ea555be0bb8156aadb49dc2e3556b8d821fd2ab4c3090e1e1f52ab3d0b321aa106c860556582f2056aab1c07d02a9174e2e884c90ba54dae2a68596a3971c1c9b55039a39640e48f45561a61623e4952555f82a6) (ReplayFast.packedGroup 6 0x186436397410882112429286750d02139c680571f8c862caa8c6c17b02ad430e861841b083a42d28c2d71f0b953af675e8ebb0fa941a68c790690afe46128c0c63f1b0d407e8c6901f0aca4602861d125083e430aba8d76b2ea15dde1d1839b17795dd62a085c6aee7014402781eaaee3596430e576f84d2187a21ec43d0aad238647086810b9d5db62ee8d6caed70f94935576987f22b3abb3c4570c395d0e9719742ae9f0fc43b8950f2aaa5d3aba4c63f2e915d960cc83d2aec30fc43b897612aab5554bb1c67b23dd5d861fc8accaebf18fc597575d8d1a0a5abadc4f109da010c95d57518ee25d441f89759aa1e5d5ebab8b2eac6f135cb1b57578c7e2ccabaac7290a822302ba9c3a317755d463b883f12a1e5d1cba7d7490c7e5d2aba6d6f7038d5d2e1fc8c6eae930fe46355747aaf619ec0cc9740ae8b1bdc21b861cae870fe4639521f8442487aba0c31f080e0f62abcc3fb2af14f268e585470bbe4f24478481386d60b5c9398812ae7f08d416b53ed85024fb2b9ec11302ad5cee06181f103955ce638491f7246a4a943309302ae6f4ddc46f923523ee1a3c9e883c10d9e198495257358aa63f2cb99c5cd0b9e1554b98c4c900615cbe12082088aa7154c26385caae5b12f406186a509dd5ca61418319115e0874b94572b808201e401f8077076a0d4ab94c28325c222bc35282690606010403696eb249d5c9ea508354ae4b0154b7a572388765bd2b90c21d04115c7e3758682ae3b07b42fb571b882e1044b8cc1992e2f0c649dd523f8a7248fab8ac28305715c4e10895392b62555ab88c6ab05e61392b87c2e304e64cf2b86c27926ee4c1c981570b8e72237c91a83f70e124c0c33093d8ab13237c3309588ae130a0caaa54b98a6a52e2b83c54d27d153163529587298a0af22e2c4b30bb21712477c74d0ce623bab82c19b0ba15c0e3f988eaa7b34f6495257018e724c1c4645539861654e2b7fc0130f8a063aaf0c6432bc158b6301962ca8ff182ca3f48ab8e4e22aa9f9c68927e55ba634496e8ad7705a4b5d560982e25822b1bc0e92c6d5a2e251968aac5705f4b15542b8dfa50aaaf8c1692be153c625294f0a9031824a40538b80aa4e2a943c709250d0a161f38284ad730374b5c564d81ca5932b50c6892d4159de0879676ac9f043cb2754e38126538ab7ec6fd2ae1551e0b181ee8ccf1adcaa343bb8cce0eeaa65c65d29955bd635e96f4aaf31aacabc56bd82d65af2997c051265d0a6e0b5829aac4b038cb12558b81c6562ab10c49b2c4151563049454ac53128cb14560b82ce582a05bc0e3016d5bee0b4812e8f4303743d0552784b2549a39bc5d70e6d10c6302843083fb181c0fe478f8c0e1e3aa4bc69d292d5b6607d96d8adaf05ecb6b44e187d61382931c3df24c55236127948cadf31a6ca4b551382fa544aa45c2692915529e07194a6a94703bca5154318d1250c2a28c68928a1231e0b088c6915b1cac456489184da2242004c047001128562518a14adef03c4ae24fc3881a3f0aab0c4ab2b49543e388950ea81f1bdca0753d389464f4a9cac1ff272949a62519268a4af010492b52878802558494356f58e2218d2455c60311564b22b79c2ed2dcd5bc617696efa6d253dab76c4092aa94fce9f99578ad5f0c74b5756eba5764c4c0ce83d6add34f64abc485f82da217ab73c3f52a825852b72c3ed0e995b8e98588eb0e75562691a83bc850b1bdc11488af2b120a141408031063a04d41ad56e1a6220f0ab6fd2310eb55b76329865b29914c7e136931eadb7116401480c4adb309a41538304adaf16440ac56d59182203c1b5568188ae5a0422d56d3893a03bc3bd56d1895a16c2b67c6a10e9d5b360ee93c0ad9707749d056c98e2e18e2a1ec22b287a08b2b63c2550c2e08560fc8214ad8b014c018824102a95b0e136947107695276084816d29395b0607a93c0ad7f19ec3408522ad7b0cc409956bb8ace57c2b5cc4d90f415ade336867b05711f3e3ef87cead6b03dc06a40a9815602a434156b3899a5962b58c4e32cb15abe18d8030ad5b040c17f56ab86165854ad88336ad531a5425985d909b54cbe0bb932ea7ef1ccc9fb56a786360c74967524fa776493c0d0819d25695a961208636a7f7176c9fd56a38962136ab50c2f3242e4ab695686c6ad3f1294242569d96322c042ee8b22ad371e7c3da80cb001604f2b4cc6af05b51b2636586c90cd55a5e203942e8d53180c35488a8a4d71a6c9355263a4c61bd4b4ac6750e9d5a4e47c8758ad2305dc0ab85550b95503610f8208a3bf503427644e989d213b434e8a14a3ab03cc9d048d184f223427eecfdd23be13e48ea55dd820e5772b47c497085e13dcb1e479b82c21e6ab1bd63109ee58dab46c17906f2055292ac51b2476596492a86bf0a3d5a2e9e9843324995a2699a9656ad0f185c69854ef8906589c2434123824653bab42c4d72d07023406e80b4ad031a7430f567f85421a0ab28c42f2ca159f627b9650acf716e42f256798076125c979567781be593ab3ac01f002e05fc2568088ace7129c044567181da599ab12c0932c4959be2dc9136ab6756cc05a566d894a1444241566b906a01aab34c4a909c6115ab33d2f32ccb1f340f742c18f8e07ba15bc2b70cea0b02b31c5710b6159862908470ac37060cb0d558fab1e07bab2fc22b026208bab2ec4ab0b61)))) (q (q (ReplayFast.packedGroup 6 0x4c44bdd900516664fa436f84cd271a068c0cf81872f5a0cac90f82790782207491a87f124e6209421183a52f6a2a7aa1cc7012871487e4e189c7243e5ec2802c76f2f764e3498897ad0aa6068c0c3876f200a1bdcb408cbf14fa29e45d18fcb2d5e4ff41109235104a108c1c9835503720d62b40c6f70aa6061c3578adf04f20f0440e92350fe2223c412842703da2a7c346829304161b1c29286232d0212ac2fb50058aa61dbc22e97591b1233f42249149225e06e40dd90051e8a158c26b9147a28e17b48a257bba6221dbcbdf97baaf870f9c06184bd2e5a0adc9f082292f8314dc22d57bf88f25d62bdec64319695eee1f38553034629f453c8fcb2d5e0874a7982b70b9606dc36f835aaf670bb465f53118ede5d8c98884cd271a061cbd6832b2f66108c1d28adf16662a7c9fe8275103a1fc493997b4af7314d4bdbc4b909d95ed6458868d2eba5a64149968303f21e5c32187db042d5ecebd6882710322b7c9fe8a9eaf6332d4bd7c643197d4c463b78b21030e1dbcbd68adf153e2bbc9fe85d526225e3abd6c3f515bd5d8e3b784792ec55eae01681aeaf53048c0d757a7a7c217cca9b544d8dee5132bd2c6431af95e8e1768d88af131754bc4545f8e06517abd0c6bb266213f416d575f8962137a9f7c0fb01891fe63fc978e9d1706dc15f47ef8d3222521c7c21d057d0dee3f7837b0ede0e3c745840b0ffd45fe08d968ca03b407c2b1856722fd3a061768c6e8fff0bb4599438f871e1dbc745875f0ec2102c20483e127de0f3474096c30ffe4ebcbb147ff9d161024205876f071e1d7c3b093ef033a3a04a3896c32ea604e43ff842910522044baf5017a02e158480e575f956e2b34baf8703046a4d723ffc1a507c21dbc0f687ff2a6f030c0e747ff88162c84394818708122bbc3ff85d51d753a060d283e10812102c141876f25c23a04a9b976396665d663218b289d03061c3b783af2ea639fc74087ff956e2b345908aef06121c0c2a085d509661ffa9f7c3e12e2e546cba993ef24ce5d64214882910225d7e55b8acd0e064d7411d975eaeb34eec193971728e204e41f081ed03914fbe4988935280e5d8a745c38f0ede4c54bac482b87b64fba1c7c76f271a20ac0d28199034206743998e8b07920f3420483cf071d5d7e31b8b2e871f1d843af876f071d5d261cd8c5ca5d312d42e447838d5a4ba21c7c2fd030e2ccc54f8acd16421a34baf86af04e60e6c394974915de1e0cbd0838f282e09ac92186430dee2ca21c7c38f0bed5e8656687030b46061439183b511aa099c9398637116208ec597438f926224d495a838f2f42073c300834f243e2ca2bd0c7290a4a14d43638aff116a12d41d847838e5209cc357868d224e44a473f85b70c7e19ac59787832f3f18dcb91c23511613a2e41581990ede5d62415c76f1d16102c204882b2f365c8abccc07f00fa0ed2bafcacd07360ebc88e57238ede3a2c205840910561d843af951b05fa1ccc5998acd16420e6cbb1831907ae19d433f82892cde5c8c0e4941704ce18dcbaf5723926a24c409a8137006258ac1a783b52e4657d4597863b16515d8e1d7979890570bf41ee83af2ea6108c7408e7f10565d8c2e784af09862ccc54f8aff0d1a4a02bb1d7530846209c17e83af1cfe2adc5668b210e065d8aba9c39b2ea55e66bcb966f16414246373876c9d170bf47458e87285e1dbc8488b33153e5e5c34686af04e6108c41587f124e6223c44a975d2d321b1c26884f50f414246a17876f2e964bac1d7911f2f32424489f579d8a6a147abcdc5cd0b9e1bbc34083d6af330e8c602579787462adabcac2f3153d5e4e6c4863d1b1d5c7e37285d0a123102c8a085b921210dee1bd971f0ee15b56301870d04765b52bc4c4492f125e3e2a0978eae3f5c7c14183e30d461d3c37083d703322cd2bc8d34f109e4e5abc7c4b30b8d449689391250ac63ffab8fc28307c61a8c935874f0dc20f5c0cc971eaf1b22bcb01c2692db20c0cb01810309e15e26aa8861886f70dec3b855778cf2139a402c3952982201421150f191361fccb874c73886a11721bdcc7305fa0dea847c26d07690dee84783e50332069487892630dea5b3c3a7866f06f65c7c6c58d7f19fe11242ea919c86f70c6422e960f08be00bc9fb8085010e08b41bd8354a1e35e24b8f8c171b160e8c108974f223a55dc878578b8c862e72847c3e52f16423ab37d08d2533449c2dc9128a11f0f94a8d82312f12423c60b8d8b04225d3c878508f85e6423c89a90f1253225f44bf92bf2cde301a94cc2f304220e8c88e83af25322caabc5c3190dea5a56b4a83d6af132e74bc3c643174931ce639926b0ee15d262a085d509663a6cba4521f8d3a187490f861eaf0b10d422b578380d6212429757818c3e188c25184330d3a115abb0c7010b4a1c8aba8c2930416187a402c805104d5d3e17182ed174931ce1f287708fdf1fbc639876f2e9d5d0e351874e98e71fbcba88c732e865d82bbfc17f02715df63219180aef7015423f803098e731ccb8f8b3498e70fc4639831f2ec95de604385b0aed318cc31a4c73aed206641f892268fdf0f9463987eeaec70c24baa4c7387e231ccbac974b83325d8cba057498ff2171a639c3f12e96543cba447ef87c20f946ca975107ba2e9c6c68c1907f231cc10882f30d0e1abcb8787ef0fe62cdc44288bd0332) (q (ReplayFast.packedGroup 6 0xbcc3fc91251e920bf45b48643196e1a34805861f0416098c31f8cbd0e3218dc353950504e6149414995330d8d402e0dd95832cde32ba7a4c7f9100a08841bd8b6905e630a485f8bd10746190c65b91250ee21d143a189cf139227341af95bd2b7e4bf4afa9259076e057c0f98179030a3d2482f8ff7201603942d3864f2ccd417e2b1905f216a577c072864d0c9e4e927a4cf49212e18727a4cf490ac63c9284bc4410376138c84b85a50ac649747fb8fed1fe603b4b275097a0be42d484b915501da5802892c37b04421dc43a2874316d20d7c64285d5195e5b8417e9125037e06e493681c32156423482c8f4101625802892cfff224a159c89085532eb15b8664285d5195e273cade95bf2bea49641db81f32dc208ac01380c5038e066c57056e18c4a115c9f284352e0a2b82b45c7f1052d42fe110877107d630a27a7c4410a4a139a614c2210ee20dec7a7480586f608843b896f92d151fe6110837b0ff230a440290bea8ef066cac150bfaeee42fa99dd6e12e5d20163b883eb24d6190c63347f98ff208843b8839b28ee4cec3a18745100a389cb798b4a900b08841bd8b6917a20bcc1fc8804a8ab52ec0e34805900a082ca2a533b8ff208843b8837b26755a2e3218cb6a8ef1fe4110877106f60fac99d54558c86187c65b51eda3da423a99dcf4f1c4e3ebe935978a9e9f190c9358cb68ff308843fc8f4f2eee3ebc85fd6f317793ebe110877107da1fe47a7822106f60fcc1d797770822459a7a7c22117430fa43b847f984421dc435187f907d20dec1108c2907360ebc5e8877108225434176911f0c8632dc379976f0606036c07d810301fe03d47a791751f5e023485f917903d6562c936879f202a1f1c09581ee8ff30dec570822186f61dbc11087f917424cec65f8c1507464e34b73533ba6761034a87968b2f2d4cee1f783af2ea60bf49c6911c97432e8465f8ba304ea4cec6378715081a3f0c18b91ef1a520bf49c686a707ea4504bd193fd03e2061c0f3930502a635f42ee8d6aa6772e8c9c6954297431cbc99d8715081a0c5c33897b123de543c9c686a70c7e2e8413a83f52f464ff432181f1030e36140f3930528aa054c0a697450aad4ceea3b938d07ea18fcbc786bd0e225ecc32186370c6a4cec632579fa4e65e7abd9c6af04f20c341cd97b2af1f2e84aa18c6aa8ef18fc65d86bd0e22190c31b8635196a4cee9ca86f72f01487e38588c28ff30dec3b782210ff2487c395933b182a0e8c1859477081a543c6c796150c061bfcaad881aa8ef305463783a32f1e0fcc212842301d61c0c18596152d56206c0958807102222340f7955706da1c8ca3b87cca6770dec3b782210ff2487c99d840d2a1e5a2e31f8c1107465a2a99dc76f06f608843fc9753243e0fd431f968b0d7a1c4499d827905da5bcc3578bbb2f671c0cbdf8812ad175bcc608521f997e2f3cbd88c270e060e8c65f872f2f661abc31f8cbb0d7a1c443218cb50d3e182c61383f9061218dc31a8235272a4d744098621101e09c4332968b2cb25d54b838cac8ff31fe490f5749a4e65efc16b5587946e146a3fcc76f0ff21034a8797490ff21034a879586af47207491a9273104a0b5c211823507260e22ac3c76f2b0d5d266c784790c7a3622ac3c479203b190c80e4a7b83364c1253bc0c3203e561a3fcc76f0ff25d241fa830d07361c0cbce8a7b14ee09e41de881b246a2044446882506d60db43918423084a094408781630b4a169c17593a52b555e761cd830d07ea550613c82ed2a820ef2ba4cc6f0c8611e46324e818c061bfcbaa47f98ede0fd43fc8c6f115a0c341cd979c8ff30fd4bd18e8104f21abc1e0881d246a49cc41282d7084608d484d899b133a1fe4b9a9748a1370c6c84d57a3873650843219235104a108c23c97a2af3b1c0cbe347f9933626743fc8c39050a190c63247f98a821abc13c872b0d165cbc3fc86cb0da65e72be3c81b10220dac11a823b1b1e5f1635e87110c6d5ec6206950f2f2f18fc65d42218ede0dec1109796af5b045409c579795be2cccbcb96f3156d5e76395887d1106230c985866507895e3e381830b07461cac41488272ab620643329302aec749b40e357598956115ab97c5d52f1d0886110976305f9574e1f386a5018622bcae981cb039a08a410e85f3026a4f8427884bb257601cc22d501f87ce07cc09b9536a03b18fc6c25017a03a405c80f5723896a171a3fcc5d509661fe2ac3c6a50cf65414ac395d3044648fab90c31704da0ddc181807500da5cd484dc2812e4142663398681057d40161f380c3039617cc0fa95150606088cac34e9b89725e72713c2f32a8516de020803d056d08861bd90052eb25d8cbd882212b061cac3b7938d2f5a09e454f8b212a862b3438a85b71c4e3a7c8b085bb2e45389e2df85b91d3516de71390992e4616dc84d4221af621dbcbb197c50b9e173498286810dde103c49889352eae5cd4321972f04422ca2be2c2790e561dbc9c697ad153e2bbc59095430baa12cc56687151d355c8e34686af07625f143fb9722af8b18fc597913f8d7a18da74dc68d0d5e3a6c89f83b10c7e1d843fb979f165d5efe11a8636af7b147c2578894af77134436357b18ede2b7abacc76f16654c4606192df2622072ab40c3e70b9e5cd410e94f2a43f1dbc90f8cbea62317cca8a521f88f25ef2802c37b0ede) (ReplayFast.packedGroup 6 0x2d345df8b5918ea0e8cb0b83f12a752d3e475882d11ca22345d58b4f18560e8cbb0953b185e0fc4b294b4d88121c54a879617120718fc66446a98f222dac48191350d12175c39e88e70fe2237c39286a90e2a2d345ac82f30c8609cc63e863f05261bdc63f820b0d7a18d4b2c8622969b1c5434485d70e7a2d34afa91ef2a1e585c35396a10a4e18fc64455f58e2a239c1f88761081a5e7c31f8ada969b18fc5b2950f081a2a32354cc1b169a12cc13986a918461af43889475ac065e7a89ac18707ba0c64a17947507ae102c17e8271157a1a242eb873d11be1c942598a8b05e63a0c35788a892071a242eb873d11ca22341cd87032ec21c8c326864f0c7e16a448186890bae1cf4475882d226a4a7c5ac51358d12175c39e88eb105a239c4479135253f0fe4a9d513596ca2d7c17686af28c21b1c2938b5a9207061c34485d70e7a23ac41688df10f20f7418c942f07ae0fc420582712a7644d49988902a26b061c18c83d704e2239c447927305da1abc16d890309fa1b1a481c8e7111e49cc17686af05b61b1c023809301c6032c481942696d70cac34485d70e7a237c43c88e724e61fc42a0972f0b8e19a432f84b50f462dac60d8b5918ea1c5417986c10eda193c1f897b496d70f7417e8b6b16eb1024aaa4b6b87ba2d3c17991348f4723ac41688e5111a0e6c38197610e46193431f85a90f460bccb5087d108551e8e5b58b6f28c22dd23c8c7910f464a7cafa96072c522efc1d196f10c7e0fc4a878c7eac531c5434485d70e7a239c44796ab2c515b8620687f2ad570e8c34482ed0d5e5bc431f86c707e2149ca879617191158a631f8bcb2a1e103455256078d12175c39e88eb105a2ea417683a30c7e108c611960387e2543aafac6890bae1cf4472888d11ce223c1af839b075e5d8431f83372bea2efa19bc70307361c941848336abeb2f145e582ed0d5e5184363852717814a7e0c386890bae1cf446f854105060f84b76920927760ebc2058307253e2a8c90483f12a9f0e8cb78529f8e4a0e6c3818eab0fa91e8e34485d70e7a23ac41688df10f223942a0972f0b8e12bc33184b50e4a1e8c5df8c750746517c17686c10846306c1f891ee8f471c9414183e12dda1e8c61586430d824a7c61947a38c86517c5ed8bd30d824a7a3c8d54f030e5c5c19586890bae1cf446f88e5111a2194473888f24e61504392864305da1abc31f86c708f232c463e86bd0e2218dc2968527046a321ca87946107e2327416b82dd0e021694bb08665012e09dc06587d50ad60e6c3d1810b0f21553e34485d70e7a237c43c85412e5e171c334865f2a9e190c23c8c7caa9f239c41583f10ebe1d8423c92730c860bb416b863f046a18dc6785543893e509aa99c4bd0d4a5cb49f0853727d25cd42a9845b0dbe51b610f861ea43f05bc24f87d0a0bf285428c480b8c06487a335c18708ff130c2e7437b90d2202a110c56f0ff2049c05781c4825711fc33586a106f608840958cc109c2305c1d196e70d421384170905ea74b0fd413c83c0a5bf0f9c061951525bd45a63909168a5fb180c454525daa9e1fe2267c8010bd511fe1bd82210256330423f866b099e305c897c3a32dcd133e1f48ba52a8631c418b8cff07d21bd439683eb24d61d3c6c5866f08920bf46c5912f2c1e1bc438c8fae88ff0dec110812b1982133c60b866b19fe0b84ba786a307da5be43a78d8b0db21a44224860114fe2a0418583a30e560fd4b0a96ab103a206c91a8127269e2194446955b104a1864bb0863d0d9a1c74212820b1ada36442b481ed05725adc31a85d503920a0423f8fcb1afd0cde403888d2ab60cdc39185631d7545760cd85cca2ab180c3598894a17f168c46544cf8442133c33550998a9a1bc27d7c63d1b21304e35988a88ff31754a36466b84421dc2267c3e92e9d04ae267812b0ff20884176866b217d1fce0a981e686470c8c018466b8ee23ebc89286a10cd6301cb838643181a1bcc31f861f0c3a304c13187192c5218e2335c6af04f20fd45a5868d0e56190c31f8c0d18261bcc38c861f0416098c14986370fda1fcc35f923517d60ef425a86d30cd53ebe35083ed2df2030c7d7960328e25e3484c95152f4e13bc25485390272581cb1a50bf899e04ac3fc82210ee242fc892c3a32de542fe3218c0d0d361bccb7c863f0c3e187460982632cb242d638c8638a12f171c33483c0a0bf3ebcba7500b8b5248da7d7c6a107da5be406192df056e1a0414084ef2f4e581c1174ba18cd20f0a45ec1870321133e11087711e92133a402c45b09e1133e11087f9025620145d0877107d60c5c37a900b06aa082c3a7868524d61cac17e91351f5e09d474182930fda1fcc45e864319ee1abc36384cf1151402e37a874f0cda49ac17e977d0e3218dc1fa837722593d2635084e0900b0bcc110880498531104093856e900b1dc41f483eb1f5d04ae3fc835f04421dc41bd89cd1392273c4028b6905e630a43a18745217e2f441d18643196e3d24805905f2b7a56fc97e95f524b240341db812b025207cc0bc8185216e41848ae85a50b4e15940a091490f76425c32792f2a12f03b4072915709c63d2a805d00b20bf0bf4893500b939e56f4adf92fd2bea496480683b702f206148ae85a50aca32948a4871b2cb24f942ce4f4984420dec4028b69217e2f4461483a30c8632dc3b887450e86))) (q (ReplayFast.packedGroup 6 0xbb417e8721218644f25a8c6890c7e223c17686af0d8e2784a878ce918b2149c38a96171a3127861f8875f0ec210245a8979f18b126961cd83a307261a2439c88e724e6223c4d2863f25d61a243af876108120bb435786430d8e278429286370c6a33249ca9659018e0e145ad8c330a4e30fa4f0cbb718c20c641ed93ae934b0e6c1d18393116f18fc45b84091766190c18c83db275e315a45bc82b2a1e300218ac01102560c544f088b7134a5c1c5b588e5111a5d8431f8b5f193e580c3e94b6bab06485c0cd8a8c934b2d843e983f10c7e543c65448b793c245844d28b6b116e5d825b5c4bd16d52696b8389a7134a54ca8b0c63f1952543c1f896f09d1f0a047e549a993522f1c1428ca696d71a2417686af0d8e14949f049e183f65bc41f8863f25d60fc4a878c592e8e2c724c9ca772e511f4e90b92d92a751aa60d29582862b004409586a9062a2784bb0863f2de20fc4a878ca91846327c8f7859f8cf24aa218ac6890e7223ac416863f0b3e1f4c18a459f8d121ce4472888d0c7e5d84473888f2de20fc4a8782ed0d5e1b1c293898f0e2a55ecb0b867915f634642cf8d12931f31644c9898f2b022b225adc69f0c411e463c886c696b314942fb4b478e7a485c2ed8b5895d70644a87819b081d278646789df8efa53da3f2c1a503211f4e1f8950f19d227844ef958115d51c7e0d2979a8d5307ec09545c38196133e98e81ee862b0bb421141fb87f25bc2008c12b0d522d1c267801103f5042e04780e52b6500461d383a50746175c2a086890e7a239443285c1099a237c43c88e7111e49cc392864305da1abc085864d0c7e1c8438f86c70b8e15a42b5844102120044658943f179507ee26781fb168e1aa417e812b0d12175c39e84cd062a0bb4472888d0c7e5d848b081870d5e1a24473888f05da1b1c32688eb105a49cc3f885c309fa33246118b65193e2b6cafa87f303da10aa2e1c2ed16b62dac13980e92eb9133e0fd8b470d5204ac26783a7074a0e8c2eb85410d121cf447288650b82133446f887911ce223c93987250c860bb4357864d0c7e1c8438f86c70ad215ac220810b0b8e061c0848b4d00222edca1f8c6082171abc2a085d70cd2042a267c2fd0256133418a818705da1a242eb873d11ce223c35786c70c8618fc475882d11be21e493987f10a821c945a684cf0b8613cc25a931909fa13dc6648b5518c209cc14992810d3a082c74792690c41170e326812b0d12175c39e88e5111a5d845b59160899f03b421543158d5e1a242eb873d11be21e42a085c70b8619a433184b7096a1f920fdcb470d5204ac26781fb0fa60c5294cd48302791f4e1d383a50746150434485d70e7a237c473888f11ca18fc43285c124e61c9432182ed0d5e1934390871f0d8e15ac084926500231c4435e8637046a1abca878cc907e2011c07194f50f12181400887d30fa949966588479179544d608481692b1d3d3e93281ee8b8300dc01d856e862b04ac34485d70e7a2394446976111be239c44781fb0c7e061c475882d10f249cc32182ed0d5e193436385c11e9e0c542f884fd1992308c64f96e115b5170629285410bae170425793e09e9f1a9418a84f309fa33246118c9f19622b6c0a988cb0b321b7c934861c99931af4388950f0c6e0fc4a354315899a2dac076842907e2543ca5c8c8883f71a242eb873d11be21e42a085c70b8619a432f8663096e12d466485d70a821334344873d11be21e42e386690cbe042e33184b7096a0e8c344873d11ca2194473888f24e6237c392864305da1934390871f0d8e15a42b587d5089a042c4188839062a21640fd852f01c60b62664c4cd0fcb1a2439e88e5111a5d8431f886511ce223c93988df0e4a190c176864d0c9e1b1c2f587e511121f5441b871d089a15a23f2cb6b0bd6038c44482d90fca07ec11e44cf8d522d1c09584cf030e5c5c31f8cc907462d345db86bd0e221fd45514cc98bae150466481870d121cf4475882d11ca2194176871d085615ac0f6812707c20722664c1870d12175c39e88df0a820a0c1f092e119925bb4b6144cf8d521a9409586890bae1cf446f887911ca2194473888f0a82171c2e184af0cbe12dc25a84cf05da1c843638f4f0ad1133e26686890e7a23ac41688e5111a2194473888f2ec244d4321864d0e3a15a422684cf106544d6bb084cd0e46169c17686c7085603b45b54b4782561a242eb873d11ca22341cd87030e46168c5a34b5b96be2d94a308b5a968f1a245a3873c9d7b1a743104cc9a7760c1c75e4b6b8a5e2d3e2f5880110ad2d1e475882d11ce223c17686af07f21b1c3c88428967f59643d1c6f70c451e46292971c8d5304ac34485d70e7a23ac41688e5111a1e4435487a3030e2cfc5a396072c522efc5ac83a305e65d84a9d842b18f20fc40f687f315a12d1e0c382fd168e2d3618f840928c655ea5a3c12b0d12175c39e88eb105a0ebc5a38b4d2a1e2d3c1d1863f176d2d3e1799298969b0fc4205953b07462a8a5a3c8eb105a2ce417683a30c7e108cb018b54967f1e4435486890bae1cf4472839b06be0ebc475882d167e4a7c19b8b3c967f1a242eb873d06be0ebc1cd88eb105a4a7c34485d70e7a2394446863f07365d84473888f066e2d0c5a382ed0d5e51843638527167d1e8e34485d70e7a23ac41688df10f21504b9785c70cbe12d43d18b4f0e2a) (q (ReplayFast.packedGroup 6 0x30fc0f887f303d2031c16f823507120e4cbb08b8d17f211e46b04c3f956a2a74ae98aec934b16fc8dc49978e76237c91a96150e2a1d842068ab5132e1a5c34789a51539265e39d88df246a585455a892b04f24e940c388e510ca26e454e847907ce2c9c31e8b2d0c6e18d41bb8a15132e11245768c1fa00a4c424cbd1690ad122b62eb854105e21cec46f92352c2a2ee4456899513321a5c347869516ae318c1428c36915b175c39d88df246a15041788279077a1b4c9d281872c2a2ee44cb8acb11ca2194473872513722d5c1f388ad2e763104a168c1d8d7622524dcc73b11d620b4472886511ce1fc497c82e308460a5c1d283a7021602c44dc48ad977209e42a094b9186e12cc44a86b518d211e463184490ad251842d28c508fcf52940b795428f8b1c3c902433780220fd4008812b0d121ce44728811111a237c91a88eb105a22b44739273066e09e417686af274a524416b83bd0126193c31f83110626063c11e87e70f892d4634082ba915b0e6c381830d07e622b4bb0842508460db417c964e95d70e9c08547cf8f9e085a4dcc1ef226a1f342b595ef0add22ee46f923511ca2234408839b0e060c3445693032ec21c8c1b6827f0b521ee219bc6890e72237c43c88e7111e49cc2eb83370d5a09e417697a10d8d0cde2eb85410d121ce447288650b82237c91a88eb105a239c93982ed0d5e4e94a4884270846011c06f94a50c9a193c1d3942685e31c0ca564011802204ac45d833716ce0bc461289b919562d444f0d305137b066c56e49b98e2a2d9c90b88df10f2175c5a896171916291c9988add030e17740f887f319410bc61cd83f90e06485c475882d11ca223439185a90b4e26e44de8425084603ac1789666866f0cdc4dd89bf2a665cd464085db0d2a1cf4472888d13c22bac5e683a32ec232849548b510cf247ba5a8c40d15b92bae23c909b1966090431e8cb893c330941cd8b512ec232e45758ca0866f32ac2eb833715ba07c4a878cb916a230947e18c8b13c22f341d1873b11ca237c44688792ec2291c65081870fe52d463018725073627845e689b511ca1cea4f0c63d08f232ca19bc5d707e21d7c3b08add081a30944f08bcd075e1cec19b88e493c31c0c1cd85410bae1c944f088e711ca237c408888d10f25d843918ca10b5211e465986010d1e18f44618cb9061e518431b8c8b046a1aec52384b506de225409f827b0f6e1f040c649e1937626fc39e92930d2a32cc1428c809177004409588bb13c24bac5a84c01988234545b5c39b2ec12d464f0872516aa2394475882d16a22dacba5819903e20ebc17e8c3f183a307c6008c0318b639fc4da4c3f87460e6c5dc4c1f85fa3074b378c01968e107c71f8c00983b108c7578b47180326d41718b5696d727845a88b5511ca223446f8b1f16d60e8c55a4b6b8e4a5d8454e8b150d2e1c4cb2982732a1e1db457e8b2d0d4e12d497e4b5f85c62a725a8cb5511ca2234a24942f07ba19ec0cc95550eda2b2c389839b16a12d5690b873b0bae2e4a5a8d76116292d1e1718b48967f0b8c5c949e18812102c565839b07e22644475882d28322a724c8d217153922ee008812b117626c44f0882b06be0ebc41583e1262a2cfc4728990967f0e6c3928ab51d5626d2523c5412e4527861f093152e122b2a4dac703136922ee45d89b187c21c7a45dc01108161024565839b07e204ac4d888eb105a108c20582e111764b8457648bb85ce0bac09587610812102c565839b1362239446f887911ce4d3c3af87250d2a2b2c381888d0e4616a42d3976107c222ec1d78ab51d5626d6184955a91770b841f085b706560a34b8b8479030e06840ce972f148e292c6ac8d730f0e18f422487d91af2186445d863503ee5dea4d8c40b1323264439d49a588f22c9a4c8c5d7163d22de5ee847919e522c60bf86328a5b4cdc2974315830e5c5a102c3e1280d0046095868900220c541d1839b074a14b44588b550d121fc445b93e92b061b7c37286eb13220814a87876d0cda18fc5b282ed0c8609ccba88cb0840b12f4397876107e249cc3f884cd0c86269431b979f040a4a8c5b149a58c7e0bb45b282732f6926469f486df0aa61a9425e972d27c2010c29b953308b650d44ae48b7978e26445a848b18d122d5429686a907260e8c1cd88b10c7e2784a878c0118b20f74aaa48b18d5222da296c3a7074a0e6c1d18689116226945a388e716be223c939868905da1abc32186c70c9a18fc59f87150a5a543cb0b8c7f0a4e3222296c715111e1a2417686af0d8e49cc3f883f10ec21034296979f151914b6176868918fe2d944da89b10a592cfe29286af167e308c3608385018e33225afc68911620e8c1cd89a5168e239c5a8cc1f0e2a2d8431f8ca90d7a51d24d2c689134a2d445aac8e70e712d4644792730d120bb435786430d8e18fc29292650d7a543c66480c7070a2cfc2068b510a4e2b425a8cbc108f2321a59fcc1b0a4e30724d2cbc7132311e43218ca691631a244d287391162239a4c7c3dd280d22c65a883a7074a0e6c1d183930c86193431f88b12a1e263c38a831f071655ec5a68679035a4aa4b0e969116bd22c644786890d5e0bb436392730fe20fc43af8761081222c4bcf86370c6a2d4c59c9395167d22c61768689131a264461a8b550a5b14b413988b10f0e0a4c3ec95f696a30e6c5a84b5f8726) (ReplayFast.packedGroup 6 0x515c1de57e1833611fabefc17902b14fce35593f2afbb09e4bea43c58b720f12bedc3e50e3d1fbe25887eea9631c9446088c311e22394a585231a462472a2a8c6f507be1542becc6ab23955f5e9098de49d1f1c6474755b1ab620cea9edc71927b526962d2853f10ca26942b6573d86161bf4a64c4030d7209e4a64459f8b3e5cf2beac6bb096222a260ec4b518394a2694488f2afa719ec15e44c78dde0c8c26385d0afa32394432856aa96352c439e57cf8b4a46dab98c5532e62172aaaed1f7246a5572be6c6610781068e0d184c90ba118be358862eaf974b043be940b19915f2620196e0a7b71c042d2853f10da4f6c2c057c78d0e2252be1c0f301a55146a28873caf8306949dd522b8e36153491557b58bb61d02191c32106455ece0cd8190af435e5c976819b2f415ec606f81eeaf4f4aa4bd1c67925d95e8633c9202af3706b40c85495a92a1792bcbc40f2be95e3eb0887ecaf1b1adcb45578b87465df637e91f2ae9b1a64ba65775903239fc1d8543384e60b8ca19576f8dfa5c8aba8c041007e0d6aba6c6b709625332ba5d2d926395d1691a9538ae7b1c4c3b6572982ea5cf2b91c3fd2dc122ae35888aaae434eb43ab570b8d724ae2848d09107b14ae695c88a498531a7c6145709ab7a117a988d31127755c1611d862ea663178499846d78e4e1b5ab76d6dd2e15580e29f9602917730fc45d873aadd70f94971529d8d1a4a72b01d6032b671cac40c95b2adc7177c9f553f58bbe4fd445f56e18d724a92b61c6ab0d124f62a9ad53511bd5aae1fb86fd0e4e0e8c18594cb2ab65a9640d96a48daf532c36b88c326165a96479955c9d034b2474088f0a9971994a6556a383d6079cb4bc0a301a95a46b7188c8ad171a5c9ec568183325a5ab14c1950249581eb7b81e49827180c25a8c12ac07233cbb055f58e261da2a7cc08129f157be1f2874caba706948f855318a7e1c04a9855b39cfe2302ac7c5410bae0bc2aaac7130fe954c6446886d0b4a5d841c995310b0555361cd931ca49f0f9c18c8283249e22bc10e96eaaa8712a422f5533881a47ba94cc10702c24a629fcc3e327f12dfe54e8fc316fd53f65cc863d173d52b6a569438a9eb066454c54eb85065bb2a56c8cd0e0655321d5c72b061a1c0ca579438826f0c5c09b83ab06ad51d6255845ea8d70bb435786c68c4b010c0208624a887102c982543f88164c52a1cc70328854c5e2a09316a86b10340a981eaa85b14fca1c54078e76237c91a93a4a77312f427653af8d2e485c17182732d16239a9cbc6030d6612d444a4c2984525444614944c85e30fcc1785337880e07c40cc87f2a63b0fe4a0c47ad8f5a216a988c199082d16a60bc92fa8b4f169c2d45305833250ba97ec0eb25cb097cb3345a98b52599a951c5db0bae33ba94fc4ed2f8213ba91cc72507e60c34387865724721ce28c2d2351cfd45a633e86f08f8b0c343e25161880e56028a0c1ad2b0544f629a85f6a19b07a40f3926d2e99430e1f3973aa00b049c0e34e8f8d7e18d2743d6af0de139fe33286d307791f1629f87c48f231e442134e3f8ee61e4a6b3c13b046a0e4268cc617089933a624f96669993175cbba452d8a5a02d260fc31927712d5636f85d09497435c1e490cc94731124b5149b984e655624d2c4410c39265e24f852e9323038c29794fd10ad0b76025804705b9088606182fc8257112411040118256004497248b78a4a5a8227fc423084e0cde24f826101da05bcb3340118256004419b83f509fd22b6258889489ff09e427f873b11be48d41de831306220c1c36986d5274a061cb0a88e510ca239c45689a5116e26444cb930493232e4c5258697137122de427934f0e4a22dc9828ce90b9e1a5433984af0d02130c44a86bb17ce0f9c23c93971a4122de1468cc9183e1a3c224864b0ad215bc30c85a929d604b227fc8ad134a1c944c8840d1f8647bc53d88b70d4e2e4c5aa8b3f1a360bf434b88e722823a1c940927309fe52424c8c8ad134a28e445b899111be48d49d28187260a2c7a45bd1ef0cf2543c2ed88b711be48d4b0a93a5030e4c1460f48b78bb61c9439c93770caa22dc1d1830b2c2a206c446955b2ec21bfc6bc92a91acd28e62ed8279115a269439287611472239c46f92352c2a4e941de81870da60c1c6748b1f2b06173c5bb9431095e130c9408cca99d3307c2a985cd2b06173c36f855513ca278c5ee84c900620f9cb40821d2e420d5260fcceb18060f9c60f4a398bb622b44d287150e5e1c9490b873926ee1a1432a8ce9103628e45aa9451286225344a78609097a4fa4b9a86830dbe080430f4a39911a22dc1d1830b2ec2556c37f8b1f0aa6346425e97072b06461451d8a391d1d34664f289e319f25a94b9a48b79992154c45b84bd27c25cb429c80432a6601c44ba83032f8533a69bb85db2c2a4e940c38ce916aa560ca184ce99992560c45b4cc9980611e46b94c3f987e22ec600c65b0e71269613c89a515964c0c61f96e2934b09e439289a50e76239c47288df111a48d49d29303077a061c62d86d32b0630dc34a85cf032212bc2618c1d180126962ed89a5187f0e6c381830d260622ec40d8739111a195c2ac8722934b316ca3b8c36915b22b438a85d70e76237c91a88e5111a239c93985410e4a09e4b0a93a5077a061c3698307132e1db433d86a7134a225434b868f0d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x15fc8ed4ec3994a32f49058c231d8632e2905c40d1279329619e8c9f0e0e325465296e31951329664a947718fe5ed446f91f7067a327c5b2c7072e450cf66528cbd0dfa2d94bd98ca90bc2325419e85413032482a5b2cc8916ca574c6544b8f861223025b2cc95171e329465e8b65184632241fc8cb924ca0bb445d92d303da23e41cd95da971f2e3c6528cbc971f325463f8b6518462e3c38483fb254a23c43be97b5067b32ec19e8cb896cb2d9464455d383364862aafc2ed084d54ee3ac873711e12d960f88fc3197a32545b297071952616445dc5351175499665c95d319752d9663f8cb90d16615219ed723067a150447988f111f22044c2d92c1105a168c2d29331193e3224c2e864315b632c434d86f32ee21664aaf813b18460e6c1fd836d06124994a9d8b64b0bb1a84bdc913d0c8632c40e0926a867b175463f8f4919722f2c1d1972311e6190c403888d19621c8c2b19851067922ee37e85f70b4622ec2ea8c7f1e922f2c1d1872330a6233245dc541117632e2c2dc8650ad2190c22093a3a74632c245dc6fd0c865c8c65888f310ca22ec2b458598dfa5c1c6548cbb27ba322429a8adb03e2615c2fd55d38d12574ac2bc7510ee161563218ca5197a574c65c8cb10d361bf417683fd2e4623e44168423074613845e55853a3ee5c8ac0cc5db0bae31fcb838ca8aba7329465e8cbb171e556e1fe93298dfa4f62652c7510e2632943b4931d80223252761c3f91d8132962068c2319720fc47608cbb0ede3292760c39b2de132969e2864319612ff61ca96f0971f1abc65c4b69849e4ca24dac82917ed236620f917a90535504ae9882911b20f945e848d99052574c1af83af2a820c241cd870307ca0fb45b489b52982200c40688d9287200447618ec130321f524dac20b04224a8465b48298022574c1af83af0736550441487251d824c745c78bd1194a26d447292010e7632142eb9707195d2e3e1cd8ec10e4a0f845fe89b511ca485c39d8b8f0bae1f945ca4bfd87362ff43f29852a63b1c941cd85a50a7e5d84a5688cf17a21df41f09217169520a600895d306be0ebcaa08cc318320f845d3830907361c0c7618ec12ab620a498e5853980e175c8c855d386be0ebc1cd801122e15196ae988daa6234c44a3253198a8e177498c4c139826237ac28c20b2541613e9a095d0b09b041c3c6554187360fcc2ae830d05e255046aa584b89662252bf4d439119e300640c877d18024c0a609c7291825346624d8d18addb1c1cb7654418e625102317c7050c5d50863b797e891b70f940d283d70dc2508446d58498c7a18d46c8584782d21e32c22d6a301ea07aabf3c30d2fce4dc2bf4d8430e8e5fa436c933eb08719b433998418eca1b942e5582d8bae176c675582b8cf2172ac0ec19b273d5b9635196e4affb14942764f13810a3c4abc0d3952f01580e31f863d1815567e35e8711272a18daac7c3eb3059515e3b793c48b0b013402485848c4b1a6c31254218ce61d3a789c07d0a753c3e98393709adf1a249e84c3f81261ee245dc44127451f0e25a98268f07066c0f24559820e1f0a178c55d00220bc41f98703061a156440c95b3284214f4c0e43c584f20ef2178d84507e6157400882f1187e22ec6be93e30c7e35ea1d5c68b0f050bc61d585b3187e1dc41f9839b0aba1c0c18682f12c061564bfe8d6e875730fc3b8855d07560bc46c043ab987e1dc42ae958f0a822cdc0f883f3061a17e42d194390756233c3328f0f1e2620641e24c3f87e61574186801130564e7cacf85598736610a178c3f307360c341af8c3f05e2515c8c891a9119e15641d7582bb08a1574008835f073661049e283f307da0facc158e270c862e42c15cd73172660ac60158458a82157400883f307361c0c18695b33087209c4678425287207b4c1458418e961bd41d7917089031c5c240583f8942081abfcc54d2ff21d3ac1ecbff0c86300ac1dc281048511662198458b0733524c1bc6431aa560d6a308b12a68f059c9a34371809601241b858338c862fba456c695115960be3008691305d60c633c84eeb05f1cac35c8279112960b637a874ab0570c341cc82112a725fcebf9881ab053168c2fc58278e5609d43468894b04b2234b5253ada75a1d6ac11c5d5145560861cd836cb03f4c2c47c881f0f02151c2ef875b0cbe1722c0dc5271a19100638184008abb1c0c18694c88ab350e42ac855d30360d1c81b57fd90325ff40c8559f830e567ac0ec1870b99120624085a0b0370e6ca1c98198ab24642c0bc6b717cd605635b85e10eb54e7e2e685cf0dbe4e7ab76c6b70bc61d6a200c30d08025bb2c09d811030a17e2c08c5f92da217eac07d26d03c9603633985ceb0171aac35b8afc91a31ae4468580995a6518456d5807817e12fc27658018d3a4aecc008030b00b1c5c2cd580382ea0562c00c45309cd5ffe3be873aaffb061ca1057fbadba4f62a58c54129610a5613982e5052951063059440aff31b642cd57e9afd21d1abf7c01f2fdd5fde30087eeae3f130cb8f928caa6b0ef4983873ca963175c32ad4b10caa1974a9a873ca27f08d489f56e98d565ba2bfac6bd0e225efabf9c80706695fc6344873cafdf01bc09c57ed84da4962bf5c043007a13baa3ed47d11c951062a69440afd31b7c2e557e78476206c408836aafcb176cbf1c7410ff64ac2a2bc8190efa) (ReplayFast.packedGroup 6 0x5dbc1a44481819a5ed429986f70dbe1b64240915d13520f9c31749a98dbe120406686f727d25ed490b8b728c5f2ba4a02972d0a6e285422d802314ee18d2240c0cd0dee18bc1f384808c5f32ec90b8b90890328fc06683492f6a1bf429986f70dbe0a3431785d727d64f742ef8d850e7a1a244d48cb9198e33740a9848093531bdca5c8d208c5f0d2437e80cd0dee329c31783490ea226a251fc0cd06925ed437e86f70dc20f74531828d2e2e5f040cc8d85147e290467386a518ad298e37b80cd2f6a32ec90b8a6317210d26299834914cb00449f143498dee0d240088ca9019a29946bb85d707ba46a2532ca6714ca263a1a4c349019a1bdc5958407196e32940c393a5261623ac65a873a994b033413c86f706920fc439286df194a1a542ed97b52a6a237c36997d51a4a531c6bb84b311521abc6c54ca5819a1bdc1a483f10dbe33dc65292251aed329667b827916560cac2a085d70e76239c46f88eb0fe221e491a882d212e0ef40c5831121862e7434b93af25b60b8c14980e50846096410b94e90169327eb9792772f690d2637b8b2b0dee362c1a48cb7194a0bb41fa914323320f9c17e4349869219eca244349a60a1bdc6548cb70692054c64f43498db2497c1a483f50022466264fc6f71aca169465b8ca90a661b640a380112ed20fd48db4533819a327c37e972311e21df4bda86b907fa5a2c37b86df197a14cc8ae8d8707ce18bc6538c7d27ba52e4643462fae4623c43be97b510320ff48fa81870c5e5cec6734d8796c62e445308b968a6732f464f85331353105437e972311e21df406689a90e7532f60668c9f0dfa5c8c478877d2f6a1ae41fe968b0a661bdc5318cbd1b0a35c431f8d729b0b4f7457c8ae929722a6267ac5d72f9532f637b80cd2f6a298c370968126222e4465dc5d728a1327e29986f7193e361a65ac5db0bae33dc6bb94771655327e31f8d8a98af29dc9274a638dc21b7cbe0940316e5298620192c90c5e23c252ec67b0ed914ce3a880110db21bdc5308a6314ba1b6437b8a6114c609bc31f853294c7318459282f104de0cf2530ca6124162c92530d20b14bb18fc59348cb8dbe1b64c158764917f506c1a4917a8c5f175cbff453399660bc4631447b8d6e17843a942898bbe5b7c45f426f88161da2066c6f70dea35240668d8d00222ca4a218cb524164e8a066c6f70dea298c52f8d490dc21b6437e8c57197a14ccb918d2311e62234066840707ba06641eb951b18ca0a241cd94392ec2168c23d8d62819b1bd437b8d490ea2315c65e86fd2e4623c496088f3111a23d445092730a66348c35c81f1197635d41f88a6314be1b7c36c8cb5082209e452e8cf50baa12ccb9793c9030e358c0a988cb28c216bc2d685a103ca168c6c28461018e0334391862f29224c240448393046a0b845cd822304dd297629a87710bf514ce37a86f7197a32ec6ba8d490bc21bf462b83f10d6e4eb467a8541096a605447892c10b92061c8618b9b11f220b4479888d11ea21549398a5d14c21b8464f80c90a660b8c3bf840718ca0e6ca1c82370b4e10a2299c6f50dee352462b8cbd0dc20fc435b8cbb1aea178425a85410dfa4eb467a981511ea49cc42a88f1258217240c38c9f0192430c5cd88f9105a297453086d9196a09e4aa8929b059654c412a8503093e5334211868d074e14ca94dc2d70efe4a6aa98c23508c218b4a9855518a4a140c6c4846105da4a5431682352a6318e46c24c9f8a0e149464f53a385e2319264fd3a3196a0f7464f53a384f25244984929b85c24b7c5cd4cbd8dee1bd45944c9fa7760f5c5cd82712611315e3a88c9f18ae1bdc37a8cbd18ca4a6c65a83f723754a6eb408b28997b0fec8dd4c578dee1bd46a48cbb1aea175467a854118ae1bf465e8d230d6e178425a875311e24b042e48187285e32d41fb91bc997b14d42fd81f1165132ee37b86f50dbe32f262bc6f70dea352435c8cba9353176c2eb86f70dbe26a48ae93a29353175c37b86b913522c6c1fd83f718ae5a0465349a98dee176c2eb8ce714821bf419592a52d162c6c4788b9110321df441589a907ce4a6cb9d53a396364fa4574529b830e47d265dc6f50dee1bf436f86d91976358c2d2929b28561d4c632953111e54a6e2ef8d75197b45745944cbb8dea1bdc64a8cbd196a550465d8c64997b50bc0cc8b2899771bd437b86fd0dbe0fdc95288f3111a32ec1c987230b46232c5944cbb8dea1bdc370929b165132e663e82f1186532a663382f1196d329664a8c9f8dea1dc264ac75100221bdca8795e11913351c31e8d4c98ff190c6a44c238ea200425e5c8a52aa2513a56dc6c10a310cf619e8ada936f14644d9c4a7090d235e17683aa815302a4bd448bb81fe0c123ccc7990f350cf664a88d718fe0cf4a3b8ca8867b0cf464f8ca511ae31fc2d2870103e23d245e591ff074623348fb89b319124ec445d801093674ac42ee80113026464a46bc33d193e14fc65285a511ae26cc65485d50ad2110422493a29367133465289b3136e154c65c864319621a6c379976701020214b9a81f103361384b7c80270056031409c81c691af0cf464f8701194a21848fb88d71952508465d48d790d2235c4308879067a327c2d285d5114a4c642ef8c89197a3f0ca1c8c22a63b0bcc1d54cbbae4632f2652cca519753b0e0cd94c6994b329498e8ec2a4cb)) (q (ReplayFast.packedGroup 6 0x18bc37a86bf069e00449f188bf25ba233a4fbc6450d7e0d3c4fb46f58c8a1afc1a786f513ef004490546f58db21bd41a786bf0c8a0334008826f1b2122fe2d28643287218f4634462f8d7e22fc3178645069e033436c89f718a643e4347801109024e4433c86431ad943e64fb862f0c8a033437a8d918c8627ca6b6d2711b2230946208d6d18b5364617891d498a71afc915864493ef033435f8645069e1b64008864327c609bc489c63d165922fe3178645117e36444fb8c50917f364435f88bf08162c5245fc8bf0c5e0334415937711d620b43218c512a9a2e3245fc645069e004437a86450c5e244c62986bf07360fe445f840b162d27de1788ca09227244c62949f398de0bc465f491385e2328a317c9f30c8a27dc066868f0d7e244c20684091b2243e4317827915b943e66c889f30c8a0d3c00880cd0d7e244c20684090db243e424093e30cf22c7c938c68f2406061c29991d58c7a0cf287cc645069e004435f8913081a232c5884b6980962da26b6c2790c5d27de48986bf081a191435f834f0db200449468d9115f927ce96d86bf12261034322834f0dea00449f18b2e922719141a780110db21da435f4645819a35b448989f31b2234fca1380cd0d1e1ce446f8d910c8a180436f93e91352335a4f9c645284e03346b689130d1e1c943008739227e239a48ac6a5252d19166b680cd0c8a244e3218c968c8b509c35f80cd13e627dc48a89130c8a2c2a4fbcfc32e1a190c62549f393e627dc3228d0aa0731b542e443cf879e47c26b6cd6d1b23190c0664d6d8d7e510c5854cbba42e4b6497c4a3987361f4a4d4c72b2fb91bde31f833c86031abc322804706011afe0668643069e475435f8cff0c7a36446aa90391ada518451c8d2a8d7f4c1465d80cd23aa1a3c3928643069e180437b86d91aaa35fc00885d724e2239c46f88790d7e612431b89a9142a495c17e90f88d7f1afc69584b5148e44fc940818719825c5c5d250f9ae9e453430b90f8935303348ea8643069e355465d8d7f0bae00444d453fb84ca0c0a9e3c6df0db216bc0a4859aa60b033431e834f0c86364293ec701278d475637a80cd069e190c6ca4c7383a6475251cc6df0dee033434785db2526239c4278a390a4a1334224834f002213cc8e48a1518e6117422f91db0052020481984f90bfe3f8c0f880d2a4571af41a786d9090300443b2434f89020d3a46ed22b24fa129c46e52958c96485a81cc5a5207149c62eb9292a4bf0fdc9ec503988925ed49ea93fa9ad30fecbc6434f8dfa033435c834f0d1e19221a7cd69069e177c2f080cd0c861bdc37a8d291ad65184bc94d69819a1bd4bd24a738dfa192a471c40527e5192ec2988de8c930ff49ec434f819a497c1a74447888e17b42f790ea888f47942f890e6869f111ca13942b0b461d4437b86f50dbe1b643248597142a1dc4938834f207119260668447284e50ac2d286430dea35aa223c6f5088e03343218c6e888f509c06686f514e6238c32184470b4a35aa223c6d90dea0334a13944b07ee517447986fd111a1ae443288f524e61d4419586e10e4619243258393074e111c11a8639071a1dc451b927091c71bf4982944b07ee5174479888d10ca23d49399427019a0cac37086df0db2054c85f87230c92192c1c983a7071a1ae411a844787ee238c94a804705d648bca64811101261b541888447006e00ec2b64447a5e61e1c3d784470eed29ce96d944b07ee5174479888d10ca23d49399427260a1bf406686f506561b8436f86d914e629bca288d6902a642fc39186490c960e4c1d386b9071a09e411a82d705be0bac979877b245e53243d7811101261b541888773088f111c096856ca8a31bd496d8a6f14e6512c1fb945d11e6223443688f524e6509c37e8727019a180437086d90a7e5d84a1688c326361924325839302760c4c35c838d027a09e411a87bb05ae0bac979544ba60a5a0406686f52f5d509e06686f5306d506e646855d1885500e637855d197d12062409304a7930e6c51f520d880648329d1d81b19b14c1698280cd0c861bd45995375830e512a982c6fd019a5c8c47892dd8efa4dda96dc63d0199483613c920ca53712c4c1747538d721d4a92fc68f0dfa1ae4ab8525d87ee1d5a912c3f70cc147f63fd87589acf0fec964833c91d3175c8fe878111d119863ac87570cc252aa2c3cd670b0d44fe13c8c1c9b1b4dd42eb93aa9b0f150422485d50add361636f86d90b4135960838161290535162f092dc9a4b112492e944e998f0fdcb9b4cbd846a589a65dc6df27d132e63829722996b1c1cb714ca98d561d62652c27305ca5a6264ac01125190c0613c82ed26ee0c0416d4c57830e1722531d4f91483040c29d49a987ce46a2322c2ed0d5e1c94343860107ea09e49bb88e711be23ac939888f112a48d44169295292251ac9d28423084e095407184f50c8a52940b794268c5f1c9430085d7183a239c949412b8a8204aa240c6df22b90d268fb92d2819b033437b86d9069218bc623870307360fe42408d4b1352324c1868c012fce203c6a2913f06d526a637b8349135128feba592168c5f1bdc1a4862f192626a62408d4b28862c1a240c3fd0d721bf424093d9019918be24083490dee033431792751a9518be1a486f7160e103464a920a8a674b9c9d244818dee0d2406686891a8d0d2624088df23ee) (q (ReplayFast.packedGroup 6 0x19fc0b4816d1c8e3bb40ec95fd081e307c1d7586982f2617c73882c9211e3a32c33c26d30be39c4025803730b2590c12a8eed02da1e1c06d8302b0bf617c1bc8ee30dc619dc3b683fd1f5d619607681eeb0bf0d7c3db985eb0c715c4305860d0af215fc77689b31dd161861be835f30bf577c70a585d809609543c3585b80960124738837d1c29616624697af092a6156bb38ee8ab9b1bb436e95e306ae57329c7c107271d613e3908eed0be23bcac24ce47306f17cc779582f83823b22c0fc4e72975606e0b4812caba7574c14680b2ac8f1084746558b811a182c306958b2c8e3bac27985012d3e3ba2056c1051c5e04240878df71c2a00fc02880acb033065c95a57fb8cde1b743a757eb81be03ac6e657e79c1e044c6f84e418c16183c13282469c7738ec72057dd807e183c30680a3022a00c2ad1c1e302493836706862d1c2d38eead18e3aaf975f2c77a57c7af8e3922be5c62d1ced5f1e3168e3aaf83133422e57af89361284776558d8c16183cac657a99dd2185c72f57a59b6236dc2b28d9cadc75b8c74c57a387fe2f42ae9c6090c1e574abcdcdb109ae3baabc6d47d2b495e060088b0eaee300445c457678c1618342c78486ae97395430b8e70ae6f182c3079594ae6712a4ad2571fa6d24ddaad6c60b0c1e5654a674e39ab5a38e296dc67d0cde4b6a97fc60f0c1a4bfa8c0c66f0dba1d1a7d7d1811f5d5b8e6f885651d195b7e33786dd03821d3ab52c0111aad57ae0088d4aa5ff3f2c97f51818c86182430591809d4b1b147524d0f9a72343c2ee8d429d5b3ab472255e38c12183c15295d384d208b2ac0d5e31c793ebe3048d8b0c163ebaa5fc0111aa951f633e86090cde183425493a989da1172991ce471b6238bc0728169309d4afe00596faa407046caf551d981fe4c9a7acc4ad2645273e1fe82ed228526be01782410909268e1fe96f092bb51f439e46bf8db21b7c35f447b80de01cc2d891d900aa01442d189a312ba268423d89ab0a9a168438b92b292bb476402a804f0a3617b44df93c50c8626ba23dcf59257e273c35b847b0bc223cc95c888d133e1c8c7a483a312b9476602a804f138e480c93289a11a165c1c4d189ab1eb24f7495f89ce9fc347847f084f923b14c2623591daa4cb14d428d5203938e0154027899f257e273c90189a10a3617b493291eb0bb6268a932c04f00aa268428d85ef0bda014493289ab0bb2177c7f1908321d252fc64f89a2a4cb0154028921d1346269c2ed92652105480e4df899f00da01cc27985270a76480c98491e4a4074b0c4d5804f00a217c4901530980aa013c969cfdb0a02474a95fd72525670cf431f89bea4e347948ee84f91fc9480e3c1890a9eb31bf437f89cf2e4a0cf279fc6b72565342e03780730b61278625384ad0a3106a62a981a92e6526f6253805b0b1e00b424148d59e7e3d647a8837704ce090a365c2730d2e0ff435c87270bb212cc45c88e711be22548fb86cb2dc12056139930886df1c241fd935c835b0dbc40a81ad0fca26f4bed8d6b0bc62ccc46a8d28937b36545408a7f28c906b640a87e503591afe02880550b41174e5028a03006106b60d6836f102a069459a847f162a178c57e41ad902a0dbc4de9581080e31c454081ad14fe174c35f8c17072a28fcbe08ba48d7f2a040d68a7f0d7d26f640a92eb102a101c1f889bd11be47dcbcd89e125a631424f0c7072dc126f64f085e32f3626f24f0c8d52282332cbda8d0a937b450467097b51a6923560d6847e91474ea4065481586de330440a8c8b0bc62b74bd98ca0902b26f423f43cf8e360c84378436f93c20f3c20587512ba627841e7840b257e0dbc65097a324050dbe4f083cf08164f8c19e83f1081a30949388c8b04761c3435988a31142205446a836ea57f066c1e7436f873650e42bc836ea4e327841e7840b192e308c0cd971e879f2b744f084092fb624b449483cf15962ccc0d292bf183e0f8455a9271153959ce0d2847e93c34bac4f055db80222c2aae9c011192d56066608b35150229fcac050858aea15ec84245c3811a170aac4c4d70f4313f43d0450f883e4662285c4a50a1e14ec2858682a86f044ca1b557180aa59ca8d2c6810cea5faa8cec1df2bf9409e8ce90270aca4692aa8c7190c8955361fb95388f0b58543c2970ea5031ad494055358e0e607aa98c2e3228553a6252853aa91306641f1c6a307c60a0ca44874ea98f17643a054b58712077c1c65005815e4012a55c8072d4952862528486a9070c2ca9a46b38e161aca743c0cd0e6219f42648e86a2d31cc48b485d0a8a314fc38386d6a8971b943b254278e1a5f9a9f4d53924265bb2982c54111854b7630097c6a5b702fc27751858e561ce447388df230a44fa962c6010d1e4b149bb5205a5ce0f0a369c6d10d961b4c90243498692237a96cc27507ee205a94bc6910bb21cf2948c78111ee220c9859224a5030ffc9b8823b26b60b5a938c395147d495e13394a0a45703341ad835704d6505a359c6b3252147563a2861ea337151ca5a50f9813a00c284cc7312131409636a86cd1b230fdcb6e97fb2b121ce26b6c8df0e71314e0668041007e0d624fbc199183d1afe8f88c1e8c8b495c31b462f8e221af4b7a97810c6d0d3e98383c4819b03341a786bf0c8a18bc321863d14ca2cb245fc2f115991bd68128567233518be4fb80cd0c8a) (ReplayFast.packedGroup 6 0x5dcb2540bb80a2046c5b440ad89fa140477a4007800e22047174007815a001c3748df6815b3bbc6d880bb030e02b46ea80931de216e4ac59575031d02ee7788c1f1dd6619c05d8e1530c6013c0038df72fba38bcb2784d11c8d02ee60f8eeb009e001c6fb80bb1dde00fc08992b51de2022c04d8db12f3603a405a879d109258c47748d99894e5d9a60fc0bb0bda3bca05dc0071bee02ec374c1c31d9102ee0038df709a222040e58e471b62039405d8e1524da0d1c75987211dd902ee4408e2f0dd213447238eed0176593a440c0071bee06e476446e989a217da2acc5590b4e2c342ec8b048b4f17542ed8b208ab32bbc57385d715c513460038df7037e3b2205dc5710af602ea166c04f287508c608992b481e3013cbee40bb9dd201a6305860d2941001e00380bb1d66049c12e82591d1a573472e400780d202ec759816b000e385408382cd1b6208c4096986901e108c605d8eb30c12183c19583311cba3b241578230859b001c70a8107009201a477580bb1d6605ac0938d990c12183c07480f1025a0cac1988e5d2b9a0d741188e8d1ce2533cae5828d27fe0d94362923318c631bc26882cd05864b12078c04901763acc0b580370f5e572c979400780d23bac05d8eb302d600dc02880f10b4e1ebc37480071baa011c3c393350ab23974198829b025a38bc082888116d3183c306803d21f115660348eeb0dd200dc07880bb1d6605ac0038dd5008e1e1c99a85a70f5e0144307860d00821564195812d020a04240188e2f013a22066d898712d05156605d81272b9a3a34304835d059639c2003c0691dd61ba42d387af01e2014405d8eb302d600dc304860f11023a340038e5d0082480c7178109025a0cac1ae82311d9239c414682af30ba36c499a8558800f169c3d788811d1a01a477586e901e2014405d8eb302d600dc198829b025a38bc003800f24061e1c01e87d91b620a3c109488181763acc09395cd1cba0a6c71781dd2d811ba606d80e301d203b46ea8db11c8e026ca8f45a780d261a40348eeb01e202ec759816b006e4bcc0258e710b4e021c44045a7806e01a477580f101763acc0b592f3009a3ba4003860b0c1a121cbb385711dda217c2b18eee81e3123424e849130aa3bb2034c0bb024e1bb436e806906b257347468eb308426122034c0bb1d66169c723964700d238bc08480bb1d6605ac078812d0f5e1f7409395cd1cba182c307959505fa39c4146948c8b4f02ecc278eb28ab3023c07380b281e301a471780bb1d6609840b58127006e1b8c37586ed0dd21824305860f0c1a1b741988e5d1d920104ae6822f205608c41ae82af1d1a021c1468e711b62039c02595cf0f2e1e2ca7d98591dd256bc9c440699d92491c05d8eb302d6049c03480eb01ca037c7468db11baa573401e81bb009e480c6fa8ef11c2a618c2ac406981763acc0b580370c16183c2108ec91d1a578c0dd95951cba36c4738833103f20bf4146806916d102ee77980f11d1a169c72380eb02d24c8c05d80370bda3bb4777825f2f5e158cc2682070f1a38542b8841f020a05e40ac83791dc5169ec1b80ba81e303c42d38db103763b222d3c0bb183e4cd49c985a71baa02348ec80b28b4f4e4c2d380f1183e1eac027986f0146490c723816929da04b4146810505f64ad2921c6ed0dba060492192faa727169c05d810301e2307c3d586e30dd6017c07280dd025a391c6ea8105020e06040e980a31c2a034c0ab85ef0a22165a2d3c0f11d92169c0729247836a391a2d3c32b2b32397412d8c1f266a491c059800b25f64c8c60f87ab006e057c0c28181025e3bb42d38e46a48f02ec8ecc28d272503c6ac694c31c8e307c99a8e2f01e236c49238e8d02121eac8ec812cab1b307c99a8e2f01e236c4923958d1d19476602f95cf051a4762923c0e7248e573aac6d4c31c8e0cac0c092faa98738bc0788db10176307c99a95d1051a491c746939384da5ab2078ce2f02124c8c60f87ab305e391c0b4812d0656566472e939304b603c29c9c0bb0c161834246806330b21254c2f8ee90f7612143d284f30a2252946ea53238096616cac68e7081e33b2407888911d1903c601b8e4702d203acb3340bb824e1bac376860f0c1a618473880bb1d1a61b4723841f1dc60b2c6ea804f27264c8c01e80f1013600c4ad180d0a6474e4cc3698611ce202ec74682510096572c01b8db1248e4c8a9c9c0bb1d1a61847388037009661a4128986d1c8e05a477595cb083e3b8c1658dd50d8a1e2c42d81e127264eca923c6090c1e0a3414794c31cb902ee92380bb30d6391a05dc0bb1baa491c6d8808d183e618473898690096572c99a803702d2574c72e824f2ccd491e13680fb248e3b22c0dc109303502ee05d8ec9264f19f433782a9303d02ee60f986d1c8e4cd46d89327051a02ecc38d79b1ddd4c9e07a9326b0df013c1368c1f266a182430780412b3208b4a45832b051a36c4a7695cf02c238bc9018e14b0db60bcc35cec91b62307cc349335036a38bc777979b2cad61a6775986781d203b46d8982f1c8d61861338880983f1edc60f98612b19307e60f8e150f6e231cc318ef0b0bf3854305860d091a125477484870ae2231a60fcc1f30ce3a3260fd8691dc6307c06d80e701d603846d88e471baa026c0ec80d0983f39c412898691dc6617c738804b006e307cc2c8786983f)))) (q (q (ReplayFast.packedGroup 6 0x1db43ce405781da2f9402b845d000e11049938ed0817715e409f405781be015c05d8be501b6541c6ee87211b9d02ee06f80570176375c0038be50c1e1824a458dc90c2e00f406d860b095a22046e188391b9618b452b931f2b5a373c1b28c60910312b4440800701be015c05d8dd7085e2f9430786092916372430b803d01b601440bd931f0112373c1328dcb0c5a018441d8d19099a14ea030c1f900c21fa43ef823d073257da440c057017619dc33e85229073014c720931f2b591f7602f80631bed02ee0038be501be015c30786092916372430b80db00d212943ee8de100aa001c3048ddf243a20e405d97671b8a37742dc85611a7520e601e81ed0dc61bac3048dc30b364c7cad68dcf1c82372c1b28ac703ca06545b4405780ae114628887dc80af19bc5f2805703761b743a78007009e54ac375867d0b9602ec01e809b256a0414b9b860f0c12522c371860b0b422244279883908a2379c7018ded1bde37e430b862d0afe357a41cc8811c39114602f8063000e18242b3812f0f521ebc41f8839196234ec6a485d908a132c600384412f525884ba5489197ca013c01e809b256a065498040578136036c02b80d48fbb182c306969e80af2f9404d8e0f0a22036c02b97370dc619dc33f86ed0c1638947038e31112218b43b683d91c5a1e7419e40578c1e2f94304948b0136013c01e92b5020a383c279851119621bb436e86e30dd645a4b9b80db0fba224402b80d09123078c06847dd800e18243058e0b1c1a185cadb8d7080af183c5f286092916026c027803d256a041470784f30a2232c437686dd0dc61bac8b4973703da19dc33f876d03ce0f647d7823100ae37e47398e5f1c361f743d7829b1d6a22447664e1b800e542cb634057809e00f404d92b5020a2f94b9b860f0c12522c02b8063000e10bc70d8def1cfa387c3d4883f08da15d42f68e789c3f5cdc30786092916395414d8e6b112239ba70dc007085e182c3169621067a210470d84031cb5386e003803b0c12182c0fc86170eee062c6b84cb18dda1b7437186eb22d22f94b9b8057000e00ec33f86090c1639ec7338e371c3e3bec0fc842f0c2e18b4b108b251ae221040f1877707b2062c6584e0f97ca026c027803d256a1bac376813b024a070c082973700be018c06d800701aa13cc2888e0f1cf639cc217857f1bef37dc09f4e0f8dd61bb409d8125020a2f9402f80db1c1e56ac09e86e906ca59d41368ebf0afe3ad2707c7bb10863b34b108006910304ec02f8063000e13cc28888811df204fc2178df78f76210c2364be581d63a7407597eb17ca03b474a8df7009e00f404d92b5020a017c0038e0f0ace37c4a958e291c3613cc2888ea11d2216e42bf9495027d386e5f297eb01b65712707c0eb2fd62f940768e951bee04ec00384410dc61bac3378e0f29a606ac97b8511160a52ec5718ea11d2216842ec93ff0afe34da707c13b009e00f404d92b50dd61bb47078e8903c204940e18e849c1f57b470781c31be1383e09d86eb0dda049cb144df7809e00f404d92b50dc61bac37686dd2fce383c05d8e2922d23a846fb80a10f521efc74e85b9160a04640a681e3188a0fcc7444df7809e00f404d92b52fce001c2b38e9c9bc74cd43d592bf016936a608495f0815b12549794007800e55840564d03ad121e1a60fc6090c16190c31f8a568463014411840ad800e5ccc0564be581d603946d4452d804a053406840adae3a02b228ecc230ee1117607695e4815b001c5f280ad2b4a11740de947c88bb010c33b867d0c12569450a84a928fa14b428c94d2830356ec31f863d1ac102b65f28181015a001c6ef851d08ba370437186eb0be617c46ed8d031bba49946f08597183e375a28ed7330a393426087934697cb001cb9995610bed060605681811ca514b6307860d009e026c01886eb0dda075c0e981248303001c29686770cfa182482f81808a5b5ccc00341819bc607c4a69978c815b001c305818109e649a4ad284a9015906060038609030214b450a8e488a5b001cb99852c90af0654c0c452d800e340c6fb81c11d990606003852d10ae5ccc0c0851d837a37da0c0d733092a11846fe8d091dce14740c08be501fe386c1698e769c37010c9248e4109560d7c1be8efd1c323884aee4be59dce0b3c74a451d9dce19f42308677018e147475c8be508363a525f2ceb91bfa1bb4304860b0dba5734731835906622f9431e8be29a1337f433e8677018e1474376860b0c1e1b7470d95952f96342475c95cd1cc60d641988be49a13182c5008dfd008623142558efd1c42342270dc047018e3a5472c825f1c36558477e816d1c42385c3c68e19020a388e0ec968c9c43158c77f4e1baac23ae43908efc9c2f0584c264de98b7215fc3dc4857ae66392a296c52d1c9e14b400385251bee070476c452d8cfa149424880e3008e001c33788570a5a37dc0d981bd1bd21174c0393e12b4a010c304860f0c1a01cc04384ab006208b471a81051c4605b42b18e1584b61e326fbc67d0c1219bc30693a88a5b38846fa80e31b46023426b852c9beb06ec722445d8c12183422e48578c121834be0849101c614bc42b879f2c49375634792ca9b633a947814d038c12285260fc5631a0522067858ef90afe38723cec4031f5d02b60568f0109f23bea374cf070dd215d42bc8e168dd33bdc2bf8e1a89a3) (q (ReplayFast.packedGroup 6 0x454a4b1c5b70022258a50bc3f1261d262618597f32c29224613c92808c4b08ec35940f181e23f1c7e484f71f890bee2db82fb0ede004451742fbadca0bec03c80772b1e0edc312889112d6251c1d182e322552246ac786251b465b9417d807900ee563c1db889107462534176912a912301049b745b78b6e26244488def1bd922464c4807500f20c0c2db8041256e2534bc5889112e1262603a8079060616dc3128dcb0082190c4c48d13256e251cbc5889112d5262632185b70c4a372c2ae91251312285c4b5489187be22426f6c6fd137637c44b845b79b9629e417698571b9637e42db89511b9629e4321978b14be25e40668df68b6f372c03b80790b6e37b44e183db12f20edc1d1912a9bf301d403c83029bef010402186229beb135c8a24df1861653226f7c3eb112137b637e8dcb29920c2c1f389789bd7159c87b4de78082010c75e48b7807a010c45b84f09bc3277c4784ddd80ea00f402080790d4a0a0c18182ba9bb71a2435593289baf1a2493a4dcb9b96374e34486ab2ab5373e14197409b9b0f9c4484dcb9b9628826c6c5e11b19372e53986b900ea010c03c86fd2f6a278c1819217129a5cb49708a4914aa26ea6e4c5a3202d371e1f085b69b8b0c24a584dc3819a4d8a6cfc3091b3d37062eb8695275622926d7c4490bb636ba6ddc3fb05e64c84abc4db3a29a13547a64daf91724d349074dad8092385a6d3d2ab2af136968a3914c9b4725ac32189709b4301249d34d9f8c02230a2e2c6950b89367626a968291232244b954d9b87360e8c4ad4d7186164f426afc3a3202d34ce38994b69a3311ac93f4d13935a18944e14989931218944cd4d118d1e1a5c4a34cb184221754224910097cb180445487ed26792da638d80cd062e4262589c449241d295e34492cc94ab0fdc43746258de6189250bc3eb1121208641095389123033418b975090df175c3fdd2a50ff61cea42fc91d0bc6244242bc9110bc2248a41cc0f710711166251845890731294288853a8f3b03dc25285112bf61212374d5270537536414d44eb838e072415a80c488bb1c549464451a8c20cf2078c0f1238613e48e040f18a0213f48df406380ae03c40318e090382384a166c55d178504965ec85d717a9018e078806300ae06f40e18e4480c703c4275806301e2015c00384410dd61bb4304860f024a0b342288dc701c603847258e3d095a522c71c80db01e200f441c80571bd6001c3048e4f0ace285caee931f1c75114637586ed024a018c07896df08a2038c2f7879c88a30b340e08dd280c703c422886e90382374c078806308a213ac37481c12dbe038c3ce845d1da91e76375867d0ba2001c220866f09ce3bfc0f8855888bb183c07886092916001cad4806908ba38046f695c10ac25a1a22ececd020e1172374c05700be001c7268deb1b8e159408380e3025e392c3d495a900d21ed4b058e4889d7015c0d98df488a303c401e80db0dd61bb402782cd024a215c9e0406380ae018c71e8e4d1bd6038407781071b8e392c2288e4908bb15ec275406381e21bac37681b3024a0b3403186e91bba15ec22e46e98ae2038c0708e951d3201a42bd8e9088bb37346eb879d1cb1018e031845d01c2370408384eb1bb90b3601e860f0c1a0b32275c063000e159442f445d800e110474c8df12dc6041c42f40f188ba039c06e80e900ae001c220867d0cde182c07886e909d617bc0348e091c7a39247278e512e6e15fc26c97c709de337a275c0e900ae13aa374c4eb0dc61bac2f78dc708a21682275ce4b0be23c0a078c6e30dd6166c22e80e7000e03c42758a5514ae21bc37488911c39295e003860b1d325cdc3748f05293e136466f4a55800e1104440c67d0cde13ba437c0e700ae017c03180070c12182c4408e3d1c925cdc217857b2f8e11c466f8d5f107e112443785aa9103001c2f986e911223c42275c0f108ba03740748057000e110433b867d0cde13ac7258e191bb63bf40f88f010a322202448c4d90ac2333a440c06301b622049d08e3281e3117406e80e900ae018c00384410cfa19bc03484eb1c9638646ed8efd1e0215e40f888811c6603c46fe85651a65117602b8da308ba36cc52a8db501c6366c0f8889094ab17bc3ce489188ba36cc02b8da300c622442f88dbe9123001c220867d0cde11442758dbb1b3e1b8c3758db70b3615e44408da101e25e9469948818af2001c304810f268e2c4c2248ae48f3b56a4034445d9b3e11746dd857f1b3a041c003842f00ae368c22087dd09ee36d42f797a529b911766cf8881000e10bc6cf845d1b6a038c6cd80f11b42043c6dd84f70fb9117622e8dbb1b36118437186770cfa1bac304860b0a0216842918d110c7a344a22ec0571b46118437186eb0dda1b740788da11b7616848b480071b7217bc2dc8db70ac234ba02bc063000e039406f8be500ae57246cd97371b4e11446d9842f0c5a11746cf879d1b42043c44884710a4256aa448c4511b6622062bf8dba8f3b001c2288db3085e03c46ce8dbb0afe19feb3088c688bb039402b8be52b92037c6cd97371b4e11446d9862d0cfe013c901845c8cff001c304860b008219fc52a445d80ae039422e8dac8cff185c6d2445d80ae03945f280df1b365cdc6d395c908a236cc31680070c12182caf18da50c2e11740f18b2488bb1b8c33b867f0dda182c6d783d9067a) (ReplayFast.packedGroup 6 0x25c63489788825b058409642fb81ee0bea00dc4a7003504de066813692d70334a0a4963819a4fda4afc0cd2a7d0d56066835486b703341ad4357819a0d5a37cc0cd0df1074e0e995848db71b6c36e86df0db258aa4add5a5249922b639288ac92ab1ca460e49518d1a55624a6c3e714ed251e1fd9738928757640034931886653c2096c107025924a61be93bc920f0584083857f0626570a47dd0d1083a45c246cc77d10320c2c39c865b07790d261a4874091ab1c1c6c848b7838e01b400e83ed0189112e2b3810702c2112a2cec6d90dbe167240fc69b09c11f7e1ef926a8f4b05c40b787228f4741ec27c907c8dd3015402790e71f2a13e487145b795362a442358a948a0b14d49ce851b2bae5412236c11b2ac64f020fcc1f90dd10d660668358876315fcb274399806a340a1b5cf530e423daa189c7a51086032c006846c85ff10bc247844e85f7144406942d182fe5972163c38728b20e2a162c5e316210b0e0729656842700dc01a8f208403204438183992fea0daa03dc68d137101e63c28d4a80ef01dc86c841b218d01de21088d880eb077c8bf404383a25612020c167027d00fe40f930b0f0223aca0585c6807b1a8c15b82bd040208ba019c01500a24d2a00dc58f00b600b424340198bae4eac6644017a6e24c1c9004015802e006400a801b1b9a250a00bc0151b9a005c00d88fb0065005e00b80150082010c34295111a2100ce00b83f504f2006c00a832b007e00f401980410e7214cc47288df11d601d44469235105a0bac17383bd060e1b3c188831318a60e4c2128723094205c497987890f0e1ebc3ef9335025a084cae88f228037006400d807707ea26b432189ba80ef006c17180170032005403b89ad2e3e0e4c62983170736260203bc27305c6005c34b873900eb005446f88eb246a20b41de8423060e0e4c629401b8082010c3d180148033370c00a4017802a0bec0668a791bee0bec3218a5e802b0bec00c8079120e255403b801514f2279c6f3807514be254431d878514e2270cbe282432e8e24c200ac07712aa16dc0208043002a005c4ec86230c42274436c866d0901005e03b80150c86278a00acde700ea00544a68643128d005639280751bce344400a86af116d00561398de7002a256c48380170032006c2e98a590d760b8c5f284b5149251dc494407580ea01e4181803d00821a948d282ba80ef01ec4ad80770b6e00444fa407b80ea00f4021807900f60b0c1818db28587256c03b82ed140501ee4ad807714060bb403a80790606256c03a807b099a14ec8ad407785861a6413984b112aa241c17d80770a4e29e4392921711ce23ac8aa882d14d6543c1f883a3283101de03a807900ee0bfc03d895b099a14ec00a80d5120e00f416382e512be0a3c1628f1a858f1a64139807500f201dc17f86bb096201ec4ad84cd0a760bec74b8e9307621fbc45a88e70d8e1ce453c42c380ee0bec4a682c312a10b1601f803d003201047948f3d1e8e0cc416782cb11a901de03b82c507e20b1c03a807b12b6133429d8955002a035401e801b0086543c24280f109aa3c7427b8f18858f0fc44aa895b0032006c03c807b09fa13e4169950f048a121488c42c58a0a0bec53c8695120e5c044dd807500f20c0c6e3407785f6141453c8695120e1c9435d807500f6256c266853b12aa005406a8077007e01e44af82d11eea376416383310e823ecc47388df115a26a418183ad13763ea420482c51f790b4628282fb14f21a54392807500f6256c266853b1252258c16782d112d65f546b6496b80ea01e41818e9292c70bec53c869512aa241cb80943f1375257e17d8a790d2a1c9435d807500f6256c266853b12aa005406a803d0082010c73090ff1f323cf426c89290e82239c46f88ad13520b444dd840b21f9141603a807b12b6133429d8955002a035417d8019008201e429382c30a0a39847328f991262257c87e961321da0c0c16590f492bf1a2c16782d107565f5445945058a0a01d401f807906060bb48044505920e01d403c83310a0a0c0c17691228a0b01dc03c83b685871a2c39282c30e710b1e01e80431f8e136478d42c38a4e1a2c35d84b100ea01ec4ad84cd0a76255400a80d5120e006403c88e711be215444786c7058e14146ec84612faa5bd416182451f3d0b1e293868b007e00640208079059e0b1c16597d51cea3b946fd8e6104860ddc1988eb692b7256c4aac5b712aa27b453f82fb15060bb403a8079060628bc00885db22c525562db890705f62a0c53f94f711be48d4b0a89cb11ce1fc403b807500f201ec6f38ddd264a5c3c4aa495b92be0bb44ad495f92b60b8401e804112be0b8c4a682b712c6241c17d8a79007a0104b8086850d2a0aec8d289e292bf0fe44af496387c226ea4adc90705f601dc03a80790606256c53c89631f860eb44cd839507f2447c20596f31385258e17d895b1261257e4ca8fc31251256e483807500f20c0c2db8077076e256c1d1912b002228824add4f711d620b4473888f0d1201e403b83b700ea0c0c279803f007a010ca35849f12b63ffc8908f41085613540b487d092b70e8c483493f8e2a1024b0b490785f616dc020804312fa25e44b8890712be3f0c4ad83f91b36190c3e9896b16b624fa4afc95f002a01d406a897105da01e418185b712fa006c03d89631f5a4f8c8b28501090a))) (q (ReplayFast.packedGroup 6 0x2e622adc55116c625242ad8b83153215445b1836f1c1e2e74203914116a62dcc2ed83488ab7371c5cd455186de383c5ce8b990dfa5c8c47a888f24e61ae42a88b832d562d1406683f107d63d243a78b730cda19cc3428b7c8aa3383c5ce86fd17062e6c54c836f07e2383c5ce86b910de0ce45c885db28ee2dca1b7c551173625242ad8b6306de0c7c5328b91170621fe7078b9d0bae21fa532c1a514ca0f622adc5511736156c7078b9d139f0fdc39d88df0d7209e43aa455b8aa22e6c2ad8b910bae2e0a2adc55117362e0c2ed8b7328ee2a622a8c55107ca0fac5b18b451c1e2e74b558b828aa3383c5ce855116e62e0c7a48b4506de5aac4e7455186de2e0c2a88b910ab6383c5ce83f7139f2d8cb758a988ab717548cb455197060dbc2a889491b8e2d8cbfd8e0f173a2e64b558de5168a23cc18b84e116d222343368b8b2ec20e4c31f83552aa22e5a2a8c9491b8e0fd45b1436f97320dbc5a98e0f173a0e6c1fd877122f647b44e7436f9c1e2e745a9870907f64a9c479888d0aba2d8ca1c839b0c7e2e5c40888f10e4e25245c1976117161c5c2a88b45075e0dbc1848eaf046a2304b64855b142a45ca707ce170ea2383a70bd3e3172e18fc5cc4e13881224f2707c01117050f0613c84030781383625985c89c170c2c1de4b7d85da51aca4883ab0a4a031c28f8b7c9c131dbcac7487fa3362e2c99b8a9887a7551443f41a7864e069c1e94e078d6a5c12701c4492736513a6fdc74b0e9a1b84a3d4df98d5609d417983f72c222774a6688b32f7537de1fd8709061a251cb6e88df0e7937d618594509bdf1ac419c4ded87ee4a9490994729bcf0a04a064de3880a5e8a537c03501ce4bca534c10f031d294e02981ff1a25290e18b8354943300dc0b480eb0ef502ee08780ba93ff10440f346d584d20d521dfc6d5077d277613a86ab05e65e3cbae445988b2583ca3a8596931b516c523496d8cda1d924a5c3f5230924963a888ff80222b52464c4b3298e1764ab648ad8ea21dbc435c0111619213613c86af05da5d246f14809813e03123fdc42726aa2322114c3db2e2e0a0c18c944d0d3e08a474547e78da609e439286890d5e0bb439e88e711be23ac939888f112a48d4416969905ae51ac9d284270846038c27a82550fcd1a66394984a817f138c05f8dc28b8303f429d437b9e2617da19cc3f70ff50a56347829525250cce1fd92c88533045cbbf4205840a29bc19c88ff0532290c1028a6f1b8e0cf401c803707d60fb44b6894b061609d41d1833310121fc44a88a68853308145378039053228642ea89dd1e9225b41d1837b07ca262419e437b840a29bc19cd26b14a6190c534429986720cf414c896d061600e401b8a190a8217041bd833a8533081453783eb053249ac5294299840a29bc7a489dd006a00e414c4339840a29bc34c83e9040a29bc34c828307ca00d401d803712da0ce44ee80c3292e3cb47b0960529890ce61028a6f0d3228642a085c110d62034430887905060f9401c80372e5e061c1eb830707460ce234cc20514de0f9401a803b129621344b68a190a821704433934f109e483c52986f32d9e2774259869909bd21364a5820514de3d244ee869914320814537803500763d244ee84b309be21344328230853325e450c42318a821702102c20512961a5c01a8039242e239c3f882730531081611889dd115a0cf447f8035040a0f840618a43124a3d52118c8ff115a0cf411889ff0d2a1ce4473884f131a17646f348ad9bda294c6f7896d07ea09e411889ff0d7623fc6fc8e7f1bee239c4568df49bef37b452988ff1bed37e66f68a531bde25b447f930b11d637de39c86951beb0a144ee4def807200dcb0a830b2b6137b63479377052b4d3414a4de7840a290a4c6c03500765d7a118c23114d10a5601c803b0c3108c611889dd14325ed44728865046227744c68a43007600dc2ed856f0a7a06aa118c29504620cf214ac2951bc7239ca7b4295911e1fc434486af052a252ca1486890d8e149450c8a75280a290a53ac5410bae17049ea97f0852b00d401c8294931b1a2401a803b0bb212cc26f884f11ce531a492c5d7143108c634492e714d21a249b8898d124a3f0c93a8a74802b00541184ddd802a3d626ecc01525fd373600a8e869b970054ab841a9802a06a26e3c01528c9370e00a9800864700541914db3802a5cc2263c015098d154600a8550840b0054102498f802a263a6d1c015249d366e00a91609b230054bbd4d25802a48fa689c0152e69344600a932e9a070054b534285802a0a12629c0152d89307600a96ae97cb005498f4b8f802a3f2a541c0152b3929fe00a947e94f30054a49454f802a153a53bc015270529c600a9332918b00544624a6b802a4c4a532c01523e1297e00a92ce94b3005495d4477802a11da524c015256928be00a9248806300540184089802a0222510ca21145e455c26a9148945f13646fa4a219e963d1c2698f44940744cc89884f91f4d27d605584ca93db10f42ab843b0a31279e3008b8e93c747f4a7b49d98d7a09124e8c015095a4c324e5c1650279089604384e32c46089422f430187ea0c024e1c729260926ee0728de293730394aa349ad8e4a4b12240c75109010a26383828893371c0cc1049958e5244fa4c0c6790c6d0f3e30783ce92fb1d4453249798d2234921ffc3ff284d) (q (ReplayFast.packedGroup 6 0x10347724c09ac06190c6044ef5a25242347d294e3224d3bce8a29157229e3ea48ac8f470a025ae2775ceeb2acd3bc624d8495237d3bae775916a887f543c0bd80511c7a1c548f78fc307120c8c33c86ef206610fa738c1c705520722733ce671ce13bbe8738f930a024382776c04d0096011c7ce4ee9804e3ba2307c037007600d47934203acbe080c3074ebd833206541f7821f006139e673c8ebc9dd710748ca4e4b809a392a740ce811fce05947fc4ee7890e2b6a75aceb51dcd3ace759905c9d6b058c0b786c520b139d675a8f449c73422479c90df208a38e486e4447888e422c8728f3b1c72411a3ccce791cbe1e640f787c90f563bac73a90089dd71e6cb5e904c9377397c4dd86c51cdd26ee73c89bb1c8d39e60758e789d7b39e407780e71e75132e2658a2180525eaa3d0ca2121663cdc85c87a11f1939d621082f30f31396e28d84a71d7939161f78e451cb6107c20d90bc9cb70fbc856841d223939161f782ed22590bde17b841f1c892c9672d8b2501d61b14816965520e52c9636290d486d3496c74390b31cea3cda1b1c6430c7e2c921b0c36122ea41cc1b2911286c30d8c833836120a90d8e1b1836922193ba601581ae9dcf058c0b790669dcb1c541634ee3881a07aa76cd6f71f86575a768c44721ca43048458ecd8b720e8c5574ec981da01240b196792cc93afe36290409d5f1b1485b4e959d2a3a1a748c0491d2138562108e151d5e406a74cce9922d53a868438f8d216e538c85c4e95a4b63a8474a4ebd8d82147c28d84c1090d3aee0768ce89d2701247494ea58a02460a732c0eb1cc93a1e7528ffa85f30f3417c8e64879b39147434329879a344c194840d035d07e672f8ebb03f203ac0f787c90f561f6475e8feb042a3fa275ec0a11c8e40fc198903a83f340f482c8fed209207e48284ebb9d7603ac0f787c90f561e6c2108ff520420ec480c4ebb9d763fcc8079007201203b41d84ebb8f36041c3d495f10f6a03b4463914f0afe456275cce730842107c8b34e6b83de1f243d5879b2002399e210841f2029397e0b48e6a9b53399c6d48e5e9d6f1dbc1f783c78e5e1d7c1e386f09c8b1b1487090471c8a3fea75ac6c51ebd3ace7a29149212638e48a54eb19e66418482e8f7f09b2126c02392329ceb14940748e748c1f183c3784eafa2fa419c24d825f1b593a963628ff69d4314943628e749c2b3a847408e9d01da1b1482c90ef00923852750c6c51ffd3a7636290aa9d3310848994e978872120a74ad2531b5a411a749c04d0096414a748c04b008e3df2746c05304ca02224ddc49f13760984b1f825b209526ee01b8dad13760cc48358f811e6a5a1402393409d170a9417e49bb9b5a00dc7988f7b209e135c02389bb0f0d3a2601b95c69d0f3fdc85282551ce93a1605181e1035d10fe244843e9d0305ac0b48161208539f624b844e968b013c5a24e7781b639dc027808883b724f422e81da9cf7127c24a91d29cf339e407280ed1e8d39e679b80e9216539867308f8d01ba3cda73bce771cf203a40718f149cf33cec06e8f929cef039407680df1e35086610c83589ce339c47ff4e75a166410424f8dac9ce7416420e905a9ce310748014e6fa01a40247928ff71ee2403c26b964c9c2b041c24f8e149cd705bc0b18fee9ccf3fcc80690091ee2538c8074e65a94e528c7d44e6383ca39340f44e6181ca037c78b4e5fa10e3fcc84a903d2946595272ec1f303ea022272dcf43200642bc82d913b01d2595272cd12b217610748a14e55a2a64044831963922c9202640481c68f33406c7a88fb30f32419a729c05509460222728c02502b1393639795290ebe548a725c0471f05392607080e71e29050608381409c8f05a47a781329c8b12546d64799811a1e62720c60f0cde1bb4a1e8358815b01340564e3d8236056271dcf2f1e5217b47954e39821e535a71bc715062e0e2271ac093031d0d0e06683430de10a9e15393ee9c67097c1308255220938c68878251225538be1bc97de85ff540417f439d82f6372a1b6c39d06da059c39149078a02241a0edc1db290938b624884f7120d1e663cc80b28f1b05ac3c64b9b8a022e6a712ce251c5a3dbc2698f649c5b135426b91c89c532f4c63a96f3199538968e28f6909b2478a710d27109fa13dc7ea4e1f884245aa6ddc39b1b75386e23185029c33151c9da93189c2f279c4784e0f8c121a7c3414ddd84ea205a5cfc6810cf661025cec04f1bb92e6e06e890690b7134c24b80e90a5e216c42c8837266a492cb174b99892258f2439c17110e52e5e07684d713721f1c3e487b5266a537cad54b91820e56aa46ac30b11a92e2eb558b8497070334a044b7396e62d9a3fdc3f50ff52df6108933d26be513a5b9cb5707fe2e7a5b1c5df11492d4e7c990a7059642ca5a2c0f501112a66355981694cb162c1c64897a4525cba43fc6ab0e0e4eb2291c6730cda013c02a852290df514c44b920e8ab7427436290a080f32fdc5c4807919351546016802f06510dbe2a88b6329ea15445b1836f07e2383c5ce87270ab62e444378b9b10fe2d4c3848b830a8225241d78b4507360c245cc8e812af22e5c4798811111a517c9ae94392ec23aec11a8b8b0ac25b2450a8eb09293033418c83df2d2921fe1b7855116c6101c54c486f9c1e2e742ad8b910aa22d8c1b783f11706175c43f8b5327e6) (ReplayFast.packedGroup 6 0x27c74c82030a3e146c72d94a3088e11dc260839d1d2a087c0188f21020a57c2101c1c92be6587a031c75100221dbc2f885ed086a342c0d780810e5e0a2c37c82a10ec21d7c10181851e6649eca4c83730c6616c4a7583772a660cac749835b091a4a3c84d82b30392344c05480631cd2349cac081691d11080e150875f0ec21dbc14586f90be2342c0d780810e5e0ac430596f52c8200a4016802f087210ec10186f106520722158c28b1ce10a861b0828b886a06bc397847924f60a841588761087e5bdc14542b1835e5bdc15842a18d3e5bd4740965905421882145cf150c1e17c4040869f039217b474c8751002210d41a682b903be0a2c17cc49f05f1183e78a81af0c121cbc3b080810bda17c474c8751002210d4685821f1dee09146899385093e0be42a8c17b2a510be67768e331d32528c72f82f92cce00dc79042b1886a11e493d869f0ea200442f885ed035e0204a87822f1e2a19ec9478eeb0572528c7928e3303920ac4b0e8e5f05f239ac75c44cb830a3ccc3198ed90a3510feb6c829d16b60d4e2238e0e869b1a7c5ad82b92eb20a0c795422f8e5e1db436c822f02610ac604e8435032a07ac0bd8f1d0b6212ac94782a91e4a5ada091c72f1d5a048cb0f851f1cb619cca798a5f2f8a4fb41ae42a9887e07aa117d475088e5202101c35706a61bb477b41af81021d440d7817f0b624f341018115027211e479a42038be2072a0d7c0810be2073a042c49f1d0e3afc024938e8103020430586091ce1020604081b90376342c04095f30be217b42d1808509e212ac2d8817b1e5a13c478084bb08b61a94bdc95150ede1cbc3a882bb0c36087c52c81230ebe1c54b5183e1027b00445868ac12fd22b52042cf2d086a0f9c93d83e1010257cc2f885ed1cf2021409e8203035e183c79582b12c3a397c1178f2305510ac635e96f52c824f0428f42a985521b044f08ee68553587478a93a10c9a599c14fc0491c9506be04082032c3a04f404283e7086a342caf985f10bda1cbc158829f1e0e3c9435e86c127823c540d78e911cf2397c1178e330c1e1542101c08507ce10d40408195032e080c0bd95291c7a3a5c1db8ed11e4a10fa101c081033604f404284352be617c439781f91e0e0aa209ec3e71a1657cc3398681027a06beade8a82827b02041f385f10bda39e4042860f16a2080cb0e86810ce6342c397822f035e4f34b7a97c50c62145453f81050be2397c2f6939506be39e40f7834d0f8e39bc3da86c5027a3fc21a6c751002257c20d7c5ed0be239e4042808107ce0f843078b51040658741178e5f086a06bc2618a531e2a38cc3268e932ccd06be05584cb035e0d34015965f0db2585cacd840e8aa33aec7789666845f3a1c7578e950ace42c436290da840719e421a8d0b0be217b4a998f291e66567c72f87510ede066c33c95330aa207bc3e58195087a1a04339872f24821d7437c8203045e1d7c01781eb13ea145c3268e748ebb19e4a99924103de1f2c055876f1d7a10e473a849f1de115460088e94888f12acbc24085895602140bd85b0886b021c79c42a9aa661dbc2f6872f0ea20aa434f86f91e6a1c44a8787f502463a1428f8f2685531d4415d862130765f1479a41f98ec21b04b5140858be217b473c80812be612aca3a965927ca115cbc285b10b96020c0c2808503f20f8451041f995b600a4b7a8479051a1d4477283e10aa207e414f80d5002226ec3cc41f98d3e1cbc15d8e0f0c361d743784085805e5bd43a8925b07c22884772824700220f32040c0810186020415a82a3055e0aa43a883e7038607e404287111e6902160fc94750ede1be42f885ed0e5e1d441b087611c9a1a0c21a8085030a111c73896f50c621454732875112fa38546d44e718ea23cd2223c5f10bda1d4479a96f50c62145423f81e51ce510d6bb48f3486c31d44a878f3483f357cc2f885ed051a1cbc3a886112a32188436f84ab2cb2115c2e685b1005e10d4041818502f6383c56d89d90ec25bdcb518e331d4200440fc40818ede17c42f68f2f01021be434f951509e2115430d85b1057605fc73840818ede3cbc37c869f0dbe173406686e10db217c42f6828d0e5e071c0bf926d027216c4319802b004a0204043848d09564f34ade8621053e0a9473c83610ec21a0c9c2851b088e3ad40f787cb1c7239d4b0995f89ceb38cc749878a9c7300ec01a8e74888f39e492d8eaf088e38e475f86c51d3a134c02495031e6d0d862f885ed1cf21d44b0b876d0716079c0698ea113b23ad41b08e331de63ac47648eb29e73020c2d84f2f9e5e1c442f88751038e05fc2d884ab02623cd600895e09e5f17c43978f2e9e670614798d7792c853cbe1f38299038d3cb6a7c94710b613cae2a98a209e5305ec71e4f27a79a5bd4be28483005e090a792c1ff13b13c8e130825f04b643ba757ceaf21c93c868008421202529fe158829f03fe29fa74cce992195387e70f90ca9e3b055ca9981589e3719cca114f198cda5f4a78bc40b03d53a5eb0e95331c7933c6321863f19e13a069e686309cbf397c74043618d8a0d8474b4f15894e1222783c29f282539360bd8e4c9d2f18fc56446318e5e5f14b7a8e970c613c0635284ec9da354cc33893569d4317c42f68e739da20bb47504e679ce659547334efdac6a58cc0d74efb881251e277bc2b32cfd2d463398b509dcb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b449058435049213cc0af964305660be40f787c70f3e5644b2483c785da3d321c2c0f70a750e061598e331dda0dce17c864d2ccd09be205826f0ed61b9ca3143699cf641fc7b4903523a647945cd8fda86c313dc5cc43598d124ab4a7b42b3856639821a6ce25231640d48f191d3238a05acb0643458a023f5a1a0d35b29210ca660e835a863b037c0728f1e85f342ec7cb82cb21510bdeb2e84f0858f13c435093c509da12ec22d42bb85461a0a15cc41d22550ace0758e48855344243169152854319b4c184243b0764e5415d422f82c6599a0ffc3952dcd06be7a686c51ed104d609a9010827b156409941358d8a40d2099d1e30d8a458a067d1632022159c8a640a9a5ea063a042c2ed2d3100c62f695f3019e00c40bf80850d821cbc319851b0a3219cc33e91fa806317b4af9876f0266033c04280310be204d49e086c10e5e0e1428f90311cb619cc33e871114ee07fc0544135abe6033c09993c1010a00c4af980cf026617c472d950f07924f048188a76826717b409a876f019e0214360872f0ea2168c0d78e9b02663b6409e41af806217c4a2a80312be602142f881ae826b00c4af984350be2033c0428135206206ba09ac6c12af604d4068875f0052009c053824313c253bc28c41af8d821cbc28f86730cfa202209ac76d0dc61cbc848867523f5033e2f6813502fe033c08a8139019a066c04286c10ea208bc0f0950f0c6616c428c84ab0ce606ba09ad5f3019e02143608031026a0a840f08e9b05150a860188135019e07840cd8199032a1dbc04285f1039e0fbc2f6822f819a1b0428d851f1cb6015421e8d03248904d606781990ede02142f88fc30d8200c43b684352be63ccc3738305026a06ec1ab8e44826b00c404295f3086a0c142f685f11f86033c7948f330ea239e400882ed1cce0da2067c5ed0062021409a86c1054252ec25c85191162021401881350d820a84a5d84b90a3228dc0188085026a17c40e486c1054252ec25c89e10a32033c027876f1f86079c3af840b07de0334799822f0d8212e428c875106360c7460e8dc308fa3cd2150c5f12b0e079209ac5ed010a3f0c150809f0ede17c4018847f03961b0439781e503ce013c067875f08160fbc0668135068229244f686f0845f1cbc1ac959f271504ce2789515097212ac4ad84330a31048e35084ec810b342c21a95f3010a05fc04493cd056202142f88123036e5bdc0f28113045d048eaf9808502fe10d4685808909564f343a88123022a04e40668133300619c40d74133810a05fc09185f12be6065c0dc84351a16022425593cd091a18cc01883050bda07e4a998f3301aa38e473c829f049238cc09987a10d8a387a099ceb52ccd048e01895f3086a342c042817f011212ac2f8876f279a1d4409181cb07de03341a882b8810b0aa409996f70552021409981dd05410aa621a8d0b2be602140bd808909561dbc2f885ed006258740ab815b169a009408f82a9018a072408b895f07dd0aa6042961d054317c40e34133886a342caf9808502f6022425585ed006204cc1508e3d1d2e0a2c3389576854305ec3b785f1024607a40e4949907de03347208e62826710d468595f3010a05ec04484ab279a1d440998f3324f619c406681af8c3a3cd2099c4351a1657cc042817b011212ac3b785f10062071c0cc8197039e38f474b82a105520fbc1c081ae810b57cc1599697056610d404281332dea4f3435e87112ed2120c0c2855314423bec7934133856600c4af984351a161d44099828b058e49ec0c280cd01124f0c79a42c7856604cc01895f31e2a021421a83050be217b40dd875100223a643628a0315e504ceaf984351a1617c43a881cf026649ec0c28345019a022425582b98c463cd2099c5f10bda00c4af98435060a3c540428133056507fe06683ee826739e43a881ff0e2a1d7c09941ff839e1dbc15c83c907de103c18b838d2b3607fc1ac42b99cf21d441638133849238cc0088b25079a0bdc7334085856600c4af98435060a17c42f6875103323b8c7998f2704923c5404281bb00220be474c40859cbe1dbc73c81cf07de0cac04281ef0f921eac3a8801102660bb473742b38be2071cb7b81e505661c4415842b38be2071c0e485f10ede5bdc0f280312be6342c2f6872f0ea2168c158860b2dea4f34a878483005200b4017843b018a370c37c86f11d6e0f1c18b813c85631d44008863f1611021672f8e33010a2d4a150c1df2c390a2e04e80c4842713c401484bf23bd021673c8213010908be0f2855103d1080e9be85d0835f3c941ac412388162d340f481e701aa05ec72841178cde19f42734081883642b2018c1af018600c2031cc1d06ad00c60d780810e5e168c68585ed0be21dbc018817f0c6606dc03186c10a32146c339867d1db2080c37c81230ebe3cb414c811727da297a091c7510ede0f54091813c840706bc2f6803102fe18cc031851b1db206dc2d893cd09561dbc3a885a302621b849dd80110c7e0cf46a797e91891018e018817f0b624f3425581af086a1d440318f34824707a40f38ed9013f044cc014063836e1dbc2f887510b461a7c23c81310c4249ec93686d90dc2087cb7b81e52776566c09e4031835e17b403184cb0d821d44008876f0be2342caf9808100621be41b0875f1e5a048c0e440318d8210d468595f30e5e182434f822f087e) (ReplayFast.packedGroup 6 0x469c838857923552b6e20197d707812aee1cd83fe950712d443d4a7f872a0c241fc96d494ef1c3c18688c294d30fdcad0875891f723ec8cc4a5994b2433a52fd6e124260f0252cd16f084244da529c25304ba4422524c31d01ba3e5a520c4a927c9288651794ee8103432404090bc8a1f143c89c49f5857255d4a5246f58dea409a4f6c5471c191bd637a85610ac6408a4f1c30b240927868f390830af6476a4ddc547096a55ca4dbc0cd2a79264e1788c6a92db320c2ae8c3892b7100c56f493d8d564ae2483c6ab24621722481c30b2b6523a634486ab25b1234e34b92d8912f49b4b034809896a21ecc0a44cf81be133ca5246d787ee1b5a402c55d05e235523faccc12a8231c210cc31b04311e8663d855d18611e661fe93732e451e3600384d909a636d23b6c6fd07ee0c2cc1291fe8ec7420c87490a31ede058c08782c3265a04fa3aec39b07462eb23a5c70907f63712376c8e90e6e197c47887588cff4c2cb49451f94be147a338c153082118c62018adc8c472b74b0a8ab48c3b32ac9b88c5a8c37031c0f694348c1f48d42e8c3f50789170e949868f132a239a2adc73b11be21e48fb88d28aa30b8c5bb44bb89da12ec40244eb89fa13dc7c844e78e36168437794b503c90b2688a82c9059e3e8a271c4910cfd132e217848f08e1131e6ad8b90898b1f1c3e487b5266a537c09f44c1821e56aa0d1c1a3098d0a9e15384f0897f1aac4f143c782d20f1a25cc3e713250916a0e8244891b1ca49cb44838baa225a240c751192902ee0b880ba88fb1a2c6fc42c58bc20b1223bc713090105060b0814088db1c5477d4215849e0852229c1dd08d904ae348812a88971abcba4443f8de647521e6d36d0a750e660728398878f03942e143858d4a368a1c0c3f907ea2aea1b9c3ed29750da6be8873c869b4f94b2c85a0868b01542c68dcc864713f48f1407780ee396217cc67d0cee147a17bc0032b550aee83d862d20ad0ae60498a68856711fc9be85ce854f4f1425582c728e90a8615091e11eda13548e342a185423d8c2698f668543135c26c91c28497098c9eb8388849303b406f8fd8848b4e54125831b06a906bea9786c6827b1a1c346836e80f7082c03d409d81ee4f02018cf2d006202740bf9811013a06f409e809d02fe091209ec031013a05fcc08809d02fe00c4b6881b1037e07c40d7813d044317342e786e5267d06be3a5874d0db225b20cbc1e5026712b41c24131868a473a04ec09d02f65b4401885fb013a01440cb803103e2507c8c68e13127a0de401680250382018c22e803127c63c54a69813515a64494554409d826600c40d793b1035e00c494686d9032e04c407d824927c6088404e828b054e54641b14221806206bc09982bb0bf506be0cb813104420aca098c13300620a849d88197049204cc15082b900624a340d793e305760a2c098923b2bae0bda098c6d900624f8c098836285ef4a3436c86c127c61cbcb5f834d06c50aee018928d0dc61b040cb8133035e092439782bb013613ac8fd42bb80624a343738133095a1c54360963b032e06bc12493e3235e03149dd840e854300c40cb813327c6168c78a82b30572149427184cd05da0a8480842b9806217ea159c031032e04cc0d782b3095a14ea159c031026617ea150d1631b4a454c225906282673cb409941359c424b4c9384133849200c409993e3079904ce0c185ef032e0924a69803127c63c5409a813305420acc2b385b109561b148a642b3826a0a843628e548493065c12482b904420aca15cc1850062482c79842b3806207c49c38197037607c41248031032e07949d896f6854339ec7ed91d320fe47948ad80e1120d0a7e07180ef1f5909260f88031032e1cbc0d782492dee026ca5d928d2c761b0437181e10bf613ac0e4850d05750926018819703e207940dd8f2d30264e1a0d7c0fd0bf5065e0cb817b035e0916b6882f6832f3cb41c0819700624f8c0d785a30bf614d478a8d0b086a17ec0e381cf0a4a10fc2fd85350a724e84c098369048a0ae433686791e564a7a122c3690542114c34e981102be604c2fd85350a724e8415984cd057209243b1840f048a0c84774838d1196294c30f424585664f8c122959b05f20c8c0f7808b0f924cd405a83c684930a7c9f1893d049238cc1b942b9a7c6384c1e4824900ee450c15c82f8870306bc0c185ef05ed065e79681f1006206bc0e3819727c617ec29c853501aa3c54292920b0b4610fc21a9811302609240af8380887f00dc01a8e3a879b1b042f78e5b01e6034401484c5136d0d4e2568a40869b0d4c09841db8c860dba0d7c1db00624a3438a963b035e0f340e7834d038d076e0ed83d5895a57cc29d43698eca1dac38a834d8792103a0edc0310bf606be7968183079a57cc2d8803127c617bc3978db1035e1b0472d89e10ce647ea0d7c0310bde4f8c1e68135030657cc2d884ab0c6610d41b48c7301a6076c2ad8027283e590c08482451d2638cc1a681af0d8a033a1b4c0310bde4f8c1e681830b6212ac31983d5039a58741b443d58bde00c49f183cd026a36c40c185b1095618cc0da855b02120da4ab79487023e384c49e837912be0d347128e2117a60e8c714436986d238947108902835f06bc09a8e7b07aa10f607380e922b50f566d6878d20dd0f3601895f327c63cb40f885fb095a14ec0e3963b03c2)) (q (ReplayFast.packedGroup 6 0x377e1fd8ac496e31a5c34a8b709bbb34fc65582f118b537666258c9714d234d200bcc4b19ae005c64b4dcd8fce011c0424dc3843a0d52697cb651a5d36fe0b496669b731e94b3346cb8d962e32614c3e7185125ae1ee896a9b6f0bc45514d998e06519a59fcb3f1149359e57c983506c532a659a893b0fcd2cfe3c088f71951101620293ac8d070bb459f40a7814e1a0a228c63f08a1349e1fb8df48aa30bb42a84d2198ee169463c4d1fa642379264ac0a32d6922fe56f88bf1619322665b954118cd314e1628af690e703dc9d0458981be124c4394007800e1622151c00705450d0e0038342936f001c4db4c1f800e59125ddc0072a490a66003829896d3001c5b4450b800e142a4b1c00712c52d3e00396188a2f001c28b4a5b800e58aa524c0072b2526ce003952292bf001c4af4683800e1a0a378c0070de1250e34b869516f5241e4838aff0f0217846934907961a4cc457f442f885e11c2440c6ab0d62363a3c6cb4f0a61147e360851e8dbb47dc36e46eb82364f2c9b581568dc71adc96846dd9bee359a33ec99b1a1250e233bcb170bbe2c82337cc370aba3202306cd7f18b61574655460b87ee2b5a304c0111aa5172e3a895da899319e42648c530c6d14668ca84fd1f71135654a85e31521125e1d18dc28873177c48343cd8d7232521e2c6b907890dce35c8dcc83471bbc0d141818bda06021b6c76f297d0d160578a48822f153408b40158d5e005215ac6fd05690be6381836c830312b41e6411788720d12034c5dd1c31015e34b8ddc802b0fd493c400794b60054003811700ae01a402b8dd9002a001c17c81810ac237fc0df8ed48303045c00a8007030239aa17cc015022e5b7c5dd418189b21e342f98dbe80af015c00a866f0dba380464481bf0e9e14747884117802a001c22081170be617bc60f40698be217bc732849680af00542f88f10802b001c220866f0dba00543a7918100ae17b40348c891bfe06044408496830332246ff80070ac213640e18db680d31b8c375866f1c020604034859b09c249b202bc0150dba19bc3a780571912001c2208117092e134c3c68567038637f202bc0070882045c36e866f0e9e3bfc785849709aa36e41b98ddf05f213f44a186090c16347c31f8d20802b015c7318519000e110433e866f0c16183473492f71c9239a42f686e3000e11043758c890ace38140bf96d10b424b6c00a45199cc6015c2f68f10892f182c3048cf119e618f467c40578cfa1bac2e58057000e110408b8bba80af398c305860d1c9e3bfc02b85191366129c6cc84850ae23874279816303de058c003849700ae1f3417b88450c9e14c228ccf0b0cfa19dc77c85191dfe13dc0038441022e18243058e4b19e25784224863f1a3d392e003842f0c12392c31e8d209cd7182430595b49cd319f437585cb177718243058bbb1912250c2ed85d719cd060678586091e0a1b8c37585971df215d40c04e638bf214746444e01800e3c1470085651911307e0038f111cc6322252dcc1f0c12182c52d863d14d9399e08184ad17c93226304860b2bc218243058c889ccb134c7814e638ac23c226ffcdff000d22060e188809cc3335cc168cfc9cbf178c2ef89fc9bff15842b38dfe9cb70d1cbf74e5983ca2472728ce51157d39561fe83f519092d7e1768b5e9ca32b4c2ae8b009c631adc57d4a5394a638c2726c3a307362a8a725c49108de4f7c2984b5596aa1d1a4b6c96d1a012a2e5468aa10aba2a2a724d25109092af65788ad10aba2af2722cacb166a157456e4e418dfa523c3914e3b8d425ee270fcc711052355215ac703056931b665585e1191529aea8a84ed14d60f6215ac6ff18d90a8e15182b50d0529e62cc805514f11e2e1d18e1e8b1b39046da45898b1a162217bc0490f8e1f2c3da82f70f1504c671d81309c831d742f097769c7713dc27e8fd089d713ac7774e3980fe035259ccb3b16820bc459c4e33adb24fec1044e2980222fda710c1532c0d38569ff8e1493e727cc6a94b4785da2d1a70fc39b175d385614186a31e323c6c3414dc387362ec26d4c70d0d6a36a26d1c6fd07460c2c1fb955d29fd34661fe8da323f25b825f8c2fd1b85227e3858d188b0f1bbc29e846b0e1621b444f8586976f2fc419e82f1176d2ece5f68bc705e22eca33fcd3d05e231621e2c4030cfe0f12483c547120d384e21d848a9c1f383c2f085df1a29383e68d85e31ab12a0e2a38a829c1b3bd4891439187220e2cade8a2e8f335c8c47c882d07fa1e642138da305da0e8c5a44df98022350a6d8c39b1b6137361fe96e124de4d4a6e2c0af052d370e1fe95309b6b0e8c1cd8bb29b630fe42114dad84e61a626d4c23b07f20c241ca88129b4b0fe435a94328d6711ac3594da387fa4be249ec7070bbe24f26adc6ab1bd9349e47b8f3e852f1a341728273052d30f61788c3c9a07552c36380af095e5ff264ac2792a9131ae9fd97c497a75414278923b27392eee80e979296a307ac71e81e8810b09e41fa808494d30fcc5a843bfa52240e4534403fa04a0fdc01f91f524ee0efa359c6b317370b4ca224b998aba2eea5a9c72b0616486a5a8c30d16a25fa24c0d23507ea39fc4d44241848226022e1c6010b852d4691c8c010ae6203c4cd484d87ea2132100c30904010efe1df90968b0f161c35941fb872a07ea3f3c3f50fcd297e2018a5e964b) (q (ReplayFast.packedGroup 6 0x456c17d8fad0762058408381e085f70ec4054915b036631cc7a684f3036210f48088161020e0bec8a9849122c6135c29787ad025d0bee0d98c730a2a0bec8a684a3015213a4b2c43b183a606c480891650152456c7d6829f1c5a454c17d914d036240448b1856322be12ac0548433076215c492a9640876306c480891631f5a02a48ad88c70f6e4cd4b4280ce85f706c480880a922b60bec0d98f4d10b6458a17dc4f318e63eb427e916483c3033ca739684819f06cc7a640a9a2ca17bc8af857922c602a47249010815317bc6e340a3a176058c024916322ca17e42fd80a9019e3eb41d8914d0076028c808817f036e2e747a6824d01ca126cb3340a38146058c08396bb13ca03943d48f4d0f6a06ec463857f0a1e454c0f082fa8763033c7d6883907621ee42639010907315c42bf9153086659b23dcc0f713723d340dd961f0a1d0ec60678fad0146058c0bf81b7173a3d34126803501ca26e43e687b1015a454a067c16322c6037cbd887c70f921e7c99a80cf1e9a0234b4196492c5e1334280914d2cb2454a067c1632f621f1c3da80df036e4044b2a88c7019e15fcb5891528153427408790bb22c645942dc83b11e9a26e404780a88763458c84e91650b7242ec09d87b90762560c29a9607163e00c416243b1a17642748b19165095a16e42e084f310720ec44fa91530a223eb241cc10f02c6037c7d6883922a615fc6f4800d0fb91ee68b281630ae21304b3b87b90f7a3eb404588230bca13ccb5a4e1d887a023c6fbc4d729aa02d26e3c5f91b8706fc89c422788b6089c52143b3876603945c8cf4d037644e21d9cb9120c601d40ee91431f5a0ecc1699108972306140ca813902c640448b2965503de033c3e387b5172215c42bf893122a533c64db926c8db750dc089972906fe0dd436d858b0de133960f685f899c7338c7da918909f2461a671cce31f6213dc7d94ce389fa3a92670ce1d20d11e8e3d18f86915f0f8419392e1115e54dca388138915f07d41f08283115e511c9704327864e06749dd49b5936a2ef266fc76f24792fc63a8877117e1204e11d82e304e6204a66ec5db1425333e17981da9227244c5934a65936e0c5c5324c799f460d947c44c2f8d82512c0d549b393661e525ebd391173700c42fc4b6f94d2206a572c7a5074e10924f2c1070ace04ba149c697242e5c0c14949d380a246ca1a0c3f5068217424a8c3f52275236e9dd920724110e6623e83988ffb1c2c3fe48c1a46a47dc2f092248e6b55ac20586e707ca5d92364d30b0d9110fe3f8843e8ce307a433881e48a0f037c07685068b0b027c0e343d78b0a1cd41eb976b0c6b190c66943d792a20364383873507fa4a9c479888d0b0a5dac31a831f07ae0fa432195a72ec118d63218c3287af1614bb580d90e0e1cd41fe92a711f220b447a87f103b60bcc678871907ae033446084232e1e569a1ebc3e50e5a1d3c336867511b60f5c0ce863528de1bc24a8c5852ed60364383873507fa4a9c479888d0c862dac66948c18c862f6a39ac58507fa036438389e51b8e33ac2ef875711e6223439a8bdd07465d8466b47359292066457645858e6a161446083fd01b2335c4a883e90e0e33ac5bb85df0eae23cc478881926c230dc270881f0cda33cc31e93db19f1254646084e10ce6173c0cd8aec8b0b1cd446083fd01b21c1c95388f511e223e43f8888f103220b42c289d307320fa45b6458591820ff406c853f07d2207c0ed8707254e23e441688f1103223cc43688f5111e1fc4179839908461c842c248c187fa03644608ae517b90e66355868d04ea277417993fd12a2108c363842704b2127c0b7839895cb1c1c95388f50fe2190c5ed96f9254201ec59e48c181b21c1c6f8473581b21c1cb9188f3111a1cd45df8d2123fd1cd640f8c7d0c86320206cc0d919ca0ff41618ce319c21cd45eb881f0c86337239ac2c319c6338406c8ce51bca23cc40383a30c863374950976b04164d9c63c40d981b22b92161cae511821cd416148c181b233945b78c2f25c60f844604b6f81b233943848ccf17ae2e6c1ca91f316dd333e06c8ce507f61c24b8c8b6f18a71ae4b454bfd82663c4c629415d82ba04746fb4b9b87c24c5497183f1185e2ff467048c196de29cc90b42c3858633743218ce0858731e446082c3225e2f5a161cce30c2231e41fa8279065611e45b792170d2e4ebc65d88e711be23ac29982c30fe248d441687970526174421187db04b20c4410b48c185da338240dc279260648d4412881b111a204418683f51b625fa417882f905d60b9cc1f40d9918231e406c920b27c630bc55d8cde9183102ca878cdf0c7e338206ccc23199d029e9f880a701b11ff623586030e56151c25a88c12c5a1ff44298b9b0cad0c6e18d8dc2870f0e1ca8642c98592450a737ce05166939ae5e69541177139a638391cb0bbe151c9444e658e32589a731cc0b0eda32ca606cbdb08fa3032727c3a31c8110fe4a8820b087d121ea879653090d392e07184f9062539260b38107118e158ca704e1d8af615e48c34e198bc246f2702cb150bbe2c7a3e2c3f30f89380634a868f19e537fe5f08cf72e1e2dea034c46b00d1314e5dd81e4858b5a74629969d058a177c57a4c5d98ba0bc46564dfd819a5c9a6fbd4372aca0d5a581caf30bba2c0a202c7090d7210126fac64b0e75339e34a868f19cd) (ReplayFast.packedGroup 6 0x51ac73f80c70a4a5ef21b3c39904023f0c3a8843b189a07c45eb9125085a11e41b3443b887600c43a8801124790e6623b843b073111de3a880113071112e31f8d4e887b033460e86f088771b0423b863f28c2353a216ce27170d091612291068767112c19e42018036080437b43a1a7220e66018923c8403006c10080cd1f861d449f180110c8618bc649420180361d4410081f117ae004464c420180363f0c3a8863f067a4f8ca8783f107320044a8783f1178653dc10088e48733553c5d4401b8d8255542058fc3287e06640f881e703d2027c0e394bb0816543c3608fc3273a44f400d819903cd0d9e0088bf486cb435c0d98f5a869f09e43fe43458a8212cc9e7431d833209ba189c6ab0d1a0bcc13a961113ba22cc68142ff85e60bee17e800e856b09cc21f42a993661644a0f4293869e1ce2115c3f70731070e1cf83a12ce106fe259843882830b8c139829281cf046ca08407782260564b6b807680eb3eec03a8fb701ce396c7bc40e780a23e2403a8fb700de01c4073835f25320cac1db40e780ea3edc0378071076902b617f812e80eb014c0288f8918f20ad4056807505523de203ac0e71e3e00d402a8fd500ea0d1424a82b500a601447d18f8902ca0a8c0878f8b03723eea03acf1f00a23e240b280551faa06c47c58fe300ea3f92073c1c31f7502b60108071065606fc7cd822b015a0abc7dd40ad80e20cac01081bf1f3608ac15a805300a231e47d182531f12059402a8fd51e3e00d417d8f7902821eec7dd82a5001e039c05642fb86565fba0dfc2b500a23e241988f791f7606fc0e181b91f2e0c74b278f8a856b01447c480551faa15ec7ef85711a150ace181800e855335940a042a384a60d946d042638696098a14fc17f2e5250dc089926d24c2162c4db41e18f4e52920a7c4f32ded02a629084c081470d940b194a880eb023c6f4404382e21284b33400f801e010c8af816d202205c46e190ba8087003c05190631d52010c85d816f02d244ac80881130152003c02190bb02de44ac051906302d240440898e2f24da0d1c287404383e2458c021909d22ca16e42f7915b001e019c0af80a320c601d42b881910b1e454c27b85e515ee2224282882f2ca210b4bac914c80eb010c8b1909d22ca16e4007815f0146418c0ab810505f5010e03a8043217501d603a80a320c6046c0078ea902de05a4672912b202202a62c880778b16296a021c00f22c6028c83181b1008606cc8088fad1e9a05b48af85ef22ca56248ad40758146418c007815f09a26042007c0a320c63aa403a915f02f602a485d800f213a45942fd80cf1f5a5ec43e3879f029e077c0f08e3d053e13cc28091531e2a590438c843b136e0ecc03b429fac922e420f0c0a320c6003c84e814f03be450c05490bb00ea457c8b285fb019e3eb4bd887c7100215c49a4915302b714041fe85ea829f028c831807522be003c84e9165015242ec2fd80cf1f5a5ec43e680df023605eca34951d0ae2454c28080d3892a0c4a067c1dd0139003e05490bb0146418c8b180cf22ca16e400784cf1f5a034c0f1914302b6053c0f787c70f7e200408c83f70bd1056e0699165001e458c2dc81870146418c14f85710322054c2f28d05110e30f43e08118829f42ec0728f4d0146418c0f18ea90a6a143428981e10546143a069c07522be028c831817b019e02a485d9165001e133c7d68b9d049a03dc8b185b9030e3aa406982b30a6a144448f892122a61254b3381e12dca1562007d16300ea457c06791650b72061c05490bb0146418c75484f3001e034c7d680932f6214043e391530f7e5474082818e81a705ec07b94d301a600948c6879524c2071c2c58cf0801f13cc8b1807522be033c8b285b9095a061c05480a320c605ec7548ea71d46003c0f180f72286056c14f85910b1606440a781532bea01dc1c98a2f14b60aa4b6491092022316415a8d3d06ce1c8c2af94ae853f028c831807522be02a40bd981082b7163cb2080290f61003e279916300ea457c8b285b9030e02a485d80a320c63eb40f480932f6214043e391530f7e1f842c78f15137a063c313835f07060de4007910914a608f2067c5fb015307c403a915f0bde456c8b280a320c6056c2c7915309ee124402685ad22c6014405485b9213a06c4263901118e600dc7d6829f019e14bcbc18859049a4cd4b0d96851e9902a603a915f0146418c0ad858f0ae202a421e909c898f010c28d443d8bde456c8b2915309ee1244051906302f61794444888b105e392cb28842d1f5a453407996cb2baa5d62054c07522be17bc8ad91650146418c0ad858f22a613dc24885ad0ae205ec8b18187032259ec57b88890a0a20bcb2880a882b701d48af91650bde028c831916309a242742dc815b2022042417dd15b05f6458a0adc0a320c607c4b94407580ea40442d18dc680eb168c2fc84c722c6168c051906322ca17d4250815b0ae257fc84e811b00ea0744494914322120b4c04e8fac82b7128408091630146418c268909d293a04242dc95ff0f5215d43df9153094a056c0eb843c82b705e4ab7815b005a0dfc51040cf89ae033a263c721225510f671a8fac8763098405640a9885a02a20f0c0e501be3d34a5d8fac8153115c8a640a38146458c0f0909d021e02a48ad91650b720bee70e8f4d038244e20f0c1e1036240420f0d1630152)))) (q (q (ReplayFast.packedGroup 6 0x29b44cc89750e1a0fe41ca83090d6a08ec409910b07c2253a159c62f060a13acb9282b314da26644df8975072a0ffa182c06d00e20f9c182864124161304496464180da01c41829725098229b44cc89bf129e4d8440e92731b4918be275972500a60acc536899904764442275d20b09d517ae2ec85d713a90bde037807305ed174e50e863f144914be037801f004601cc519852f2b1e4f14b72897f0272116c533902b12b208444ac806d00e22a0418282f321e637ac7fe452f950e14bc519801d00de01b402a804f00a201c403980751272143c0f28a51030e175c64f89f10a6a282c8ed850123d5157e291853a84930edc124452f80de01b4038807303e224e21a2c6910689148602a805113c114460368071060a1302275c2b312590a8e38a840905451306176800e88af46d427c91b0803b007402780550a3604d428885fa85ef1afc2d842bb921a176c48b42a3863e4d92124c45b1abd011649a891727ba248a00ec01d0ea25c940228011143908be670906c808b01142fb81f10c7e24b2022c2bb0ae2013c02a851b003a00fc15184c123a2127c7e980e300a6446412a8249008a17c401890e3120208ba15dc04f00aa146c00e803f054613048e8849f1fa6038c029911904aa092415d89d30be2438c0b182f730c90a8e00e804f00aa146c01f824900a60a8c28084fd222e095422b82bb13a617c427580df02c65ec432082f688af01542b885dd0af214848e642a3803a013c02a851b007e092415184f708ae15c42ee85791f9e1486018892d0a1e293222bc053009e015428d801d007e0a8c27b8f9d04aa127c12482bb13a617c427580ed02c60bdc0f742bb8c7e28ea151c05500a6013c7cf862d1f99092602a8053009e014415d82490a0213dc7c2424980aa013c028907909fa3e0a01fc751002227e200ec01d08ae148401f84b500aa014c02780510a5e157c4e985a30be204c42eb8a3311fa178437e8f3f0f461ba447988f10492058cb27888d25821c8c2e4854b2d92287432084c1054644622afc055009e04c42eb8a0c8a5f007422b8521007e00842ee84b5009e014465a92b111e2245c96081f12afe0792290c03f150e178451585410a42013c02a80510bc21e8c25a857113a617c43748f3f0492593c43d4457803a115c527850f1269148651e8a2b00de015402780730b6216947ee451580aa01442a687e50b42271c178871b1339115e22b84e79426143c48b4457803a00fc02a8053009e014422b8a510d6e248c0f8977303ca0fc40c381991356145451a89d30b4639042ae839309ce261228ac5e3245d115e28784570041143e027805103e21e0a22bc055009e04c42ed851b0a1e115a289c05500a2274c3f2854d2e0e11ec2d0855d0e36260a287c85f2e0e243222bc055009e04c42ed84570a1e560c486450f830e0694917847a88af01540278131004601cc2fb8fdd0ac2158c0788f7708b6115c0de869d277100fe02780550a3601bc0398a09007e27f428785b10bee14460f889108a1f5ecc488403f809e015428d8a0b007e27ec286ccb513f100fe37e85b3009e01444e985f113f24fac2eb885703ca061c0cc803f13411306029804f0c5a3e8427c911a803b013c02a851b00de01b403880730ede00742d185f10b621afca0083050042143c35b850d0dd2130420f84211c81130602a804f09824542287c05500a6281431f96c91401143603680710d7e5004182804f00aa146c037805100e61784286977303ca5ecc1f88199149a25144d58de50c860bcc13a88f5265610fc501450d90ae1f94b838905125a242c23e890c80430044519401d809e015428d806f00da014403880730bee16640f8801d10be24e200ec05500a2166448e850d009e015428d801f003a008401185d31fba1694512450d809e015428d891100da0154027805100e23f743d1857b23a21b141819150856701b403882ed056513a635b88d2898f1c34703413182623f82260cfab09f24562240d3f9070618e2122c2fd2e9e003a100c01706ce0bf4260801709020e841008fc30e6a0cf45b38273047636a45e683eb0489130610083f309020e6c211882710324dc2240c0170742080439a82e316ce0bc45c240c581fa031221dcf49178510d63b286d926d908067e18017074210d45dc83a30e6a30944c4820b2fc2316c1008c3719be1dbca2b96e5189651d46318cb116ad0e8600b876f074110d670480168403005c7a48017040210d40188cde886b3f0c1d7843504022ee4a3b8c5b29720e8c17e8b5705c659bc88e81bb0a6a2f4a21ac01706cf1dbc9f14201802e1dbc9c8401b87461c0446c8827119e2b94211842523fe03ac25092e4802f10d400d86c106ce4bb41008fc30ea210ec008801688ef3c3c39d443b886a0d9c36092ed0402006c7e1875100224f9c1cc8c96886b006c1008fc313e50e666258d4d2e1a0ffc4488d47072a0b8c5f9847917090d9e100801b1f861b043a889f30e4a3764008848112fa1dac37386e50df60fc41b38c2519420cf41cd8b6b0a7e3b0c51f96d5119e18f46558b67284a218c65985d718510d9e1788c5118d214fc30181f116a617e45dc95f3086a0c0cb21800f270e0b8c1f38b5684031b04100836705da0e62216c30d0d1229a460093d1101e233c326867c87331a241fa873904f21abc39588e711be49cc44792352d32) (q (ReplayFast.packedGroup 6 0x20b46d88c4506cb4b8c58242f786ca350c35c83e507ba0f846a08bed17020b8c2728c4505ee2c121b2c3e507ba35045f68d3f03f631142048d3f2a1e0d921d6cd3f2ed60e1e3218d3a870b34fc3b793e306cb18fc69e432986160fdca559366835f06bc457430585063114a1f89f703324c544578d4327760fc466887090dc21ae418294011a810c1634a93d88607101c98a42f7a42e237c8fb92352a9a324499b8d2e8287058c9a28142858b05ec0fc42c384f2278a00ec01d08790aee00e851e856700747334289803a29aa142c01d2fd9068e00e81a284930074bad4063803a018a11dc01d065108be00e8e5c817f007405f41f9803a27420d4c01d035106fe00e898e835f007425c4181803a36ca044c01d070901d600e8d9a80e700746924071803a2532037c01d1a2501b600e828480ab007460e4053803a2f92028c01d171d013e00e854e808b0074538403f803a2312011c01d24b1008600e8088803f1aac0d7401d804200fc00e801f03e2247200fc04f00a2396200ec01f009e00740118075004200fc02a80510b3217bc0f28191122e248c49a85d7214643a4b3b9082803f007400f8045004717b44e9401f804200fc00e801f009e01442f98e58803f01cc03785b1141a007c01180712b1e4f1409c824912cd011600e822f00aa01443a382f70b390086010805300a200fc027818103ca4ac447a888f0d6e13cc383801d0a4a01b4039853b125a560c94e8045120a0fb411d41818042014c2f1801d0bde17cc02a805123d242148ee4053807e06fc00e8535007e01bc00f828903f204e402988b70391014e00e81f90302148c010875100de0154029805100e207c42f995b92bde1b6437083b7071a18e420985d3070e5f3a144c01d0a6a0a24010803f057607c42f785f305650aee027805103ca24d448b8cb512450ace2ac8520854703140e34289807e11fc0dfc911009e01440f881e481971a84189403f80421bf40df81f9007e032a117c06d00e6148c350853a83f3007403680731e92157c27040cb830e0084065819b033229344b48d5b1355032e0c38021124624b448481a50d5637b4485403f837e032c0fc801d0be6015402881810b32061c010806f00e208bc29a852307ae13842ea84b3076e00fc2ef8a0c807f00841448439007e0e8c4ba428980aa01442cc804f12ce0e8c8c790c5230e16247da422f8b6606fc0fc801d0be6015402881810b32061c010806f00da01c4039853b1e9208ec1f283ed1dfa5dcc1f88289045e259c4d396ab14190a262ef85e113f508ee038806f00e60074036853b1e920edc350818100421d4402a8053003e008c028874f24d6116c09c86d90dc254dc1c686392d5a174c52c858d202d07e600e818100da01cc2fc81b50e9a4abc2af41818bda06020dfc0cb030e00840df823b03f228f450486b71456145449a8a4f0332178425a83bf138d07e611d81f90bae00844fc8a250d6e178434496fc83f3008411d81f913a6139c2ed851313fa248c35b86fd0332293423d868924bd07e60c38021146a143c0d2885f03f108ee00e8535047617ac14485db141a487450942898042275c28982c2847728f44f4921d3046293a0dfc0cb030e008400e823b034a0a8c29a8289149e29f40df89e8851317ac14442a3847606640d28571030e00843a882c5126a0a8c28689fc8547008495888f511e2223c96082a32afa248a151c01d0a4a196425a946b149908ee065823b0546143c2b8802110be061c917890a8547032c11d850f003a14d415d8934847700843838187003a01bc036807100e63bf40f8977307e208ec29a82a30bbe151c3ab88f125821724259922f133d0a8e527828999ba275a11dce5f245e26ac4dd89a0845f08bc4fe89ab12d24fa44a2422faa6a08bc4d08a832dd908bea3993fd128107e691789a683ab5d4c3c585d71b69032e00e805500a207e40f681b1045e032c0ea85ef0b3217cc290891c81970154027805106ca40bc8dc9075235a3efc04680dd020e05842bf8501297a032a117c3fd004107e601083fd03f200843a8822f1246069420a8055009e01448dc9075235a3efc2bf8501123a4874488422f83f2061c010806f00da013c03880730b663bf411781b903760f24525902f23723d6c7df85e1078d08be00e822f123a274c2f691a8845f008414486ab125907e60c3802100aa0144bb9819b03320fc40fc847b135616644d382890d5626fa0fcc19b030e5dcc1f8823b03f24c2c47580210ea20a8c3b8822e8547293cbf88a4c83f34c2c47c8021003a015402882a30bda166415981f91bca28ea159cde514990a8e0c085f884770f04010422f8042013c028807521d247ac84180df0bc2058c0f787c711a25a6a0c0c06d05ee1d1c291818083f31c1c9fa403f80aa014411740218476008411d803f0a1e0a8a01fc06d04760acc00e80510be61dbcb928525060a07e400b9533007e0044959830305da29b455d8998860728ac1818a6d11222662181c68912960c0a182c92d0d5e24d41768358860718fc52242b380a2013c11d801d0be63c5c151c011122d08ee036805300e214bcb9282b305460c0c18283dd075a14445368999129e08ec1719106875b0acc18283dd00da01c418182a3003a01bc03992e12e2e14ec29183b521a64e1a182c2b305465c94038806f075a01b418180530982) (ReplayFast.packedGroup 6 0x513c26f96a90652083c047849f01d24d0a1c3c32721e22c4a1c2c147007a01e21bbc36d0be9063613a818c86bb21e4b9784b30e5213ec0c6827511510c9e5f0832715710ca62a085d50892361c0b68568864f2fdc71481f10baa17e42fd85a30a4a0d1216fc64319810afe13a830b08922c4c5be886f1126106cba24281807a09120a3c1471292066414041398502051c09c94431aa90a0609c8b0a828f04e45f983a3007a2e141f282fd05c644741d796eb161504e601e8139028d055e17f836e828f190c0a3976b06de352cbc58bee828f190c19487df06de352c1c384b3028e34c4179926307e2379447a95e1111e51841d58d06828f10e40c3894882731dbc1df40f18bae1cf2060caa50aba2a8a05ec281071d00f61f4803c80fb0ddc521403d85be01f41f181992df200f41b1807d07da5d0c370931107c6066436c96f901e202f40608283064e04e495b835d1cca01f44578327050603c406080bd07da5d0c36c86e107c606649888139256e06cc0a395bd04d649ec29d85f6828f5be403e88af064e0a0c07880c1017a0fb4ba186d90dc20f8c0cc931102724adc1ae81b30dbe0e340a38157146e12020abc5f729d2165a0a3c1572c3a0dea09cd4711c664a3c9fd92fb07a20e346c8815681e301f419383ed0e5a3854a38813929f20a0c35182bf04d2008407f81ce80fb01f407883ed0d46051c16fc76f2dc9051e64d80110e9903c603e803d2dca1dbc8928e2880fb051c03e80f0830b31f4b558bda80fb01f4a0086f3028e1b7c8ae8ad92d562ac20a3c643007901f601e864300fa03c601e96f9192644945f7407d807a5be403e83fd01e25aac01e863f067a0fb4ba186430dbe1b642a096f90dfa1aac9528e4f11e2168c2d292c1193a518464385e1096a4ae42e48c7d030e030c0e6926d0b3503c61f6803d2e86190c36c85412df21bf43558bc90aba0fdc5da92a511ea23c4939888f2582302400a82351cca18dc5f1867b0bc212d446b85c907822f6a03ec643194e5aac5ff403d87da0fa4b72836d0972116c21d97430dbe457403e803d08760b7c0ca818707da0fa4b7c96e506da12e422d97430dbe1dbc2f085df01e2051c5fc8be7217e52e45ee84831815051eb558ca1217e0ff435c8e4e81e3177c22d85410dbe457439386d9075e39acb5583a3184a32cc6368ca10c0252e49e38459295a04e46e4403d87da0fa4b7c96e506da12e422d843b2e861b7c8ae86fd0e4e1dbc01e860d1cd61504b558c2519660fec70b88a6807b0b7c1f683e92df25b941b684b908b610ecba186df22ba1dbc0f8803d02a6051c0ee926d2a6e0f1c0c285a30bda18cc2d884ab1cc6146c224931701e2346a0c2c1f12a6e17dcaa186f4807b0b7c25c96e50ede0db4b7c83ed2e860fa421d803d018206dc061845b0dc21b641c2838b07220614ade845f0de90e1622d86df22ba1bf437086d903e20fc4a2e88f3111a0e1485f872307260e349fd8a58870b1bf41e3972100fb300cb558caa807b10ec16f819507da5d0c37086df0db25be41f481f10e5a073c52d8139071a020c03e93fb00790b7e35183ed07d25be4b72836d0972116c21d97430dbe457437e876f03e21cb4b9d81c90396049c9368385087a27fc0f281e707e2517416f88f3078e139cb9083a3180510f60f8960703950e160f881e503ce5bdc1f8845b0dbe457437e872d08220b7c1e3843d070a139e432888d2ec235646c38d60887b10f41d185df18050b7e06386fd0dc21b7c36c90bf1b0a145c35c8271254a390447a839324e60e3411a82de8973522421dc3e92dca0db421d97db08f72ad4b9e8adc88b72fccb9e8c96887b0e8c5fc443badca0db4b7c843b1c0a2c7c2f08afd28c2244a21dd6e506da0fa421d88af0c62517447888190c4510eeb72836d0dfa2c2c58f970b15d90d5e18b80cd2e52307c1bf835687ff20a462f42238752088c52143d78e3626da1e3c3d719fd0efe17682fa870f0d9c1c383bf07fe0f1c1f48643292e2fba1ffc6a1062610ea1e3cf4916810f060c380c3292e0fb4a6281cb039a00ac0f98138877f190c1b391251926525cbc58b5c870f5dac17686a1170660cc35584e50c862c1cb758c4686cf335c31a836718ee0eb4bb58cd886cf0d9c1c38cda875b335c1b38dd319b50d9e1b38cd915c6335c1d68c2d2a661af41df43ad87f20eb21b3ccd706ce0efe31f8cd4875b335c1cd81fb0c861f4c1d68bd4876b066c46e43ad96da11e46694387875a33541c38cd924ea1a2466b43ad8c7e335a1c3c3f729961bf46f8972329922f5447a8307019a0f5c1f5944128c20d9466289950d0a1d3a1c2c8f32dc10d9669f83291a820bdc6488a0f14220d945c082f30d120fd44ef96ef0fee209c45a8261010a4be4a3580e302de33a21b2c3651a8634fc19483ad1a810d961948d411a7e1a241b24329870a350c18283eb17da0bdc64883f7070e2e0437e83a32e260ca4c288d3a870f0fa45f682f71922449469f43059a7e0c146a0926b070d0d9617b927519210c1669f868905ee324418283651a7e0eb634482f719220fd44ef97010fee2fb400a823508f25f1469d863b1a790d9669f868905ee32445078a1117020bcc47482fd0fce1abc4ef87f7116a021494e913729c614ca182d2751a850bde1d683b505ee0c1458242f785ee0d921dacd4117020bdc171921711d6))) (q (ReplayFast.packedGroup 6 0x3b5c6d5808f016a58bc26684d71d8e3b3c5208a5a8027083470881611be60d7c02f805d00b2181c30281b1037a3b5c7158dab021e023c3b980130f261eecb1781451d8e15c41684293811e09fe0de8daa846306c4715420f842e395a106c1f106be017402c80650c0e1814301820d1ba2083c082811b022638ac6f9809302d61ddc75587e306fa08f4736420f86be019c032815f1b2e181c30286032ade547493085710b163b2c4db8471108e1fa411e820e841b019c032815f1b2e181430180f30a5a55bca8e92610ae2162c76589b708e2211c3f4820d041f39b41be8eab24da05ac6f9420d8c0e180c11e835f01a200943ca40b18162352a0c9c19330c907f6b33817102c64bc20c6d49b042d05062dc81090273023c0748df6825f0fdc13a974c821b043405880910022091445782de821b02c4086812f02722d2c00882fe82730434892812f982e1e145d2410d81620244097868f0272175c39e88df246a21e44728865018607c4a5c80110282049c0e38187021a291c1858bea8283175c2a098290ad504e6058812f0bae0a54654412f807a36543438c19012202c4300830b007a1504a5c8d2d096a1ab41fa82790ba21b245a9410d97420062058c6110b660d740588c9b17ee1a3c18583f5052502c65fb80b10b6604e46ab8b8904220502058c8af012302c4048812f193604341818b0e821b04bc1b3809119360c9c62783090b6604e46ab85d90d2212cc518839512ba4a5c47388e511be23ac427880710f220b419a9597021a083c26f84db093e03a46aa86c5308e10aa097c0b1051a0c9c2a0812f089217540c681fd046215a42d1820d00220e2c91e893a841b00f459b81f12d4a17e20fec3e1050600f42ea84490d2212cc2a086010e52219c4308865269e213cbc8887911ca513c3fc866d2e5e082c0578187056e4eeca8d83070dce0c7c3ea92670c6e07f431d870d18e107f6bda8d92831b04bc19380b1007a024466189c9051a27341c5412f812202c41938c85031a04bc30b8613007a34040c6873d11ca201ca608c3b06062bc20c6c5d706ed04be0588327025e2194472818d007a1cf4680418d8d1e0dda097c03d1a021a3c0978619110a239439e412f807a340434785410ade15a4300832f0e7a0e3c4724091816216cc097861503fa237c0488cdb007a3404951873c812307f446f8861109604bc30b8327041e185401c830b01620a3430884b3298e06342a085d50ff20ca42b484db01d212841068787266a573c05980912675083601e8a8483fb04bc30b8327041a185401c80b1051a184443c82d5096607f4518827f031a1764a6385c526b2239c0c4818b0a920e1213fc1fd14620c9c058812f05aa48d430b820d0c2a00e4185828d0c221804394833b068a1f542a4854b0b7a16d40c684b30616531c1e188e704fe0e16427877909b6137c3cb80e901650d1651884b310f216cc366835d0bb2531c2e388e70312062c42784db09be127c07483852b9d0cee0fe8a31064e02c409782d5096621e430b820d0c2a00e4185828d0c22180439485b30a8e0d743ea85d9298e15f42e388e7086206240c5884f0ef2136c26f879701d2573a0fec327016204bc16a84b310f2185c106861500720c2c14686010e5215042ea88a52e5e1f540c4818b067607f42be857708620d142b4886710ca213c47287f9298e03a4ae78a851c7d07f619d8327016204bc16a88792e5e062c0c4830b0c021ca42a087d5114a17542598617041a185401c828d03fa0d142b4849f10ce219442788e50ff2531c07495cf150a0e163cb882f0ef210c427b862b08e507f6193830b0c0207f219dc03d01610b5601e860119b6150430b86150b663404951873d11ca21942b4830b03fb1ca42a0871d0fa904be13c812e821b043408485c6831b16cc1ae412f8c2216cc0c6854106ce04bc46f8384825f06342a083670d2212cc5168a310a961524193830b0c22180439485b3246a22a41ae85d929061cf41e188e50316201c9b3833b02d604bc3d4877305aa1e3a0c6c3270616180439481fd031a1f520fec0b1064e18442d9889311be07f4a278385a98e0d720feccdb03fa0dde01e8d0083fb0c2c39f418d864e0c2c91a81fd031a0ef20fec6fb0c22180439485b309661a44454862903fa0d7422485d5289e25e45e58e03113212842bb885109b603a436184fb0f190d761c28d5683fb1a443948601096622a4353832710f20c2c2ec87410b8e0a5447388e50312062c9a78807289e186419d833514623544222816b025e18dc3d4823503fa1dca0c6c3b91ca902c6193838701622dec3c28c84816318441c380790a820c9c300872909661a4422485d52f0e08446d78b131c06224c44c85a310a2136c2928391031a02c429289cd06ee09d436188a8831b191c1bb40b1962622644348d8702520ca434884b30baa112442884db0a82084470184a112f202c44b8808f006a224c5e586012a2e01ac3df884906ba14c4362818d16f90e46661830b0e4221ba1c3c387072234041f28cdb105230ec9718af087232dec66d86110bae22e447387f11bfd0e1e19385b3070e2e2409c8d570bb222e447387f12e1d0e1e193838712a6255c1c58ba707ca0e440c380111bf50e46300972f12e2120c43e88651b0e0cbc1c7c71d13850e2e2ea84490d2212cc39e8c9f11ce23949a7884f10ca) (q (ReplayFast.packedGroup 6 0x13f4b598990809b010c02285f68097010c76780451da612740198e8301de181427b857503c237440eb85f6808b00cc74180591b2e05ec0b28e43008a38ac0258df300ee0762022c0331d0601648ce81dd0089012e0b28e4300663a0c02580930201012e08481651c8600dc0218ecf0026181c30298650f8e1dcc026820c808700cc741805900863b4c0258e43016a017c3ca9437005a59a40e6404b80663a0c07580431da605ec02c80131b2e181c300804b1be6044c04f96d70b1601dc9368eab06560d0c12e81ef0f9e395a025c04b1d9601340198e8301d6010c769817b00b2004c01b81ef0f8e20fc05981591c7a083c0168e2b2cd2023c6d5404b80863b4c2c78930808712a40198e8301c2390c02580f7008605240bc81d882930164a1b802125de03f40e240f7806e00d46f98dab02ea03f40104043894200cc741825f0096038472180eb095205ac7658433042a052401080f71ba2011c0214215802659b46e880472ccd05ae02680eb00261814301877b107e11c42ba8eda809700cc74180e11c86012c0b58e6d04ce07662108eaa82d70b2c080cdd103c6020e20f8ec480970934041807f01c2390c25480331d060164303860525de0554a1b8e2b004a04146f98721006e3aac5178e6d0942012c0688a191ba2024c3b940e1895200cc74180590026181c30281771a22017c080824d1c560594a089437004a04146f980370e423aac5178e6d0942012c0688dd101c2024c91b416580663a0c05ac1d903ae011676282cf1ba100ce02280331d5601640b2809f1be605ac76982c51e5209341348e2b016a395a0b5c04500660b420b2c04500663aac2548165020605ec1628e8d049a09a4736823d1cad00ce1368032808b01140b585f6841f181c3028159020a1dcc160416b808a390c1078eab1d9e12ac0bd80ed00b2004c303860504c2127c0b58e5704d200845a280fb1ba236ac02380352a2e02340b38773020a05620b5c26100b200e40b38f29013e38ac6f980b585360c9a022c20f1d56016410a8ed3095601140b5826104d239b472b823d283e07640eb80b51d8908f601c86030c0202cc0b38061108d0856168820f80b205e4847420d946e3b2a02cc20f1cda095402c40b585a6374202cc24f1be600dc05a8ec7041a05e41078e6d00960164769835f0026181c3028603047a1fac3f087e9106a085413582511d0600cc767849d2a2e1e246d580db01da038c7298e431ba23b2c0eb94d309e611ba019c4a9020600ca128c20d042a09ac1af86070c06083c736823d0fc2093c6f98037016a3b1c1bc8ec50096016476980132da63b3c2548d11083e390a10ac0591da612841af86070c06083c736823d0fc61f643008e57042a08341ba824f06b61fac43b87e91be600dc02580130f12194417a85a91d05093e106820f1cda0d7c30386030c02044c93695130656395c12794da816b08341078e6d016a37cc08982b7049e544c72b40b580b23b4c24c820d06f23b141078e6d06be004c30386030aca022c41d883d0fd21ecc11e825105a63a0c6e880f52d9a02d2194c49901150c9e30386010662085a16aced305a31c8475542b786be181c301820f1cda08f43f1883100b23b4c30286010553126414ac44f04cb158476b420f86fa0836755805902cb1c84769408b8c0a18042b2844e80cf527476b405980b2022c736837d00cd022e12a805980b2022c721835f0c0e180c0b28e6d047a1f843e3817b00266194b688ece80b3022c1af86070c060594736823d0fd620d402c86050ae2054c2c78edb1d9659f423a8ecf09e614046e894d310e60712045c35f0c0e180c0b28e6d047a1fac41a8605011615c40a9858f1db63b2cb3e84751d9e13cc28093991ba1022e1af86070c060594736823d0fc6012c02c8df3006e18142688e2b02121ddc04580932a4237420b2c1651c8617c476e41738b720d92032c06502e3159c76b416b84ca01120b3c58f1d96013400980b3092a59aa0b2c3831d8a0df40afc41d1d55039e07680eb1d9e3a0c13281f8816b539471540b38c0a180c2b8858f1d96125423840658c0a180473e829480b301640328e431b2e07c414f405980b2019e1308eaa80cb49b402c8eab06be181c30180650fc208f47368383083a3b12032c05914863aac0bd80130f8e1084741826903f26194767405982f6004c6cb86db06fa054c9368e6d05a20d2c0258ec71cae5b4401d824f03e23b3c75d8e428027181c30180650026390c0b4816f02c637cc7558e1100b20d7c1be926d1cda1f5c10640598026390c0b18e1102d237cc0b78eab02e23b4c0af8d9700ed004e009805900be38440b081b11be5017e0e880e680b3004c02f80670c0a38ac02c8eab02e605ac0b28ed31be63844a1b809f1db6075c2b8858f1ba23b2c02ec50103c1016671580591be60584708816d1da6004c6cb805d019a07c4154405d80260eba02cc01300be017402c815f0c0e18140de8ed71b56023c059820f1c22059c0878ed30ee61e4c05a84d7052b17bc767420fa86e044c71181d71d8a37449db82cf1d0502ce0de8dab011e004c02f806502be0d2c1068e570fb61e5c059828f211e3a0a106c6070c02083a009c05f00ca181c301835f00263b4c0b6816702e637cc7088eab0362044c1be837f1c5639b411e87e3266a0832107c32b0696083a106cd97037a) (ReplayFast.packedGroup 6 0x14c6f980331c22041c0238e431ba23b3c01d8ec7008a3b4c255801330ca1f1c41f87b52b5615c402d8ecb24aa4f4a02dc49100b9014e0238e431d9e004c0db8dab1dae064cb42404d9d9e00cc7088e2b021e014c6e880930099014e0238e43006638447158ecf01da00ec76380130cba199402d808f1b56014c3e08ed72c9e6194b0085710f8e20040308ecb27a63b6c27985b90bd24a1c08c40619d9e011c721801330ca1f1c41f86050c0612440a7846e80b700cc708810f0092181c302877700a71f240238e431d9e004cc32404780763b1c0228ed309563b3c0198e110092004c30386050306011c715810f00a636ac01a80e9011e1ddc3b9879300b637440798021049a1e1c24896572d663b2a02dc0331c22043c026405380a606f46f94053808a3b4c76b80471c56014c0198e1100263b6c2dc88c7187e1ef46e88823029e59ea029c18300763b1c2559662808f00ec76380331c22011c2b88edb0afe3b2c50a965927a61a740d997b6808f00cc708803b1d8e06c46f98107006e3b3c02486070c0a231c3db8777008e3b2c50a96590d3a06cc6d597b7011a31cc6e840478c0a180c2714045808a390c76780471be600cc7088053021e08c2029cecf008a390c0238df300b2014c0d882931c5501660198e110af23b6a029c0331c220124303860500821edc3bb803504fd0136071803b1d8e00cc70880490026181c3028777009a1edc27984f9027e3b2c2b893d2808f011c76d404d8c0e1814451404780663844083849d0af24d1c2b18ed6808b3b3c24e80331c2203b40228df31db615e4b048ed6808b3b3c076849d00763b1c0198e11002607bc3e3883f00863b2cb2c84cd0fa213cc9e985712c9e13140298e2a80871814301857b08e100ee0218ed30c02181401d82a8808700ec3028601093611340258ecf09a63b5a01dc49b0086390c41987b5006638440228ed300b637cc0bf803b01d603b407380591d063b3c7368e2b0566028c755403b80b637cc01d883d008a3b4c0198e110092004c035824d008e3a0c12e82571d56395c1a5927a808f00cc7088049002620f401d806b049a0114769805b1be605fc419883f03f23b3c0238dd101ea372c0264047808a3b4c02d8df302fe20dc3cb8833107e00ec02e8ecb008e03ec6ce8daa80bb181430184f908dd016e41e87b30066384400989e51dad01160218e43107a1ecc0198e11008a37cc08385652df501660728053836e36aa022c8330086390c0228e2b0086390c41887c9006638440db89b91b5501163da80331c2202ec76d4043906600ec02280531da615940218df280a7126c41b8797107a20cc01d80331c22012400986070c0a17bc767805301b603fc07980f900d63a0c6e88dab04aa097412b80b7011a39b47558e57051a1dcc13181071be5014e2f78ecf0306126c419883f007600cc7088047009b3b2cb478eda808f20f441d80331c22012400986030c02129c6e5824d00d603bc7418e8d00a609a47368eab00c2395a022c83d0f6600cc70880450f3637ca022c8330076010e0198e110092181c30281bd036236ac715808f021e1dca019c0130c0a180402c80331d8e01146f98113013e15c40218ecb00b63b4c24c8875008a37cc089805900863b2c02d8ed3006609947634043808601640228df3286e075c6e8809f0ae23b6c02f8e2b00663b1c302848f00ba037413f404580b2010c02f8e2b00663b1c01d86070c0a042402681d71ba2011c049877310660112026c0590086017c715810900663b1c0098603290e15c4026884109963b2c2c78ed30aca5424194404d808600cc7638831008b0ca40328ed28087010c02c80671c56077c7628edb009a37cc04f80830ae20114765404d8086019c71581dd1ba200cc763804d1da612647218013011620c43e497b080cf00cc763804d1da6126472180671be6159404595010141019e0198ec7009a3b4c24c804300b218143018601013e15c40338dd103c63b140418ecb085e210441882948107016404f8e431b2e49b40668a49067e057a033c059013e15c476d80331d8e013476984991c8600ec0098d970c0e1814300804701be49b419580cd00ba3b2c2ca859314920d0c19f8e571d5609640c6404d82f601640268e3d1c56390c04f8df302b20414016804300663b1c00980671d9626f425384f3099e37440f18ec5034e121ca864067802618040b880ac809b00cc76386030ae2163c76d8ecb091e10bc4178889008a38ac02685e50b723b5a026cecb09ee3b3c025c5ed1db901160198ec7091e180c217882f1112010c0ee81df1ba2056c76240439c860164a1b80431da657f40e4404380b250dc6f980331d8e004c24c8565011620c441e88710f6616ac050857125aa38aa019c0431d9e00cc74186030c02011442e825f093e1b1432840458f5e011402c804d290e012c71594371be600dc0198e8300863b3c077825f02ce019c769404d809638ac02c8045286e37cc0198e831c8601343d7981b08420cac1d78eaa809b01140218ecf00b21814421804d283e15c42c78edb2cfa3b2a026c0431d9e3b4c24e804b00b20114a1b804d0ae25594168404d9da637cc71595ff1dad012e02c8045277e57f416a404580663a0c02c804500be077c0254045808a3b6a025c0831c85011671580431d9e0114769849d00963b2c02681d71ba2))))) (q (q (q (ReplayFast.packedGroup 6 0x4346c54083abd245da03bc4f3090a04c2035c5d70bb20d9a033c1ad1cdd019633b8b3680c32f7401e8039167901760488cf680b70a640e34059834a5432029c35702b9013617482ef25e5012e65a83ac80930fbc001404787462ac2022c45d081d010e3958a7680831c246b4403b8e36299201bc13b19c100d60d68c6c80671a24700402d811222ba011c5d502550076372858680271774359400d97e60bc45e6400ba2f61c848db40098136084a001c00d0006001400491a7001640a2004c00920e2000ca6e9028801b00140048b248017158c8d44005801241c40019029020e058476f8013000a4344019800b2be207bc3e387c90f6a1eac46395df025a14fc18483972ad2200c12d8334801700148688033001241c40019029020e058401b804903de599c3e3849f0f6a468c4638571235646a42bf96bb234224c48cf4005a35617bc8d1800920e2000c8148161006e012400287a90f5e1ed43df8801118e577c2bf91a1094e07c4117824d001606cc7ab80e9093e4bca005c35f235246ac001800920e2427c0e685b9057204647dd83b929a613cc1f985e923321d44209400583e246a48d585ef2346060c0049071000640a4083816113ca07d48cf84ab00420934005909f003a46842488de909ee15fc00687dd000900760019029235646a42f791a30016427c0a085b9039a5964957958301862c849d78a96801746a48d585ef234606cc7ab958903a63eea001c00300160024838810f004600748d18003001241c42f791a7164a0102011c7b70f820024838810f000606f47ab808f2352063c2dc91aa803b46a40049071003a427c0878003235616e40de81391ead00760d88002801706c484f40038bf2000c2b891ab001241c42bf88b12341000e004907121a2058c01981ef0f924cd43e387b50bf205fcb2781432b56427c001800b036e46a42fd8f572c5e12b4262919f099a5d6452085530b621334b2c91a128ea1d24bac802f0f9600242d08717004653ec1af824d0472091c8884009801217ec01691a702f60074b68403381da00cc8d1402d801260a200ec01d001217ea00ec0090bf2002486880330ae23b842c791a1235200d414f804300124344770829f205205a4019801d03de033c01687cc806b163c8d0857102a600ec0bd800921a23b840b7816922e201dc814403381d6039406f803522723d5c7dd8535006500ee00e800921a246ac0f787c70f9a20042f285b9213e0774016c0d31f7500768d5801d008a00b42c7803b234214047dd81dd008500ee00e803b008a13cc8d5858f234214047dd94d310e60732022c0090bf2007400480452c3a0722022c009003a13cc8d5804503be07748cc8fbb09fa14048d191a1094a12242fc8f29039e0b4c07e9111047e0e72022c01d008700240e4403b801246ac8d185fd09ee28dc8d0403581ca037c7ab96f71f750076004801d0bf100b600485f8803b49b400e8175001246ac7708a37234213dc28091a31f76078c5ce88fb075201da00ecee12e5213cc8d5801d23464e647dd85012342164c01a401dae5200248d5852509ee46842c785fc801300742fa803b0ae200748d38177235200b484f81d103624f2c81481b3006e05b42b18f5700120d9c26c919f0952554a004c0730a6a093463980091f760374c1f402d8076061c0c891a9235616e400e91a7005a40a40218365235200748d38ee10ac2467c0f884a927ca00d2021d1ab003a469c01d91a9005a40a40c381910b7205dc77080730a6e49b418281f10ac200d4a1b919f086e0ea4113402d830e0644016403b803a469c8d584d1213e07c4ab79729023e40a48d485cd005b158c0b9401d83e246a48d5801d09a2427c2dc81772ade5ca408f90290b9a0c142b3965d233d00762f791a302ee46ac2b885ad0b1e468424884f7003a00fc00780ef008603e451791110d8a18b429893df08e500760f891710b1616447708045005a009400e803a808b46ac2f791a30ae2163c8d08ee1008645c42c591a902ee05540d983d7213e06447664043a35258dc7ab403ba35246ac0a8811b213e06442dc8db4806b5ca401a943680730a3417f403587ae49b2019d4bb1dc20a741568b4f2ded008e01183650bb635ea011c5d50bb2353a009c0231da600cc7088059002637cc7248ed68027004c011c04b0089004e7698023002636aa011c059008a00ec76380331c225ac40de81b71d96390c71584930152010a009c04500763b1c05780131cae0b44135817d2a260454b2d81ca802700ec76380450952004c12b82591d063aac0818284802701140198e1109421c8475580130f9a3b742f989b91c85004e011803b1d8e011425480331c22012400992f314de036c1428e82804700ec7638045006e37cc01c8e57006a36ac0238ed301fa12a4112802305a1011e07e84a902fe0894010404580763b1c0198e111d9e011476984ab008e390c076804d006e00d46f98dab02fe06dc71596632c9d013676780471c8603b401d8ec70066384400986051db601346f9810703de1f1c3e6883f0f6a21141b095ab1d9615c402d404d9d9e011c721804d1b5600ec76380451da612ac0198e1102fe3b5cb318b96809b3b3c0238e43009a00ec7638053036e37cc0198e11020e03b400998650f8e1f343da88452b5615c40308ecb00b74f4cb2c84f3099a265a029c04d1ba2) (q (ReplayFast.packedGroup 6 0x45c05380591ca214647e04055888e02ac33c86730b3e154c90e873100fe0cac066811700aa018c10c9441037639dc05380591ca222fc55e80771ee63e3c2ed8e4680ff01fc726808280ff393455e95e922ea134c8b9405f800a0db456580050aba06b42d1942a800b5c1c2a697b30fca4aa40d5867300fe00142fd80290ee213841d7841300be3934af49174800b016c9548673032206d404885f10009024669980912ff21dc203fd2a90d0219cc02d97070e6201fc0fa85ef0a16166203fd2a92f664e0402d854d035619e433985530fca5c1c03885ad0bda0d4c2e0853b25da003c03f95e908320b941648243151502462a9921d0a9a60142cc969f0be902061fd839b1c8101c62a698050b325a7c2fb405f957a149c728405baf665c1c90e819100be57f41bd92ee8077072444b81ca805b52fc014c751005a00ec47f803b0ea200440148ac100761d440088029005a1dbc45f83f3061a1c0c1cd8a692fd230044078827119e266c17c83710846109412f80eb0942081c6848d6f143d00ee01d8751002200a4016876f00b601c41cc860880e301c431f8c4880e30fcc216844a80b71bdc64b403b8ede1d44008802d2a1e1af438883f100b6326464b803b2a9e190c5e184790135016e04085710ea21dbc01680110d7a1c44a8783f1005201c402d842d1446287c40d40818ea21dbc01680112a1e0fc401481f10e221af40388081192e0bb4357803116b20d62040c05b14d210b469a407193e63134bce8c9880b72134625403b992e01c45ae403787ce088c80f803a805300b4014803680771a940618073017a0922014c0290b9600a41fa803b00b61a244ef97010fee005431f82352f8a2aca02dc76f0ea2004401d912517e900ee014805b0e5e22b41fa868913be5bc43fb8827116a0e4c00a955f28d608d40f68525007617da02dc05b0052172a02dc05b0ea200a43b7886b00621a241fa89df05da1abc41388b50f2101c6176921704e618fc1d988e680b700b401bc9250053016c014818703e2103453d95330ede005c0168751002202041b28c970a66501c34a8e6100e200dca1a8d3480e3151c380853304f20fd432c86970cae488c18585dd17ce332c0388b7e8103016c3b787510c11016e014818703e2103453d95330d4e1dbca878017005a1d440088081012200c42fb85251a9e0d94686805b1a6d0246a99840d286a054c64a8037308a32649d182ed12a102060c3863f0d1214cc19e405b896a11ac2ee83d32af900de76c8c952a0900a60f8840d14f654cc3b7801703d2079c3f98ed9029a072c0e3926d12be0d1c2ab8e37005200bc71c89d8805b00b4ba38080805b02040cc876f005a020400b803703d2079cb7b94432ec500de0f8802d006e016c04e8e4c80b750bc7264037805a00dca17805b006e024404ec3dd0362034a048c0b3006f016c01b8b4d036a2dd201bc09d00b600b401b9411290e017c08e871314ba0f6201bc05b075e027401685f10be61d4401b80912412033a048c0f301ae034436080a5212100de0e981b12a1e4bac0d0819d036606d419282bb006e49a4278901706ca0d9c1508091160500de2cc803719c62bd204ec1f100b502463898a7880b7016c0cc8081805a543c040405b80b600b40f48b4d2a1e1dbc90482b10175016e016950f00b6020615885ca80b700b40408b4d0ede005c0f396f70b0a1dbc00b96f701220204016950f0e26555433d83d90dc21bbc02d85f70f3a165a02dc7130e5e016a040c02d0102594c0cc93b2810302d43b7802d033202dc23696c1013a17dc018808107c202ea05bc1dd016e114a01bc03720d241b42ba906481bb066456540818102459c20f911c817f0b8c5c240b581220ebc5ba83e101220ebc5a6802d127e4bac0cc950f0ede0ac457e8b1f16662a7459682730d2e304c90b4091816a02443a88011005a20ac066876f28920f7433a8b750c3e02ec3218b06816f24fc9d940b387ba2dd2048c02d016602d441594490cea19ec1e582872af602441a582fd16be4472048c19d063225ac0e7979904d60a2ca1e80bf012102d60cc80b3a85e00b61f88409081602dc05a840b08121d84b8b89b1005a0f8405940db80220d9a05bc751002202da069c3192455033e17e8b5f1c1902ee5658b3327922a7205acc230812102c05a83f1016f1dbc3a8886b15262c2c51c8ac0816b0f240d28187081610243af87610ede1d4401680b312c614f4008822905ee0d9c4648c7f0c1102ce1d7876f1c9a15648b640ad970a2d9c1788b56815343ec390910281475c6445740a198c602840518011188d028e0508c6727c618fc63040a1815200f41b780a10146308423e80cb1865028605080a99ba63192050cf491866028456340a3814623e441688f10efa23cc44688f5111e2ed43558987131653dc632803d06de0e8c179929d0dfa10ac32787a51d75028e5da80a918ca2b1c6f283f1262a0dbc90b80a311bd02a63558987131600f41b7813d01460e8c37e82f3104a22cc46687230d8e10ac24e864f0f4a59c2051d1f707fa3792050c03d06de11f4610819912925e2c5da409b881a0fc404d898b130e1abc4ef82ed2de2209c1ac8261074e3aecaaf409b87e23b02048c22d1bf9013e18c80cd06aa495c10481a1009d023e13686d4811b5c1c045c4c30d3a4bdc29a84ed08aa575c92a40899afe) (ReplayFast.packedGroup 6 0x176aa1809100ba175406591c880bb024402e80bd19025aac5ee40cb812216cc22481570112032c60540bd817a0172065d6ab196502f6321818481230d9c058845b0122029e3218c92812311f40ed4047805a011c03cc3e50005011e016958f007a011c0488b2300f22d84bc58bc680f30244023802d2b1e2c8c1b296ab155d011e023802d273e06d44774047812201e4023802d0bf2168cbed80a7082a0ff48de876d0359011ebed803d014a00b4ac7804703b5029e052802d2b1e00f4bed80bd03b6190c05340bd805a563c55a4061805a018203cc091017a00f4016958f2fb6029459582df014a01e455082bf157102f60528b2b005a563c05e8643182d02f605e8af12fb600b495786a1097a2d540dd84ef0882483c44d880d0422190caab8cc0817b00f45504091805a607404880bd195e02946bb802d2b1e301c01e87851729024604880bd805a0f940cc8dfa812300b4c0e80b501221aac05e973d18050246016958f019e0fdc05286fd254a23c440c80cb007a60f4aa68090819f02d40658bc7007a5e2c5b040bd817a032e016981c817b00b465580bb807a0efa05ac02d2b1d029601693c4809f0bf4341800e805b013c016804f014a00a48928e290c86207caf540a5814a013c0088029193502ce0088029161d02960278011017901f617986ab11ea23e4447882d09fe4a7203dc3370d8d019e38385e3003d013e01e807b00ce49ac0278029014a2d9c0598b491706498c336867529fa01f405a40b38dfa013c03d8067014a5c8c479888d07fa1ae4935836f0746393ca7e80b301762e34bb08b8481772d9c99b8a9c8167168c40883fd0dfa1c9c5ab8d9f1b3214f409d8573300a2e32052c04f00f6019c1fb8a9d2e7a2d2406696cf16ee03343a7868524d60dbc30086fd0d7209e495288f50d320294048407b807a019c935804f03b5019e1f5803d016600a403387450e86013c0f880bb00f6032c1fb8de511ea49cc47983b90dfa190c56d80850f320dbc0c380c701be19c489a89a51685032e02780b301762d0403dc3f700f502ee5c58b488167013c05983e5015d02ce1f2803d009e2cec1fe807a815f00f45b34067807a0f94027806680f70e8c1768d1e80cf2a2454696ab1525013e05d83e5017602cc057807b051a00a493580cb019a2e0c4a496cf0cda19d4067804f0332498c4a483f1030e019ca2e88f125822bb458a97db13da2c7a027c71712c6191402740cf819e02ec0658949016618f40cc8b2c819f02ec065926307e225240c380cd2d9e49ac0598d8319e64b2447892c12fb635ccb978d46819702ec059807b01960fc41fd80dd244d032e059807b2f160a3437e8bb912e62d1c4b7839b2e461ae41b988f511e623e4040823724e6223441688150852037c2508db8817b5f6c0a340bb815e01ec0598c25016f0e6cbbe40b39b7602ca05ad26313ee105a059c3fd05e602bc03d8de50c8623e4050882d0d36108c1d1976b09c22ea2057c07b005255041fb8275015e379432188f5014210fc93540af87ee532c13a80292a820ee403d86fd15961ae495288f511e22064aa68bb909c23d24342866f025e1a6462097e118b501ee35c83fd00f6027613c80938dfa4a944788819077a0c449fe81112a9a23d493994d12c22233457287ed29960b8ca4891f31a32024c1d280df03de1f1c3e4879f0f7e1f64a52818f025e25540858693042e0a4203dc09d00f61bf4bc5972306e62f3447a8235015e207c659863d1cca0cf2057c6b904e61c9c645881f1e9232ccbfb8c8081570fdc410409d80f6027405586fd2f160dcc1f28c0f046a1c6431b867b25162ad2055c28d0dfa1f7c5c183df24c619b434286a101561804bb788f500fa33e435c82730d325f6c6bc407d8e3218dc322807c8157360c1b987192f7d027603d86fd0d6202743ef8b8324c61a1435083f1254a23d4bed86030c7a33cc6d68d72813b5dacbc5960280f701ec93583fd1bca0ad447a407b8c8601ec055868d0d561c9c04e80b31bca23d447888f90c7e1fc44478819105a4a7429280b513ba09d4bba822b015e12bc09189da816b1fc463e833d0e325e7c14b80af2a0902ce1fb8f4918f902761fe847d0dfa379447a863f111e0cf498e871906e632f4643407b815603341ef9263013a5b3c1f88de50c8623d4479888f111a01ecbed81472ec22ba498e8d6680f702ac93183f11bca23d43f883df072601ec521404785e6190c0238ad907ee347a055c0290156190cbc580a681575bac321978b1561029e5e480cb18190296270819b30190276203926281374c843ab409183b62e4a041c3fd259901fe56e82f1161501a6385806880ef00a43b8407187ce000a02fcb6900a9006625985d70a82006439e818711ce2394427886509ba40142b5405b8dde0c84090818080b3500c6ca4055af66015400287e52f42391202ac0550be617b490e855300b601c202ad7b300aa016401487712fb6104a02cd7a70fca104a02ac05f00aa2b3caa087e515c1015602f8055000a4aa40c88553015606c402c8acb07f620141cd81ad22f1018e0798c730405017e01495f480b3505c1d7826b036a08ea02ac055072601642cf85fb07fa5e0202cc5f70b46001490e859f0bf62bf4bc086b71c8101562fb85af0b5a5c1c39892a9243a06442cf85fb0ce619e402f87e5033e01bc02a81b92efe))) (q (ReplayFast.packedGroup 6 0x18c59193371aba5d841b2406386560ffc1b24009814e2c3c0ee800916465c1c57885db0a9a2c0404a85ad03224aa4bc297810bf6018c0d980bd0541001e003813480132c0458780a70bae02542d680eb2f0217ec8f191eb09fa3f8c00497c281d72c045878541014e175c2d18af11b825ed447288650ad21104bc091e31c4a13f4a698fe2812b2c3c05380950bae07740758b00812b17b458789371276029c2d785ad0ae22c8c0c897072552017c90e818710e62bc4bc297ad1572176c34a81a500de47ac7f191c9206e2b840fb85e7088604a44f18889012a1de2075c5ef0bda14940538b0f126e24ec2d18b350a821a24bf886ad21d2239c472888f10ca1b1c2b580eb0c9e19346df41dda8c22cc431f8b3480b3064c17d402d805a0162032c02d00c9075601681d483b700b49bd41d9805a4ce20ebc02d13e5074e016851c83a300b45f841cf805a506a0e6c02d18b9072e01688be838b00b448341c1805a22020dec02d12d906ee016895a837300b4bca41b7805a5d5a0dac02d0ab106c6016901c834f00b42d341a1805a1ffa0cfc02d2ea5067601694b2832700b49c6418f805a34720c6c02d12650616016892e830700b45034181805a25da0bfc02d12f505f60168a2882f300b46134177805a2c5a0bac02d191905ce0168d1682e300b457f416d805a2fa20b5c02d159905a60168ca282cf00b45e74165805a27120b0c02d1381057e0168b2082bb00b4656415b805a30520abc02d1aad05560168b0c82a300b4621414f805a2b7a0a6c02d165d05260168cc2828f00b46b54141805a31ba09fc02d1b1104f60168d28827700b46804139805a3652098c02d197d04be0168d80825700b46be4123805a363a090c02d1831047e0168ab6823b00b45fd411b805a301208cc02d1821045e0168cfc822b00b45774113805a33b2088c02d187104260168bde820f00b46414105805a2de2080c02d153d03fe0168ba281fb00b46ba40f9805a2ca207bc02d1a4503d60168d6281e700b462640ef805a3522076c02d1aa503a60168d4e81cf00b469b40e1805a2fd206fc02d170d03760168c9881af00b468640d3805a289a068c02d0df1032e17e8050818300b459940bd86463f8a01ec0cb001a034417880c1017a2ee401880cf007903465e680c1017a00340188aa5019f00a491e400d818202f403c8bb7019e18fc00640cf8c7e2ee2065c02d175e2fd45e1896512c22dba060c0c1059a2eba060c02d01962f3c0678bc5196a03045d9802d179e51dcbf08bbf2fca2f02067c02d01962f3c5d486fd0ea201545d985d727ba2f04a30833d019e2efca5c8b391bc64b5a067c5d70691032e01680cb1732157437e80551766175c9ee8bad28c237bc5db40cb805a2e642ae8bb1196a2ecc06080cb28ee2eaa065c02d173215742ed97e32fc22eb205ecbd1177a0bc45fb40bb8bf207e42fd405180a22c2c03fc029098101860368b0680a300a4007805105da00a49f18b2d162a01fc17582e700c22d7a03fc0292f4d0186016802927222bf4afa83f116662c7c2eb854100c21a3c593807f08122b74b488003016b0f9c55a407f805a00a459987252f2e2b2c1148a7f1569018601685411666175c37f86030e4a249c495894b0e7a2b7447388e508122284246888d11862b2c263827704f60c3ca1c846508ce402a028c02d0052003c3ff85a50ae200a400793e300fe02ec2a98b9f0442610c617848b00a2232c05a8b2d0c7a2c9ca368060816b00a49f1800f00620bcc2fc91d7036a06cc15e85b680ff00a400782ed00524f8c2d2807f163e02f401480b515f902f60148c2e80ff00a49f18b2d0c06169429f872500d22bf422e8acb00fe2daca5688cf156a2d7c18a8cf48177175c1768b1e816b15c48f380311e2a4c2459640b18052066c11040af815a01de0168076815b0efc5ab4049805a0122054c02d13260cf200bc02d002d029e0168b36814b05ec0f54093a4421d5a048c6b90125021e0bd8bba808714fc02140798d7a00a49764047805a011a02ec5a30101011e03b8038807b36dc555402d808e00b401e8091001e01749058b5e80bb01740168091001e00f403c866d2bde0b8c0564079805a021c03c8047005a4bb401e8cdf040210d41ea4087810e024601e82fc810f01740239457005a563c01e800f01224abc05282c709e20a9c04395bd094608cc1b580a92dea0a3ca7e40a5838217ea048c05d008e00b400794572b1e00f4a1080a501222fcc5c28d47028e325c31e9713142e3532048c091008e515c016958f007a50845a383a3014e0b8c1b740a78892029c2ea804e814f46448e495bd2b7e5b6a052c02d008e003c0488e2528ae563c01e8b4707465c248c8918b09ae3d4a048c03d0aa101e601e82fd00c32d7c007405d805a02ea023c02d0006017401685fb07ca00f403c805d016a011c052802d0382018471d84f1058e110404388bb001e333c05e845a80c3070402e80a5005a17d4a3a8e2503e207b41f28079016a01846d18ad0811307c42fd4079805a0a0202ec02d00f200f405a8047014a00b402e80890162116c06580a6811302d401680a5008e017429a85b3019e02240488bcd2f1602ba067c02d077d032e05286a10626076a05ec5b3011202445e68cb3015e322c01a920f26f23cfa048c3f72d562a645f38c0b169212d434982752999) (q (ReplayFast.packedGroup 6 0x1a5400c40458bc23cfa010c695130235b200ac46b24fa0552003c0c1000e190c07c4007834201dc0078059000e49cc06086af0d3e06dcbe286bd261e31ac11a83f101f6005416b814f04e21d9c9ca9350800f00a4005881d01821cbc094814f008a017c207805903425854007811f28e253e494280cd062e0f9c0478021045e040c2ff80070061017e0b8805f157e018c569808b08022c02045c05f026a018e02f8abf02e22bf4a7b88df23ee55e40948b0080bf017c0318b0107fa017c0318b0102e2376c57e40638812002a02fc17115fa1a244878ad300be2c04014800b00720fc405783012e022be423c8aa880bf2bf40b88dd715a5015e02b805500be018c0528ac107f62bcc6a286b70bc2018447881cd0efa06bc90b808a814b015c02a805f00c61d442eb80bd0ab6237c55f887923ee251c1fd874b0e124a945698aa90cbe4dd466440639bbe2b1457b87090d6e010420093d9152e06ec56b405f80ae015402f8ddf158a5ba458f405fa8c2015c02f806315820ccc478877d29ee2c2a031c70503b9017e02b8ac907f61c24b618b2c80af017c031946100ae0294584406380be16cc03180d10d6e17842ad81b5035e07d2068caf3014b29cc05e406380c22b4c0f58af280af018c02f80570bae079c56a40578d621c1431385b307720fdc02b833901a2022ca5c81b480c316cc2f0855b036a175c56a83f7118213a405288df01162aac9bb806081a316cc06885e10ab606d42eb8ad516120fdc27480a51baa022c0308aaa81a32b4c5798a6115f5017e02f81f30c16034457b9461163a1c14b618b1e81a3017c0f9860b15ae1adc0a58b1b0d1e034433488168297017c0f98ad709d22a5c35b83650dfa5aac19c8aaf00da06d2068c2791359017e38d87312e0e017c2a6806f255206ac1e781910ce603440fb814b03f207ec310821b043e0edc045824b0d2e1bf41f892cb1c624f620fdd269088e1baa0fcc02b005e13220fbc6790e3616842cd85ad26fe26bc31b41f5adfa1a5c04541f38fca1ae41fe86fd2d164f6454b81bb8d2a06bc573404b8dfa06ec23d804b029e37c408f404b8dfa168cb6194f711ce2394447888d0e4618fc0f9970708066024025841b075507ce2018ad515ae4f74c0441bb8dfa017c0dd81f307fa5b0a0f9cb0b15ba2c7c0f5c5d7139d06ee02f86fd02be03040dd814f0d725b8432194cb11ea03e40db847928c204043e1817083cf1bf403b800307c24a540d9400580ee000c0028e1f07ba1fd2002c00503ce07ec4da400580ee00148c841e780ee000c321824507b611e46444005a9ee23944468c4f2ec2175c62a800500910786b2c871b0b3212ac1a641cd8eb254ec94183ac815f02bcbb88245015f06cc0058029063a10349f180af07360efc5b941b3811606cc55041bf87e2002a045c1bf151e1a540458a9725861764548873d039a237c54d91f71971022e0df8a8f0d2a022c3f2805f03222a34544818707ee35c20dfc08b037e2a4490e8a9727ce2a6c3828a9303bb192c05e41cda8c2022a0dfc08b2e0e2a5c2ad85d71525022e54a808b039a2a5a045c1dd151e078454481bf151a079c26a847f0116061c663836e83cf078454481bf151a0fdc54a92bd11e21df4a7b8a9c83c32a5446a8a8d034a59cc4708a9315220fc435b85a51c9d077654a8a930e0e32d42ed97b5152e5f8c46f8a91246a59cc546847f07ee0ce40c397cc839b32d454941b380520efc54e4159881a002a039c06d0d4a030c03984bb29f24b7a09ac40f0015010e3008042808b002c0148044817b175c39d40a591b223c43309307242901fe36886cd258d00fe0148220804b09e420186b90ea9004e0e68364801700a4afa800b0ed2482c05e81f10bf217ec00980a516a1004e64a96b503ce0094b6b400b8016004c09a8b1e802704a40058029261e57d405e872f01822cb457e8b1515ba1aec25a85dd007e11ac55a807f10a6227428485030026189429284571596384c38a89b680ff177439b8b0a807f0c2c1a7400b805257d4018923d025200a4afa8031261e01fc0d981dd03ea07cca7c82fd1d1600fc155800b06c60e0430f871502b107760148002836700a4afa8b9a82b3033437094f91d1a4bec1c4413580521da43b586e5305502fe17680be825f18fc559412980520c7402882fd07c2000a083c40b262a03ae03b8058817b00a4b1d4095833200a41374083a42e0b8c9b4408180963202031c7051be9012e1b38063190a041c04080d9196a31ec04a810700c6321404080d9196a31ec0258c1b18ea2b440d4915d03361b9404185cf04820cf2041c0d900c6321495888f310da178c690889e8103041c04185d70101020e0838063190a1a2405e8c7528c2020c19e40bd820e018c64297f111be21e4998808198f65ecc568404b86ce0d7c0318c85020e3204025805518f6175c471404b81b2018c6428107010202540258c7a812b5f84568408180c6321463a86b70102018c642870906be041c1b38d2100aa4f7463d406395a232040318031019d018e03c86f6809f1cc48ae94772fc2066c36f86e50aaa079c043837b02b101260248c0706ca004400183e7009d01260248b9500c60f846fc800280c732bc13c8caf025e018c705930b11d653dc6bf406387ea32ba024c32b051a018c6fc8048809f37e40274063825e0e8c90b88e5111a) (ReplayFast.packedGroup 6 0xa006c00d005a01dc012801d001a000c1f383e117e6325c91e85a32fd21db46aa920b189500b60068b0a804b0bf405340218a8215142a196fe803312f40179405018614e494f821f1bce4fec48a401787c20912006c05d001a005c00e8019005a1ce446f91f7004a5f84bd9947700ea2d9400e8d1501b200846504025803a1ce446f91f7006600d402080251726346c6ac84e9266e32aa012c01d0e72237c6c68d15266e0092020c01d0e72237c019830300823634012c025191501061818025195500d600e8cb52562346a019c01d0e72237c8fb804100660c0c5b28025194100ce0198b650069010600e873911be4cdca3083fd2596009419e4035803a356436580d8806707c401a402d80320174006801703e200b4bf08033006b14d40e985fa8067007434a86530cb660b4a18873b0606237c64083f70ea900b600e8695003201740068017005a5ecca3b807501b250c401984791902349c5ee402d803a1a5400c803503a600b201ac01d305a33ac2ad8cca805b007434b86530cb6006402e800d002e0ff4016840700821bb405e88ed006901060018b9319560f9cb558c02805b007400c800300ba003400b835f03e246ec86c85d7172606bc06183e719563d7460180e511aa050c6ac815320ed006602e800d003201041f8801103e200b46bf947701f617e409985fa805b003402e80190b6600b200cc011003a07c4bf080490bf2168c2fd85250a6a006467f4041801a017400b8041005b01740f8800d002e00740088049009e13342eb8d2b005a01a40c3898c805b007402485d7005a47aa034c1f10ae2054c7108762809f007467f8c9f1b82061c01685f90bf6054c0cb40419a560074a3b807519fe33042ed86952f6a1b4c4d488de802f07c400b87312fc2066cbd9947722ba013c36f853d0dca0fc402080110bf22ff42fd4041803a01a42ed8c37199610040208c8113622dda034c01d0e76237c8fb80691a2a1b8c6284069803a1c1c95892bd0caa310418681ac802f005c03480730fea00742eb855b196a100405e8c8b1942237ca3086dc80e700742eb8c25139e31c2034c01d002e175c0348c710ab632d405e8c4118a2237ca3091f707fa4b2463440698332007400b83f900d201cc38481dc80e700441224069803a5c5c9dd83071c3e1c24a584017803a35fc62d84011956005c5c981af305a0d246754017803a1c241fd8c52801b017400e80290252482c058800d0bae3772006c0b1005248f42d193e3002e482c00e800d00e6023c3e28cab191601a419e408f988231a40348c5a80e7007462884771941003600e8029001648f42d183f1002e482cbd9873b11ca237c4469235287218746128c411296170cb4880210d2e02840068c3700da02b202ec01d00ba01cc005802902520fc456e805100065a4405a82fc80e7017400e8b3500ae1cec58a88df0e0e614a02ec01d0bae176c58f8aed2e0e2c5402e812925d659cc4d88b3507e2602c0d987072d15017656e801d0bae2c7c2ed8aed2e0e2c5403b800300ba2ad41f381b3242e237c91a80cb166a18c4b0893fd0cd6602a02ec9271256007446a801b037e2cd2016ce0f2eda34aa00ec077003a00b402e933701810176098810302720fdc02e86fd011e00b404e812b00b20f9c076813704465c840398116820700b490580c0811f023c91e80c081ff236c02c408f82b600b400e85a30182482c99b81390eda04c2016c08f028200b402e839b23260ebc1ee91aa811f04a40eb405d813a04ac02e813d0bc204e4060800b081610340eb405d803a041c09c80c100ee023c0a081f128c217e40e0805c811f027409581070272030400e80ed0a8251840918705266e04c4047815300ee016496488f1120652e40ad81e10c7a503c09f409d81825ecc00ec09d003a052c095401d81fe00740a385df020503fe00e80ff0207041c09c40ff813a061c081813107ee051c0b8812b2a6a4ff407f801d28ba23c4960957d096652e408b4171813a052e0cd80c0820703040cc809c803b02740c38147027a040c09c85e3003a26ec095401d803a069404e41038252007609e809d030e051c09880c1029604ac2ee84b52afa21f44418781261623dc0b88139003a58540ad401d82060504206814712be0074a87812282e31c1c35b83f70eb5052e0cd809d8206050404e813900161034060409d8296051c04e85df02565f84060409d829611fc0a583fd028e1c1c0818141025605c4060840702621d4c47892c1013a045c5b180ec813b1ae4a5c809c82e30ff403b91bc829704f40b881310d6e051c2f1870707fa1d6c47888192c2a056c0a58193213603041f3806f2e7604ac08b93ad01d9064e35b809d813a03fa0b8c0c10206050420397410506074407f414b846a03040a385e30e0e040c0a0877f01fe052c6e781308297051c2f187070efe03fc35b81470bc61c1c3ad88f1103258540ad88f5018211e41f3813f25365cec08b4107802e0302081c1030182052c08381388297051c0a5812b0bbe040c07581af022e1014076414b8e4e040c1dc80c1028e1c3c0d691410e3e045c1f096730d721d4c07f82fd032604f447a82731d3e1fba081c35f03ad02a605480e881f7066c0f440d18242038408d887f021102fec0781c6814f02fc00740a587ea0ff40a4408f87fa04e2045c007014d018e0d981008033)))) (q (q (ReplayFast.packedGroup 6 0x1cb40830302125e2c082403b80760424006802b0222001c99b9125010100ee006801d803a0f9c004402b8ea20d7c0de801701d5009e01f800c8043008401397b3000d009e015804d00de009c01d96b50f06001a01dc06f004e00ac02685f7000e066c02881e4805700ac003804d00de009c2fb803b00820146af980d48077001c8ae86e50e6200ac2fb86df010e01bc026819b0b9e1a0437781e30706082402a821d00760abc05f402b805605ecb68402b800e01340d485f9004e5ad4020800703be173c34085cd0dde560c0d4802b1c5e00a4013805107060824029926d06a20c6c02ac0090019014e0e381c9055e0312028c411013e01bc01389b1034a1aa4151404dafc2001a023c479036100fe01780318062033c003402f800e01e4017812902b200fc31f80a8807f00fc31f82051892286c5b7403f8d1203c42eb8a7511ce49cc6e6402f800e01e40ac863f0cfd00b606181c6804b02c4003402183e2001a00cc0db0005005e1f0801c802b1aacb6e842700f6108a004c077077d001e0068007001204a45878011000600240948017000f005401283fd000e00643838aac800f001c34494f72d86239c4758707111e20b448d891928d6268caaf849f0385006635580070d121922004c007002a002455294f711be47dc03b80192e46553c0df8ae08033005400486fd005a2b8200ac00d00ee002400a803900c6190c23c8ad8802b0f7400e40098012006401080630772001c059806100be52e403589ce801300bc00c8009000e01241fb8015009a2c42017c02900330084031800307ce0064016c007001a002c1f893e329ee014447582e1105a108c1d1812e804b015c0034019803200346eb80068033001c0048b23008e000c010806307ce001c55c830b0e76183c46f4009800e002400694f711be48d4b0a4009801a00240108063007e014c003805500de0094016802f155600642ed8aa680ab001c6f080070d120ee455c95e7254e1b3c38393d1117a2ab201fc0072fe2237c91a88e724e61a2493a93a51b9a061c01f893680a70084031804b87ce0072004c3b9081e002c003804b0802002458c92390a7e2c3a023c5d7161d002602583f3000e30044138401008e2ae491681ed001202cc2fc404b808e001c551804b159e235402b8ac280970ee409a40478042018c02580470772001caf48acf00ae2b0c026c7072d860032025c02900e1011e00384010042018c1f380b300050086003800d11d202cc01c4015800e015c059400781161bf4b91800d01160ff4010814f11ea223c939804d002a022c37e8727000e012c08081b904e61a3465280470d8e017c27e852709ea045403f970702be016c0c3805c809700840a788f9105a23cc446801501161bf40db807705da190c00780f90452047c1d191ff0852168ca3081ed115e298c2fe4047802a51840db4021808e0084478808b07ee005404583b90096057c960815501161bf4b978541022a016c02f853500ee17d2023c021009a011c00a808b0dfa2da46f6811e80430034029815511e2022c37e818d030a015404b83bb04fa0082029c155030e23cc47880150ae2022c37e804706be06340c286630132019408a8053019a2da418b815f2eaa062425a84b70b7e16ec188805f0eee1edc0a2850521023c345244065802a12c4259805f2432057a02ac155030e23d4026801501161c9c96e80f900aa180c0a6806500d2057c0d39461038901a60c8801480cb061c00a81150d3a54b408a86070c0a022c0c6818502be062c0c487730f260194189810080cb0a3406180b900ee36f202ac8f501161c9c02692dd01f2061c4798895304e1a2c080811500da014e0aa801501161bf408f830b138654b40af404d8d72022a00ac08b0d72014c0bb808b0dfa011c1af818d030a015402f81db256223d4479927310aa223c436888d002a05340aa853f285a49f4bb0800d021e1184231931b139642d43dd8235009a0ec4064852b24220b6200ac08b02ee015402f92b111e621b40ed801480ab0154335805280ab055402a811501161bf4003815f00ca4ae202ec07701fd0156039808d02ee05542d2853f0c221334029808b0dfa011c1af8727000e057c03291cb1cd223cc230886510da22342c19761021e272c24a87b71d1e1eac418814d101611a4226856d065a04b2029c053029e022c37e8a5e80a706dc045800700a60194b3981da80a7011c399805511e622340bb805d07ba04dc029806900c608a4039c0f90c860032034c04701161c6418f86fd0efe08d41c683932ec2055202ec08b00aa23c49608177023e5e2c03189b1115e057c4f6811480ab022c37e8055029e1d4c04581772562017c003967300c9015604586fd2f91011e006815502d6015407c808b0e120fec95388f10e4e011c08f89e7061223cc30081cb138614fc0af87e502ed011e0e58007082e20ac023810080ab05ac0458055016e040202ac00d011605ac38483fb254e23cc40381cb0452047c18483950d56015434f84e505c25c54105833480ab0f840e5403d9c9a015404a83a30079015602a81d52eee067c539873a80ab017402a8497033e1d7472681f10162066cbbb90cd0bc60fc425f800c80bb5f84726405b8bc22022027c125021101060f880fa806b4a8c0ec403387ea5bc2017c05b034500b60148b9e804b00a4c21401d80ee) (q (ReplayFast.packedGroup 5 0x17ec2d185250b024bc400f849502c64bf2002c0dd06165324382801c8007000400280d700065f841b240038016000400480dd000a035c1d0815707ee000a00ed46101d1000ea5c801909661a2c1d0815700120374395801d1156000c07488f528c25f64073401d801209e406e40038d564b74001400b8002002406e800501ae0e840ab83f70d56037c179868d04ea584423e94d11166108c213921f0d8d0016000800501be007400480dd04ea1a342d984b52a96009c0ab40058002190c001c47901dd0006010800129ee237c8fb8003005a01141b24003800a0004356800b0022000c1f380af2d421494044400b8042002c024800500120004344894b193500166e9800b00420124086802d1a962fdc0028001096a53dc46f887911ce223c3f884f30056176400c869d005e061c344894b28d6326c29280a3080e0a246e28b88805f1a2401793370586326a017cd391a1e55f2015ca3100564c6469c93370fce326a016c0210016374c02494f711be21e4473888f000200442eb8a47030e00e405786890bae15040f885f90b460da4093802d11ae0062002c00b1ba60012015ca7514590016bbb83af0009007601083648003000403b803b00050026b8c80088003374c0f8800b05da0004647807700060efc00785f90c860a94a388cb708a259745ad400185da1abc344827913be0fd401987f7104e22d413082dd05b6109c36380e302de127c0f796670f8e00043ba400b803a002c0ac83f1007a5bc2014c4b51c35009699b80a4803700c4012802927c600bc37b4019803200ac01f813a8033001c00d8081007e00ac00c8c3b0606036c122401980560fe400c801b010200fc01583dd07c22f845bd83950105006e003803f005627ac4f783f5006a036400d8be100822dec4a1808319764ebc5758532808300ac1f38018806b0fd401f802b008233eca308ccd004233bc1b380db230a00d400189432d220f9c5f04041807e00acaa08c3b0c4e0ed467786ff0c060fd41b380db006a15045a980032ffe501c5f083e7104e233c5bd92f915ca042c9d7403f804204a40138080805700341fe8367007e001c0158021008100ee1f083be805700ac01d85df0bc2175c06c93f314ae4cdc61a94611855010601d802b2dd25b0c6188707266e036201fc4bf005500ee003803f01b200ec1b3815303c20084040802b03d600ac04089cf24ea5cf40278ce7281e2dc201fc021010200ac1b388d5196a2f6493a8ce708f22dc201dc02b010200843d086fd06ce1ae452a402b807e00ec06c87070042044c2ef802b0102497447888192c2a012c084403f820a00ac04083f704ea0242015c02b0222) (ReplayFast.packedGroup 4 0xc0c0018001004a5aac0ae40258002009c012818f00520c2c1e240298002009c00f8015060600940c786ab05da05940b0816902ea006c25a88f511e649cc42a886d001200a429583fd0e0e024c04d839f03f900a635580670cce140c32d833d08c242d41fe973e804b009c0018015003e0c0c176800b00025aac0ba80251a8a23e441683a30845009e0018015003e0c0c00094b900321a2c259893d004e05a413c954a804f518431f83cd0679007e00f80150006000400b96ab02f1007e35582ed09c9007601080fc802b01dc00a401b82ba472c0b4401580020162005c129003500262948028800b05b40c1817507ee0c2c00a40038006000400280e101ae00240738021033a1c0400e80dd0252002c0ab401d80420c2c01386d702ad002e00480e700420d9435691cb02fa034c00e800a8013002406e812902ae007499b80df2e2203ca00ec12902ae028c181801901e6369c46b40098d5a0c2c004815705da07fc3fd83410c3603ca004c30b00420d942f083c4800b000400180e10742055c00480e728c203a400e80df002e001200ed711015603cc99b80dc801300841b280010742055c355817d01a6472c004800b81be0ff403e400980020e840ab802106ca06740f8817d01a652e400c80770d56472c2ef868b11e621b438385f921d6))) (q (ReplayFast.packedGroup 3 0x5cbc0c38479004603d2009c01300421aac0c781730eb22cfc479801900da430c07b8195008600dc0a8401b8d5605a4010853f02ba006c2ef893d11e2006496090c32972061c9748174801f007c00a800300020084007816702ba0ff4009802502e9004e25a85e10a82351459f88f100324b0462b90c2801f0004001801f004200541fb81f1001e046c2a0801302da178425a8d45167e23d4478801924e64b0406185c9030e02fc06380848027518431f8118801f009c1fb8001004200540058077001e004cb8d8e19039d003e00a923d0b5e0bb400783e703e2088c05d4027802a0004012d461008d007e0108015003e) (q (ReplayFast.packedGroup 2 0x1600a8017003e1aac176801500160004007801302fe06040b3811d00420fdc383811b254e177c47a88f311f2034442a888f10da20b4a5c8005096a002421384230a0e07f4129920c8027003c00a80030002006c00984790c860072009c1f107ee004ca5c8019127a37941f388f511e623c442788652582) (ReplayFast.packedGroup 0 0x68007002a000c002801100e2002c0028001002a048400b91250291)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37692 : (runProg 6 (evenMask 217) (s37692,get4 s37692 0) p37692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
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
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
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
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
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
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h23 h30 h32 h52 h58 h60 h64 h78 h87 h96 h106 h110 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37692 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3560,(R Z7108 u30 30),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z4536,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1566,Z5392,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6154 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z170 68),Z3739,(R (R Z7287 u110 110) u111 111),(R u68 Z170 68)⟩,⟨(R u117 Z1056 117),(R Z4720 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1808,(R Z5528 u120 120),Z1808,Z1808⟩,⟨(R u117 Z2751 117),Z6451,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z3958 u120 120),(R Z7542 u110 110),(R u68 Z378 68)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R Z5011 u15 15),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨Z1995,Z5707,Z1995,Z1995⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z6662 u111 111),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u68 Z589 68),Z4314,(R Z7708 u110 110),(R u68 Z589 68)⟩,⟨Z1381,(R Z5149 u106 106),Z1381,Z1381⟩,⟨Z2210,Z5837,Z2210,Z2210⟩,⟨Z3337,Z6906,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3596,(R Z7125 u111 111),(R u65 Z26 65)⟩,⟨Z899,(R (R Z4574 u106 106) u120 120),Z899,Z899⟩,⟨(R u32 Z1623 32),Z5425,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2609 u116 116),Z6234,(R Z2609 u116 116),(R Z2609 u116 116)⟩⟩,⟨⟨(R u65 Z208 65),Z3789,(R Z7387 u64 64),(R u65 Z208 65)⟩,⟨Z1108,(R Z4920 u15 15),Z1108,Z1108⟩,⟨(R u52 (R u4 Z1838 4) 52),(R Z5555 u120 120),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u117 Z2787 117),(R Z6482 u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4091 u15 15),Z7635,(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R Z5034 u15 15),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2028 u111 111),(R Z5739 u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u60 (R u52 Z3072 52) 60),Z6733,(R u60 (R u52 Z3072 52) 60),(R u60 (R u52 Z3072 52) 60)⟩⟩,⟨⟨(R u78 Z633 78),Z4380,(R (R Z7753 u30 30) u64 64),(R u78 Z633 78)⟩,⟨(R u32 Z1406 32),Z5185,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2241 u111 111),Z5966,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3384,(R Z6968 u111 111),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3644,Z7190,(R u68 (R u65 Z64 65) 68)⟩,⟨Z958,Z4628,Z958,Z958⟩,⟨Z1712,(R Z5460 u120 120),Z1712,Z1712⟩,⟨(R u60 (R u52 Z2674 52) 60),Z6306,(R u60 (R u52 Z2674 52) 60),(R u60 (R u52 Z2674 52) 60)⟩⟩,⟨⟨(R u78 Z268 78),Z3835,Z7438,(R u78 Z268 78)⟩,⟨Z1128,(R (R Z4956 u15 15) u106 106),Z1128,Z1128⟩,⟨(R u117 Z1909 117),(R Z5583 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2846 117),(R Z6529 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z517,Z4128,(R Z7657 u111 111),Z517⟩,⟨Z1320,(R Z5078 u106 106),Z1320,Z1320⟩,⟨(R u57 Z2089 57),(R Z5766 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3184 u30 30) u58 58) u64 64),Z6818,(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z692 78),Z4413,(R Z7800 u111 111),(R u78 Z692 78)⟩,⟨(R Z1471 u30 30),Z5329,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2316,Z6030,Z2316,Z2316⟩,⟨Z3443,(R Z7006 u111 111),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3707,(R Z7234 u110 110),(R u4 Z153 4)⟩,⟨(R u52 (R u4 Z990 4) 52),Z4687,(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨Z1765,Z5494,Z1765,Z1765⟩,⟨(R u53 Z2729 53),Z6377,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3874,Z7468,(R u4 Z340 4)⟩,⟨Z1182,(R Z4978 u15 15),Z1182,Z1182⟩,⟨Z1954,(R Z5676 u120 120),Z1954,Z1954⟩,⟨(R u121 Z2934 121),(R (R Z6568 u30 30) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4273 u106 106),(R (R Z7682 u110 110) u111 111),(R u4 Z548 4)⟩,⟨Z1346,Z5107,Z1346,Z1346⟩,⟨Z2147,(R Z5803 u120 120),Z2147,Z2147⟩,⟨Z3246,(R Z6859 u110 110),Z3246,Z3246⟩⟩,⟨⟨Z745,Z4496,(R (R Z7837 u110 110) u111 111),Z745⟩,⟨(R u78 Z1534 78),Z5362,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2415,(R Z6090 u111 111),Z2415,Z2415⟩,⟨Z3498,(R (R Z7031 u110 110) u111 111),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3568,Z7112,(R u1 Z11 1)⟩,⟨Z859,Z4548,Z859,Z859⟩,⟨Z1592,Z5403,Z1592,Z1592⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6174,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3753,Z7299,(R u68 Z174 68)⟩,⟨(R u117 Z1069 117),(R Z4905 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1816,Z5537,Z1816,Z1816⟩,⟨(R u53 Z2755 53),Z6458,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4060 u15 15),(R Z7577 u64 64),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R (R Z5016 u15 15) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2003,(R Z5712 u106 106),Z2003,Z2003⟩,⟨(R u57 Z3012 57),(R Z6686 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z618,Z4346,(R Z7720 u111 111),Z618⟩,⟨Z1389,(R Z5156 u106 106),Z1389,Z1389⟩,⟨Z2217,(R Z5858 u120 120),Z2217,Z2217⟩,⟨Z3352,(R Z6916 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R (R Z7136 u30 30) u64 64),(R u65 Z30 65)⟩,⟨Z908,(R Z4583 u106 106),Z908,Z908⟩,⟨(R (R u32 Z1631 32) u64 64),Z5430,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u52 Z2618 52),Z6246,(R u52 Z2618 52),(R u52 Z2618 52)⟩⟩,⟨⟨(R u65 Z218 65),Z3801,(R Z7422 u64 64),(R u65 Z218 65)⟩,⟨Z1116,(R Z4941 u15 15),Z1116,Z1116⟩,⟨(R u68 Z1857 68),Z5561,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2807 53),(R Z6492 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z450,(R (R Z4106 u15 15) u120 120),(R Z7640 u111 111),Z450⟩,⟨Z1282,(R Z5045 u15 15),Z1282,Z1282⟩,⟨Z2036,(R Z5748 u120 120),Z2036,Z2036⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6742,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z638,Z4390,(R (R (R Z7765 u30 30) u64 64) u110 110),Z638⟩,⟨Z1422,Z5313,Z1422,Z1422⟩,⟨(R u60 Z2258 60),Z5982,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3412,Z6976,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3651,Z7203,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z968 u87 87),(R Z4634 u120 120),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1729,(R Z5468 u106 106),Z1729,Z1729⟩,⟨(R u60 (R u52 Z2680 52) 60),Z6322,(R u60 (R u52 Z2680 52) 60),(R u60 (R u52 Z2680 52) 60)⟩⟩,⟨⟨(R u23 Z291 23),Z3841,(R Z7444 u30 30),(R u23 Z291 23)⟩,⟨(R u23 Z1134 23),(R Z4961 u15 15),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨(R u117 Z1917 117),Z5658,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2919 57),(R Z6538 u30 30),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z526,Z4168,(R Z7663 u110 110),Z526⟩,⟨Z1327,(R Z5084 u120 120),Z1327,Z1327⟩,⟨(R u57 Z2100 57),(R Z5777 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3206,Z6824,Z3206,Z3206⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4417,(R (R Z7814 u64 64) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1476,Z5334,Z1476,Z1476⟩,⟨Z2321,Z6046,Z2321,Z2321⟩,⟨Z3470,(R Z7013 u111 111),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3713,Z7243,(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),(R Z4693 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1779,(R Z5499 u120 120),Z1779,Z1779⟩,⟨(R u53 Z2735 53),Z6402,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3878,(R (R Z7485 u64 64) u110 110),(R u4 Z347 4)⟩,⟨(R u23 Z1189 23),(R Z4996 u15 15),(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨(R Z1972 u110 110),Z5682,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2939 121),Z6602,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4284,(R Z7689 u30 30),(R u4 Z557 4)⟩,⟨Z1358,Z5114,Z1358,Z1358⟩,⟨(R Z2157 u58 58),Z5809,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z3260 u111 111),(R Z6873 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z755 u111 111),Z4508,(R (R Z7847 u64 64) u111 111),(R Z755 u111 111)⟩,⟨Z1544,Z5371,Z1544,Z1544⟩,⟨(R (R Z2425 u15 15) u48 48),Z6106,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3505,Z7039,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3575,(R Z7117 u64 64),(R u1 Z17 1)⟩,⟨Z882,(R Z4559 u106 106),Z882,Z882⟩,⟨(R (R Z1601 u87 87) u96 96),Z5410,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2560,(R Z6193 u30 30),Z2560,Z2560⟩⟩,⟨⟨(R u1 Z181 1),Z3763,Z7334,(R u1 Z181 1)⟩,⟨(R Z1097 u30 30),(R Z4910 u15 15),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u4 Z1825 4),(R Z5543 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2759 53),Z6466,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4080 u15 15),(R (R Z7596 u30 30) u64 64),(R u1 Z404 1)⟩,⟨(R u57 Z1253 57),(R Z5021 u15 15),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2010,Z5719,Z2010,Z2010⟩,⟨(R u121 Z3036 121),(R (R Z6698 u64 64) u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4351,(R (R Z7729 u64 64) u110 110),(R (R Z622 u14 14) u15 15)⟩,⟨Z1393,Z5166,Z1393,Z1393⟩,⟨Z2225,(R Z5865 u120 120),Z2225,Z2225⟩,⟨Z3359,Z6939,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3621,(R Z7155 u111 111),(R u65 Z34 65)⟩,⟨Z915,(R Z4587 u106 106),Z915,Z915⟩,⟨Z1680,Z5446,Z1680,Z1680⟩,⟨Z2658,Z6266,Z2658,Z2658⟩⟩,⟨⟨Z244,Z3823,Z7426,Z244⟩,⟨Z1120,(R Z4946 u15 15),Z1120,Z1120⟩,⟨(R u53 Z1874 53),Z5572,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2817 53),Z6501,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z464,(R Z4114 u15 15),(R Z7645 u30 30),Z464⟩,⟨Z1302,(R Z5050 u15 15),Z1302,Z1302⟩,⟨(R Z2055 u48 48),(R Z5755 u106 106),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6750,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4401,(R Z7781 u64 64),(R u78 Z679 78)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5318,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2292 u106 106) u124 124),Z5998,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3418,Z6985,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3677,Z7215,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),Z4648,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1738,(R Z5477 u120 120),Z1738,Z1738⟩,⟨(R u52 Z2689 52),(R Z6338 u111 111),(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R Z328 u87 87),Z3860,(R (R Z7452 u30 30) u64 64),(R Z328 u87 87)⟩,⟨(R u23 Z1143 23),(R Z4967 u15 15),(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨Z1928,(R Z5664 u106 106),Z1928,Z1928⟩,⟨(R u57 Z2926 57),(R Z6546 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z535,Z4182,(R Z7670 u111 111),Z535⟩,⟨Z1331,Z5094,Z1331,Z1331⟩,⟨(R u121 Z2125 121),(R Z5782 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3211,Z6833,Z3211,Z3211⟩⟩,⟨⟨Z732,(R Z4474 u106 106),(R Z7820 u111 111),Z732⟩,⟨Z1495,Z5339,Z1495,Z1495⟩,⟨(R Z2346 u110 110),(R Z6061 u30 30),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3475,(R Z7018 u110 110),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3726,(R (R Z7256 u30 30) u64 64),(R u68 Z162 68)⟩,⟨Z1023,Z4702,Z1023,Z1023⟩,⟨Z1789,(R Z5505 u120 120),Z1789,Z1789⟩,⟨(R u117 Z2739 117),Z6418,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3882,(R Z7502 u30 30),(R u68 Z361 68)⟩,⟨(R u32 Z1193 32),(R Z5001 u15 15),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z1976 u110 110),Z5693,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2945 121),(R Z6618 u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4298 u120 120),(R (R Z7696 u30 30) u64 64),(R u4 Z564 4)⟩,⟨Z1367,Z5130,Z1367,Z1367⟩,⟨Z2189,Z5823,Z2189,Z2189⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z6889,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),Z4512,(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1553,(R Z5377 u106 106),Z1553,Z1553⟩,⟨(R u112 Z2499 112),Z6122,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3531,Z7047,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,Z7121,(R u65 Z22 65)⟩,⟨Z892,(R Z4569 u106 106),Z892,Z892⟩,⟨(R Z1605 u87 87),Z5417,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R Z2585 u58 58),Z6210,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u1 Z193 1),Z3782,(R Z7339 u110 110),(R u1 Z193 1)⟩,⟨(R Z1101 u30 30),(R Z4915 u15 15),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u4 Z1833 4),(R Z5549 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2763 53),Z6474,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4085 u15 15),(R Z7615 u111 111),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),(R Z5028 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2024 u111 111),Z5727,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z3040 121),Z6724,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4356 u120 120),(R (R Z7740 u30 30) u64 64),(R u78 Z628 78)⟩,⟨(R u60 Z1398 60),(R Z5179 u120 120),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R Z2237 u111 111),Z5923,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3376,Z6953,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3637,(R (R Z7171 u64 64) u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨Z926,(R Z4606 u120 120),Z926,Z926⟩,⟨(R u65 Z1698 65),Z5452,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2663 u116 116),Z6294,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z253 u14 14),Z3829,(R Z7431 u111 111),(R Z253 u14 14)⟩,⟨Z1124,(R Z4951 u15 15),Z1124,Z1124⟩,⟨(R u117 Z1900 117),(R Z5577 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 (R u23 Z2821 23) 53),Z6510,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4118 u15 15),(R (R Z7651 u30 30) u64 64),(R Z490 u106 106)⟩,⟨(R Z1312 u58 58),Z5073,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u112 Z2071 112),(R Z5760 u106 106),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R (R Z3180 u30 30) u58 58) u64 64),Z6785,(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4405 u120 120),(R (R Z7791 u110 110) u111 111),(R u78 Z684 78)⟩,⟨Z1447,(R Z5323 u120 120),Z1447,Z1447⟩,⟨Z2299,(R Z6014 u110 110),Z2299,Z2299⟩,⟨Z3425,(R Z6992 u30 30),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3690,Z7227,(R u4 Z145 4)⟩,⟨(R u4 Z984 4),(R Z4678 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1761,Z5483,Z1761,Z1761⟩,⟨(R u53 Z2724 53),(R Z6362 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z333 u87 87),Z3864,(R Z7460 u64 64),(R Z333 u87 87)⟩,⟨(R u23 Z1152 23),(R Z4973 u15 15),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1942,(R Z5670 u106 106),Z1942,Z1942⟩,⟨(R u121 Z2930 121),(R (R Z6554 u30 30) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z543,Z4188,(R Z7675 u111 111),Z543⟩,⟨Z1338,Z5103,Z1338,Z1338⟩,⟨Z2137,(R Z5792 u120 120),Z2137,Z2137⟩,⟨(R Z3235 u64 64),Z6850,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z737,Z4490,(R (R Z7827 u110 110) u111 111),Z737⟩,⟨Z1499,Z5355,Z1499,Z1499⟩,⟨Z2356,Z6077,Z2356,Z2356⟩,⟨Z3489,(R Z7024 u111 111),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3733,Z7272,(R u68 Z166 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R Z4714 u120 120),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1799,Z5523,Z1799,Z1799⟩,⟨(R u117 Z2744 117),Z6430,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3886,(R Z7511 u64 64),(R u68 Z371 68)⟩,⟨(R u32 Z1202 32),(R Z5006 u15 15),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1984,(R Z5698 u120 120),Z1984,Z1984⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6638 u110 110),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u68 Z580 68),Z4306,(R Z7702 u111 111),(R u68 Z580 68)⟩,⟨Z1373,Z5136,Z1373,Z1373⟩,⟨Z2196,(R Z5828 u120 120),Z2196,Z2196⟩,⟨Z3321,(R Z6900 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z814 1),(R Z4516 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u23 Z1558 23) 32),(R Z5386 u120 120),(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),Z6142,(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,⟨Z3540,Z7071,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,Z7109,(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z4538 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u23 Z1568 23),(R Z5393 u120 120),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6158 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z171 68),Z3741,(R (R Z7289 u64 64) u110 110),(R u68 Z171 68)⟩,⟨(R u117 Z1058 117),Z4730,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1813,Z5530,Z1813,Z1813⟩,⟨(R u117 Z2752 117),(R Z6453 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4049 u15 15),(R Z7560 u64 64),(R u68 Z379 68)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R Z5012 u15 15) u106 106),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z1998,(R Z5708 u106 106),Z1998,Z1998⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z6670 u64 64),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u68 Z590 68),Z4324,Z7712,(R u68 Z590 68)⟩,⟨Z1384,(R Z5151 u106 106),Z1384,Z1384⟩,⟨Z2212,(R Z5853 u120 120),Z2212,Z2212⟩,⟨Z3339,Z6910,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7129 u30 30),(R u65 Z27 65)⟩,⟨Z901,(R (R Z4575 u106 106) u120 120),Z901,Z901⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5426,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R Z2610 u116 116),Z6238,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u65 Z212 65),Z3792,(R (R Z7394 u64 64) u110 110),(R u65 Z212 65)⟩,⟨Z1110,(R Z4937 u15 15),Z1110,Z1110⟩,⟨(R u68 Z1848 68),Z5557,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2788 117),(R Z6489 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4092 u15 15),Z7637,(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R Z5035 u15 15),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2029 u111 111),Z5741,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),Z6734,(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4384 u106 106),(R (R Z7758 u30 30) u64 64),(R u78 Z634 78)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z5188 u120 120),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2242,Z5970,Z2242,Z2242⟩,⟨Z3385,(R Z6970 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3645,Z7191,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z964 u87 87),Z4629,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1717,Z5462,Z1717,Z1717⟩,⟨(R u60 (R u52 Z2677 52) 60),(R Z6309 u30 30),(R u60 (R u52 Z2677 52) 60),(R u60 (R u52 Z2677 52) 60)⟩⟩,⟨⟨(R u78 Z274 78),Z3837,Z7439,(R u78 Z274 78)⟩,⟨(R u23 Z1130 23),(R Z4957 u15 15),(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨(R u117 Z1911 117),Z5586,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u52 Z2865 52),(R Z6531 u64 64),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R Z518 u15 15),Z4134,(R Z7659 u64 64),(R Z518 u15 15)⟩,⟨Z1322,Z5079,Z1322,Z1322⟩,⟨(R u57 Z2091 57),(R Z5767 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3197,Z6820,Z3197,Z3197⟩⟩,⟨⟨(R u78 Z695 78),Z4414,(R Z7805 u111 111),(R u78 Z695 78)⟩,⟨(R Z1472 u30 30),(R Z5330 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2318,Z6034,Z2318,Z2318⟩,⟨Z3445,(R Z7008 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3708,(R Z7237 u64 64),(R u4 Z154 4)⟩,⟨(R u68 Z999 68),Z4688,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1770,(R Z5495 u120 120),Z1770,Z1770⟩,⟨(R u53 Z2731 53),Z6378,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3875,(R Z7471 u111 111),(R u4 Z341 4)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R (R Z4992 u15 15) u106 106),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z1963,Z5678,Z1963,Z1963⟩,⟨(R u121 Z2936 121),Z6570,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4274 u106 106),(R (R Z7684 u64 64) u110 110),(R u4 Z551 4)⟩,⟨Z1347,Z5109,Z1347,Z1347⟩,⟨Z2149,Z5805,Z2149,Z2149⟩,⟨Z3255,(R Z6860 u111 111),Z3255,Z3255⟩⟩,⟨⟨Z748,(R Z4498 u120 120),(R (R Z7839 u64 64) u110 110),Z748⟩,⟨Z1535,Z5367,Z1535,Z1535⟩,⟨Z2418,(R Z6098 u64 64),Z2418,Z2418⟩,⟨Z3500,(R (R Z7033 u64 64) u110 110),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3569,Z7113,(R u1 Z12 1)⟩,⟨Z864,Z4552,Z864,Z864⟩,⟨Z1595,(R Z5404 u120 120),Z1595,Z1595⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6178,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z175,Z3754,Z7301,Z175⟩,⟨(R Z1070 u87 87),(R Z4906 u15 15),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1817,(R Z5538 u120 120),Z1817,Z1817⟩,⟨(R u53 Z2756 53),Z6459,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4068 u15 15),(R Z7578 u30 30),(R u1 Z395 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z5017 u15 15) u106 106) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2004,(R (R Z5713 u106 106) u120 120),Z2004,Z2004⟩,⟨(R u57 Z3013 57),(R (R Z6690 u110 110) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z619,Z4347,(R Z7722 u64 64),Z619⟩,⟨Z1390,Z5159,Z1390,Z1390⟩,⟨Z2219,(R Z5859 u120 120),Z2219,Z2219⟩,⟨Z3353,(R Z6931 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,Z7138,(R u65 Z31 65)⟩,⟨Z911,(R Z4584 u106 106),Z911,Z911⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5443,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u52 Z2621 52),(R Z6253 u30 30),(R u52 Z2621 52),(R u52 Z2621 52)⟩⟩,⟨⟨(R u65 Z219 65),Z3803,Z7423,(R u65 Z219 65)⟩,⟨Z1117,(R (R Z4942 u15 15) u106 106),Z1117,Z1117⟩,⟨(R u68 Z1859 68),(R Z5562 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2808 53),(R Z6493 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z456,(R (R Z4107 u15 15) u120 120),(R Z7642 u64 64),Z456⟩,⟨Z1288,(R Z5046 u15 15),Z1288,Z1288⟩,⟨Z2040,(R Z5749 u120 120),Z2040,Z2040⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6743,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z640,Z4392,(R (R (R Z7767 u30 30) u64 64) u111 111),Z640⟩,⟨Z1423,Z5315,Z1423,Z1423⟩,⟨(R Z2264 u48 48),(R Z5989 u30 30),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3413,(R Z6979 u111 111),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3671,Z7204,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z969 u87 87),(R Z4635 u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1734,(R (R Z5469 u106 106) u120 120),Z1734,Z1734⟩,⟨(R u60 (R u52 Z2681 52) 60),Z6326,(R u60 (R u52 Z2681 52) 60),(R u60 (R u52 Z2681 52) 60)⟩⟩,⟨⟨(R Z303 u15 15),Z3854,(R Z7447 u30 30),(R Z303 u15 15)⟩,⟨(R u23 Z1135 23),(R (R Z4962 u15 15) u120 120),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z1919,(R Z5659 u120 120),Z1919,Z1919⟩,⟨(R u57 Z2920 57),(R Z6541 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z529,Z4169,(R Z7664 u111 111),Z529⟩,⟨Z1328,Z5087,Z1328,Z1328⟩,⟨(R u57 Z2102 57),(R Z5778 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3207 u110 110),(R Z6825 u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4418,(R (R Z7816 u64 64) u111 111),(R (R u78 Z702 78) u110 110)⟩,⟨Z1481,Z5335,Z1481,Z1481⟩,⟨(R (R Z2342 u110 110) u111 111),Z6050,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3471,(R Z7015 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3715,(R Z7244 u110 110),(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),(R Z4694 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1782,Z5501,Z1782,Z1782⟩,⟨(R u53 Z2736 53),Z6406,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3879,(R (R Z7487 u64 64) u111 111),(R u4 Z351 4)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R Z4997 u15 15),(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨Z1973,(R Z5683 u120 120),Z1973,Z1973⟩,⟨(R u121 Z2942 121),Z6606,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4290,(R Z7691 u30 30),(R u4 Z560 4)⟩,⟨Z1363,Z5127,Z1363,Z1363⟩,⟨(R Z2159 u58 58),(R Z5812 u120 120),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3261 u111 111),(R Z6877 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z756 u111 111),Z4509,(R (R (R Z7850 u64 64) u110 110) u111 111),(R Z756 u111 111)⟩,⟨(R u78 Z1545 78),Z5372,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2426 u15 15) u48 48),Z6110,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3506,Z7040,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3577,(R Z7118 u30 30),(R u1 Z18 1)⟩,⟨Z885,(R Z4560 u106 106),Z885,Z885⟩,⟨(R Z1602 u96 96),Z5411,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u52 Z2572 52),(R Z6194 u30 30),(R u52 Z2572 52),(R u52 Z2572 52)⟩⟩,⟨⟨(R u1 Z186 1),Z3775,Z7335,(R u1 Z186 1)⟩,⟨(R Z1098 u30 30),(R (R Z4911 u15 15) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u4 Z1827 4),(R Z5545 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2760 53),Z6469,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4081 u15 15) u106 106),Z7599,(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),(R Z5023 u15 15),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2013,Z5720,Z2013,Z2013⟩,⟨(R u121 Z3037 121),(R (R Z6705 u64 64) u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4352,(R (R Z7731 u64 64) u111 111),(R (R Z623 u14 14) u15 15)⟩,⟨Z1394,(R Z5168 u120 120),Z1394,Z1394⟩,⟨Z2230,Z5868,Z2230,Z2230⟩,⟨Z3372,Z6940,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R Z7160 u111 111),Z35⟩,⟨Z916,(R Z4588 u106 106),Z916,Z916⟩,⟨(R u65 Z1689 65),Z5448,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,Z6270,Z2659,Z2659⟩⟩,⟨⟨(R Z249 u14 14),Z3826,Z7428,(R Z249 u14 14)⟩,⟨Z1121,(R Z4947 u15 15),Z1121,Z1121⟩,⟨(R u53 Z1879 53),(R Z5573 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2818 53),Z6502,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4115 u15 15),(R Z7646 u30 30),(R Z466 u14 14)⟩,⟨(R Z1309 u30 30),(R (R Z5052 u15 15) u120 120),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R Z2056 u48 48),(R Z5756 u106 106),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6752,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4402,(R Z7784 u111 111),(R u78 Z680 78)⟩,⟨(R Z1444 u124 124),Z5319,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2295,Z6002,Z2295,Z2295⟩,⟨Z3420,Z6986,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3682,Z7220,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),Z4673,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1744,Z5479,Z1744,Z1744⟩,⟨(R u53 Z2721 53),(R Z6346 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z329,Z3861,Z7454,Z329⟩,⟨(R u23 Z1146 23),(R Z4968 u15 15),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z1935,(R Z5666 u106 106),Z1935,Z1935⟩,⟨(R u57 Z2927 57),(R Z6549 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z538,Z4185,(R Z7672 u64 64),Z538⟩,⟨Z1335,Z5096,Z1335,Z1335⟩,⟨(R u121 Z2126 121),(R (R Z5784 u106 106) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3232 u64 64),(R Z6838 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z733,(R Z4475 u106 106),(R Z7822 u64 64),Z733⟩,⟨Z1496,Z5352,Z1496,Z1496⟩,⟨(R Z2347 u111 111),(R Z6062 u30 30),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3477,(R Z7019 u111 111),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3727,Z7259,(R u68 Z163 68)⟩,⟨(R u53 (R u23 Z1027 23) 53),Z4703,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1790,Z5508,Z1790,Z1790⟩,⟨(R u117 Z2740 117),Z6422,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3883,Z7504,(R u68 Z365 68)⟩,⟨(R u32 Z1197 32),(R (R Z5002 u15 15) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1977,(R Z5694 u120 120),Z1977,Z1977⟩,⟨(R u121 Z2977 121),(R Z6626 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4299 u120 120),Z7697,(R u4 Z566 4)⟩,⟨Z1368,Z5132,Z1368,Z1368⟩,⟨Z2193,(R Z5824 u120 120),Z2193,Z2193⟩,⟨Z3317,Z6892,Z3317,Z3317⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4513 u106 106),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u32 Z1554 32),(R (R Z5378 u106 106) u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 Z2500 112),(R Z6129 u30 30),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3534,Z7056,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,Z7122,(R u65 Z23 65)⟩,⟨Z894,(R Z4571 u106 106),Z894,Z894⟩,⟨(R u32 Z1611 32),Z5419,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2606,Z6214,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z202 65),Z3783,(R Z7340 u111 111),(R u65 Z202 65)⟩,⟨(R Z1102 u30 30),(R Z4916 u15 15),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R Z5550 u106 106),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u117 Z2784 117),(R Z6477 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4087 u15 15),(R Z7620 u111 111),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R Z5030 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2025 u111 111),(R Z5728 u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z3041 121),Z6725,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4362,(R Z7743 u30 30),(R u78 Z629 78)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z5181,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨(R Z2238 u111 111),Z5954,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3378,(R Z6958 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3639,Z7174,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u23 Z935 23),(R Z4608 u120 120),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u65 Z1700 65),Z5453,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2667 52),Z6298,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z254 u14 14),Z3830,(R Z7433 u64 64),(R Z254 u14 14)⟩,⟨Z1125,(R Z4952 u15 15),Z1125,Z1125⟩,⟨(R u117 Z1903 117),Z5579,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z6517 u110 110),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨Z493,(R Z4119 u15 15),Z7654,Z493⟩,⟨(R (R Z1313 u30 30) u58 58),Z5074,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2079 u120 120),(R Z5762 u106 106),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R (R Z3181 u30 30) u58 58) u64 64),Z6787,(R (R (R Z3181 u30 30) u58 58) u64 64),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4406 u120 120),(R (R Z7793 u64 64) u110 110),(R u78 Z686 78)⟩,⟨Z1464,Z5325,Z1464,Z1464⟩,⟨Z2304,(R Z6018 u111 111),Z2304,Z2304⟩,⟨Z3427,(R (R Z7000 u30 30) u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3691,Z7229,(R u4 Z147 4)⟩,⟨(R u52 (R u4 Z986 4) 52),(R Z4680 u120 120),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R Z1762 u106 106),(R Z5484 u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2725 53),Z6366,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z334,Z3866,Z7462,Z334⟩,⟨(R u23 Z1153 23),(R Z4974 u15 15),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1945,(R Z5671 u106 106),Z1945,Z1945⟩,⟨(R u121 Z2931 121),(R (R Z6557 u30 30) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z544,Z4254,(R Z7677 u64 64),Z544⟩,⟨Z1339,Z5104,Z1339,Z1339⟩,⟨Z2138,Z5794,Z2138,Z2138⟩,⟨Z3237,(R Z6852 u110 110),Z3237,Z3237⟩⟩,⟨⟨Z739,Z4491,(R (R Z7829 u64 64) u110 110),Z739⟩,⟨Z1531,Z5357,Z1531,Z1531⟩,⟨Z2365,Z6078,Z2365,Z2365⟩,⟨Z3491,(R Z7026 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3735,(R Z7275 u111 111),(R u68 Z167 68)⟩,⟨(R u53 (R u23 Z1039 23) 53),(R Z4715 u120 120),(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨Z1802,Z5524,Z1802,Z1802⟩,⟨(R u117 Z2745 117),(R Z6438 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3903,(R Z7521 u64 64),(R u68 Z372 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5007 u15 15),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z1985,Z5701,Z1985,Z1985⟩,⟨Z2999,(R Z6642 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z581 68),Z4307,(R Z7704 u64 64),(R u68 Z581 68)⟩,⟨Z1374,Z5137,Z1374,Z1374⟩,⟨Z2198,Z5830,Z2198,Z2198⟩,⟨Z3323,Z6903,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z825 1),Z4520,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 Z1560 32),Z5388,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 (R (R Z2504 u110 110) u111 111) 112),Z6145,(R u112 (R (R Z2504 u110 110) u111 111) 112),(R u112 (R (R Z2504 u110 110) u111 111) 112)⟩,⟨Z3543,Z7076,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3564,Z7110,(R u1 Z8 1)⟩,⟨(R u65 Z849 65),(R Z4540 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u23 Z1571 23),Z5395,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6166 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z172 68),Z3750,(R (R Z7291 u64 64) u111 111),(R u68 Z172 68)⟩,⟨(R u117 Z1059 117),Z4731,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1814,Z5531,Z1814,Z1814⟩,⟨Z2753,(R Z6454 u30 30),Z2753,Z2753⟩⟩,⟨⟨Z387,(R Z4052 u15 15),Z7567,Z387⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5013 u15 15) u106 106),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2000,(R Z5709 u106 106),Z2000,Z2000⟩,⟨(R u57 Z3010 57),(R Z6674 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4340,Z7713,(R u68 Z592 68)⟩,⟨Z1387,(R (R Z5153 u106 106) u120 120),Z1387,Z1387⟩,⟨Z2213,Z5855,Z2213,Z2213⟩,⟨Z3341,Z6911,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,(R Z7132 u30 30),(R u65 Z28 65)⟩,⟨Z903,(R (R Z4576 u106 106) u120 120),Z903,Z903⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5427 u120 120),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2611,Z6242,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z213 65),Z3797,Z7411,(R u65 Z213 65)⟩,⟨Z1113,(R Z4938 u15 15),Z1113,Z1113⟩,⟨(R u68 Z1851 68),Z5558,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2789 117),(R Z6490 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z436,(R Z4101 u15 15),Z7638,Z436⟩,⟨(R u121 Z1279 121),(R Z5042 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2030,Z5742,Z2030,Z2030⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6736,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4386,(R (R Z7759 u30 30) u110 110),(R u78 Z635 78)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R Z5189 u120 120),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R u60 Z2245 60),Z5974,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3386,Z6971,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z7194,Z88⟩,⟨(R Z966 u87 87),Z4632,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1718,(R Z5465 u106 106),Z1718,Z1718⟩,⟨(R u52 Z2678 52),(R Z6310 u30 30),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z277,Z3839,(R Z7441 u111 111),Z277⟩,⟨(R u23 Z1131 23),(R Z4958 u15 15),(R u23 Z1131 23),(R u23 Z1131 23)⟩,⟨(R u117 Z1913 117),(R Z5653 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u52 Z2878 52),(R Z6533 u30 30),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R Z519 u15 15),Z4160,Z7661,(R Z519 u15 15)⟩,⟨Z1325,Z5082,Z1325,Z1325⟩,⟨(R u57 Z2093 57),(R Z5774 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3199,Z6821,Z3199,Z3199⟩⟩,⟨⟨(R u78 Z699 78),Z4415,(R Z7807 u64 64),(R u78 Z699 78)⟩,⟨Z1473,Z5331,Z1473,Z1473⟩,⟨Z2319,Z6038,Z2319,Z2319⟩,⟨Z3446,Z7009,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3710,Z7241,(R u4 Z155 4)⟩,⟨(R u68 Z1002 68),Z4690,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1771,Z5497,Z1771,Z1771⟩,⟨(R u53 Z2732 53),Z6379,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3876,(R Z7475 u110 110),(R u4 Z345 4)⟩,⟨(R u23 Z1186 23),(R Z4993 u15 15),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z1966,Z5679,Z1966,Z1966⟩,⟨(R u121 Z2937 121),Z6577,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4275 u106 106),(R (R Z7686 u64 64) u111 111),(R u4 Z554 4)⟩,⟨Z1349,Z5110,Z1349,Z1349⟩,⟨Z2151,Z5806,Z2151,Z2151⟩,⟨(R Z3258 u111 111),(R Z6862 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z753 u111 111),(R Z4500 u120 120),(R (R Z7841 u64 64) u111 111),(R Z753 u111 111)⟩,⟨(R u78 Z1536 78),Z5368,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z6100 u64 64),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3501,(R (R Z7035 u64 64) u111 111),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3570,(R Z7114 u110 110),(R u1 Z14 1)⟩,⟨Z873,(R Z4556 u106 106),Z873,Z873⟩,⟨Z1598,Z5407,Z1598,Z1598⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6182,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3756,Z7332,(R u1 Z176 1)⟩,⟨Z1076,(R Z4907 u15 15),Z1076,Z1076⟩,⟨Z1818,Z5540,Z1818,Z1818⟩,⟨(R u53 Z2757 53),Z6462,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4076 u15 15),Z7582,(R u1 Z396 1)⟩,⟨(R u57 Z1248 57),(R (R Z5019 u15 15) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2007,(R Z5715 u106 106),Z2007,Z2007⟩,⟨(R u57 Z3014 57),(R (R Z6692 u110 110) u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4349,(R Z7723 u110 110),(R (R Z620 u14 14) u15 15)⟩,⟨Z1391,(R Z5161 u120 120),Z1391,Z1391⟩,⟨Z2223,Z5862,Z2223,Z2223⟩,⟨Z3355,Z6934,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,Z7139,(R u65 Z32 65)⟩,⟨Z913,(R Z4585 u106 106),Z913,Z913⟩,⟨Z1659,(R Z5444 u106 106),Z1659,Z1659⟩,⟨(R u52 Z2623 52),Z6258,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z225,Z3806,(R Z7424 u30 30),Z225⟩,⟨Z1118,(R Z4943 u15 15),Z1118,Z1118⟩,⟨(R u68 Z1862 68),Z5564,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2809 53),(R Z6494 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4108 u15 15) u120 120),(R Z7643 u30 30),(R Z461 u14 14)⟩,⟨Z1291,(R (R Z5047 u15 15) u120 120),Z1291,Z1291⟩,⟨Z2046,Z5752,Z2046,Z2046⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6744 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z641,Z4398,(R Z7778 u110 110),Z641⟩,⟨(R Z1441 u96 96),Z5316,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u112 Z2273 112),(R Z5990 u30 30),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3415,(R Z6981 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3674,Z7209,(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,(R Z4636 u120 120),Z970,Z970⟩,⟨Z1735,(R Z5471 u106 106),Z1735,Z1735⟩,⟨(R u60 (R u52 Z2683 52) 60),Z6330,(R u60 (R u52 Z2683 52) 60),(R u60 (R u52 Z2683 52) 60)⟩⟩,⟨⟨Z316,Z3858,(R (R Z7449 u30 30) u110 110),Z316⟩,⟨(R u23 Z1136 23),(R Z4964 u15 15),(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨Z1924,Z5662,Z1924,Z1924⟩,⟨(R u57 Z2921 57),(R Z6542 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z531,(R Z4174 u120 120),(R Z7666 u64 64),Z531⟩,⟨Z1329,Z5088,Z1329,Z1329⟩,⟨(R u121 Z2121 121),(R (R Z5779 u106 106) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3208 u110 110),(R Z6828 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4419,Z7818,(R (R u78 Z703 78) u110 110)⟩,⟨Z1485,(R Z5336 u120 120),Z1485,Z1485⟩,⟨(R (R Z2344 u110 110) u111 111),Z6054,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3472,Z7016,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3719,(R Z7245 u111 111),(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),(R Z4696 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1787,Z5502,Z1787,Z1787⟩,⟨(R u117 Z2737 117),(R Z6409 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3880,Z7495,(R u4 Z352 4)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R (R Z4998 u15 15) u120 120),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨(R Z1974 u110 110),Z5685,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2943 121),Z6610,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4293,(R (R Z7693 u30 30) u110 110),(R u4 Z561 4)⟩,⟨Z1364,(R Z5128 u106 106),Z1364,Z1364⟩,⟨(R Z2160 u58 58),(R Z5813 u120 120),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3263 u111 111),(R (R Z6878 u110 110) u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z758,Z4510,Z758,Z758⟩,⟨(R u78 Z1546 78),(R Z5374 u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u112 Z2497 112),Z6114,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3527,Z7041,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,Z7119,(R u65 Z20 65)⟩,⟨Z887,(R Z4567 u106 106),Z887,Z887⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5413 u120 120),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u52 Z2573 52),Z6202,(R u52 Z2573 52),(R u52 Z2573 52)⟩⟩,⟨⟨(R u1 Z187 1),Z3778,Z7337,(R u1 Z187 1)⟩,⟨Z1099,(R Z4912 u15 15),Z1099,Z1099⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z5546 u106 106),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u53 Z2761 53),Z6470,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4083 u15 15) u106 106),(R Z7604 u64 64),(R u65 Z418 65)⟩,⟨Z1256,(R (R Z5025 u15 15) u120 120),Z1256,Z1256⟩,⟨Z2016,(R Z5721 u120 120),Z2016,Z2016⟩,⟨(R u121 Z3038 121),Z6716,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4354 u120 120),(R Z7735 u30 30),(R u78 Z626 78)⟩,⟨(R u32 Z1395 32),Z5171,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2235,(R Z5871 u120 120),Z2235,Z2235⟩,⟨Z3373,(R Z6943 u111 111),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3633,(R Z7162 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,Z4592,Z917,Z917⟩,⟨(R u65 Z1692 65),Z5449,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2660 u116 116),Z6274,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z250 u14 14),Z3827,Z7429,(R Z250 u14 14)⟩,⟨Z1122,(R (R Z4948 u15 15) u120 120),Z1122,Z1122⟩,⟨(R u53 Z1885 53),Z5575,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 (R u23 Z2819 23) 53),Z6506,(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4116 u15 15),(R (R Z7648 u30 30) u110 110),(R u78 Z472 78)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5053 u15 15) u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u112 Z2058 112),(R (R Z5757 u106 106) u120 120),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3158,Z6753,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z681 78),Z4403,(R Z7786 u64 64),(R u78 Z681 78)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5321,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2296,Z6006,Z2296,Z2296⟩,⟨Z3422,(R Z6989 u111 111),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3684,Z7221,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u52 (R u4 Z980 4) 52),Z4674,(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨Z1750,Z5480,Z1750,Z1750⟩,⟨(R u53 Z2722 53),Z6350,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z330 u87 87),Z3862,Z7455,(R Z330 u87 87)⟩,⟨(R u23 Z1147 23),(R (R Z4969 u15 15) u106 106),(R u23 Z1147 23),(R u23 Z1147 23)⟩,⟨Z1937,(R Z5667 u106 106),Z1937,Z1937⟩,⟨(R u57 Z2928 57),(R Z6550 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z540,Z4186,Z7673,Z540⟩,⟨Z1336,Z5097,Z1336,Z1336⟩,⟨(R u121 Z2128 121),(R (R Z5785 u106 106) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3233 u64 64),(R (R Z6844 u30 30) u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z734,(R Z4476 u106 106),(R Z7824 u111 111),Z734⟩,⟨Z1497,(R Z5353 u106 106),Z1497,Z1497⟩,⟨Z2353,Z6070,Z2353,Z2353⟩,⟨Z3483,(R Z7021 u64 64),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3729,(R Z7261 u110 110),(R u68 Z164 68)⟩,⟨(R u53 Z1032 53),Z4705,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1791,Z5521,Z1791,Z1791⟩,⟨(R u117 Z2741 117),Z6425,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3884,Z7506,(R u68 Z366 68)⟩,⟨Z1198,(R Z5003 u15 15),Z1198,Z1198⟩,⟨Z1981,Z5696,Z1981,Z1981⟩,⟨(R u121 Z2979 121),Z6630,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4300 u120 120),Z7699,(R u68 Z574 68)⟩,⟨Z1370,Z5133,Z1370,Z1370⟩,⟨Z2194,Z5826,Z2194,Z2194⟩,⟨Z3318,Z6895,Z3318,Z3318⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z4514 u106 106),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u32 (R u23 Z1555 23) 32),(R Z5380 u106 106),(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R u112 (R (R Z2501 u110 110) u111 111) 112),(R Z6130 u30 30),(R u112 (R (R Z2501 u110 110) u111 111) 112),(R u112 (R (R Z2501 u110 110) u111 111) 112)⟩,⟨Z3536,Z7057,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,Z7123,(R u65 Z24 65)⟩,⟨Z895,(R Z4572 u106 106),Z895,Z895⟩,⟨(R u32 Z1612 32),Z5420,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2607 u116 116),(R Z6218 u110 110),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u65 Z206 65),Z3786,(R Z7342 u64 64),(R u65 Z206 65)⟩,⟨Z1105,(R (R Z4917 u15 15) u120 120),Z1105,Z1105⟩,⟨(R u4 Z1836 4),Z5553,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2785 117),(R Z6478 u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4088 u15 15),(R Z7633 u30 30),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R Z5031 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2026,Z5730,Z2026,Z2026⟩,⟨(R u60 (R u52 Z3060 52) 60),(R Z6728 u111 111),(R u60 (R u52 Z3060 52) 60),(R u60 (R u52 Z3060 52) 60)⟩⟩,⟨⟨(R u78 Z631 78),Z4364,(R (R Z7744 u30 30) u110 110),(R u78 Z631 78)⟩,⟨(R u60 Z1404 60),Z5182,(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2239,Z5958,Z2239,Z2239⟩,⟨Z3380,Z6964,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3641,Z7176,(R u68 (R u65 Z62 65) 68)⟩,⟨Z941,Z4616,Z941,Z941⟩,⟨(R u65 Z1703 65),Z5456,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u60 (R u52 Z2668 52) 60),Z6302,(R u60 (R u52 Z2668 52) 60),(R u60 (R u52 Z2668 52) 60)⟩⟩,⟨⟨(R u78 Z262 78),Z3832,(R Z7434 u30 30),(R u78 Z262 78)⟩,⟨Z1126,(R Z4954 u15 15),Z1126,Z1126⟩,⟨(R u117 Z1905 117),Z5580,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2843 117),(R Z6519 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4120 u15 15),Z7655,(R Z514 u15 15)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5076,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2083,(R Z5763 u106 106),Z2083,Z2083⟩,⟨(R (R Z3182 u30 30) u64 64),Z6800,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4407 u120 120),(R (R Z7795 u64 64) u111 111),(R u78 Z689 78)⟩,⟨(R Z1469 u30 30),Z5326,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2308,(R Z6025 u64 64),Z2308,Z2308⟩,⟨Z3430,Z7003,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3692,Z7230,(R u4 Z149 4)⟩,⟨(R u4 Z987 4),Z4685,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1763 u106 106),Z5486,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2726 53),Z6370,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3868,(R Z7464 u110 110),(R u4 Z335 4)⟩,⟨(R u23 Z1154 23),(R (R Z4975 u15 15) u120 120),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1948,Z5674,Z1948,Z1948⟩,⟨(R u121 Z2932 121),(R (R Z6565 u30 30) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z545,Z4260,(R Z7678 u110 110),Z545⟩,⟨Z1340,(R Z5105 u106 106),Z1340,Z1340⟩,⟨Z2140,Z5795,Z2140,Z2140⟩,⟨Z3242,(R Z6855 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z742,Z4493,(R (R Z7831 u64 64) u111 111),Z742⟩,⟨(R u78 Z1532 78),(R Z5359 u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2412,Z6082,Z2412,Z2412⟩,⟨Z3493,(R Z7028 u111 111),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3737,(R Z7280 u111 111),(R u68 Z168 68)⟩,⟨(R u53 Z1041 53),(R Z4716 u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1803,Z5526,Z1803,Z1803⟩,⟨(R u117 Z2747 117),(R Z6446 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z3934 u106 106),Z7533,(R u68 Z373 68)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R Z5008 u15 15) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨Z1986,(R Z5703 u120 120),Z1986,Z1986⟩,⟨(R u60 (R u57 Z3000 57) 60),Z6654,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u68 Z586 68),Z4310,Z7706,(R u68 Z586 68)⟩,⟨Z1375,Z5142,Z1375,Z1375⟩,⟨Z2206,(R Z5833 u120 120),Z2206,Z2206⟩,⟨Z3331,Z6904,Z3331,Z3331⟩⟩,⟨⟨Z833,Z4524,Z833,Z833⟩,⟨(R u32 (R u23 Z1562 23) 32),Z5389,(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R u112 (R Z2505 u111 111) 112),Z6146,(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3557,Z7083,Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3566,Z7111,(R u1 Z9 1)⟩,⟨(R u65 Z851 65),Z4547,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1591,Z5396,Z1591,Z1591⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6170,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z173 68),Z3752,Z7295,(R u68 Z173 68)⟩,⟨(R u117 Z1067 117),Z4732,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1815,Z5536,Z1815,Z1815⟩,⟨(R u53 Z2754 53),Z6457,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4058 u15 15),(R Z7568 u30 30),(R u1 Z389 1)⟩,⟨Z1235,(R (R Z5015 u15 15) u106 106),Z1235,Z1235⟩,⟨Z2001,(R Z5711 u106 106),Z2001,Z2001⟩,⟨(R u57 Z3011 57),(R Z6678 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z599,Z4345,(R Z7715 u111 111),Z599⟩,⟨Z1388,(R Z5155 u106 106),Z1388,Z1388⟩,⟨Z2215,Z5856,Z2215,Z2215⟩,⟨Z3351,(R Z6914 u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R (R Z7133 u30 30) u110 110),(R u65 Z29 65)⟩,⟨Z905,(R Z4581 u106 106),Z905,Z905⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5429,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2613,Z6245,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z214 65),Z3800,Z7417,(R u65 Z214 65)⟩,⟨Z1114,(R Z4940 u15 15),Z1114,Z1114⟩,⟨(R u68 Z1853 68),Z5560,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2806,(R Z6491 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z440,(R (R Z4105 u15 15) u120 120),(R Z7639 u110 110),Z440⟩,⟨(R u121 Z1280 121),(R (R Z5043 u15 15) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2033,(R Z5743 u120 120),Z2033,Z2033⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6740,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z637,Z4388,(R (R Z7762 u30 30) u64 64),Z637⟩,⟨(R u60 (R u32 Z1413 32) 60),Z5192,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R u60 Z2256 60),Z5978,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3390,(R Z6972 u30 30),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3649,Z7196,(R u4 (R u1 Z89 1) 4)⟩,⟨Z967,(R Z4633 u120 120),Z967,Z967⟩,⟨Z1720,(R Z5467 u106 106),Z1720,Z1720⟩,⟨(R u52 Z2679 52),Z6318,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨Z281,Z3840,(R Z7443 u64 64),Z281⟩,⟨(R u23 Z1132 23),(R Z4960 u15 15),(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨(R u117 Z1914 117),Z5657,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2883 u64 64),(R Z6537 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z525,Z4166,Z7662,Z525⟩,⟨Z1326,Z5083,Z1326,Z1326⟩,⟨(R u57 Z2095 57),(R (R Z5775 u106 106) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3205 u110 110),Z6823,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4416,(R (R Z7812 u110 110) u111 111),(R (R u78 Z700 78) u110 110)⟩,⟨Z1474,Z5332,Z1474,Z1474⟩,⟨Z2320,Z6042,Z2320,Z2320⟩,⟨Z3469,Z7010,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3712,Z7242,(R u4 Z156 4)⟩,⟨(R u68 Z1004 68),Z4692,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1777,Z5498,Z1777,Z1777⟩,⟨(R u53 Z2734 53),(R Z6390 u111 111),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3877,(R Z7476 u111 111),(R u4 Z346 4)⟩,⟨(R u32 (R u23 Z1187 23) 32),(R Z4994 u15 15),(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨(R Z1971 u110 110),Z5681,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2938 121),Z6578,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4280,(R Z7688 u30 30),(R u4 Z555 4)⟩,⟨Z1352,(R Z5111 u120 120),Z1352,Z1352⟩,⟨Z2154,(R Z5807 u120 120),Z2154,Z2154⟩,⟨Z3259,(R Z6871 u111 111),Z3259,Z3259⟩⟩,⟨⟨(R Z754 u111 111),Z4506,(R (R Z7845 u64 64) u110 110),(R Z754 u111 111)⟩,⟨(R u78 Z1543 78),(R Z5369 u120 120),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2424 u15 15) u48 48),Z6102,(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,⟨Z3503,Z7038,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R Z7115 u111 111),(R u1 Z15 1)⟩,⟨Z879,(R Z4557 u106 106),Z879,Z879⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5408 u120 120),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6186,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3757,(R Z7333 u30 30),(R u1 Z180 1)⟩,⟨Z1088,(R Z4909 u15 15),Z1088,Z1088⟩,⟨(R u4 Z1822 4),Z5541,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2758 53),Z6465,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4077 u15 15),(R Z7587 u64 64),(R u1 Z398 1)⟩,⟨(R u57 Z1251 57),(R (R Z5020 u15 15) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2009,(R Z5716 u106 106),Z2009,Z2009⟩,⟨(R u57 Z3015 57),(R (R Z6697 u64 64) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4350,(R Z7724 u111 111),(R (R Z621 u14 14) u15 15)⟩,⟨Z1392,Z5164,Z1392,Z1392⟩,⟨Z2224,(R Z5864 u120 120),Z2224,Z2224⟩,⟨Z3357,Z6937,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R Z7141 u110 110),(R u65 Z33 65)⟩,⟨Z914,(R Z4586 u106 106),Z914,Z914⟩,⟨(R u1 Z1663 1),Z5445,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,Z6262,Z2639,Z2639⟩⟩,⟨⟨Z228,Z3809,Z7425,Z228⟩,⟨Z1119,(R Z4944 u15 15),Z1119,Z1119⟩,⟨Z1871,Z5565,Z1871,Z1871⟩,⟨(R u53 (R u23 Z2810 23) 53),Z6497,(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4113 u15 15),(R Z7644 u30 30),(R Z462 u14 14)⟩,⟨Z1296,(R Z5049 u15 15),Z1296,Z1296⟩,⟨(R Z2052 u48 48),(R Z5753 u106 106),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6747 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z651,Z4400,(R Z7779 u111 111),Z651⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5317 u106 106),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u112 Z2275 112),Z5994,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3417,Z6983,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3675,(R Z7211 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),Z4644,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1736,(R Z5472 u106 106),Z1736,Z1736⟩,⟨(R u60 (R u52 Z2684 52) 60),(R Z6334 u110 110),(R u60 (R u52 Z2684 52) 60),(R u60 (R u52 Z2684 52) 60)⟩⟩,⟨⟨Z322,Z3859,(R (R Z7450 u30 30) u111 111),Z322⟩,⟨(R u23 Z1137 23),(R Z4965 u15 15),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z1926,(R Z5663 u106 106),Z1926,Z1926⟩,⟨(R u57 Z2922 57),(R Z6545 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z532,(R Z4176 u120 120),Z7667,Z532⟩,⟨Z1330,Z5090,Z1330,Z1330⟩,⟨(R u121 Z2123 121),(R Z5781 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3209 u110 110),Z6830,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4420,(R Z7819 u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1487,Z5338,Z1487,Z1487⟩,⟨(R (R Z2345 u110 110) u111 111),Z6058,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3473,Z7017,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3725,(R Z7247 u64 64),(R u68 Z161 68)⟩,⟨(R Z1018 u116 116),Z4701,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1788,(R Z5504 u120 120),Z1788,Z1788⟩,⟨(R u117 Z2738 117),(R Z6410 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3881,Z7501,(R u4 Z353 4)⟩,⟨(R u23 Z1192 23),(R Z5000 u15 15),(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨(R Z1975 u110 110),Z5686,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2944 121),(R Z6614 u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4297 u120 120),(R (R Z7694 u30 30) u111 111),(R u4 Z563 4)⟩,⟨Z1366,Z5129,Z1366,Z1366⟩,⟨(R Z2161 u58 58),Z5816,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u112 Z3293 112),(R (R Z6880 u64 64) u110 110),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4511,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R Z1548 u96 96),(R Z5376 u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 Z2498 112),Z6118,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3530,Z7042,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,Z7120,(R u65 Z21 65)⟩,⟨Z888,(R Z4568 u106 106),Z888,Z888⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5414 u120 120),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u52 Z2576 52),Z6206,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u1 Z192 1),Z3780,Z7338,(R u1 Z192 1)⟩,⟨(R Z1100 u30 30),(R Z4913 u15 15),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u4 Z1831 4),(R (R Z5547 u106 106) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2762 53),Z6471,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4084 u15 15) u106 106),Z7612,(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),(R Z5027 u15 15),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2022,Z5723,Z2022,Z2022⟩,⟨(R u121 Z3039 121),Z6719,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4355 u120 120),(R (R Z7737 u30 30) u110 110),(R u78 Z627 78)⟩,⟨Z1396,Z5178,Z1396,Z1396⟩,⟨(R Z2236 u111 111),(R Z5914 u30 30),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3375,(R Z6945 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3635,(R (R Z7169 u64 64) u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u23 Z922 23),Z4599,(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u65 Z1694 65),(R Z5450 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2661 u116 116),(R Z6282 u111 111),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z251,Z3828,(R Z7430 u110 110),Z251⟩,⟨Z1123,(R Z4950 u15 15),Z1123,Z1123⟩,⟨(R u53 Z1888 53),Z5576,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2820 53),Z6509,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4117 u15 15),(R (R Z7649 u30 30) u111 111),(R u78 Z478 78)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5056 u15 15),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u112 Z2067 112),(R Z5759 u106 106),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3179 u58 58) u64 64),Z6781,(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4404,(R Z7790 u64 64),(R u78 Z683 78)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5322,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2297,Z6010,Z2297,Z2297⟩,⟨Z3424,(R Z6991 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3689,(R Z7224 u111 111),(R u4 Z144 4)⟩,⟨(R u4 Z982 4),Z4676,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1760 u106 106),Z5482,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2723 53),(R Z6361 u30 30),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z332 u87 87),Z3863,(R Z7457 u110 110),(R Z332 u87 87)⟩,⟨(R u23 Z1151 23),(R Z4971 u15 15),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1939,(R (R Z5668 u106 106) u120 120),Z1939,Z1939⟩,⟨(R (R u57 Z2929 57) u58 58),(R (R Z6553 u30 30) u110 110),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨Z541,Z4187,(R Z7674 u110 110),Z541⟩,⟨Z1337,(R Z5098 u120 120),Z1337,Z1337⟩,⟨(R Z2131 u106 106),(R Z5788 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3234 u64 64),(R (R Z6847 u30 30) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z736,Z4484,(R Z7826 u64 64),Z736⟩,⟨Z1498,Z5354,Z1498,Z1498⟩,⟨Z2354,Z6074,Z2354,Z2354⟩,⟨Z3488,(R Z7023 u110 110),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3732,(R Z7264 u64 64),(R u68 Z165 68)⟩,⟨(R u53 (R u23 Z1036 23) 53),(R Z4713 u120 120),(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨Z1797,(R Z5522 u106 106),Z1797,Z1797⟩,⟨(R u117 Z2742 117),Z6426,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3885,(R Z7508 u110 110),(R u68 Z367 68)⟩,⟨(R u32 Z1200 32),(R Z5004 u15 15),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1982,Z5697,Z1982,Z1982⟩,⟨(R u121 Z2981 121),Z6634,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4305,(R Z7701 u110 110),(R u68 Z577 68)⟩,⟨Z1372,(R Z5134 u120 120),Z1372,Z1372⟩,⟨Z2195,Z5827,Z2195,Z2195⟩,⟨Z3319,(R Z6898 u111 111),Z3319,Z3319⟩⟩,⟨⟨Z811,(R Z4515 u106 106),Z811,Z811⟩,⟨(R u32 Z1557 32),(R Z5381 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 (R (R Z2502 u110 110) u111 111) 112),Z6138,(R u112 (R (R Z2502 u110 110) u111 111) 112),(R u112 (R (R Z2502 u110 110) u111 111) 112)⟩,⟨Z3538,Z7070,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R Z7124 u110 110),(R u65 Z25 65)⟩,⟨Z897,(R (R Z4573 u106 106) u120 120),Z897,Z897⟩,⟨(R u32 Z1614 32),Z5423,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2608 u116 116),(R Z6222 u111 111),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u65 Z207 65),Z3787,(R (R Z7361 u30 30) u64 64),(R u65 Z207 65)⟩,⟨Z1107,(R Z4919 u15 15),Z1107,Z1107⟩,⟨(R u52 (R u4 Z1837 4) 52),Z5554,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u117 Z2786 117),(R Z6481 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4089 u15 15),Z7634,(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),(R (R Z5032 u15 15) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2027 u111 111),Z5738,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u60 (R u52 Z3061 52) 60),(R Z6730 u64 64),(R u60 (R u52 Z3061 52) 60),(R u60 (R u52 Z3061 52) 60)⟩⟩,⟨⟨(R u78 Z632 78),Z4376,(R (R Z7747 u30 30) u64 64),(R u78 Z632 78)⟩,⟨(R u32 Z1405 32),(R Z5183 u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2240 u111 111),Z5962,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3382,Z6965,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3642,Z7177,(R u68 (R u65 Z63 65) 68)⟩,⟨Z952,Z4626,Z952,Z952⟩,⟨Z1706,Z5458,Z1706,Z1706⟩,⟨(R u60 (R u52 Z2671 52) 60),Z6305,(R u60 (R u52 Z2671 52) 60),(R u60 (R u52 Z2671 52) 60)⟩⟩,⟨⟨(R u78 Z263 78),Z3833,Z7435,(R u78 Z263 78)⟩,⟨Z1127,(R Z4955 u15 15),Z1127,Z1127⟩,⟨(R u117 Z1907 117),(R Z5582 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2844 117),(R Z6522 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z515 u15 15),Z4126,(R Z7656 u110 110),(R Z515 u15 15)⟩,⟨Z1317,Z5077,Z1317,Z1317⟩,⟨(R u57 Z2086 57),(R (R Z5764 u106 106) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3183 u30 30) u58 58),Z6812,(R (R Z3183 u30 30) u58 58),(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4408 u120 120),Z7797,(R u78 Z690 78)⟩,⟨(R Z1470 u30 30),Z5328,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2310,(R Z6026 u64 64),Z2310,Z2310⟩,⟨Z3441,(R Z7005 u110 110),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3696,Z7233,(R u4 Z152 4)⟩,⟨(R u52 (R u4 Z989 4) 52),Z4686,(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R Z1764 u106 106),Z5487,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2728 53),Z6374,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3873,(R Z7465 u111 111),(R u4 Z339 4)⟩,⟨(R u23 Z1155 23),(R Z4977 u15 15),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1949,Z5675,Z1949,Z1949⟩,⟨(R u121 Z2933 121),(R (R Z6567 u30 30) u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z546,Z4270,(R Z7681 u64 64),Z546⟩,⟨Z1341,Z5106,Z1341,Z1341⟩,⟨Z2143,Z5802,Z2143,Z2143⟩,⟨Z3244,Z6857,Z3244,Z3244⟩⟩,⟨⟨Z743,Z4494,(R Z7834 u111 111),Z743⟩,⟨Z1533,Z5361,Z1533,Z1533⟩,⟨Z2413,(R Z6086 u110 110),Z2413,Z2413⟩,⟨Z3495,(R Z7030 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3738,(R Z7282 u64 64),(R u68 Z169 68)⟩,⟨(R u53 Z1043 53),(R Z4718 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1805,Z5527,Z1805,Z1805⟩,⟨(R u117 Z2748 117),Z6449,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3954,Z7540,(R u68 Z377 68)⟩,⟨(R (R Z1231 u87 87) u120 120),(R Z5010 u15 15),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z1992,(R Z5704 u120 120),Z1992,Z1992⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z6658 u110 110),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u68 Z587 68),Z4312,Z7707,(R u68 Z587 68)⟩,⟨Z1377,(R Z5144 u120 120),Z1377,Z1377⟩,⟨Z2207,(R Z5834 u120 120),Z2207,Z2207⟩,⟨Z3335,Z6905,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z840 65),Z4533,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u23 Z1564 23),Z5391,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u112 (R Z2506 u110 110) 112),Z6150,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3559,Z7107,Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37692 ok37692)
