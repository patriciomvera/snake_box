import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s24132 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 113258623778862) (lf 90117) (lf 90117)) (node (lf 1466419) (lf 1080990361923141678) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 114358739402766) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8121131061)) (node (node (lf 10403029131) (lf 123154228576340) (lf 10403029131) (lf 10403029131)) (node (lf 1548349) (lf 1117019159478976596) (lf 1548349) (lf 1548349)) (node (lf 123160269340878) (lf 999895884634652698) (lf 123160269340878) (lf 123160269340878)) (lf 210015244697662)) (node (node (lf 99516071190675) (lf 16107044908) (lf 99516071190675) (lf 99516071190675)) (node (lf 5436416069) (lf 1022425977399590938) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642343) (lf 104465416306736) (lf 66528037642343) (lf 66528037642343)) (lf 3440973)) (node (node (lf 810740302977712260) (lf 138553498501216) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 122609573945487) (lf 7674485122781442850828) (lf 122609573945487) (lf 122609573945487)) (lf 16980484325) (lf 3187075))) (node (node (node (lf 1335435) (lf 927840488210939956) (lf 1335435) (lf 1335435)) (node (lf 33538661720085) (lf 1080962874132299828) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571270) (lf 7674638249566820237332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8121147495)) (node (node (lf 112159850864772) (lf 1035945571099918422) (lf 112159850864772) (lf 112159850864772)) (node (lf 12819308721) (lf 9298240003512342544486) (lf 12819308721) (lf 12819308721)) (node (lf 123709890961569) (lf 96767761055776) (lf 123709890961569) (lf 123709890961569)) (lf 3227913)) (node (node (lf 3825410071) (lf 112162266251316) (lf 3825410071) (lf 3825410071)) (node (lf 1663051) (lf 124809335046180) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 127555697705016) (lf 136905372803301) (lf 136905372803301)) (lf 3424599)) (node (node (lf 7046766631) (lf 139654889193596) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192781) (lf 96766418878476) (lf 62128917192781) (lf 62128917192781)) (lf 16175194319) (lf 139647037456389))) (node (node (node (lf 319495) (lf 927853682484691020) (lf 319495) (lf 319495)) (node (lf 4228325415) (lf 8412724216084984234060) (lf 4228325415) (lf 4228325415)) (node (lf 103971162662587912732344344) (lf 990879889018322966) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 66528440295513)) (node (node (lf 3288604689) (lf 1080989263820882020) (lf 3288604689) (lf 3288604689)) (node (lf 13624713411) (lf 1044959917515800588) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 91270471270436) (lf 57731139018789) (lf 57731139018789)) (lf 3244321)) (node (node (lf 14563942553) (lf 126457528238156) (lf 14563942553) (lf 14563942553)) (node (lf 114912724082885) (lf 15235153968) (lf 114912724082885) (lf 114912724082885)) (node (lf 892971) (lf 122060556189758) (lf 892971) (lf 892971)) (lf 3514795)) (node (node (lf 15637881001) (lf 126450682986540) (lf 15637881001) (lf 15637881001)) (node (lf 132506252353741) (lf 7305586271203111387150) (lf 132506252353741) (lf 132506252353741)) (lf 132506789224625) (lf 15301927012))) (node (node (node (lf 1384581) (lf 1008919575154917454) (lf 1384581) (lf 1384581)) (node (lf 16711622837) (lf 9372026966613175435342) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454455960) (lf 103364159832086) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 2072701)) (node (node (lf 3422773267) (lf 1135039055815114757) (lf 3422773267) (lf 3422773267)) (node (lf 1026932878649892996) (lf 1022420479438716948) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731273252903) (lf 96768163708966) (lf 57731273252903) (lf 57731273252903)) (lf 3424567)) (node (node (lf 1318945) (lf 15301640276) (lf 1318945) (lf 1318945)) (node (lf 8117504253868195217548) (lf 124809469542470) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1663147) (lf 14899937368) (lf 1663147) (lf 1663147)) (lf 3539307)) (node (node (lf 26941189349391) (lf 1144013269854748718) (lf 26941189349391) (lf 26941189349391)) (node (lf 680003) (lf 91268994875406) (lf 680003) (lf 680003)) (lf 13651122103079349665842) (lf 112155286667269)))) (node (node (node (node (lf 548875) (lf 117656670355502) (lf 548875) (lf 548875)) (node (lf 12148170899) (lf 1135043453861691438) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 1044957168870948878) (lf 119311441748119) (lf 119311441748119)) (lf 7852564565)) (node (node (lf 11476787339) (lf 125351037140999) (lf 11476787339) (lf 11476787339)) (node (lf 2072765) (lf 1144046255204073556) (lf 2072765) (lf 2072765)) (node (lf 1843297) (lf 999902481704517658) (lf 1843297) (lf 1843297)) (lf 140204243271902)) (node (node (lf 98966046916740) (lf 12080021550) (lf 98966046916740) (lf 98966046916740)) (node (lf 7047094345) (lf 1022413883174158368) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738601) (lf 114361021104176) (lf 66527500738601) (lf 66527500738601)) (lf 3440975)) (node (node (lf 1026919682362613892) (lf 136354743648356) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 122609439662223) (lf 81373255860236) (lf 122609439662223) (lf 122609439662223)) (lf 7584211047) (lf 3416479))) (node (node (node (lf 1597603) (lf 1008905281503756340) (lf 1597603) (lf 1597603)) (node (lf 103915996995749) (lf 9150611980239078457396) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061472918) (lf 103364025614356) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8523800663)) (node (node (lf 79174434898054) (lf 1117010363385823237) (lf 79174434898054) (lf 79174434898054)) (node (lf 12685090977) (lf 9298276037806919712880) (lf 12685090977) (lf 12685090977)) (node (lf 8302034753247350751392) (lf 999902482107170848) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3195149)) (node (node (lf 5972893717) (lf 123157382692916) (lf 5972893717) (lf 5972893717)) (node (lf 614467) (lf 1022413883576811558) (lf 614467) (lf 614467)) (node (lf 136904835899561) (lf 107764756545596) (lf 136904835899561) (lf 136904835899561)) (lf 3227993)) (node (node (lf 3825606697) (lf 123151745138732) (lf 3825606697) (lf 3825606697)) (node (lf 101553310987325458780586000) (lf 103363488743436) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1974385) (lf 1089582))) (node (node (node (lf 1368199) (lf 1035940073407561804) (lf 1368199) (lf 1368199)) (node (lf 4228177943) (lf 9371981929517390020684) (lf 4228177943) (lf 4228177943)) (node (lf 123709622509769) (lf 7010510428015306260502) (lf 123709622509769) (lf 123709622509769)) (lf 13872496543863466033208)) (node (node (lf 10805715087) (lf 1117018060839911524) (lf 10805715087) (lf 10805715087)) (node (lf 8338874188302428700867) (lf 1022401787338113038) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 7231970443788607258660) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375405)) (node (node (lf 10403070090) (lf 139651667968076) (lf 10403070090) (lf 10403070090)) (node (lf 121509793849485) (lf 1022435875017654328) (lf 121509793849485) (lf 121509793849485)) (node (lf 811083) (lf 990900782826569796) (lf 811083) (lf 811083)) (lf 3457381)) (node (node (lf 1400971) (lf 1117018059967332396) (lf 1400971) (lf 1400971)) (node (lf 132506252353681) (lf 990876589946519566) (lf 132506252353681) (lf 132506252353681)) (lf 1085498367919390896) (lf 16107044871))) (node (node (node (lf 1646737) (lf 1035941172919189582) (lf 1646737) (lf 1646737)) (node (lf 16711622809) (lf 1080981565829988436) (lf 16711622809) (lf 16711622809)) (node (lf 190221015138330) (lf 990900779739562006) (lf 190221015138330) (lf 190221015138330)) (lf 208915598770236)) (node (node (lf 14161191059) (lf 1135043454465704056) (lf 14161191059) (lf 14161191059)) (node (lf 98531217821735768226848774) (lf 124809469132820) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563297027211302) (lf 8560118003799113007142) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309881)) (node (node (lf 123156108083344) (lf 16912449620) (lf 123156108083344) (lf 123156108083344)) (node (lf 8707854109071898083468) (lf 124809335406672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8389533805) (lf 3457393)) (node (node (lf 34637770711055) (lf 1117005965339246638) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972369477) (lf 7010591488410552565774) (lf 48933972369477) (lf 48933972369477)) (lf 2007219) (lf 123154362794028)))) (node (node (node (node (lf 1204357) (lf 131950321729582) (lf 1204357) (lf 1204357)) (node (lf 31339638579237) (lf 918833285667848244) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415303) (lf 84672327663636) (lf 135804250415303) (lf 135804250415303)) (lf 16712114405)) (node (node (lf 7453250302387237781643) (lf 136347495596037) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 516143) (lf 9150666042126304673878) (lf 516143) (lf 516143)) (node (lf 193520556703776) (lf 114359544709146) (lf 193520556703776) (lf 193520556703776)) (lf 1148553160883421374)) (node (node (lf 118207768879251) (lf 14362001454) (lf 118207768879251) (lf 118207768879251)) (node (lf 14564270279) (lf 1044959918857977888) (lf 14564270279) (lf 14564270279)) (node (lf 108807751488355205353373736) (lf 127555160834096) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3244369)) (node (node (lf 1035920284480454790) (lf 136354877866086) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8781587041621250719886) (lf 999883789067042828) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8523735143) (lf 3539325))) (node (node (node (lf 303109) (lf 1035926879268028468) (lf 303109) (lf 303109)) (node (lf 134702591025317) (lf 8855365009061525962828) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882133) (lf 108861583835156) (lf 66526426882133) (lf 66526426882133)) (lf 974935)) (node (node (lf 1187857) (lf 1135024762163740679) (lf 1187857) (lf 1187857)) (node (lf 104466222612656) (lf 1022398488668962828) (lf 104466222612656) (lf 104466222612656)) (node (lf 1013430876934635680) (lf 114359947362336) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3326221)) (node (node (lf 10268893333) (lf 136351522422836) (lf 10268893333) (lf 10268893333)) (node (lf 1679437) (lf 1022431475763118118) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 118759872987196) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391835)) (node (node (lf 11879653543) (lf 1144013269854748716) (lf 11879653543) (lf 11879653543)) (node (lf 132505178595533) (lf 114358605185036) (lf 132505178595533) (lf 132505178595533)) (lf 13577312605488510992464) (lf 13691297868))) (node (node (node (lf 598057) (lf 1117004865827602437) (lf 598057) (lf 598057)) (node (lf 3825639465) (lf 963883575726997582) (lf 3825639465) (lf 3825639465)) (node (lf 136903762043033) (lf 91269531746326) (lf 136903762043033) (lf 136903762043033)) (lf 136905641107641)) (node (node (lf 11879456909) (lf 1144039658134208517) (lf 11879456909) (lf 11879456909)) (node (lf 97926090784102505085681668) (lf 1022435872199081998) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474179749) (lf 104464611000356) (lf 128108474179749) (lf 128108474179749)) (lf 3359023)) (node (node (lf 2214780943) (lf 125358150811726) (lf 2214780943) (lf 2214780943)) (node (lf 130306960662733) (lf 124809335242812) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941731) (lf 114362497499206) (lf 1941731) (lf 1941731)) (lf 3408231)) (node (node (lf 33538393350181) (lf 1135043453861691436) (lf 33538393350181) (lf 33538393350181)) (node (lf 8855446076609906966672) (lf 990879888481452046) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 958563) (lf 16912449541))) (node (node (node (lf 7379454317793767374980) (lf 1135020364117164037) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12685041819) (lf 1080987063388209236) (lf 12685041819) (lf 12685041819)) (node (lf 16913268957) (lf 1044957169407819798) (lf 16913268957) (lf 16913268957)) (lf 139104597410012)) (node (node (lf 12013756563) (lf 12080021548) (lf 12013756563) (lf 12013756563)) (node (lf 8486466154191170060422) (lf 1022405086409916438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805189808295) (lf 8560145025396877279270) (lf 135805189808295) (lf 135805189808295)) (lf 3195205)) (node (node (lf 11476967587) (lf 131955757547606) (lf 11476967587) (lf 11476967587)) (node (lf 100949364581849158054887438) (lf 124809469689944) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 7315693645) (lf 3424627)) (node (node (lf 91277957943849737030778894) (lf 126450682986542) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308436063486623764) (lf 8560136005003482988558) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1859795) (lf 136348368306220)))) (node (node (node (node (lf 1204359) (lf 138546786975751) (lf 1204359) (lf 1204359)) (node (lf 29140480991253) (lf 8855364995867386429492) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609976631447) (lf 90169885884436) (lf 122609976631447) (lf 122609976631447)) (lf 16443547829)) (node (node (lf 9887797121270329483268) (lf 139647037456468) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 2089151) (lf 9372026976508780085344) (lf 2089151) (lf 2089151)) (node (lf 123710025179345) (lf 90170691190816) (lf 123710025179345) (lf 123710025179345)) (lf 3547567)) (node (node (lf 117657878806662) (lf 16107044910) (lf 117657878806662) (lf 117657878806662)) (node (lf 15638012101) (lf 1022418281489170468) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404873) (lf 114361557975096) (lf 132506789404873) (lf 132506789404873)) (lf 3424597)) (node (node (lf 1384489) (lf 138554572243056) (lf 1384489) (lf 1384489)) (node (lf 53331750412365) (lf 7674584201973245181964) (lf 53331750412365) (lf 53331750412365)) (lf 8523735087) (lf 3441023))) (node (node (node (lf 1351813) (lf 1116991671687872519) (lf 1351813) (lf 1351813)) (node (lf 9002857884217955877012) (lf 1080976068271833164) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426865737) (lf 14899380244) (lf 66526426865737) (lf 66526426865737)) (lf 17114783975)) (node (node (lf 5435957263) (lf 1117015861816655968) (lf 5435957263) (lf 5435957263)) (node (lf 103366442483872) (lf 1022425976460066828) (lf 103366442483872) (lf 103366442483872)) (node (lf 1892579) (lf 1044957170078908448) (lf 1892579) (lf 1892579)) (lf 3277077)) (node (node (lf 10805780629) (lf 13690896460) (lf 10805780629) (lf 10805780629)) (node (lf 59928551661581) (lf 936845486160740400) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052578913616040) (lf 114361960628286) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3318163)) (node (node (lf 12416524453) (lf 113255335444524) (lf 12416524453) (lf 12416524453)) (node (lf 132506252353743) (lf 127552744914956) (lf 132506252353743) (lf 132506252353743)) (lf 132507191877809) (lf 1089620))) (node (node (node (lf 1384583) (lf 113255335444485) (lf 1384583) (lf 1384583)) (node (lf 66524279119913) (lf 1135020364117213262) (lf 66524279119913) (lf 66524279119913)) (node (lf 1008925627905540248) (lf 999900282412793878) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1121531563521802424)) (node (node (lf 14027202705) (lf 1117019160351539302) (lf 14027202705) (lf 14027202705)) (node (lf 918844288368394372) (lf 1022405086275698708) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8707908163813707907236) (lf 118758262374436) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309873)) (node (node (lf 4228079639) (lf 138552290541646) (lf 4228079639) (lf 4228079639)) (node (lf 121509793800333) (lf 124809335308356) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958091) (lf 14765654096) (lf 1958091) (lf 1958091)) (lf 3309929)) (node (node (lf 90673421238059478307651620) (lf 98961684070446) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839167571) (lf 8560027918612425900046) (lf 5839167571) (lf 5839167571)) (lf 974899) (lf 17046741118))) (node (node (node (lf 2885787659) (lf 1144027563506122759) (lf 2885787659) (lf 2885787659)) (node (lf 104466222563482) (lf 1080989262411497556) (lf 104466222563482) (lf 104466222563482)) (node (lf 123710025162959) (lf 999887088541499418) (lf 123710025162959) (lf 123710025162959)) (lf 1139544861982818492)) (node (node (lf 10182836929063844724740) (lf 14362001452) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4899528773) (lf 124809469149206) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 127554489745446) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211591)) (node (node (lf 1351717) (lf 125359358771296) (lf 1351717) (lf 1351717)) (node (lf 114912858300559) (lf 1859804) (lf 114912858300559) (lf 114912858300559)) (lf 7315497005) (lf 3375481)) (node (node (lf 11216124826914660876304) (lf 139646433132590) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1761367) (lf 104463134605326) (lf 1761367) (lf 1761367)) (lf 2007157) (lf 98959536537605))))) (node (node (node (node (node (lf 548869) (lf 5637521413) (lf 548869) (lf 548869)) (node (lf 434227) (lf 1144040757645852718) (lf 434227) (lf 434227)) (node (lf 12618104419007622332438) (lf 118756785979406) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8389566565)) (node (node (lf 11476770955) (lf 123154362794068) (lf 11476770955) (lf 11476770955)) (node (lf 68723570810925) (lf 1135033558256894036) (lf 68723570810925) (lf 68723570810925)) (node (lf 139653010940118) (lf 96767358402586) (lf 139653010940118) (lf 139653010940118)) (lf 210015244632126)) (node (node (lf 810731505810817156) (lf 16643981356) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 5973286981) (lf 1022431474957811738) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243913) (lf 7674728336952530599984) (lf 62129454243913) (lf 62129454243913)) (lf 3457357)) (node (node (lf 1026913085091496068) (lf 139653010145376) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 131405666967695) (lf 78074720927756) (lf 131405666967695) (lf 131405666967695)) (lf 15906676941) (lf 3219847))) (node (node (node (lf 1597579) (lf 98964972666932) (lf 1597579) (lf 1597579)) (node (lf 64324987297813) (lf 1116991671688134708) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191327264458147414166) (lf 96766955749396) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8121147479)) (node (node (lf 1171471) (lf 1080981565829988357) (lf 1171471) (lf 1171471)) (node (lf 12819308705) (lf 9372026979807314968678) (lf 12819308705) (lf 12819308705)) (node (lf 123709890896033) (lf 999900283083882528) (lf 123709890896033) (lf 123709890896033)) (lf 3260681)) (node (node (lf 5972893719) (lf 113261777895476) (lf 5972893719) (lf 5972893719)) (node (lf 5302231115) (lf 1044959919126413348) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388489) (lf 999903583497863228) (lf 132506789388489) (lf 132506789388489)) (lf 3473751)) (node (node (lf 3288670245) (lf 98959536537644) (lf 3288670245) (lf 3288670245)) (node (lf 62127843418129) (lf 7674674273965792755724) (lf 62127843418129) (lf 62127843418129)) (lf 17114718439) (lf 1089580))) (node (node (node (lf 581639) (lf 112155823800325) (lf 581639) (lf 581639)) (node (lf 4228325399) (lf 8855446073854818779212) (lf 4228325399) (lf 4228325399)) (node (lf 103972048106303450790821912) (lf 999887088273063958) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 66527500640313)) (node (node (lf 5436088337) (lf 1080989262411497479) (lf 5436088337) (lf 5436088337)) (node (lf 14161584323) (lf 15234859020) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 7674638258362913259556) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277089)) (node (node (lf 14564139161) (lf 131955086458956) (lf 14564139161) (lf 14564139161)) (node (lf 121510062301387) (lf 1022420481854636088) (lf 121510062301387) (lf 121510062301387)) (node (lf 909411) (lf 14765506622) (lf 909411) (lf 909411)) (lf 3375461)) (node (node (lf 1400875) (lf 131948912214060) (lf 1400875) (lf 1400875)) (node (lf 123709085556881) (lf 990874390923231246) (lf 123709085556881) (lf 123709085556881)) (lf 1085498367919587536) (lf 15435874309))) (node (node (node (lf 1646725) (lf 1008919575289135182) (lf 1646725) (lf 1646725)) (node (lf 136901614280873) (lf 9298276019115222040654) (lf 136901614280873) (lf 136901614280873)) (node (lf 23220338762) (lf 990896381692985366) (lf 23220338762) (lf 23220338762)) (lf 208915598835820)) (node (node (lf 10134659219) (lf 1135039056419192944) (lf 10134659219) (lf 10134659219)) (node (lf 1630279) (lf 1022425976996937748) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 7010591501604692099110) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473719)) (node (node (lf 1297089471455625232) (lf 15435874388) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8707800064226900869260) (lf 1044959921408114758) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1071986468854513834) (lf 1818844) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3285391)) (node (node (lf 34637904994343) (lf 1008918473160097838) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134467) (lf 7674638246268285353998) (lf 14430134467) (lf 14430134467)) (lf 2023669) (lf 113258623778860)))) (node (node (node (node (lf 548883) (lf 125351036829701) (lf 548883) (lf 548883)) (node (lf 1466531) (lf 1144050653250650158) (lf 1466531) (lf 1466531)) (node (lf 122610110881991) (lf 14899331086) (lf 122610110881991) (lf 122610110881991)) (lf 7852564533)) (node (node (lf 13624270987) (lf 126450682986503) (lf 13624270987) (lf 13624270987)) (node (lf 16980091061) (lf 1135043453861691476) (lf 16980091061) (lf 16980091061)) (node (lf 53332287299617) (lf 103364428267546) (lf 53332287299617) (lf 53332287299617)) (lf 140204243271870)) (node (node (lf 98966248267908) (lf 13690830894) (lf 98966248267908) (lf 98966248267908)) (node (lf 7047159881) (lf 1022431475360464928) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642313) (lf 118759067680816) (lf 66528037642313) (lf 66528037642313)) (lf 3457359)) (node (node (lf 1368103) (lf 138553766936676) (lf 1368103) (lf 1368103)) (node (lf 131406606491791) (lf 6789077436038792790028) (lf 131406606491791) (lf 131406606491791)) (lf 8523751535) (lf 3441021))) (node (node (node (lf 7158066364012550996100) (lf 1026919677798285317) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103916265447589) (lf 9298185932829023305780) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 999903580813508628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1040503)) (node (node (lf 927820697673220230) (lf 1117010364258517078) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12685025441) (lf 9372063014101892137072) (lf 12685025441) (lf 12685025441)) (node (lf 1013431976714764448) (lf 103364830920736) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3244301)) (node (node (lf 3825475609) (lf 125356405981236) (lf 3825475609) (lf 3825475609)) (node (lf 13893214411) (lf 1022424878693253158) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803273) (lf 108864268189756) (lf 136905372803273) (lf 136905372803273)) (lf 3277145)) (node (node (lf 7046832169) (lf 918833285130780716) (lf 7046832169) (lf 7046832169)) (node (lf 101553901283135817486237712) (lf 999903580276637708) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 62129856913489) (lf 1105966))) (node (node (node (lf 1630343) (lf 1035940073541779532) (lf 1630343) (lf 1630343)) (node (lf 11437512784544570687526) (lf 9372026965513663807564) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 136904298930391) (lf 7305658333195195957270) (lf 136904298930391) (lf 136904298930391)) (lf 113643491687329514818043960)) (node (node (lf 11879456911) (lf 1117018059967332359) (lf 11879456911) (lf 11879456911)) (node (lf 1613893) (lf 1022405085873045518) (lf 1613893) (lf 1613893)) (node (lf 130307766132933) (lf 999902482375606308) (lf 130307766132933) (lf 130307766132933)) (lf 3391789)) (node (node (lf 2214813719) (lf 13825114190) (lf 2214813719) (lf 2214813719)) (node (lf 121510062301381) (lf 124809469427768) (lf 121510062301381) (lf 121510062301381)) (node (lf 614443) (lf 14765555780) (lf 614443) (lf 614443)) (lf 3506533)) (node (node (lf 26941055131685) (lf 1117019159478976556) (lf 26941055131685) (lf 26941055131685)) (node (lf 8855446076609906966728) (lf 84671925010446) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1085498367650955440) (lf 16643981317))) (node (node (node (lf 1384601) (lf 1080977167783411717) (lf 1384601) (lf 1384601)) (node (lf 1116994424494424216) (lf 1144031961552699476) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 139103322218701) (lf 114359276273686) (lf 139103322218701) (lf 139103322218701)) (lf 1711436585663037500)) (node (node (lf 10403111059) (lf 1135043453861691399) (lf 10403111059) (lf 10403111059)) (node (lf 127008023109831) (lf 1044959918052671508) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777063) (lf 101166210285606) (lf 131407277777063) (lf 131407277777063)) (lf 3309885)) (node (node (lf 2617548835) (lf 17046683732) (lf 2617548835) (lf 2617548835)) (node (lf 1695823) (lf 124809469624400) (lf 1695823) (lf 1695823)) (lf 7584194637) (lf 3482023)) (node (node (lf 91277957943850287122169894) (lf 1144027563506122798) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 46734814781461) (lf 8560117990604973473806) (lf 46734814781461) (lf 46734814781461)) (lf 2023651) (lf 125353251864620)))) (node (node (node (node (lf 1335429) (lf 136348368306222) (lf 1335429) (lf 1335429)) (node (lf 31339638579221) (lf 8265060178308352278580) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441649815) (lf 87970862596116) (lf 119311441649815) (lf 119311441649815)) (lf 16712114357)) (node (node (lf 1155085) (lf 136347495596039) (lf 1155085) (lf 1155085)) (node (lf 8523341871) (lf 9298239994716249522262) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212121) (lf 14765211674) (lf 123710025212121) (lf 123710025212121)) (lf 3227907)) (node (node (lf 83573018345606) (lf 15033172014) (lf 83573018345606) (lf 83573018345606)) (node (lf 15638012103) (lf 15235022880) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404901) (lf 103366441533496) (lf 132506789404901) (lf 132506789404901)) (lf 3342673)) (node (node (lf 1035920284480454790) (lf 138553901154406) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8781650092566125297806) (lf 999887087601975308) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7449927759) (lf 3359103))) (node (node (node (lf 565253) (lf 1080962875541815348) (lf 565253) (lf 565253)) (node (lf 6936804533563976614036) (lf 9298086866831360507980) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769431) (lf 114359142055956) (lf 66526963769431) (lf 66526963769431)) (lf 17114800375)) (node (node (lf 1140973581) (lf 1144031961552699399) (lf 1140973581) (lf 1140973581)) (node (lf 104466222612640) (lf 1022399588180606988) (lf 104466222612640) (lf 104466222612640)) (node (lf 827491) (lf 118757993938976) (lf 827491) (lf 827491)) (lf 3162383)) (node (node (lf 10805780631) (lf 138550545711156) (lf 10805780631) (lf 10805780631)) (node (lf 44535388921869) (lf 1044959919260631078) (lf 44535388921869) (lf 44535388921869)) (node (lf 8855486620552901755048) (lf 14765490236) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440987)) (node (node (lf 12416524455) (lf 927853678659469356) (lf 12416524455) (lf 12416524455)) (node (lf 114912858316945) (lf 118756651761676) (lf 114912858316945) (lf 114912858316945)) (lf 13577312605488510992432) (lf 13691314252))) (node (node (node (lf 79791760605869320014184452) (lf 1135019264605519877) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8120639541) (lf 1008919572671791182) (lf 8120639541) (lf 8120639541)) (node (lf 136904298930377) (lf 999895884366217238) (lf 136904298930377) (lf 136904298930377)) (lf 136904835801273)) (node (node (lf 14026940557) (lf 1144039658738401380) (lf 14026940557) (lf 14026940557)) (node (lf 97926681115941660810297348) (lf 1044959917650018318) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134705543946405) (lf 990899681167441956) (lf 134705543946405) (lf 134705543946405)) (lf 3408175)) (node (node (lf 4228128791) (lf 126457662455886) (lf 4228128791) (lf 4228128791)) (node (lf 121510062301325) (lf 1044959920737026108) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941707) (lf 14765572166) (lf 1941707) (lf 1941707)) (lf 3424615)) (node (node (lf 26941055082509) (lf 1144050653250650156) (lf 26941055082509) (lf 26941055082509)) (node (lf 8855446076609906933904) (lf 999887087736193038) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 958547) (lf 16912523388))) (node (node (node (lf 1138699) (lf 1135020364721520718) (lf 1138699) (lf 1138699)) (node (lf 12819259547) (lf 1135030259721961556) (lf 12819259547) (lf 12819259547)) (node (lf 138553499295948) (lf 14899396630) (lf 138553499295948) (lf 138553499295948)) (lf 139104597409980)) (node (node (lf 14161240211) (lf 13690830892) (lf 14161240211) (lf 14161240211)) (node (lf 8486466157489772093574) (lf 1022431474689376278) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870068535266394310) (lf 104464745218086) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227973)) (node (node (lf 12013838499) (lf 136353804124246) (lf 12013838499) (lf 12013838499)) (node (lf 12322920481182758551566) (lf 1044959922616074328) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 7315693613) (lf 3473779)) (node (node (lf 1450033) (lf 131948912214062) (lf 1450033) (lf 1450033)) (node (lf 102762974708232082422267924) (lf 103363622961166) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1859763) (lf 138546786959365)))) (node (node (node (node (lf 1335431) (lf 139646432821253) (lf 1335431) (lf 1335431)) (node (lf 33538930286629) (lf 1008905279020630068) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653068487) (lf 7010510426915794632724) (lf 135804653068487) (lf 135804653068487)) (lf 1135043461982748852)) (node (node (lf 79174300680324) (lf 1008923973201428566) (lf 79174300680324) (lf 79174300680324)) (node (lf 12819341497) (lf 9298276029010826690656) (lf 12819341497) (lf 12819341497)) (node (lf 123710025179297) (lf 91270202834976) (lf 123710025179297) (lf 123710025179297)) (lf 3383707)) (node (node (lf 1253401) (lf 16643981358) (lf 1253401) (lf 1253401)) (node (lf 14564335817) (lf 1022420480512458788) (lf 14564335817) (lf 14564335817)) (node (lf 132506789404841) (lf 118759604551736) (lf 132506789404841) (lf 132506789404841)) (lf 3473749)) (node (node (lf 2751782949) (lf 139654083887216) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434573) (lf 90169349013516) (lf 62127843434573) (lf 62127843434573)) (lf 7449731119) (lf 3473791))) (node (node (node (lf 1613957) (lf 1135006070465789957) (lf 1613957) (lf 1613957)) (node (lf 9002857885867424645268) (lf 1135019264605585484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426865689) (lf 127553281785876) (lf 66526426865689) (lf 66526426865689)) (lf 17114783959)) (node (node (lf 2214731789) (lf 1035953267547095140) (lf 2214731789) (lf 2214731789)) (node (lf 1597507) (lf 1022431474018287628) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 14899478560) (lf 1859779) (lf 1859779)) (lf 3326229)) (node (node (lf 12416393365) (lf 117661435084876) (lf 12416393365) (lf 12416393365)) (node (lf 12249124497688531386436) (lf 124809335144496) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909421) (lf 990910678028714046) (lf 909421) (lf 909421)) (lf 3375457)) (node (node (lf 15637749925) (lf 1144027563506122796) (lf 15637749925) (lf 15637749925)) (node (lf 123709085573265) (lf 7674512145478718750734) (lf 123709085573265) (lf 123709085573265)) (lf 132507057856721) (lf 1106004))) (node (node (node (lf 1646727) (lf 113255335444487) (lf 1646727) (lf 1646727)) (node (lf 11511308765289616048152) (lf 1144027563506171982) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117015867454570648) (lf 101165136543766) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 9187586568371679461560)) (node (node (lf 1204243) (lf 1135033558861054054) (lf 1204243) (lf 1204243)) (node (lf 8412634141899923931268) (lf 1022407285298987028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003056068993060733092) (lf 14765293604) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424565)) (node (node (lf 4228079631) (lf 139651802185806) (lf 4228079631) (lf 4228079631)) (node (lf 130305886822541) (lf 15235317828) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958059) (lf 14899871824) (lf 1958059) (lf 1958059)) (lf 3359083)) (node (node (lf 90673421184014633310388236) (lf 1008905279020367918) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 696403) (lf 90169483231246) (lf 696403) (lf 696403)) (lf 811091) (lf 17046757502))) (node (node (node (lf 5033271307) (lf 1144027564110495822) (lf 5033271307) (lf 5033271307)) (node (lf 104466222497946) (lf 1117018059967332436) (lf 104466222497946) (lf 104466222497946)) (node (lf 140202833862871) (lf 87971265249306) (lf 140202833862871) (lf 140202833862871)) (lf 2089087)) (node (node (lf 10182981044251920580612) (lf 15033172012) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 5436416071) (lf 1044959918186889238) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 101166881374256) (lf 1908841) (lf 1908841)) (lf 3260743)) (node (node (lf 55528894341157) (lf 126458870415456) (lf 55528894341157) (lf 55528894341157)) (node (lf 122609573945543) (lf 1859806) (lf 122609573945543) (lf 122609573945543)) (lf 16175177957) (lf 3408249)) (node (node (lf 16174686377) (lf 1080981565829988398) (lf 16174686377) (lf 16174686377)) (node (lf 48934106488855) (lf 7674728318260832927758) (lf 48934106488855) (lf 48934106488855)) (lf 8389599349) (lf 98964972404782))))) (node (node (node (node (node (lf 90119) (lf 8926167086) (lf 90119) (lf 90119)) (node (lf 1482931) (lf 1135039055815114798) (lf 1482931) (lf 1482931)) (node (lf 122610110882003) (lf 122060555796494) (lf 122610110882003) (lf 122610110882003)) (lf 8389566549)) (node (node (lf 13624254603) (lf 125351037140997) (lf 13624254603) (lf 13624254603)) (node (lf 173726931255340) (lf 1144040757645852756) (lf 173726931255340) (lf 173726931255340)) (node (lf 139653010940110) (lf 999900282681229338) (lf 139653010940110) (lf 139653010940110)) (lf 1720444884563640382)) (node (node (lf 83572884127876) (lf 16912449580) (lf 83572884127876) (lf 83572884127876)) (node (lf 7047028805) (lf 1022435873004388378) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642341) (lf 107763951239216) (lf 66528037642341) (lf 66528037642341)) (lf 3490125)) (node (node (lf 8412526037914533249156) (lf 126459138850916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 122609439695047) (lf 6051198665889813790732) (lf 122609439695047) (lf 122609439695047)) (lf 16980484301) (lf 3375485))) (node (node (node (lf 1335443) (lf 963869282075574277) (lf 1335443) (lf 1335443)) (node (lf 93091568025198314593337380) (lf 1144013269855010868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 101165002326036) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 991351)) (node (node (lf 5301985295) (lf 1080981567239487574) (lf 5301985295) (lf 5301985295)) (node (lf 12819243169) (lf 9298276032309361573990) (lf 12819243169) (lf 12819243169)) (node (lf 123709622460577) (lf 101165807632416) (lf 123709622460577) (lf 123709622460577)) (lf 3293449)) (node (node (lf 2214797333) (lf 12080283700) (lf 2214797333) (lf 2214797333)) (node (lf 630859) (lf 11006664740) (lf 630859) (lf 630859)) (node (lf 132506789388457) (lf 104466221613116) (lf 132506789388457) (lf 132506789388457)) (lf 3490135)) (node (node (lf 3825541157) (lf 113254932529196) (lf 3825541157) (lf 3825541157)) (node (lf 62128917192777) (lf 101164465455116) (lf 62128917192777) (lf 62128917192777)) (lf 16040911055) (lf 360455))) (node (node (node (lf 1171591) (lf 1026932871938015237) (lf 1171591) (lf 1171591)) (node (lf 3825524759) (lf 9371972922318135263308) (lf 3825524759) (lf 3825524759)) (node (lf 103972048137830297584074776) (lf 87970996813846) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 13872496543863466164312)) (node (node (lf 5436219409) (lf 1080989263955099748) (lf 5436219409) (lf 5436219409)) (node (lf 13624729795) (lf 1022398488803180558) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 96768029491236) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195173)) (node (node (lf 7969822190145161576596) (lf 136353133035596) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 114912724082829) (lf 1022425979412856888) (lf 114912724082829) (lf 114912724082829)) (node (lf 909387) (lf 14899724350) (lf 909387) (lf 909387)) (lf 3391845)) (node (node (lf 3154485291) (lf 138546787287084) (lf 3154485291) (lf 3154485291)) (node (lf 132505178579089) (lf 999881590177972238) (lf 132505178579089) (lf 132505178579089)) (lf 1085498367919587504) (lf 15436144742))) (node (node (node (lf 1253521) (lf 1026933971449659397) (lf 1253521) (lf 1253521)) (node (lf 136901614280857) (lf 9372062995410194464846) (lf 136901614280857) (lf 136901614280857)) (node (lf 23220338714) (lf 104463671476246) (lf 23220338714) (lf 23220338714)) (lf 1711436585663037500)) (node (node (lf 10403094675) (lf 1144046255204073477) (lf 10403094675) (lf 10403094675)) (node (lf 56630687948871) (lf 1022431474555158548) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798886) (lf 7231952430489609371686) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211577)) (node (node (lf 15100813465) (lf 16107044948) (lf 15100813465) (lf 15100813465)) (node (lf 8707854109071898132620) (lf 15235334214) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 15571058792) (lf 1941613) (lf 1941613)) (lf 3375473)) (node (node (lf 26941189316623) (lf 1008919572671741998) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 8560081961807954444302) (lf 14430134419) (lf 14430134419)) (lf 2007267) (lf 8926167084)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452763508782) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466515) (lf 1144052852273938478) (lf 1466515) (lf 1466515)) (node (lf 135804653084887) (lf 127552879132686) (lf 135804653084887) (lf 135804653084887)) (lf 7852433461)) (node (node (lf 11476885643) (lf 126452897726548) (lf 11476885643) (lf 11476885643)) (node (lf 16980091061) (lf 8855473100950141190230) (lf 16980091061) (lf 16980091061)) (node (lf 193520556769360) (lf 990896381961420826) (lf 193520556769360) (lf 193520556769360)) (lf 140204243140798)) (node (node (lf 1237015) (lf 13825065006) (lf 1237015) (lf 1237015)) (node (lf 13490512069) (lf 1022435873407041568) (lf 13490512069) (lf 13490512069)) (node (lf 108807751456828358694338600) (lf 14765391920) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490127)) (node (node (lf 6912598055) (lf 139653278580836) (lf 6912598055) (lf 6912598055)) (node (lf 8781650092566125297862) (lf 999881590043754508) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7584211023) (lf 3473789))) (node (node (node (lf 106501) (lf 1026919680013271092) (lf 106501) (lf 106501)) (node (lf 103916265447573) (lf 9371972909123995729972) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 104463537258516) (lf 1777753) (lf 1777753)) (lf 7986798679)) (node (node (lf 113259362508934) (lf 1135024762163740677) (lf 113259362508934) (lf 113259362508934)) (node (lf 12416589985) (lf 9372081032898448162936) (lf 12416589985) (lf 12416589985)) (node (lf 1013431976714698912) (lf 990896382364074016) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3260685)) (node (node (lf 5972959257) (lf 126455917625396) (lf 5972959257) (lf 5972959257)) (node (lf 13758980291) (lf 1022425978204897318) (lf 13758980291) (lf 13758980291)) (node (lf 136905372803241) (lf 114361826410556) (lf 136905372803241) (lf 136905372803241)) (lf 3342681)) (node (node (lf 7046897705) (lf 98961684070444) (lf 7046897705) (lf 7046897705)) (node (lf 101553901350691461164236816) (lf 104463000387596) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 62129722695761) (lf 12080021511))) (node (node (node (lf 335889) (lf 1080976068271767557) (lf 335889) (lf 335889)) (node (lf 11437512784544570687510) (lf 9298276018015710412876) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 123709622509721) (lf 990883187553255446) (lf 123709622509721) (lf 123709622509721)) (lf 136905775456473)) (node (node (lf 14026940559) (lf 1135032458745249797) (lf 14026940559) (lf 14026940559)) (node (lf 55531042054213) (lf 936826794463068174) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132901) (lf 103365099356196) (lf 130307766132901) (lf 130307766132901)) (lf 3457325)) (node (node (lf 2214813711) (lf 117661569302606) (lf 2214813711) (lf 2214813711)) (node (lf 130306155323589) (lf 1044959920468590648) (lf 130306155323589) (lf 130306155323589)) (node (lf 13355938164704931299370) (lf 14899773508) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3539301)) (node (node (lf 24741897609229) (lf 1144040757645852716) (lf 24741897609229) (lf 24741897609229)) (node (lf 8265082710607389065360) (lf 6493974567954688507918) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1085497268139327664) (lf 16643981319))) (node (node (node (lf 1646745) (lf 1080977169192976462) (lf 1646745) (lf 1646745)) (node (lf 12819341491) (lf 1026943867054456916) (lf 12819341491) (lf 12819341491)) (node (lf 138553499295948) (lf 118757322850326) (lf 138553499295948) (lf 138553499295948)) (lf 139104664527069)) (node (node (lf 12013723795) (lf 1144052852273938437) (lf 12013723795) (lf 12013723795)) (node (lf 7896134315035445444742) (lf 15234924564) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608413863) (lf 103365233573926) (lf 128108608413863) (lf 128108608413863)) (lf 3350935)) (node (node (lf 3422855203) (lf 123159664394326) (lf 3422855203) (lf 3422855203)) (node (lf 44535523106831) (lf 1044959922079203408) (lf 44535523106831) (lf 44535523106831)) (lf 7584194605) (lf 3359091)) (node (node (lf 91277957943850287122169870) (lf 123151745450030) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933972254741) (lf 101164599672846) (lf 48933972254741) (lf 48933972254741)) (lf 2023635) (lf 131950321729580)))) (node (node (node (node (lf 1597573) (lf 138546786975749) (lf 1597573) (lf 1597573)) (node (lf 33538661834789) (lf 8855355988668131672116) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804250415255) (lf 7231862348601457147924) (lf 135804250415255) (lf 135804250415255)) (lf 16980549861)) (node (node (lf 9887652990688889487364) (lf 138546787287045) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1040447) (lf 9372026971011221946454) (lf 1040447) (lf 1040447)) (node (lf 123710025212113) (lf 14899429402) (lf 123710025212113) (lf 123710025212113)) (lf 3416479)) (node (node (lf 963853893275631750) (lf 15301640238) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14027399365) (lf 1022408385884373028) (lf 14027399365) (lf 14027399365)) (node (lf 136904835916005) (lf 104465953177656) (lf 136904835916005) (lf 136904835916005)) (lf 3375445)) (node (node (lf 126455112851590) (lf 139653412798566) (lf 126455112851590) (lf 126455112851590)) (node (lf 8781650092566125265038) (lf 87970325725196) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7449927727) (lf 3383707))) (node (node (node (lf 1155205) (lf 1116991671687872517) (lf 1155205) (lf 1155205)) (node (lf 9002857885867424759972) (lf 9371873843126332932172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769429) (lf 118757188632596) (lf 66526963769429) (lf 66526963769429)) (lf 16712130791)) (node (node (lf 2214731791) (lf 1026943869403299936) (lf 2214731791) (lf 2214731791)) (node (lf 104466222547104) (lf 1022407284762116108) (lf 104466222547104) (lf 104466222547104)) (node (lf 843875) (lf 122060555943968) (lf 843875) (lf 843875)) (lf 3178773)) (node (node (lf 12416393367) (lf 139650057355316) (lf 12416393367) (lf 12416393367)) (node (lf 42336231399437) (lf 15235072038) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150634525732254580904) (lf 14899707964) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3473755)) (node (node (lf 15637749927) (lf 1008918473160097836) (lf 15637749927) (lf 15637749927)) (node (lf 123709085573321) (lf 14765096972) (lf 123709085573321) (lf 123709085573321)) (lf 13577312605488510795824) (lf 13825531982))) (node (node (node (lf 1187975) (lf 1144026463994478597) (lf 1187975) (lf 1187975)) (node (lf 8120639529) (lf 1035941170838667342) (lf 8120639529) (lf 8120639529)) (node (lf 136904298930329) (lf 96767089967126) (lf 136904298930329) (lf 136904298930329)) (lf 1121531563521933528)) (node (node (lf 11879587985) (lf 1080990363332509798) (lf 11879587985) (lf 11879587985)) (node (lf 125907840311491) (lf 15234875406) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229124) (lf 107763145932836) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457327)) (node (node (lf 4228128783) (lf 131955220676686) (lf 4228128783) (lf 4228128783)) (node (lf 130306155323533) (lf 12617277500) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941675) (lf 14899789894) (lf 1941675) (lf 1941675)) (lf 3457383)) (node (node (lf 33538393350157) (lf 1144052852273938476) (lf 33538393350157) (lf 33538393350157)) (node (lf 8855446076609772716176) (lf 87970459942926) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 974947) (lf 16912449543))) (node (node (node (lf 1006739467) (lf 1135020364117164039) (lf 1006739467) (lf 1006739467)) (node (lf 12819194011) (lf 1144037459110920276) (lf 12819194011) (lf 12819194011)) (node (lf 16913244364) (lf 127553416003606) (lf 16913244364) (lf 16913244364)) (lf 139104597278908)) (node (node (lf 7748434236364146507923) (lf 13825065004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8486466157489704943750) (lf 1022435872735952918) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394278) (lf 14765309990) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342661)) (node (node (lf 11476983971) (lf 138552827412566) (lf 11476983971) (lf 11476983971)) (node (lf 12322920480632667160590) (lf 15235481688) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 8389501005) (lf 3506547)) (node (node (lf 62125695688749) (lf 136347495596078) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308434414017740820) (lf 990896381156114446) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1728691) (lf 138547391594540)))) (node (node (node (node (lf 1597575) (lf 918833288956182580) (lf 1597575) (lf 1597575)) (node (lf 33538930286613) (lf 1026919677798547508) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976533143) (lf 7305658332095684329492) (lf 122609976533143) (lf 122609976533143)) (lf 2023543)) (node (node (lf 918813498284261508) (lf 1026938369496236037) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819341489) (lf 9372026978707803340900) (lf 12819341489) (lf 12819341489)) (node (lf 123710025113761) (lf 7674638256163890004000) (lf 123710025113761) (lf 123710025113761)) (lf 3178761)) (node (node (lf 1677910037) (lf 16912449582) (lf 1677910037) (lf 1677910037)) (node (lf 15638077641) (lf 1022431475628900388) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915977) (lf 14765457464) (lf 136904835915977) (lf 136904835915977)) (lf 3490133)) (node (node (lf 3288670247) (lf 138555109113976) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192783) (lf 7674593209172499939340) (lf 62128917192783) (lf 62128917192783)) (lf 16175194343) (lf 3506559))) (node (node (node (lf 122887) (lf 1135006071070359604) (lf 122887) (lf 122887)) (node (lf 3825623079) (lf 1144026463994544204) (lf 3825623079) (lf 3825623079)) (node (lf 66526963769417) (lf 990876590483390486) (lf 66526963769417) (lf 66526963769417)) (lf 16577781975)) (node (node (lf 3288473613) (lf 1035953267681312868) (lf 3288473613) (lf 3288473613)) (node (lf 4765294659) (lf 1022435872064864268) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 127554087092256) (lf 1859747) (lf 1859747)) (lf 3490079)) (node (node (lf 14563877013) (lf 123158993305676) (lf 14563877013) (lf 14563877013)) (node (lf 100344827885064449117683724) (lf 1044959919931719728) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893027) (lf 999917877283455038) (lf 893027) (lf 893027)) (lf 3408225)) (node (node (lf 12416589993) (lf 123151745450028) (lf 12416589993) (lf 12416589993)) (node (lf 132505178595473) (lf 8559955861018387841038) (lf 132505178595473) (lf 132505178595473)) (lf 132507057856689) (lf 14362402902))) (node (node (node (lf 1187973) (lf 113258758045774) (lf 1187973) (lf 1187973)) (node (lf 12416622761) (lf 9371981930616901648462) (lf 12416622761) (lf 12416622761)) (node (lf 1117012018962432152) (lf 990895282181341206) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1121531562716496056)) (node (node (lf 1543675923) (lf 1144040757645852677) (lf 1543675923) (lf 1543675923)) (node (lf 1026930679425286276) (lf 1022413882368851988) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074083391570215076) (lf 14899511332) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522869)) (node (node (lf 4228046863) (lf 14362001492) (lf 4228046863) (lf 4228046863)) (node (lf 130306960629901) (lf 1022431477910601798) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859787) (lf 127557308317776) (lf 1859787) (lf 1859787)) (lf 3391851)) (node (node (lf 90673421238057828838834188) (lf 1026919677798285358) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5704933395) (lf 7674593210272011567118) (lf 5704933395) (lf 5704933395)) (lf 811059) (lf 8925855788))) (node (node (node (lf 5033385995) (lf 117656670355540) (lf 5033385995) (lf 5033385995)) (node (lf 103366039781530) (lf 1144039658134208596) (lf 103366039781530) (lf 103366039781530)) (node (lf 140202833862863) (lf 90170288537626) (lf 140202833862863) (lf 140202833862863)) (lf 210015244697710)) (node (node (lf 83418980840614172431630340) (lf 15301640236) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 5973286983) (lf 15234940950) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243941) (lf 999902483180912688) (lf 62129454243941) (lf 62129454243941)) (lf 3342663)) (node (node (lf 88253503491431971867082756) (lf 131956428636256) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912858267791) (lf 15571116136) (lf 114912858267791) (lf 114912858267791)) (lf 16980517101) (lf 3424633)) (node (node (lf 16174686353) (lf 1144031961552699438) (lf 16174686353) (lf 16174686353)) (node (lf 12618104419557713788998) (lf 107761669537806) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 8121131109) (lf 112159112134702))))) (node (node (node (node (node (lf 155659) (lf 117653515911173) (lf 155659) (lf 155659)) (node (lf 12148170915) (lf 1144046255204073518) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 14765113358) (lf 119311441748167) (lf 119311441748167)) (lf 8389566517)) (node (node (lf 10403045515) (lf 125353251864660) (lf 10403045515) (lf 10403045515)) (node (lf 1548469) (lf 1117024657037197396) (lf 1548469) (lf 1548469)) (node (lf 139652943757518) (lf 101165404979226) (lf 139652943757518) (lf 139652943757518)) (lf 140203773386943)) (node (node (lf 810731505810817156) (lf 17046683692) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 5973352521) (lf 15234973722) (lf 5973352521) (lf 5973352521)) (node (lf 66527500738633) (lf 108863462883376) (lf 66527500738633) (lf 66527500738633)) (lf 3408207)) (node (node (lf 1026919682161262724) (lf 131956697071716) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 122609439694991) (lf 7674512144379207122956) (lf 122609439694991) (lf 122609439694991)) (lf 1957999) (lf 3391869))) (node (node (node (lf 1597587) (lf 963869285229969460) (lf 1597587) (lf 1597587)) (node (lf 93091568007182266614972436) (lf 8855446060660679245876) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076770979996205891734) (lf 999902481301864468) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8523800679)) (node (node (lf 81605370723237347941498886) (lf 1080981567373705302) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12685090993) (lf 9372063008604333998182) (lf 12685090993) (lf 12685090993)) (node (lf 1013431976714764496) (lf 990895282852429856) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3326217)) (node (node (lf 3825410069) (lf 117659824472116) (lf 3825410069) (lf 3825410069)) (node (lf 647243) (lf 15235055652) (lf 647243) (lf 647243)) (node (lf 136904835899593) (lf 999906882032795708) (lf 136904835899593) (lf 136904835899593)) (lf 3211609)) (node (node (lf 7046766629) (lf 5637521452) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192721) (lf 999902480764993548) (lf 62128917192721) (lf 62128917192721)) (lf 17114718415) (lf 1105964))) (node (node (node (lf 1237127) (lf 1026932874152804428) (lf 1237127) (lf 1237127)) (node (lf 4228276263) (lf 9298194953222417596492) (lf 4228276263) (lf 4228276263)) (node (lf 103972048137830297449857048) (lf 90170020102166) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 13872496543863466164280)) (node (node (lf 9731956877) (lf 1117018059967332357) (lf 9731956877) (lf 9731956877)) (node (lf 14161600707) (lf 1022399588314824718) (lf 14161600707) (lf 14161600707)) (node (lf 107598382910851810972958756) (lf 101166076067876) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3227941)) (node (node (lf 1269787) (lf 138552156323916) (lf 1269787) (lf 1269787)) (node (lf 112713566560397) (lf 1022431476971077688) (lf 112713566560397) (lf 112713566560397)) (node (lf 909355) (lf 127556100358206) (lf 909355) (lf 909355)) (lf 3424613)) (node (node (lf 1400995) (lf 139646433132588) (lf 1400995) (lf 1400995)) (node (lf 132506252353737) (lf 82472901722126) (lf 132506252353737) (lf 132506252353737)) (lf 8892402629997261095088) (lf 16107044869))) (node (node (node (lf 1384593) (lf 1026933973664432206) (lf 1384593) (lf 1384593)) (node (lf 16711622825) (lf 9372081009808703979598) (lf 16711622825) (lf 16711622825)) (node (lf 23220273178) (lf 107762206408726) (lf 23220273178) (lf 23220273178)) (lf 208915598835772)) (node (node (lf 12013707411) (lf 1135043453861691397) (lf 12013707411) (lf 12013707411)) (node (lf 98530627489893313900199942) (lf 1022435872601735188) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214755541699262988326) (lf 990893084231794726) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3277113)) (node (node (lf 15100813457) (lf 16643981396) (lf 15100813457) (lf 15100813457)) (node (lf 8707854107422429315212) (lf 1022435876628267088) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194661) (lf 15571075176) (lf 7584194661) (lf 7584194661)) (lf 3408241)) (node (node (lf 34637904994319) (lf 1080977167783411758) (lf 34637904994319) (lf 34637904994319)) (node (lf 117661905731730) (lf 96766553096206) (lf 117661905731730) (lf 117661905731730)) (lf 2007251) (lf 5637505031)))) (node (node (node (node (lf 1138821) (lf 131948911902725) (lf 1138821) (lf 1138821)) (node (lf 1482805) (lf 7600977391653600460852) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 82473304375316) (lf 122610110881943) (lf 122610110881943)) (lf 16980582645)) (node (node (lf 13624369291) (lf 131948912214021) (lf 13624369291) (lf 13624369291)) (node (lf 1564735) (lf 9150621006130030886998) (lf 1564735) (lf 1564735)) (node (lf 193520556769312) (lf 104463939911706) (lf 193520556769312) (lf 193520556769312)) (lf 140203706269886)) (node (node (lf 712727) (lf 688174) (lf 712727) (lf 712727)) (node (lf 14027399367) (lf 124809469231136) (lf 14027399367) (lf 14027399367)) (node (lf 108807751488355205487591464) (lf 14899609648) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3211601)) (node (node (lf 92370185240710) (lf 131956831289446) (lf 92370185240710) (lf 92370185240710)) (node (lf 8191291231262545068174) (lf 82472767504396) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7584210991) (lf 3506557))) (node (node (node (lf 172037) (lf 1026919677798285319) (lf 172037) (lf 172037)) (node (lf 101716973625493) (lf 927853679062138956) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 107762072190996) (lf 53332287348821) (lf 53332287348821)) (lf 974951)) (node (node (lf 113259295359110) (lf 1135024762768031830) (lf 113259295359110) (lf 113259295359110)) (node (lf 855787295642878112) (lf 1022395190134030348) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1013431976446263456) (lf 104464342564896) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3293453)) (node (node (lf 5973155865) (lf 131953475846196) (lf 5973155865) (lf 5973155865)) (node (lf 13758980235) (lf 936839988602601510) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063176) (lf 999917877149237308) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359067)) (node (node (lf 11342766245) (lf 1008905279020367916) (lf 11342766245) (lf 11342766245)) (node (lf 123709085573325) (lf 107761535320076) (lf 123709085573325) (lf 123709085573325)) (lf 62129454063665) (lf 12080701492))) (node (node (node (lf 335897) (lf 1080976069681348684) (lf 335897) (lf 335897)) (node (lf 1515577) (lf 9372081008709192351820) (lf 1515577) (lf 1515577)) (node (lf 136903762043081) (lf 8560036930209727168534) (lf 136903762043081) (lf 136903762043081)) (lf 136905641238745)) (node (node (lf 10805715085) (lf 1135032459349426276) (lf 10805715085) (lf 10805715085)) (node (lf 55531042086981) (lf 1022431474152505358) (lf 55531042086981) (lf 55531042086981)) (node (lf 134705812644005) (lf 999903581887250468) (lf 134705812644005) (lf 134705812644005)) (lf 3522861)) (node (node (lf 4228128795) (lf 123159127523406) (lf 4228128795) (lf 4228128795)) (node (lf 114912724033677) (lf 15235219512) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958125) (lf 127556503011396) (lf 1958125) (lf 1958125)) (lf 3359079)) (node (node (lf 33538124898317) (lf 1144046255204073516) (lf 33538124898317) (lf 33538124898317)) (node (lf 8855378520966094717072) (lf 7674566188674247294990) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 974965) (lf 16644104312))) (node (node (node (lf 1646761) (lf 1117005966212005966) (lf 1646761) (lf 1646761)) (node (lf 12819341467) (lf 1035951066443415636) (lf 12819341467) (lf 12819341467)) (node (lf 15034196172) (lf 14765178902) (lf 15034196172) (lf 15034196172)) (lf 139104664395965)) (node (node (lf 14161207443) (lf 376876) (lf 14161207443) (lf 14161207443)) (node (lf 8486430125394151096454) (lf 1022401787874983958) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 990896382766727206) (lf 131407143297191) (lf 131407143297191)) (lf 3547567)) (node (node (lf 11208532131) (lf 125358687682646) (lf 11208532131) (lf 11208532131)) (node (lf 12322920481182758551622) (lf 15235416144) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 8389501029) (lf 3391859)) (node (node (lf 91277957943850287122137102) (lf 125351037141038) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12544308436063486623812) (lf 990895281644470286) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2023603) (lf 136347495268357)))) (node (node (node (node (lf 1138823) (lf 138547391594542) (lf 1138823) (lf 1138823)) (node (lf 33538661834773) (lf 9298077846437966217268) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609976631495) (lf 999889287162134548) (lf 122609976631495) (lf 122609976631495)) (lf 16980549813)) (node (node (lf 9887797105876965343236) (lf 139646433132549) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8523341871) (lf 9298276023513268551766) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212065) (lf 127553684439066) (lf 123710025212065) (lf 123710025212065)) (lf 3514795)) (node (node (lf 117657945956486) (lf 15435874350) (lf 117657945956486) (lf 117657945956486)) (node (lf 14564270277) (lf 1022413883442593828) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803303) (lf 108863999754296) (lf 136905372803303) (lf 136905372803303)) (lf 3391829)) (node (node (lf 126455045701766) (lf 136355548954736) (lf 126455045701766) (lf 126455045701766)) (node (lf 1712209) (lf 7231862344203410636812) (lf 1712209) (lf 1712209)) (lf 8523735119) (lf 3408255))) (node (node (node (lf 1220741) (lf 1116991672560844852) (lf 1220741) (lf 1220741)) (node (lf 9002857885867424759956) (lf 963882476215369804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332377) (lf 14765162516) (lf 53332287332377) (lf 53332287332377)) (lf 16712130775)) (node (node (lf 3288473615) (lf 1080987064797626464) (lf 3288473615) (lf 3288473615)) (node (lf 104465954111648) (lf 1022418279878557708) (lf 104465954111648) (lf 104465954111648)) (node (lf 1876195) (lf 14765260832) (lf 1876195) (lf 1876195)) (lf 3195157)) (node (node (lf 14563877015) (lf 113263388508236) (lf 14563877015) (lf 14563877015)) (node (lf 44535388872717) (lf 1022418282294476848) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579047833768) (lf 127555966140476) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490139)) (node (node (lf 11879653541) (lf 1080976068271767596) (lf 11879653541) (lf 11879653541)) (node (lf 132505178595529) (lf 14899314700) (lf 132505178595529) (lf 132505178595529)) (lf 132507192074417) (lf 688133))) (node (node (node (lf 1253511) (lf 1144026464598868044) (lf 1253511) (lf 1253511)) (node (lf 8120639513) (lf 1117005965339295822) (lf 8120639513) (lf 8120639513)) (node (lf 1117015867454570696) (lf 990893083158052886) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1121531563521933496)) (node (node (lf 14027071633) (lf 1080990363466727526) (lf 14027071633) (lf 14027071633)) (node (lf 125907840344261) (lf 1022401787740766228) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229092) (lf 114360215797796) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522863)) (node (node (lf 1812127759) (lf 136353267253326) (lf 1812127759) (lf 1812127759)) (node (lf 130306960629957) (lf 15235252284) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958115) (lf 127556637229126) (lf 1958115) (lf 1958115)) (lf 3506535)) (node (node (lf 33538124849165) (lf 918833285130780718) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 7674584203072756809742) (lf 1728595) (lf 1728595)) (lf 974931) (lf 16912539772))) (node (node (node (lf 1812045835) (lf 1144027563506122757) (lf 1812045835) (lf 1812045835)) (node (lf 104466222563498) (lf 1035953265466703956) (lf 104466222563498) (lf 104466222563498)) (node (lf 138553499295948) (lf 990879889286758426) (lf 138553499295948) (lf 138553499295948)) (lf 139104060407996)) (node (node (lf 1220629) (lf 688172) (lf 1220629) (lf 1220629)) (node (lf 1646665) (lf 122055857823766) (lf 1646665) (lf 1646665)) (node (lf 9076843046387410583718) (lf 14899527718) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162439)) (node (node (lf 12013854883) (lf 139652339056726) (lf 12013854883) (lf 12013854883)) (node (lf 122609573945547) (lf 127558584336488) (lf 122609573945547) (lf 122609573945547)) (lf 8389500973) (lf 3252619)) (node (node (lf 11216124826914795094032) (lf 138546787287086) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544308436063486509076) (lf 8560145012202737745934) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1108019663920054450) (lf 139646432804869)))) (node (node (node (node (lf 1204363) (lf 927840484519739397) (lf 1204363) (lf 1204363)) (node (lf 31339638464533) (lf 1035926877187506228) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068439) (lf 91269397528596) (lf 135804653068439) (lf 135804653068439)) (lf 8523817079)) (node (node (lf 112159649513604) (lf 1026938369496236039) (lf 112159649513604) (lf 112159649513604)) (node (lf 12819341473) (lf 9372063007504822370404) (lf 12819341473) (lf 12819341473)) (node (lf 123709890961617) (lf 999895885037305888) (lf 123709890961617) (lf 123709890961617)) (lf 3211529)) (node (node (lf 2214797335) (lf 17046683694) (lf 2214797335) (lf 2214797335)) (node (lf 15638143177) (lf 1022435873675477028) (lf 15638143177) (lf 15638143177)) (node (lf 136904835915945) (lf 14899675192) (lf 136904835915945) (lf 136904835915945)) (lf 3408215)) (node (node (lf 3825541159) (lf 139654620758136) (lf 3825541159) (lf 3825541159)) (node (lf 62127843418185) (lf 7674638245168773726220) (lf 62127843418185) (lf 62127843418185)) (lf 17114734831) (lf 138547525812229))) (node (node (node (lf 188423) (lf 1144013270325116980) (lf 188423) (lf 188423)) (node (lf 3825623063) (lf 9371909871923351961676) (lf 3825623063) (lf 3825623063)) (node (lf 66526963769369) (lf 84672461881366) (lf 66526963769369) (lf 66526963769369)) (lf 2039929)) (node (node (lf 5435957261) (lf 1080989262411497477) (lf 5435957261) (lf 5435957261)) (node (lf 13356277955) (lf 124809469067276) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 6789149506826970382372) (lf 1876069) (lf 1876069)) (lf 3211553)) (node (node (lf 12416458905) (lf 125358016593996) (lf 12416458905) (lf 12416458905)) (node (lf 12249124496039062568972) (lf 11811971120) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893003) (lf 118760007204926) (lf 893003) (lf 893003)) (lf 3490145)) (node (node (lf 15637815465) (lf 125351037141036) (lf 15637815465) (lf 15637815465)) (node (lf 132505178579145) (lf 81373390077966) (lf 132505178579145) (lf 132505178579145)) (lf 132507057660081) (lf 15301910628))) (node (node (node (lf 1253509) (lf 963883579015348302) (lf 1253509) (lf 1253509)) (node (lf 12416622745) (lf 9298239990318203011150) (lf 12416622745) (lf 12416622745)) (node (lf 9150593986187843141784) (lf 999902481436082198) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1121530463204868280)) (node (node (lf 1812111379) (lf 1144040757645852679) (lf 1812111379) (lf 1812111379)) (node (lf 1026932878448541828) (lf 1022418280415428628) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 127554355527716) (lf 1892455) (lf 1892455)) (lf 3408183)) (node (node (lf 1288063580436119566) (lf 15033172052) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 8707854109071898132676) (lf 1022435875957178438) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859755) (lf 14765719640) (lf 1859755) (lf 1859755)) (lf 3457387)) (node (node (lf 26941189349415) (lf 1080962874132037678) (lf 26941189349415) (lf 26941189349415)) (node (lf 712787) (lf 8560036925811680657422) (lf 712787) (lf 712787)) (lf 679987) (lf 98964972404780))) (node (node (node (lf 9597722763) (lf 117653516222471) (lf 9597722763) (lf 9597722763)) (node (lf 104465551409306) (lf 1080990361923141716) (lf 104465551409306) (lf 104465551409306)) (node (lf 140202699579599) (lf 91269800181786) (lf 140202699579599) (lf 140202699579599)) (lf 1720444884563640382)) (node (node (lf 10182981059645284720644) (lf 15435874348) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 7047028807) (lf 1022405086678351898) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755045) (lf 103365904662576) (lf 66527500755045) (lf 66527500755045)) (lf 3375437)) (node (node (lf 88255274414891845003001860) (lf 136354475212896) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 131406606508239) (lf 5460875833932270125068) (lf 131406606508239) (lf 131406606508239)) (lf 16175177933) (lf 3449251)) (node (node (lf 131953274978448) (lf 1026943867054456878) (lf 131953274978448) (lf 131953274978448)) (node (lf 12618104419557713788950) (lf 108861181181966) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 8121131093) (lf 113254932529157))))))
set_option maxRecDepth 524288 in
private def p24132 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaa75dccab1a5a122c6984447825200cc2234eb986ee12541e64eb78b22139275ac5e50bd61952759c08b015537062cc80a51b2e37040f84eb18c22148432a41d98ae605ec0ec4e398c6e168425c85171c713abe02584228d0b165431386849d5b2fe40f28cf28cbf18dc21285e70cb1197632e85e30cbd3aae73484b09d530f947524e6988a639a2753c137026a1962752c451084d3a8e2d0832b07253a8622884229d3f016400d81849d3b31dc620815717a13a6e00b801902913a662d083b10b91116e313859108b53a5e17a87429d2b12d42ca862f1d29373e6e787869d2b06342724c4b831a312a749c5e7081219626f2c5990c5637943c24e918c0615bc3324e8789723a1a747c6331ce11b363b586cc9d1b3334614821f1a253a2e1938d689d1316841dc83949897043c1728c4a9d0f145c31a8e6e9d0b16841dc85c89d07145c740c59d0b8939fe1ef84648e171dac385444787da111a73ec4070bed39ee25281689cf3156c2e44e7788f212ba368c7950da139d60cd8b329ce716841dc85c29ce3167c3454ce98b3e339614c868a997f00e401d8cbf19d213046724e6f8b3a13d23a9c6370896195226ac4b709a91c263a9877f0e111356308852109a91d263b587488d431ddc35080529c97392c0294e6d8e8e1dfc3c54e6b826a01c272dce5b088939a622a80708edf1e243b785e0888f111c07d8e678e4e1ade3c186b6888f0c0c2234e6580a6025472a869e8e531ca43bb8e638d82058a6dcc13702251aa66dc86a89cc3115472fc3c900e13976342824d0f321b863bf86e08f03182c3b8c77f0ee21782359c7810d65396e39487770d813966313859107220b8c3428dd309c5395e31683fd1b9a138a387c70f1cab1e0c3544e53828203540384e5186361952727c49f08e11a8e02986a30e55392e72586a09c9b1ca4725c7770e211b1e3bb86c69c9303340384e47828601c2722c1fd03f601c2721cd690c0a14fc3314e418c72168c3454e3f9c3e1a2a390c77f0e411c363a0870c9c7b130466e4e3b8dc61d563b587549c730bac2794d8d851236326e7c7890e791cc625a8dce8d2b1cc434a87971ae938de14a8d749c6b189c2c8867c9c670b942714e31810e05226c7cd8f04ed38be2be86729c5b0ec41c84e2b864e38a61ef84629b1b19d433b85e91b19389e35180529c4b029460546e98e721ba2711c3df07fd38862bf85c29c3f17bc13b4e1d8b1619f23afc75f0a99386e2cf86889c33043c6394e178c761a2270ac6051445384e34a87869c230c946b44dd9864a15d46ec4e059c0a1c82397c7950e5d383e034806d02d11e4e2cb86828e7f167c347469b8f261e5c34d86950f0a1cc470746978d2e1cfa6dfc0531b7e096a707c46708ca14fc2e986629c1b03ac08c4e0b8b16365a6eac4731ac5116e2bb8dd488af115c036845a98930a440c68c4888530a643464423885217b42114e098b3218ac703c2930cfd33be0c68cee9c0b1dfc3cc4e038c4e164433f44e9896a13a2700c4b90b4a0bac31e84f89bff06d40d784d6832312e425e81909bfb35ac33e475b8d361d6c2a6466b8cd615343c287950eb51cde34b87369bf715d46bf4df98b2e37be6f787309aff37e433187850d361cbc3c98d7e9bf30c9c2cb85cf0ba619f46fbc3d108c537d63c487309be719f41e8c3d10e6137c601381489bdf0f446cb4ded89fa13926e9cdd30f3137ae25d84bd005537a6314867c8e071dac3814de788d6161433b4de58d361e4c33f4de38b6637863c387890ecd377e17a87649bbb15b46e885b30da21e543b24ddb8c06198a6ecc7970d2a1cc43c9869b0f0a198c2e984629baf162c33f4dd58cd2370e3c2869b0f2619f236bcdc30f251a6634c86d69ba71dfc3a94dd1838a07d40f5475d8eba15326e7c2e509d137363aa876b0e45372e3428dc103d537262a0854b0b6a07841b94dc787b20ff26e2c72f1b871e543c246d58ed61b526e0c6d50ed61e6a6dfc6e70d471d8c3514dbd857e0bba11dc039035e05bc0c24233846617a411d4dbb809206c40c74db98f061afa074c0e901ce17da6dbc20504ed36d6202840d0bed36ce01b813b00e1369627683131b4936c60b781830302186411b4daf82de060a6d6c37709320f32162c2c51b5a0bcc178837b057e0d7a6d6c30d061e0d7a162c385058936ae2d28da98656158a6d2c0491b49040e07281029b4f039409d81029b4b064c01482f0882f106c20b85f69b47012c18980709b4332f42d78cb09b3f0a84650409b806a026a6cec2a3055a3402362c7830d8900160d7804902de064a000c009000a000402982e70d3a1bde3c086f69b37160430a86729b33099c13480709b2f18ac14a86849b2b0c740384d9381c604226c8c06508b10f4634a879687970f2c03483d09b1f17a43394d738966182c2b98d729b1b155413b4d8b8b0a11ba6c4c2050471361e39783db059e1a6c38a83ee9b0b12dc26a4d8384f209ec2f48d818aaa19e26bfc597064e19f42eb84629afb098411b4d7b862e19526bcc2f50e7535de3038577050619926bac62b0d0135ce0bd84c89ae31cbc398869b0d2a1e143cb8d6f8cc614ec33e4d6d8d021e5c34a8731064a15e46b685db08c535b62cc81c50cfe35ae2a687970ebb1e243ae4d6987b6118a298c2bf061a184416e42f58f2a1e4a162c2c505e914be297806f0a61) (q (ReplayFast.packedGroup 6 0x166c6e04f9f839209ea7cec6250c92094c4974f9b814a166c0f64f9981da09e27cbc6a50f093c6e3128f1a9afb184c6be4f9587be0f6c5344f93821e18c47114f91864e02942cd83729f1f04dc08b4f8d836606527c5c06700d605a271fc54f0aaa38fa7c4c5e30bd21a2c7c3c55b04ed3e1603283d49f07081411b4f818266044a7bfc6b70d393df62c182dc9df7181477d8dc51c213dee10285f684271c643a3877107e2084c3244f79861206b41d5ce4b07553da630f8f689d873b0c3cb4ddb8ade376a7bbc089015d3dd6041809a9adf0f6c6b745158c6a14527b9c2eb07193dc61438db69edf17dc16182d88d1318e42d186889edb0f7c3148f698bf635c66b884630a7e15146e1cdc30cc5381630687709adf18147218d7108c61e5c7b443ff9c0a0ffa39ec73d0e76384c17a8d6e9ed70bd42318f698a8a19f27b3c7350e92130a7b2c4fb0ca93d6e27d82e309e5145628a8f5a9ec71cdc2324f5b89e613dc2a78dff1eb53d8627d842d0c893d7e36b86649ebb05cc0c04f5b831e05bc26b4f5983160b8c27c4f57857e0bb2771cee30f1d3d560a583fe9e73198c3c287258e5e118a2f0c7250bc13c5e2fd86231e2e10c46b482e30e663ce42794f538bfa0f7c2188f2e8ce311ac3384f51863e13ca7a4c6031e913d3e2b78d7e9e9b052c6324f4b836a063a7a4c56f1de53d1e1f68c389e8b181477d4f4385a21bb40294f4186220c4c32a4f3f8e1a1dca79ec08b07213cee32286fb0ef13ce63a384fb0c893cde3318e130e3d0b5e2c182d71b093cd63b787969e67093c11a4f318e6e1782787c5811e1d3cbe1678eb89e5b021c0544f2b9c261dea794c37d1aa93c9e0758f25826a044a791c3bb095d3c860b38d989e3f07042994f1d8bfa13fc3234f1b8bf610d4721877b0c911d5e6fa8e8a8e1b0c9c1ef87510eae37d4386872508d20dd40ab84029e3337d42314f1787be10c46b483fd0e421cca78ac13b020d1b6604380ae83ef1a7c36c81f69c6715c47194eb99d723842789c7971bea3842788cdc50cc9390e6fa8e131c853c3e30a8d849e1b18dc03584510cba395c32c46718b0a19c2785c08701553c26250865c9e0f0ebc195838c9e0b18cc3444f0389863c061f78eff8e3a1d2a77ec46f0ce13bee2ba86629df30a246cd4ef78bf63bd62ba8ee11de737143314ef1819a02b2777c70b0e693bb62c286729dd7169c70b4ee981ae05a2773c14d09213b96205845e9dc71a5c2464ee187be3b7e19284629dbb13ec17184e29db7169c23e86889db332540a58c729daf2f540a98bc69dab058415b4ed38c1e195a768c1bf0a653b3e19384629d730fbc75bc7190e653aa607581129d4b17fc21a86449d2703140fcc69f0db207e2730c42308420f940894e578c2214ca719c2cf098537960db81809bbb054465d4dd18c66169c3444dc9819602b26e0c1c50ebd0e3e2ac838e9b630afc1784dad864a1d7a6cfc4310c891e561488de48f13166c6e4408b808a022a3c1c4b51cad1dfe1e38e608efb07d46ee4777807236c23bac2911b811dce3168e32858b012c162476d86863ae23b5c4b51d6d04460888ea88ed317b474947638c6e3a923b0c58f1ba11d3e18d8dac8e8b0a8c6cf44e7896a139a261c4b3098503e601780f889c712d4271417f806205fa0bec03102f90b4601982d085a700cc1694095805a025204bc02d012d0266016809881fb00bc07e40a7807a029a07fc02f01fd03ee01780fa85cf010c17342e980860ba2272c4b509c91b2e3c486ca8e2f1e2438b47418f121d12352c7950d491bee3ca874e8d5b1d8c35646f38ec61bea006c77700191bbe3bb86f28dbb1bbc36e46cf8dde1b3a392c7410e491c763a0871c8e0b1d0438246bd8e821af23afc76b0ebd1d663b587688e8f1dfc3be46db8efe1b6a38cc77f0e311bd63bf87468ddb1bb437a472d8dda1cb2389c6ed0e251bf637686fc8e731ce43ac46eb8e721baa36cc7390db11bc63c186f08bc31dd42f046a78ee61782352c76d0bc115363b0854c80a71a9c029469f8d4a014a34ec69f00a51a4e34e8052801b1a4c0064ded8b1212d46f644c589661312263c4b3098d132625984c89d6701147594db9808e36e2737c4b91cdd3a8e1d88ea29d3315fc74c4ecd81a2026a6ffc4b71bfd36f60258dbc9c1b011c7064daf835e36ba6d3c0371b4d36960da8da4820700dc0814ecb8102026a0c7c049031d064e0248192832f01240cb42f180960bc2177c04b05dd0bb602582ec85e7012c1794195809206520c1c0390305027e01a809e859312ec1644109806e0422082c037020902be02280ae89f312e427c4d93806e364a08ac047022904660238118822f011c08b40ad808a02b2054c045015102ae02280aa813b00d404e40a1806a0282083c037020d044e0238112821700dc08544d7896e135a26dc4b709b513de25c84f689eb12e427a44f3897213ca0c0c0390301062601c8188830b00e40c241878072061a16dc03b05b50b6601d82d885bf00ec16f42dd80760b72170c03b05c1136625b84d889bb12dc26e4e9f80723a7a26ac57b09a9064602481908a6300ec2984ec983aa07445cd408b8152022404585629d8f014c07c86b70d3d1e1e3c487870cc93b16322877b1d871e243c386629d8306342808cf8858f0bc425d82c70bed3afe2af81c9038e17dc75ec3e307ca) (ReplayFast.packedGroup 6 0x195431a8916a113162c33e87971c2641f448e82891c7e247c30f858b0cfa1e643a390ab0a0a4222855c61f0e4a244c7998645086a243a854c08104f53d1e71f891e9b5712e46d54d4d9a9a3d1c6b050a78b4e3392852c2cb0985428e3cc87470c89426e83f84c48e4b1c9430a8915121e0a246f3890b059e15c4307891b213612cc30b89091e660f6c85184c9211e1d0a851c17b11dd1c963928919214315f484c509f8a2616742e14f67889a12ba70bc59f1c2d1c96392891b0ce2242c799856b0512366c48a8505121e0b3c1ed83251ecd426e310909b122d427632183eea137188c30f8911123e11ec34447258e4a42661448672a12f11f46e847258ce2242c192890f07b63ccc2b285810afa245448c82cf0e4a18d448b84fd1ecf3d9c2314eb98e921cd2392c90f0ce2242c2c08915059e23bc2b2832507b63ccc75c890902f613243928742a12b1c143a54eb98b02245416783db1e663edc2168eb89af70b8418c8d7aa12706ec0c4509186320b82847c2030d493cce79989150c12243a334cecf0e6e1e3c334478385ca1e0a844cd9b12293cce8448f331211422e192833aa113422448e8581211542362c5856b074216c2845d0891fe22472844c605121d3cce306890e82f31e6c3cc87490e8e131432381791e65421e2f78234a10b08146c482350276041281bd0370f31420e28284c520fe191a840c505098541fe3a0877aa0fb15a483a890ea0f715a43314d799af219f283ccddf0cf941de2b486070cc541d630286629cf7035c73d50738c9e19342fb5071822a41be07780ed0bed41b603f80c7013541ae2a7855906c50da61b4855306c10d261ae83490ac536a610581c704f91ca617c82bd01f64184168439582720412028c135036609aa027c2dd05b2160c6d4404d80a2013c026872908810e3e1c78394a0d3168c34846ed89163582358c2d10dda1ac2833c35307a9419606983d2a0c7153c2ac8364a0c31bb435d4d678b5e359a82fc0eb1b71378e2b48de2a0bb0bfc35042af84ba0aba1aac34506aa158a82dc1a5006200fc0908e26a0b3070418f86530a71415e00e8070a0ab1d54353505381ba03ea828c1730309413e0d7818ea09b0394082504b8ca609aa824c44b0229411e06f80faa08b0dec20e82eca087020404e5041811a0522053c075014d40fe03f80c7015540f60db81849bc7378c331503b8372060a81cc4d105c140de3a386469447182430585fd144540d6311843307f914ee29d867ea06719243528778a06339b42614c9d816e02d464e4bcd818602e45e64c15805e00cc0188c14a05f0c1c5b64db1861a36c2816c7470f3140ae0b5817ca0532bac1108b22a04f00ec01a8362a04b06343ba5023840a184c13e855f0bed408609e810aa03f050422c806902d13cd67fc820309663cd280ec20d04f9406e06780a0a03304cc08b50179a4a0a8c6895015819202b2809c0810291404606380a0a01f166433f500d8c2e0a2c10286732017155413e500984063e8a803c20d0231401613c827b0bde156c3454fe98ae23fa2801c6ad0d714006192833e9523389c5484fe38c3e1a021f3c0f307ce008c0a44a918e56110a534cfe314d210d45484fe3886610bc5434f9d81d60452126c20304993e560e28f9a9ecb1e743c786830d0214ec2e78662951b043c1264a27885a3d9250cc61f1fc5150e2a18a8d144e11ac8008a191f3a11e47ca50018e6e1e74800899a9b9716646e550019b2e166448c4f9d88c60c944a14a278512266c23785851fe219cc51385f90c1e265c71b87990e8e3e7421a89649fff169431e82eb09e53ff618f85389ff705ec30584c49f67080c3b84a1994323eca7fcc2970d013fde30286668a87150c71fc29905123e2471f86729feb18843b84ff381aa05a27f8c6171fdf0a343394fed82f608927f5c3db08c93fa616784c89fcf081475f8db69fcb0c9c2cd837484e309c42fb4a8d951a266234cc3d108cd153634c854c9fc7198c36b86808d0b0a4c3424fe19d7e09f2546ca8d0c5635bc4b24a27944e3ebc5384fdf87b63da27eec44b15553e1e346868f0bde3e1a7edc3af1fb30cac7b9c5a51ee53f5e30c8d848a2b184428a4fd58a92118a546ca8d13351c5e38b871e951b150c14c868d0d1e18ec2d38a8c9fa718cc3464fd18aee198a7e7c63308513f3626885328a87150c4cc4fc78b223e8c7dfc7991b2d150e7df854308e2124c7e3899a9f9716645004fc98c6a3eda7e3c97107be3f244978fc71ed2265a7e4cfaf12c93f1e7db82610c6a19744c784fb0b2224647d58d96955718dc7db4543933211c42498fbf08f2150c50cc3db12c9150e7d987330e6e1e742a18aab1432298414a86809f831cdc3ce8aab9f86266a50cc62b0c4a2aaa2a1c6371f6e3f044cd8d971f86150c50c82030c0e1dc27e2c2030c0e3e8a7e1c5971b2d3f06315899a9f7f11c423d847d15193ef614c8e409f7718cc7db4e23821e10c47114a8d9f2a0a647208fb30e661c84546897112aa3ec44c74fb98aea3c427dbc61304c219627dac55b1ee13ece231832712a93ec608782e508052a36317863115193ebe1ed862b040618347d6cfad08c615142a48f351b2d3eb631587330e6e1dc43ce85431b2d3eae6e98e949f5318f427a4fa78c5e063474a8e3b9c76092a7d2c62b1add3e8e25a862f0ee13e8610282789b83))) (q (ReplayFast.packedGroup 6 0x42fe5ad83ed16e942f61c0903ea10312dc25d82dca0cf1ce434f4f4196ea2dbc2458b1285b70d2c18a82da907300dc41c4e51896e12e467ec989132e13f44c84bff8276042a5b0c0d320cd2be62f585e5063a394244fc5eb0bca3d02449c1b9030922265b08b7107f62be241cc0e5010237aa417c4b709721a8e036806b0a6519e6193846689e3185433c44ef8b16187c33f4051807e01445e344d38d461102209c31108b908c615f82dc80a3010c5ff908100a201b408b405189e2300c0218bff00822f846d28c0d0232104c0218bff004e009407182f1177e13bc028861905ba2ff41f688931112190c2608bed04622f6a028c41300822f840288bed0c86224c41c83ed043e2ff45ed84d305b913be0218bff00822f8427785e30c2614c43088cfd17fa2f6c1f684c1111113c60218bff00822f846d28c0d082604dc188811508ba038c30985310ca218445df8bfd17da08ec5ed821f098220ba209c04117c2010c5ff8ad5113e04dc2098311022a009c83784f105e142ee8378112913f227c0218bff2103107460550358d7e1adc07c489f80822f840218bff113e13c456a88cba0de046244fcc0300822f840218bff1b622ff481a80051b4a2f6c26d8c0d0982222444f8431119540d66d29035026a197281ac1151b4a009432e8fb38366064a799c0e3026204526e1c16f030135e61ef903499fb061411d81bb09e9336610581c704ed2e9e27c8f4b09e5247e26e81bb1b0924762fe9080923718cc672491981ae036415a4915974e332c0e98cfc9223034406c8362921f10d430f8d79091d242e0648f2c921316fc2dc85628bb3370c48c85d90e7e247c48589110c52242448e8f331f65242648589111b8624643928e3f051238bc48f8d9b0c1e185c66c8629122a246c484890f051e42fc34050b987be11a239fc2990e7d42ae257816502ce3dcc2958fef8b960ab432e4f739b3201c4296865c9d7f18ac33f490b9216243a71ac32b07623dca485d0b9123e242c7d2891c921717646e189191216385c48f490b9b8624642be890b2192246a48bc17b19b9242e144861f0c7e1c946e189190bb2242c71a867d122e165c4868fff0a3238bc175863d0bce41f4215813708c1242e48589091d7e185448a90bf121d3afe6e18e2f1231242e6e190af123123be31e8fe68bb3370c48c90bb123e1764477891b12163afc48e857d1fdd3afe85e90c29217187c30b90ab123923be48589110bb2081430987ab0f5218dc75f8613040a0a1c555826104fa114482682368bb3242485d891f121624446e189192182246c862891511de176448e90cb8afa432630790988bb315cc0bd86371e6635dc141878d0f161e143a486db05ea131471a84fb122e167471c84f3121a102c2cb865d1e7e093c2ec8224a18f167428b85c2a18b18dc25b857b0c22148475884d70cae36d40dc8f5ca183430448e90c30f2e384c6bb88eea18742ec71b891ea18342ec48f861f1b862464799872512260a247178d9b0bd2245448784b3086a42fc340867d051e151413c814707b6119c1098732a17f1c9448984350966187c799879907b6084a85ecf330f2e384c7e888eea177242c48890b98c76370c6748918a15f15f47f84fb98ef219227d9c3df1ae13d1e7dc8ee09e7f3d7c33e4cd992260fe46e189190afa0a247178d8f1fe2366c30781c71212245448d8457030e23bc0bd843319b1173672285cb8b9a153c2e54f378afe0f042e14773896a1dca485cdc312323cdc392891d1e660f7c77a890b0afe0f0479f891f0c5235c279fcdc31232167c23e82990b8624347388e4109f6187448b85931e7d3cde1fc8dc312323ccc48984810906169c71f8299123a3a3c77a891b121615fc1d888ef0b8615dc27d90229dcf183c7174dc39dce0f5c6e1891f1e663cdc48690af0ad23ce63318dc51d9d3cde77385ed1b86429c48f4ee79e663b9c48883df1e8e24742b48f371e713cfe25a847d121a0b9479f4f379e8e24747d9891b0ad23b9c4888dc3123e3ccc193890d0b4e3cdc31c89170a020a648118913216711f434750238c4610cc7624f379b86247c193890d0b4e3d1c48e8fb312363b9c48886230ad20f7c7998f37122610cc331878b0e421d1c81a864505c613ec28084f3122d3cde193890d0b4e0c94485832107be3ccc23e83af071a0b8c0878f3708053ece7a3891d0ad23b9c4888dc3123e3ecc85985490c660f7c79986630f0a1cbc23281472046242485bc2030c621a92859cdc3123e18cc6728fb31dce24441ef8dc3123e3ccc2ad85570b4e168c4868917096a18b485982010ee21ccc76750b38c663ccc2fb827d0c26051c484846920121cca7d9cdc3123e3d1c48e8ee712220f7c14c82871c82242447789170c5a35dc3c2872f0f163ccc23185491f653b9e6e1891f1e6642cc23d847f12262434857878f873a0c9c2c685690cc61e343c2878f0e161cbc34b83731dce119a85ac63b0d1942ce6e1891f0c761a346e18299123d42c61758fff20fa10ac27c8db9036a00940c74f479b863d1a857ce3f123942b609a8116a0fb0bac31e84209cc71a847314dc3a0fa244c392891d0ad2162c392891d1e6618ac6e150ab9ade243a844c5050c8941f6315858b0cfa1e6c3cb879d0eb2384c34b907d123a422448d860f051219cc6cd85650b0a245448583a1091a16c421684fb09fa) (q (ReplayFast.packedGroup 6 0x2728ddceb9099142162a7855906bd3606842827c994f360413e4c5d8b1e16ca5f7cbef194e054462e4df1804637c28dcc027021146de8808ecca36b014c38983a8a367188c21886489ea304f4083441388ba104c7a851b18df61d9279ec55b0abe158479e51af9b8613728d6c20b231a09fa26bc53709ad247e48f85371b0946ae8d3806f0632060426b44e98b260b9438684e8a3530f6c3b751a789ba247c0c051a58afe16841958ea3071a41b411883629bef0cac2bf8ea320da0d926f4cde907be37da8d1c617201a42168c6903a813f020404f503b840a42140728d89207608da842c205210a060c03581b9020a08da371c18d049607ac36a86e2a34333440eb8baca10f178c843519f89f616ca044c6d9015e022413e50ada15a045c0988236a33b07cc2e54f9b8ade180c262454d864e15347cd519ba31a36a28ccc57d138507660e281d8a32f18cc3454e3b831a38ec8cac4ff1d29464e33291918dae38da8c7c7951aed057e2cc80a502be19fa8c6c021004a05228c5c54f0bc61a2a83fc5730c161414876907f1ff542a604f8083215128461928a108e83159c27e8741230d462681684ee8f230a0c0e281f51aee0764367c6cf0f213d7e7af867e9cbf0f1c72f518789fa3a5253bc50514ed43b612986250c8d396625a8e589d8715a476150578ad243b279fc03b20ad399e0948e668007010c00142c780960b1a797c61f1e7d388e3188e229e1b1824797477d80da3c323bbc58f0ef906be0d78776a1e7049c8795185824a03ea73dc1391cf53c763108f1ca3070c5c22e511187023bc287fc1412221412e24c90fea057070482544ed836a13b20cdc19b205524762b3891c8ee7164c3b9509f8af6427a822c30f2089029e05980a6a30306dc0c14c9d817232725e6c0c517991dae313876a822318dc088430d82724132028c03d00a108c61868230a2ff0c5c84050698c7241a27abc30d1ead36f61868dbc9b5f00e46d74ec39d863afa876cf5f1d7d428609490ec94e718cc70d42d78a460b5a536d17f14da26f42bb856d14e629c430a90a0a2ff15cc4de517d87a219fa8bdc3530b9145e6052859b052e19fc3cd86d50e1607c42a58374a2ef0c7c2304e47837a391a8bac1bf0a711b7e3b786df049545ce06980a0a2e30c6c22e4123807e048c3504fd783023f5c0c1516f8c22135a8b6c0cd07023c2a1c9c553072540e618c9038a0af0f041e4905705b145ae09786a0a26344c40824ecb81a23b2a8b4c0cb1e59459e72a91408d531aa40b1504381a60d4c8215165803a0b726cac1bf1b290236047808d0ac5458e06c81bf0b8207fa8b0c0d707a9413e0b7904ea2bf1684195857f0ac5422e2ba908aa2bb18ec738515b8afe3a8c8acc0cb0115455e191833aa2ab183c33851538bce17b432c4769884618dc3b48420a2a3163c0f644f18b0213c28a7c205050e35f28a6c5170cb93df67be836486c30d841b2858304611af63c687490991057e0af86bd0f3945261ce9148a297033c7655149814a300279fc5fb1e7d414e08e9052a28f107408a51459c4e1cac222514385b2448c160838ca2070bb488182f0a28301d40598096a27f010c7314e6781f6399c221513d8dfa014a89dc4970532120a89cc381019a02aa89bc6ab012e0cc416c5135894244ce0a08460a1f7050487d44df89be064a81ad03502c544c600f809aa097050c82544ed89da064a897c31905b944b618982f0a2570d6404e51298286194c18f845c9cb7396c0b15127819e0272892c0cf0135448e15f830d05b1448605f8337012d447e03b8096a23b18ec23f90f8a2370bec1735119838201c288bc3370e5144560e082b8a227169c34751118636129422f510f81ca364282ec04320b9443630982051b69442e007801700e144260748104a20f01940348460a20b070429a51038b4a13d2880c083010a158a87ec40f21f943fe18d8137081e11626e1c1af1b85437e01790dea1fb04dc7ce50fb806a033c038437986f20e0c2b146f185f20af417382d10de21be287cc5a70d2143de2fd86649dd711fc77550f58af639ca1a2c0d3068a021404e50f381be087c07c50f1892e05a211dc4cf047543be09b840f022906160148184a1db03ec73384409b2304f4082417f80d236420b5c19b02d605fa875c1c10372135a379c3891e15000e3798e2700060b9a874cf3108d1439e18683891ead365606c8d94a1cb00cc1818e2695f70fec57d4741898a1d043a850e3810e37aa5a1cb0509162c0a56fc48b16912b6e56d8b191686088456f4b0d816a2b3a56ccad902522c3253bc50114ed026619b80bf0131435e10e812701f139d686b8e7516454386096812515cd437e71386b901f51b9e71386430dce096a86ec0bb21b701dc04a503d896e12f481e4b1b862e0b72570c13101c6041256dcb1b15c2086c56d4b1b843a087c58d50d9819a01fc1a9809ca1af069c0d08b1481ff03fc34e50d58176030c55d40ff8d6e03fa869c35905bd08be117889296e32db42458b7296532ca459e819d16652ca60d581a116512dae5b5848b16e14346573848b15c9433e06f8446a19b2df4728c4b709723942864c13902152a0653d84fd1501430607281089ca3394486090c58a0214144c24893896e12f444941f9818207e2861cb7d16ea190c5a750c1896e12e44c784ff130d3c0e2b882cf1e05) (ReplayFast.packedGroup 6 0x1dba341c6831c861e5a6d5c2cf1a9d13d62d285e309ea36ac0d8817582ea063a937c117022618dc837526d9a16308c1f68d04a4d704e40815269841a09fa933c6b901f93c661928f1885ab0b543c252659f3639b46ed525d8afe497291fc4b7247d46b60e391aca40315ec90052638c52487a7f4c6091fd147e62bf91f89c6718247194ffb8ae63fea0bcc5fd02f1084e3008212a4c313ec27f84f31545497e2bf85c49fab049486f453d87b63f54332853d0a7e1dc43998d68a3e318e48f8432d87820d941b49063065a44bc79b525d8782172292dc3b1071949660878c64a4af05d40cb5255836e0ae291dd23b1bb516062c091ec8a27144c26c523b89fe48ea927ce8b14c13fc62c08ff0a4773cac75251e1a3c23a9270bc47b1c2d472e2c6839d2395489e31e9226a47316841c85235873a16d2900c59d240142962e3835f09f6429229dc77b0ef2384c17a853aa1db180487650898bfa4222789cf130cfd4836906921e800b290400246998d32487a917c479094d489e175842aa44b1684927521f8b2e19fa90ece2312e947767ca814309553f6e033806504d53e56255917109593cd66dd82b89b030f042e54a43852a27fa509c4791fb526d60fa8f94849b094c12649138e8e17fc25989b4805300a4489829913051dde280818d0eed278e195923a936b47743b849138c4a495c14489130aaa15f42c08585142626d491b89e29427185c1028d809227495c1448d9b24ae18942ff8ff1122625e449483db1e6926d65218a13136947f60e281f503b547162ce863d0a2613ca4f1c029051e278a83fc5a122b5415e31e921e9483167491749ff9c461c8491249e58b16415a4d4c9a91fa126be2ff91c4805300a471f8981005238fc23885ff244e1e143978d43135e447414889e4935f17fc913878b0e4226ba36fc4b5031a0a4436f49db8a9e418c1b3831507a526be711896c93531e1439791fc805300a44c144d780ca07fa014c63f24aa48744d7828919b226a430a858109e2276c13d82790ab607242f7820d08de47b401484d693b7495490e89af12fa49041ed8147247126a64d7897d1482276c4d4907f13fd29063128ff9246a25e2509ca1320fe29024d7c28919b215f47178d9b1b1e17a40c381c904f243042ec82931a4a33446168221135e46840e88ecd1a014876923925493c748744f15255a4ae260a7cbc4b31f2e376a26bd25509ad495e7ef8980a4ab13e401544d78b0647b426b802900b200aa929c13f02d144f601d803506cd446e89e911aa4a337d4767524f87623882926d08f1f713d7e1418f5ea04b0714812522f8af648ba925c31d079949262c58ec29fab1e2c3c287710e5e3f528eec5ff0a0a4772923c28b1b6e15547f851c18646470290ac597242a19fa8edc18d23b549161298d14a487140427152418c3e3872909c67d0f32484c3cb51a58762469291fc4b90a5e2df2893c081224d48f65ff90c9056548ee2d083b123d208c41af519d872e467291ac5050ace162c3cd82110eb226bc4ed81f50b65084628285670c3e17fc3cd8799246a1d243a384c50422191a91cc3d108c948de2cc8df29d6f0fc475b8462a46b1414259861f0bfe1e6c3cc87490e8e47743b852338afa19da918d159072148be28985c4a45b166c191875aa3bf0c9c8ef522b8d161a342d38480a45316647974d858af6361229dc53b0cc5489e331857711f546ae3cb8e131aed41f62cb867c9ec33ffc7b0907c9eb71cbc74543fd8c4610c41ec87210e8e0ff47ad8d9e89af06048d584d6a44b1e646ba52239a6234dc3218d12a44300e401b8238a43f0bac5d3521d9e261a026f9cdf31c21486e2898ffea4331cdc7085217986e357c1f68d4aa42b0f4474552138ee237d47ea52118b420ec42e351e9876247a48e1520f8b1615a47af520d87a23b3a905cd311a520fb46145209862e1182903c31308454816212842307c60bba16ac4b5064e0b528add15b1d31480e601815118d93bce7798e8a9bef0ec46fb52018a26171a4f2ce8b13c9470e2bf83b1238547fe0548390a3fb051c7f551fb97ea318c0a88caca3f30ec48fbc32b06c547d618a82e0a3e71cd474551cda2ee0c7c8e6508f8c4a423a8f8c5a309e547be18b82e0a3db00ec01c84dc9e1b0f6c78651c587b247128f5c4b50b260c9c3af509d9c660b3c84e4ff5896a3fd28f0d1e107dd190638c8605096638cc16787710c820fba8f4d06d0721479e30283d92391479603683cea093115482451e38c22469a8abc2cf22ad2a3610186311519478627d82cb1b09477e2cd875ea3bb19141f4891c89f3012402584f886b716241ad454b829a118c2a581ec8e1f1c3c1d451db8b12140431084e4a3b3037c07c51d7805e00cc1fa51d583161dda8e4c4b52391467e8cf84f4a3a715cc2615095a12a40028e8c4b50b261d7a0d7c1af04650b562c9875a805300a416a91a69b3f17fc6cf51b38bfe46ca8d4c5ff2351367e3118d9ea39f01b48e6c06b0a71472e2b385050b6147263168770a35312d431091a8a38f168c31c84f4a38b10c41f8470d85ca1c343b950f988fa43e2199c3330b69470e1958364a38315e43af50e987b60c9487451bf82764132234c3db064e11a21adc5010b650d1e1a3835b0ac546f625a862f031a1b7a8ddc609059e46ec880c3db2201420e2b39082a2030c94234409da202)))) (q (q (ReplayFast.packedGroup 6 0x47e474c80831d9906be1fb8e3281c317e44d48469001a13dc0d780e107fa3bec4b540e18a1213fc283820f1492237c46e8a85059e0f6c2b78f451b8a1e343c587490e061c64320908b20020fd41f780e1017e04a47634401850e09f21f8c56106bd06be4d484f70ade11a427f850509f6003425985e3080206bc4c78a89153223ac3c6878b0f0a1c843978e8b10ea29849308fff05c635e454a41af880226a427b856f08d213fc27d800d0966178c0d78a8514ea167427982e31bb61e343c587211af229ac4e38fff14b60c9c6e089f8835f11a431289a909ee15bc27f84fb001a17e42f485e302da0f6c83a878d0f161e1436687190e8e1cbc1f783f10c923a2c16584c101ee093c27a8a5d1cde0a1c0d744f58afe17942d083b122be47e42e381c3012607cc27a81db1399100627d87950eea11a44d48505001a273c0068469135214143ca8a07038a003423489a90a0a13ec5448a0709ee15bc20089bf10322a5243ac5a514c2281c1938dc1139d1e5627b89a908d213fc0068a851e921e547458a5c8f2b26a423484ff001a14143ca8aa290333ffc53044f78c2e00344d0440187b211a43118431135217e42f18ddb1f2e1e2c38c87210e8e26bc6cf91b301ee13ec12782870466413c27b82e3047e10023b8cf2b21ed0ff630b83fd0bc6003452785a319ca293a1fec00d129226a42b784690bf2168c3b8829907fa3bcc49b911d12751dc64d485e90532376c3c2872f153e119423383df064e28dc88e8a2e8d8f0a0413c44398c3e462484443f79cda3d121e8c5a107190eae28481a51f3507be3978f6a82fb3a2c1e8907c82db10d4014407d8ae63702006c3ab1c6e1e5c6fa84690f323a2c7088721001a28240f780290c32185c4ac921d07ee251a006ca0908d2187c30b887507560f6c504846903de00a430f89a90966185c10785f90f361e643cb87490eaa1d6438c87210e8e1dc46fa91d71fd638442318e8b00fa038429f8545065222c42828257150216c42d984c5087203141d481a902da1c44363800d02fa07d440c48b188d226a430b8a5f140a388c8ca8a930d2e2a8243ad2410d020a5c50247758b3a3cda34bc4791e2d0fde23c91a487bb11e44ac41ef83de0eae504861712d1095e30f9241205a42220fccd4102aa30120f7c4690c3e38dc3cc874713523a9427f87971c2623ac30b89930bc6185c23485f9086a187c4d48e370f321d1c84487971c2623ac75284fb0f3a1a5c246848f01861c64941864904ae1424283879b0daa1d2414a89ff041e0eac2ec81ef031639bc4cc41ef814a165c14a91790eea07bc02181c503f10eae94188750d3a0eac35b82cf213a0fdc1ee80f890eb22c47ff887488d311a44e48a09935246446ed49d18c5225ca475c56f20e91e561e0857f0c3217942d0915f1d3207f479e8231236e47e2309c1c50eb9143e7888e8a88d3185c30984690a1e2ab42f18ce88a1f185c30989d10c26185c4758a6314121e544d484b30ae6477c28748eb88d2184c30b85f9135216a447388eb15161e5419d8a4d141217948af81c913a2295c8fc8ecd1d31295e1d8832b0b4215fc4d486190bf217941658231072245642e384fb1c123a5c8e949f58a6a172a1fac3db059e0fd2287c79b1f850cee19283db0ae20b3c259927d1c223c3439a87330e921c0c3af87191c660cfc19d859107ea069c18480bf0252143a3cac6170c261e544e849e9859e42547f44795838a2822234c9c90c2611a43ca8fa5150d1e564e484691352376c3c4c78505ea382a234c469139226a425986130c2e2a2c5548a9b0ace162c3ca8a63064e0e7474587350e161d643af878914111e5630984690c2e2aa44d486190f2a14bc55284fd08e235923cac9c90c26185c554858b1352159c2f185a5141227440fa81c50c5638241498dcb0f36062c3ac919e8a9b18a46b744699392184c2fc84690a9a2a1c4fa82932491153623483db0bf227243158d7088d3185c30989a9139211a42f18a8b15520f6c2c5862b14120a4c2a68a4d1b2e1e6c3cc86d50eaa1c848c38aa50b4a284c54b89d1021e1d847ac84028a9b282491b8a8a88d327244d486130c2e295c23489a90ade27243098d7f1bb61e544f44469939226a425986130c2e17a45548a630ace2824143858d052e37e4234814704fa27440e181f50a99295e5458f4f14ad3d860fa9150953f051c93f49c99e762722386c62d0e1927be8be8e109393184c4cf49bf8966477c3c68dda935326fc30c8613050e29ec81b85f90bd227bc13c89a9139127be14c8fa5153d26fe940861913de40dc2fc8f3b14fa38243cb8e131fa226fa78bc5f90bce3d821fec5f90bc63c5c1fe853f0f16198a943c56920e9373e6e78666a16316948584dc5a20237147a252858b7a158a7f2c7350e163f92941c02f00660fda940d0371fbe186479d898c8d230a647b8855b0d2149fe14382789e770a641438f888ed7188479d876a9d8b18842b485011d8945f67778f909cff45f473f50378c2e18644c54a818c3e40dc92049eb8b1a163c4f54a7994f22a1c27f8a7e94ef29dc54050678a42172a287d0670a1d08461089240a4fb384475c8fe89ecb055460342f186220bc26eccdd91eca1a0439b85d71dbd49ee303878ea4f307545da5119863a44626f4c3251bd149de0128de4a4eb187c33e527389f63fea938c2030c1a) (q (ReplayFast.packedGroup 6 0x1aac016869d0d6e12dc25e84bb21020b7c0378331012e001c07c818314bd06466aa8b5b16f20b6c5b88ad121a22dac24480bb005a17ac2f2865b1c562bbc01d85f10972122c5a38643035a2b7c58b8b5d0086417434e80530d561adc3968b1d085e2da48408acf00b601bc5178191084e2b245474b1d8aae1574829844315e60fe40238a2f0722120258bcd9f16b52b7e6aa8b5b16f20b6c05d8b4315be367c5ae4adf80ee00b425b84bb20ba1aac710809695a3355405d802d1c562d6c5bc82db096e12ec84082df046201b4198904d168601dc04b86ab15a241745af848b16b92b4658e81ad15bd2ad604b914100ee2b4458b8b04845f2ad41178ab6963b06b40d38b47045e2c72724c95d12c60b944a54e2d80860bf47314b2d808601045964e2b825a04ac5a44b0d81862c3257dcb7315f62d8a710c33105bd36ce0e08db29c0b125c5bd4adb8b8643323d7cadb0f5d228655288a096d312dc25d82df16d20cc41ac9141157537b625b84b91bd937e617e916a9bdb17047684de188f605a26e5c4b70976434a6e2d0c3132e29365be8a4d16dd367e25b82309517155c25b8551097214bc54585c89aab35545bd4d79808e03ac1fe4d7581ae35c60a081689aab2d6c589908100d201b48788b789a8301b40824cd78bd617c4602c0470096109a5d1c2a914d52e76069835301412c5e0228b1687fb12f425d803507f92d6603b80bd01292cd61b582e6966302a400f8112965701fc7664a138bd617945098656959713fc27e8996958f2b2c0a5814d158d13de2d98de109ed2c7e2f585e50cae196409e88ee946f17ac25b84b90bca28dc32b4af1897212f40d8819295972bc40ab8aca962f00dc25e84bb010e03940154b158be62bfe25b84bd0bca460411a4a9b8abe17cc54d4ac995922d72577caef06160c245b34aefa05e2dca16dc4b709760b6a564cb6d09c22cc2552caa516f91af62b786030d7a376a554c4b9097a3eca552cb3509c22d92116c22d17fd2a8e5be8b5b09822c9a550caed219e2c1a54fc2a704ed2a6e15082769533034454bd10b01352a5618f8a8a952707045024a8b837e141a544c5570aa217223b8d0bf15d9191e3b88646950f2bbc564815115fd29d60d281a9162d29ae2f585e50cb1299e58a84c11655298e01881a51cc5297e10f8b1e94bb2c9c5a081d31585295e25b84b900d2019c2994a4d8b5e2d02525c4b7097a4602524cb2109822d6251fc007230928de32c831f1da128be07590e2942717ac25b84b90bca14bc0da8659141b0c7c2994a09a20e281e18d83d2940b0c742834a038aaa156c2e249fd801a48847f349eb88f61a324eac995133e14044cd49cf8636397c23049cd86363922369c02912fd1b2e36586d2939332dc6af848b1ab126fe6848cd703a62ec21c9c54f072522060148880935f11c423a83c1204d26a618c91429227187c2ff816d03de3ee2477c52b0a5a01c2475c5fb1d89237e6ad8d5506da302a46ec5a1009601141958e2c8c2715dc30948b3804e0bb2458cb9d174606ce0d9818e90f3011c025842a90eb395c32e415f852e057a40cc5610aaa44f23cac20524fd19a633485db23bd1dd610191c88e631e746ba4711837a07fa34cc5771ebd0dd61938e2b1dde0dd234bcdf50cf119060548f2d1f3d186631684208c2f0f6c7024507897212dc29a44f78ad2199227ac00d209e063c0d9823489cf06ec0c1420b8416071c13f44e598c205445f944c38e5e0bd423384650a8a11a62eb867e887746340c344218b261cc2084c109218240721fec08100550fd6193869887df0034102922111dd0fa6195925a87572fb462d81511949020e2cf8e20801b3cec006808312d508f62ce8ba6835f02947f28e8a81c30c4c177407d896601f2041c00d07de26a46ed84690c4a08f41fe89a90ade03842fc878d0e92130c1668f9b006211a43c587471b3e1d643c281af001a19143238ea502da10ec1d5808307d2378c2d880c51eb60ea41fa871111661a821fac3a907ea1c4450988df0d410fd61d488791c950fa6041823d0f161d1c1f4408388d21e2c3a385f901c219140b6823d1b3e1e143978083001a2a545518697249d0fa623485f901c219140b68d9f001a163c4f58a030d2e27f211ec3fd135215bc07085f90f1a1d2426184690f161d1c6cf87550106003431083f71e3a191401483e91f2e08f42c385890b262a54530832b08f20ebc1fa838c847b17e44d484690f161d1c070878d0e9215bc31084c30c8a0fa47cb8f1d0eaa08f427243fd935203843c687490f161d1c3aa81af010600342348a4b07fa29243108ded1e3a08f448943f78c4248ea041c4f7010603840068469135217e42f385e31bb61e343c587850e921d543a3872f1c66367c1fe8a3f14920f6c74586211e3a3fd451a923b0c8a00a4216847908420fd6171823d09cd0fbe30b89a081070fdc2b0857f01c226a430b85f907de13d41e083f50a0e0b2c1af808306c50fd6006861707ea299a283c56f2062376a27ac48509e711c46b143ef87ee15842ad83b10afe18642f283ef0b9208c491843f5801a185c4d483f5038647cc00689a90966185c8ef8a0c87ef26a42f4828707ee376c3c2872f1fd6051c13e43f78c2e00342f2915f14ce3a2c39a8327135212cc506807d13a90fd62b989d48107156c2bf80831d9a45ea1f7c5e522be) (ReplayFast.packedGroup 6 0x1ec456487b88a6b018402f81ed107e201413588370026063c3fd80110fca0a64720915d106204540c68535105a15ec8f6453580c2018c25f84ff0a6a313c65f824319e120160f6883f0fd7167c48d41dd838a16540ee47e58bc607b4674883e8fbf33fc5d081d719891f4e44088b88f7f004c030818f238d1ea628988ba8f47182c7f646e383da1f622c0c1ed1c7e1f62289c50509fe2352176c5a30c721a2423d82ed174d07b63d187a903da2b7c3df87d30a2616040bd86e28fa720cc0fa87de8f7f07b42898adf00ba01840ff803500721f4c3ef8cc51742075c3df47d380ba07b403081ff0a2600dc01c8cc5184608843dfc28919fd16062c087be87d71ea40fa87f483db20143e981ed0fca00d41f587eb03a60a245d447eb8fca07b4371c3eb00720a2466643eb806a00e476441ed87d607b414085131dce42bc02f80610fd609ac37147eb806e00e410d821d18311b8e01b8039198e088461241ed87d60a042898ee7215e16043d487e5038a1664009882d106e208c70482930f361b543aa81ed232a029441889ff1042167482b88268a2720143e943eb8f521f940e285a9100a2b7c1f587eb159e233c28988db100a23a430f883d0b322ad414982030dc51fae40283eb15be20f43d487e5007205ec3f58cc5053a0a5c66847eb807233321f5cadf0fca017c01b80390076018c2c082891dce38bc5aa8ccd185234a42fc83eb02f6208c16783ed103a34c46f3846087d720b44648887043e086430f83ed07d640ca3f2cae50fe2187c40287eb09661fd485787df15c61e5c3f283db24e12b9657288051dce1fd2572c80505121fd2571ce090fb91b36302924883bb0a0c2ba84b302f62b8c6b98d770f1a1b340ee875e95c71bd43c58d76900b3e9440287a315be3e948c7882283bb0cd40ee45138af6144a56fc037007200341438d888a2700e401d85128f03080c3c04add8c0a15d47888e1095af1b5c83d47898f124a1a56ac58b052a3b0a568c2cf15a11fae3fa85810fd52b4e2c585b295a335dc7368d728677182419d4acf8076233c26a88e2959300e401d87bf059e334c0bd87a2958b0b3c0bd8cd29583162c6f44abf806a00ec5dc8d4f066e357255ec17b24c92aee2eb8e1c9177140445d46478bf6088410f86468f0312cc3c045e187be17847c94ab98aca15bc2b491ed11812ade0ab8c42848f091c8d44ab5907a094c4744ab38c123c0a558c57102f646ea557c0390076160c8f684d90c2214da547c2cf1ae5160630a85808e1f45041b6870e94bf40840069108947f1b4c4af4a2f88ae357a454ce43085e1c7c7c946c184a63c6a32dc13902d1190e09c90f08323064405d80b5155e43548888abe832302d456a8b2b03210b6e18e8dec845f0af4173419181822d02000cb5b22fe000207cce550d6e28fc04b407f85fe389a000cb5b096e12ec8978000801312dc25e8b29230239d2000c001033203e425b84bd03062aa473a400181f23554000800902764134582814b15c22bd2004c001162e2d7c0048d5516b62de416d8b6701862dcc8708ae7005e417432d400996b62de416d8d5502c23d02000cb5b16f20b6c6aa807f1aaa000407c8b5b16f20b6c5778b170c86064409684b7097608bc017869d00a6395435b86fd05be2d6c5bc82db162e35542458b5d16d61224096803b0bd617c4198835915762b7c04b9141000e00245679185008a28bc2178427166a1202117cd550002122c07c8b5b16f20b6c5778b170c8604b412784b709764344869813b05be2a3c1178abb06621a7472a911e80032d6c25b84bb1c422d6c5bc82db1aaa01fc5bc8b5b05b62bbc07c8191162e00043218d55025a093c36088a9045e2b0c34e80531caa1c4c88f8a5f15c646fc5804a5f85b6297c09d904d160d297e1b58ae515ae0eb41b685af158a2b740658f0a9153372c5ad46c196f22d6c16d8aef01f22c5c3218d55025a00bc350865b8d82058c6aa40018c863554096824f16b60b6c01d84b70976420416f805b06b24354117869d00a6395438983a916ba2aec88f8b03012e45040008acf07f628bc579422f805e00c4016822f1561190e5548b2c80ff02c458690d500fe44aa0c8cb5b096e08c46aa8b5b16f20b6c5b680c316e204b457784b709762d8c0218191158200b434e80531caa1c4c84082df00d20cc404b9141075201cc569836b015506465ad8dcb16f103e65ad8b79096e12ec0c880f90c86434c560464396b62de40c880f90bd6179432d8d551c560b6c57784b709760b7c1188359157a2aec55b86430916030c4548ae1156200bc52f48a99572010c55e85eb0be2109c55983fb115245120c8c4b7097a06640c881ad034e060c58c4191833212e425e8b4d033e064c59940f9832235547158b5b16f20b6c57780f91aaa02ec0168b5b096e08c489f8b6281f32d6c5bc82db01f206446aa80bb005a38ac5778d9f227e2d1207cc1911aaa02ec01685eb0bca196c7158b5b16f20b6c57784b7097603e45648ae705be08c41988b5f20ba1aac55a4ac99aaa02ec0168a5e8a1f18142874a8f95ca41345814a5f8c86297c6aa40f98322355405d802d0bd6179432d8e2b16b62de416d8aef1b3e03e43218a5f8f9a398a07cc0f916bd06466aa8e2b16b62de416d8aef096e2dc456890d103222d2407c823116bd03e60d68d55017600b45ad804320ba))) (q (q (ReplayFast.packedGroup 6 0x435a117c2f9045d1ff606580a88ff718ec4f547f5801a3e0a3f8c00d1ef508d600682348473003411c4237801a08da30dc00d0c351fb601f8c728fcb15fc852454b829e152a0bcc00d02f11f8e006903a8fbb0a348d1408d811a0522196c57f06591f662ac89da8fa718a47aa47bf865647a23dcc57f13c518be3178e3a8f530034856404fa102013a3d1c63d21611e1e300908e8e1317f484146e3878e3cfa354c00f063e06fc729466b81ca38c211dc00d0475191e0db82b08b0332ec6a28155181514d614189348a2731bc6038151196d138e6378157180d136e0a68bc289b3052c637447fa4823a5c48e443780aa005c04d43eb8bc6179c2134399851613c21c5c12d025619221c3cc0b1bba31ca1b9ce111d7238ca1b8d22507620cac2d084bb0972000489682cb072241b48fc436f801e489474c81bf076216841958ea3071a456c06583131b4617942f885eb0a0e1144753842486cf0e2c1c385628673103c7c74135826a044c08b841f20dd0bb66e4838b22b10b9e1b38365062a03341e942d983aa2d62169c00f1b31089600791188447383c22f41ed857a0be416941e1860200cc061812b0d39077e01680b30d25076601686a10d261aac37b914105ce0cc415d82d88253010c21b842f22350456271870906dd018e00781651c8901862fd86071c29017609e8a5e8077080c12987a2807304a4061848b206900de35490dc806b003c0388e47037e195a009c57b0a4245ba008c00f008e39aa007cadf022a1b8c0f68581006e00e40ec81e11c82018c0098035001e205c3fe880d0ad2004440986211876191c66f4013807200ec26d918b09b1003e031801300c21b8c0f08e410326017400740638dc607847208535002600ec03080630a6614dc8cb854f23c501766a381e919f100d637181e11c82076408a85350f52017400888d909fa2322008c1e10dc6004429a803480bb212427e8846801f0784007805d002202ac5fb801300c21b8c0f08e410326003c02e8011015607b401b803917be2f645de81e30442087c5f28bf1054e2faa0ecc1e10a6a07640ef88c10dc613ec3df8513132e04544278011006b017401a803b00c63f4c8cb854f0ab241ac1b3849507a5078614c86e283b314d40ef81d91181077e08a8535109e1b8c03080631f7a2aba0ecc5350b02238c0f6926502f61fb208ac011022a14d443681d90742218402e806306620f3c371806105da21a40ef81e110de14dc2808abe83c31b8c009803b0c66478c2a78ce483bf004408a88690a6a21b402e806306620f3c030853310ce13f455f41d9802204543f18011022a200429a886d0b1e1604439857503da181c02e806306620f3c01a803b00c2071414181f503fe2e7c6818b39066a19aa08ac05d00c614d40088331079e00d401c8061022a20441cd81ff137e1f7208ac1150af207140ef83230dc607b429a858103b20e6c4718d770f1a474434488d483b3017429a806103fe018c0088331079e003c05581ed006a088c0ec81d303c22e02111c579038a017429a806103fe166c191806300220cc41e781ed0b0200dc01c8c2119862ce411182210eba47043b3878d0b6a199447141df844a02940ef41158a6a16043f681150fe9089637181ed0a6a16041cd839911c61fb445b8607050611ec7a388a483c300dc01a801300722e1c5cc8b9f043e079445841df80ba14d403081ff0b360c8c031801106620f3c00780ab03da160401b8035007200ec5fd8b8117ae2eec5f183730672074c11082230e0e1e1c3fa41d98a6a0174031801106620f3c00780ab007202945eb41158ad607b43038663073615ac2cd832300ba018c29a801106620f3c371800f0156004c030878d0f0a1c2c3ac85b50b6213ec08a8371159a0b8c91691f103be064c5ee4115873615ac009806103c20794916818f165d017e2b08362802b07d40ec40118dc60054008847f1025005600887b9002a07d42d3891b0fe100463dc8015002216041f5401183da005402f80110fa60a6488e87dd022a20241418d770f161b6c0f686010c7e017c01a806104d6080c129810f044a074c5c547d3801e01740548015053218fc0f6805f002601840c7826b04a60a443e947b98f7214d423f8997102200540f6805f00ba003c00980610152063c135825305321f4e5f481e519c51ee629a8291102111fe2d3891a802b0a642d390b3007200ec00a85e30c66018c29a80610c7214dc26d911d08fe2ae43e981ed0c0e14d4331878b0f0a1cbc3dc8997114a230428990228f7307b430385350f72378c3d48a771156236410191e68f7315142c78e29101100562d3800f00ba02a487c911d03da11fc8cb80151156226c360887c802b017c008811500c2004c0c781ed0c0e0f7c00a85350f72204200ac01500c615a483d878d0f0a1d643978463064215146f185b509f60e5c881839088ff160440b805f00221ec423f88af022a0a643dcc29124b11ec62d382990d1d07b63dc87b103da20fc853800f00ba02a4414853510661fec03183d3229220823dcc7b10ff607b441f805d001e004c0308edb015620841768193106202940c68be08f6314d441987fb03da20fc009806100c618e43198193106220dc29b8ec085db004c00a806305d914d60f687d90a6a33a42f785e305321604008800f007200ec0a4827f0aaa158426e89af1032) (ReplayFast.packedGroup 6 0x3e1210ac741042a08646134741982e085c6654723944628a43068a7a8b2316442c58fca8e3b08ac0c042c386320b0c16e471b846a081c0c746f381ba435a2b5c0c90de50cce2b5875906661d7a38bc0c30c9219141c58f788d63448419b86b08e1b12dc30885f68e0b3d8c3984703a4321cc2380c28710391bee1b98a271e191b7e15886cb836e08d22a2c62b0e621cdc1ed84630a8a152433f92710f2d1b1e6c586728d4b2eac0eb8cce8c9716842be85c2899310d48f044c7863a0f52210c5fd2136192a1ffc1f518b90cfe14c8fb51235089e31b844b1d61080627d8f3681d31f0c19f84c7099203a44668611040223b484b863310e220541138fbb0caa196441d84fb049e0a443644227885a112c44a88ad0c5a0b946e387230eaa1082100c4c90f860cfc26380e9119a189c2c88201115a0ffc11346718b221e0a1ffc89507b210b41f9c10f07fe365a19ec0d103fd089e3e1833f01d2132426388cd040222b42c88627067a089c32e433d89f616446cb879b0eaa1c02113c24f04c220ec1018295021e3972100c5910c22112c31b8fdd0cb220ec1278fbf040600c401786db044e183444a40e98992131c10080e883b71d5c3a840e983b61f0c19e80e90ad2206c148818d0fee22dc365876081d31f0c0198001005e425c31986710c22195432b842d08a6112c1308f8d05e603a41f988070522063414c8c1a87e700bc1f9885910060b940c68c1c87e718b425a8033005e18141ec83f30e2a1a943638203103d1b1e01782e5186119c684b86e310ca202c442889d0c0a0f6431682e50ce23eec32e882b049e080c36f433d8f8613ec19e88d1212e219436386e385321fea19ec33d09f61f0c40d86fb112d0cf6293861109f61f0c0198001212e0cf47e786e30ffe216437dc60511821c6c3aa8e948dc718cc30884fb0e063eec32c824f0df61c3414886e28e0718cc84b85290a4e184427d8033000200b401784550ca6126c37d80a512360a642ad82b71ee2372454c80e916fd1bee386880681d303a47a846e3904a1b261018fa6867b18cc84b86fa83b71f0c25a80330002076c84b8633067a13ec36486110a4e148437186fb889611ec9028ea724dd1b8e84b886b0f861c3445146c990ca22fc70b86c78e1a227219ec633067a33a445f433d8c66425c3e186110caa195c22a845308963e3c1338f8d05e60cf426a857b0b3e1b8c2e1433d90d6203c62588a283b700b4018803311a21e8447285210dea0b5c3fb8877103621542bb81c5064648b436486ff03b6467419e453f8c22112c31b86550cb2149c29482690a7e012c37d884e8a7f18dc2258e6085af18442908d8105ae219c22a88ba84031edc30287c30b22189c25a83db11821c5438c872f05ea1a943c58d691fd619fc100853f028e0a3c36386648df721bc79146f58a4243d236ec3db1e623a2a338c033005e10b4225889d07b2371c38b83f28c33093c32e457185262122031c57b08f20ee47398e850a46018c7b3886689931f0c448833f11ce181446087190f163f443f744c78f860cfc26385710992239c45c874b0e0a1862264c4c70f8619c42644619805a00cc80044c9867e13243048894899315c4018803309921d2c38e86dd0c32225236ec571006600c4264874d0dba1bd43a186fb0cba13ec380ce9510291bd6018802f049e098437a883a8c3300cc017842d08960fcc1ec88ac898f1f0c19f87cb0ce2214c40a861911c2159c26387430df6461a210c18d084118662bf83c1102a186438088ed0c4e00cc0008ff9052e1e6c381887106563a6491285a122b213ec72c4703864e01f43f94701a12e11ec43888ad0d0b18b40c684e88c3318647e788ec8c3320543cf80310c3222b42258fdd1076182c3a088e10782226a30cc8150d0a1e6c3aa8293031a3a548c3861909f6238491288708deb080c11346bd8ca60ae2338c03100661af219fc6f5067e214430ac2891bcd0cfe37a833f118e00b4018880911210cfe30a8ff10ce220d4428833f11211bd637a87010c1e1c0c3ee8ef910551c0e19f8ef911090cfe192802d00661834460871b0e060cfc2b290988e03455477c88448deb455437a85710ae61f8237ac28910863b9c0168031006640044048701111e1bd42634843a2aa0a24773884d1086131c3048eff1181131e018803309fa131a464c62b1ad923061ed91d6917709a432e48b9806200cc30184c8916f00b401891fc801f003c58f48b1801e2732457c00f139d22ae00788ee8b9b003c2e648a5801e397a44dc00f2155221e0078d949103003c7b9487d801e3f82439c00f1d7921be0078f2090db003c7554869801e39a23bfc00f0efd219e0078e4490c3003c6f5484f801e368a015c00f005501c60078070907f23d438688fe907b003414f82a3107e039441e81489093063430c483d85460a7c0108847221e20f432e4847840a08d241fcd7d046617bc1038657107b148427348379752074c6664833a1da1e1c3bc46198c32374c9314831832a3e340da865c905b12cc30582030edd20a62f885ed0bce232a413ced702ba055462248238912244a3eecff10fb9088e0a08222806f02ec01b40f9817603e2410c0431bf1207610289fc903315c48ab48178c5239fa409c6051de51efe2d087be902304cc0b4480d826643c2386c5930e1920262b889e8900b15c48dd480181be)) (q (ReplayFast.packedGroup 6 0x1c161ed8822888f0f6c382400b80161d0c0a58bc4801731e43a18bd2800f111c1f6800700161ac240eca311d1628e21b6cbe706da341a40dc1a5035233123efc7df10333b2441b45d192a63a54486459b8aee0714193859b0ba21d7c39a878d1d9e174c7e845d18bb6174479c4817862a0f5240ac47d22251e7e41687968eff1e7c1e383c90efe0b4c0fd82b6901f112c73b4809827e035c11248059f563822401c0e520251e0e02288b0879f03642e0831d079d1dbe2688dae8ecf0fec06e8e668ebb050422c44c987b617fc2644743829a2ada26bc06b09ad1bfe41f88f88df70f643188fb08ddb1824306892a8d4f0b943b7871f1b8d0cce1ed8332821b043474e814b02a22f22351c48b1865185e06580708c1f32546a2814f1975182e6528d1b091634622b2c4d1212514fe19585a5072100de144803689871cec2474469852a4832232c4790a7d0cce101862b2425073e69491f51a5900de199803708ca183c339855504fa17bc0e786fb11ed00de23284b30c1e19cc3a581cf006e15942ec83250b3207146d687350f3611a42314465839e00dc6cd88fd0e9610ee46485d887eb182c32f41cf839e183c6cd8eed219624844a1893f127212cc101874b0b1618ac30b8fbe873718246c3910086670e6c0a381cf006e183c776874b0e621c1439b83db06650e6e3078675073610b47768147006e19cc2a78d9b21960fd4323844b09263c142328949128610ec49d446588ca23f478688f688cb245c4b0898d130e25bc2c586291e2510ee2c5881687eb073c6cd843a8737191c3a586a70c1e11946cd81cf1dda00dc865867b028e121c3a984fb09861d0c37f83f50c560e6c49f89610d46261a1cdcffb12462484497892507362062353c60f0cea11940a38037219611e43a586a70dda162c2a146ed9fd61cdc3ce8ebe8d4f150c2c5881712b91a963148ff88d47162c789467987760ed4038461d8c121834516460b8c6e108c402865505d63c7a232c60f0ce6153c7828d9b039e119413381891b4e00dc77690cb013e14cc150880711e6241c48088f70b1618ac78945339856348c66786a5101d0fd631583f5136626e491b89a488cf1bb46ad4465a196183c776867508ce11bc232849710160ae2232d0cb0c1e19cc2a78553006e196431b86350cba119c189831d0c3a051c2324467a196366c32e860f0cb218d435186370c3a051c01b86730aa6153c33a85331da2019c15c90f102d237c4251912d08cb1d2c1c685910cfe1e5c6fa8feb102e19e452843339422119a0e7c2610c1e19cc2a88d9b0cea432c0b98333046e073c7e4865d09ce06ec29980251a810cce2f7820709ce3b4a0e7c1731b22017409e80250c6e060c3c1806f039b128422c417384c2421c119805d1f6d00de30786730aa205cc01b8261210e08cc02e86588213349c61383ed1a5d00de40481f302e60a3c3078eed215219cc2a791971b36432c3238109199a2d545d4803711fa07340e78987131a24fc4b082030c1a18ac2c5833307b61a9a01bcccd006e05ec0e74335892e34d20e7c295126900de147923d185242a45d48b550912073c1568cab024a23c448388f711e600dc315860b040643a20e7ce8d052a26c2084c60f1dda366c3398555051e432c0b981cf130e09dc2f78d7b04f6051c08483352332205416789b6866b24bc4b28ab11285073e30786731dda366c40486470cea0a3c0f98173215215942aa846511fa1d2c13b81090b1617bc1068d7b1006195427d8ad30ece206c0eb81cf164a33543ae8335127d206e5d78bb317120fb44b048039006122414784a1093e112c2499049056644a440d881d17362ebc5d88b9517122e3c0d383010186049401f8e62903b075c66e481b99be075c5dc4465851e183c77690a902e6191c3398809103607cc2b285550e9609ec2c58ad3028e1d9c3b28df505ea19f42eb84649037183c33a828f0ce615546cd8eed09f6206c70f8654903747bc81084931c7a2ebc66a81d7102b30bc66a880f844223c2260c1d7098223f2405c06900de07fa404c28f056209a44048267056a183c33985550aa219d49378cd904ee17bc10686470942125c0b381490caa442c28e819319ee09246394809851e183c339855504f5201e48a8ec91a1d1ffe6418c910b5e325a323c60f1dda1ffa0b9c28f1b3605cc0c482670c8d05ce6cd828f04c20ac415981b7030600940b98395046d201631b92070ca9200e0198031005a2e5a3ffc46f0ce9092e315824a8fef185c3f9c7331c211fbe1228c468fc3328c62c814b19090dc6037806b08b10a2e00682050516329a1b7c36f06e241fa3e1cc372042357a3dbc20703051e860b381650f4222ac22984a50b991e860b38165110222ac1e38fee8f3f0f241e382d30cba170415b47878352398a3c1c18304ba49523a5c7dd0e951d6e144846f24651d2e71f89350512366c3a5474d84a61894324474b8f061e1c144874b0c1e19cc2aa85651dda3b9c71f820f2336061c483874d028e09f42f78d7b129205ec2598325059e3fa44048cc9133617643a181cf0b1e1d6a3a5c74b0f0f38fc4c6474b8e96182c259878307b61e1c3cf816d04a61894926479f9c7e267a3c3ce3f0c2a267c0bd84b30f0e1d0c7f489488f0738fc4b54761859e3c047f4474d82f620144a4474b9c7e241a3a0c6750cee17a4805421980da) (ReplayFast.packedGroup 6 0xdf432982b708a205a406484e30c9e09c42028d6286fb0df401b88e08fff1ffc207845e8e3b0a7c01b837d08a218dc470864f21761c3e13784d888530bec21442079f1a081a347c56f109d0ffe2b683fe89d318b427443e98b420fa22f6c1b90e3910ae2f6805c83b302cc0ec41158b260452214c0bf0e1d0df65bc837d081e358a1bec4290c6e1144774884d07020df421583e50d1d21362288ee90c6e04340fc8651107f09bc15b41f9821a09c4137840503f11a3e71880e88a27326c628815117c110a62d482e70d1e18dc41f8429081e144a0fcc1f9196921164288d38907f12146b147b780861eda294c6110a52195a1b4cc93196e053460342e78636035c1e942c18d1e0b9c1b482c116351ec618883608d1f0334503468784860904626450b9a3a31bc1218d428a0702fc432445f9ab6359c68743719bae377c56943178ad23cba103d04f032e081c11a42ffa0f216d2119c5670ada23f20c4c23303110bce7ba827a84473b6465d40e99db232da057c0af0b52230447740af918203a409e91710b5202bc34488a311ce443c79987fe82ff0c7c48f852e8237098415c40e99f1e23042d4811b01d2034444e81fe81d303a408d85a91182088c0bf906d015e1a242d488a30d0d088e0578d6282ff0d4c22f40e981d202bc152868f0ab2153c7e990ff0236050411184a102fe460c1af417f85560a9485440e98b5203a40578689114643fc44b822281d30bfc0578f050ab2153c2d4811b1ba2140c067814102d21284229835f01d2026c54b80230a522c6a074c2ff0282046c0678169015e16a46e885031e0a15642508fd30c660a8c2a7835f0d1218fc074833105e641b40bf42ffa036046a0bfc84508a61224464865705fe0dc46ad861102fe0b740cc83168a070c6c252906482ff237c8da80b9018a2f9a08dcf8f0a162304057868908ae22b408d80ad0152169c4268f068237046c4608457094223b208dc0af0a16230422b817f11d21a2425683af05e621147ca811b23ba12242d488a30f6220fc1d58cbb0a0606b43ae8e6282ff050487f817e91d312b41d78ef08f6300bc0168b888a173e3c3d845038a16140c4c847b1815e1ec446088e90b5223be44e88ad03fd23b614c882691d302bc34488c10b52115c45688a3015a239c474845f0d0d23a67ca91e50959239e05788c108ae16a434488a321fe225a41fc83f197113f627e88fc91cb02f405f8d0888bf0c6c24f845e918302bc7e748b9824a04ac61248978942226a005c00b1929210e44b8c9e89cb13946554361908632f2057c36109360a6423e80af21fa1b64413485598aa054c680436186c2115a343c8b9108621bc2d7832e86c302bc87e8361093611f448d86d90d0e209a359c0011cc61acc17c8b5c8ebb02d405d8b8286c318cc14c922a865f21546584317803a21a20bfd18306d102be7c7817f093602bc23e903f10b102be7c7817f118212642498369062e11f424d832f015e21620bfc361063616a40bf8a070702115c3ae904b006e11c40864361a03e0d848368f8f10b10dc608e812718b50d861b8817f0b5207fc22b803706c22302471c26d20e50d860bf848111c211c42d3832b063e0d8419791fe91c311c444d48db88e2418a29ec6050a79236626b82b891ab2b1c54348d1823e04ac62d48518b5e351a424c8511091233e6328c510482316a271c4e3192500d60688034909b008c17847ff91721ffc0a5884d09b616bc63a48cd919631ec6228159195d232e4658c8f02a630fa465c14f1e9923264648c2288bf086422f48c9987616bc61948c7988a32941228c9a917705345fc489b9ab234342d78d6490b3216444d88ba9183231c249849b1181231e237901f11833e3c26c48bf86360f5245dcbcb02a230fa44dc14d02962f1a435c0cb0069136626c8cb689b721ac64144d989b2324a086c89b021a136c74e451f8a3e01c245ccda1194108a61148f5c916f3dd41a448b1988205745e8405f8aaa017a197c36900460cbc7be47b7807e31a2119c2370f6e08ca07ac5f30be203d2422c03f10892276037889c915b01a4032845c91470c7c29b889d80d6117244dc10d1879225e629814b190122560a1826a91233104656815918ed223e0958dbe862316a48628cfc85e70c4417948778302414443b48458086211241fc83f181100c60178031005a2e12442c3111dc92186121824919cd0fc62aa83f081eb03d4430488181860c2473146b38066030c359485181822142424c851018a212243bc4bd0bed1ace1808e6283bf074447e40a783be1acc053487197ce320c0ab8c5490df32845f3815118a921ae650814b18a9209e4138bf9195e054463240ff805e03fa373c1ad0dcd214e061885290cb1ae4356911e8c2f011430b42ff90ca357417f8d5090cb0c2417d8d5690b331ec5ea815718892156600815118d5031e02280c700e1214e05a8c0090a332745e68be289ef15a42fd84f6909f3a443019030909b3244658814b18d5212605b8bce89fb141427e89ca908b00f45e0484398ea0544606483f82a231c203fc04300fd1b9e18586e69077034c1ea41e18d6e078241bc41d023120d609b845e905b00cc7a146df84ba1b7a358c301057a1ac2415c5510aba0d8a414cceb033a33ea412c16f1b7507b683081ec90471064414481f8256298a3a1c49506a208621f9c62907e5))))) (q (q (q (ReplayFast.packedGroup 6 0x168c48d486b806e28fa432c5ef0cb113de29080130fd219721a4c50109ed0d1e2fd8ad72481034e1ec9054810b028404d80d306920d1c2bf808506bd0b5616a85c890c70b4c15c40a7807a029a428c5530ab2170a427cc651a2a09146794845908a34020d9c1b31e6921260178f7f100120ae0cf81a919c120763ae80b317a91ffe00082cb105502460e480908fd306e40c043d587aa2fd4631815719190f561ea8bc902b22f0a233c46719751f0e0dd81888a471494291807082e305c48c042d9992a343c5db8c391a6a347c400900305b11ec669992791a19131e06c85c1098d1cee63d8bd502b632ba04ec5b901391c3e48483ca8dcf1b9c4c0415382a622c48fd46e98cba196430890908dcf24a414188fa830b0b8416f806f030910be217897286ab259c219895c81a7034c1aa46e58a5226821aad1731eea0d5204ec5bf01391b162418d628d2b251449c8921042224fa347c06d04d519be14885d88a6b15a42b6890480f7268429a890680f301ec03c875e8ca304bc373460d8c0a180c3038a1c8bdb3edc2f78d7c85930c5418782c88a7f15dc29f42658bf628620cdc2650335173e4558654877f0f141df80708a6f05c40db8fd6813b034c04e450b8d2a3b8227ec52b09f913562a985590b91132e2d083b124623a6211ec63d04790b562ce82d513e9117e2ab85511516170a22dc3db1f590f560ad815d18790e0e18f831b0b8d0d0e1a1889082a70e0c0a9815117e90e0e631815517850d0e1a18153029632321a1cc3d029e318a173c2fb0602352216ac31f0636172a0e9c57f03a50b361498627242905ae01b816b08e22de2160c3db1d6d05ae01b816b08a218dc227829d0582032c1a88f2d015217a40e4827e858305ac155829d09e6103c413425b808e01144134229868617220fcc57f2421074e83585c88337098c038417f83de1cea0b5c637006e05ac0cd817f1c3639c4207829f08da1c3a0bfceeb006e05fc140847712360a642d191ad032e266428589f314fe0a44677419b82d63bac01b8637033605ac775803708a218dc48d82990a9e42d48d6840f08e2074c15b86530ca217b40fc916f20da0b020e9cde105ce033c831419b8b3e386c738857f24be1724207829f0c9e3bc423881f882d70a0421685370b9e074c0b5819b0b960e5c1ea895e833705ac0e9844f0c6e14dc0cd8229050e173c21685170ca6424c01b8287050211dc3e18d1d19b6087c50f845b135905ae0e9819b089e18dc29b8229050e0a04216816b0b960e5c337893d12f224a456888fa82d7074c0cd844f0c6e14dc11491ef006e11dc143805d08a218fc140842d0a5a145c3299093182a13ec3e18d1d19b6049c10f819502d5074e0cd844f0c6e14dc114803712d200dc143842d09aa18344a38905131605ec1ed876083370a1c2e78537050210b42bf8e991d06074c12d819b0b960e5c1ea89bd143629b45378a5313da35dc0e282d4833714dc2e781d30336096e2bf8e831d3200dc4e28a8314b240944fb41d38a6e3a64140842d0f62074c2e583970cde23ec22f894e83a71ec42e785370337114422784d90ca614842968e990afe00dc140842d0336172446d9085152e033c16188e3056d066e1cb83c5099505ae68e8d0d19ea0e0c12d80410dca1ba4362819b02d6074c3478bb5059a41b454b80d3019e212434f47b1850e173c01b8faf126519be7718ff68b9f18dc29b8037089e0a1c4d085cf045214a64b58907126a2524568898c845318442bd822921d614a22e7c0370a6e0a1c4d0857f1d323a0c2e789c7144a2a1452d85771aee1e344fc81c523d5173e29b8281006e268474c890708be256a29fc56f11f914de0bf8537050e14fc7d28a21138646446bb453f806e05fc4cc453782fe266a285cff70f0a1cbc56e881c89ab285c7868a2a8453004c30884d504523dba27ec52122ca22aa265c52111560f5445a886311061fa42b9850e87ab12341ea873b0ba6173c0f7445f8aee143a1eacdcf09190df655288bc82ff0a240bf4351808a21aa146c243184905fe0bf82a7053a13cc20784710a1509c64658cba82ff09c442885a902fe293418d837d16c212dc25c84bd006e0a340c38b7d14ba13f20bfc5a906fa09c48bf85e50aa212e426c817e83c73ab40f181e717c109c613883510282213c8bb436786ce0f540ac815b178d0f565e5815d187d0d9e5fc8c6502ae323a1a8c35104e2213c8bb8143107d0d76175853e86a30d444279107014216a4138837d06a2213c8e6910706b20d74428866f051a026c01091a686a309c418f884f0b520d448e684cb22ee01ac29b8137220e216411180ad1c0205d41b3435187aa09c442791770b5204dc8e6910706fa11bc2c1836306a221621eac271109e45dc2d4831f00d614dc8e6910706fa282445f8e010b060d2c238866f051a46ba1c1c1a910510d461958eb284e316a4138831b06fa213c89a91071412118409b835107aa0d2c7ff84711e1e1ec21a8c31b07aa0e0c1a8808a84e3117c1be840d080a213c8838d710ffe11c4337827090a311c41be484f86fa136601b847086fb2de41be884f09b20c7c89944d99ac6213c1be917702860adc137840f09b1213e44d837d063611840a08143056e04dc2d48a0904de088c1c0810c8e3b03ac809437d8e3a0df4327845124dd21366a18c6f02ba301a38ec6370e3a) (q (ReplayFast.packedGroup 6 0x227a004c009092a2dea004c2e500110006003800105961dc491f8007096e12e453b81cc8103064411b4009801215442f2909880133814083800915c2002441c906d11a9003e00385570aa22b6a004c00903820ff406d8ecb000e00041658557096e154425c85c9001e14bc52680811126083c04d8771039b001c25b84b914f1026e00384b9096e155c2a885c90a5e2dcc5888b6d00722baa040c081000e17cc11c8fdb01350706004855f0be609f208ac06d1d51002600481078ffe11d2004c007001208b400780d1226201b4035845f0679003e0038557096e154425c85c90a5e3712004c4af000e155c25b8551097211d40048ecb0b9214bc52685428013157c2f98985066226cc4db8489000e00041658557096e154425c85c90a5e29344cb90c303822aa4004800f0082230c5338b32801f001c25c84b70aae15442e4852f149a0454000803300a61c4c1d68b6e800f041c007800700320e542f984b7039a35f474f87ae800f001c00781df094a35d20efca6b001e001c06b81df06360b4a0efc00f027e001c06b82251d69001e5bc8007001e17ac2f281df03c21aa432b41e1800e003c25081df028217ac2ab85510bca195c2e48a5702d1077e00782ad0d65073600781070abe17cc4a741078bd617940e681070cad07360ef831f16f205ac00781410399077e5d1800e820f0aa4007c45903be13042f98aff001e015c00c810703be40f4260800f08b21eba007c1df0982116458a8b7903be17ac2f284c10cae06fc16d8a370aa2001c00082cb0aba12e425d903d0d7a24441b1800f0a3e0bc41158ecb03c11af635e81df0bd617942608657000e0c7c51b845510cd0df600082cb096e12e4551837c8983077c22c8a9a859f000425b8b5716fa2b0c2608b2683bf116415c826108b2001c32982cf1126077a167c45905720b3c3d98353000e194c3b347b3800e20bc3d985f308b208d42f58557096e154425c85e50b9226bc32b482f800e1ace3298a89149a064435947b388b20ae444980070ca6293454486b380020b2c25b8aa3130d077e00082cb096e2d4459d8b77164229240ef42cf96f21acc00385eb0bca195c167831b0aa2155c2e2849f10761d9e0c888fc8d7b17942a884590ce611da167c6b3149a155c2a885c9059d1ace22c86bd000d116622c8b78859f000425b8965130e0b3c4a14459800e05ac2f585e50d6604f411687b308b105ae225816a88b3116418f86568d67001c35980371c9d1ace43b85eb0bca195c0038877063e264441786b300020b2c2ae85511d960d8c3b3803700020b2c2ae85511d960d8c2394767946e001c00084b708aa1d9c43346b3800e21dc35989918aae12dc2a884b9149606ec2e48a0c905f21dc003882f097212ec3d9816b05e208ac0f04985853a09fa0f0c00116262dbc5938aed160e2d3c0d281e121e520be43b80070d670c7c2ab85510b92264408a882f136221dc5098007097212ec244844b09260bc4596800100662c3c5a58ae9024e1aca47ec001059612dc47e48778f6612e425d800702d60bc432981c100020b2c25b8aa9154a2a8c4c247b3800e0b962498b7a84572bc459641c18bd617c425b85e5037208ac43b400796f200dc0038470832300041658551097a06e47eb411583222c2c0628b08800f29ac0038269072e17ac25b85510972179432a8af909f60b6c0e08f1f1d0a0f0445287c519ae1ef43da87b30c5a0b9419181148ecf1f043dd82cf0f65001e2f285eb0cb2269424480071d6a155c25b8551097226e46bc8ecb0b921d9c78f49b98c7e12240008aa116e926464c88a7503462c624dbc00106020c0c5b349b3a1c22b62003c00116ea0c0c31f800116ea2dbc57680071585227e00082cb0ee2297447b4767913e0bdc31f800105962dd43b88b6515da1d9c57e49b182d611624d7c1bb141926b60dd8234934b09845ff499194ea2cda4bcd1bf0cb1253e1518276820b006402b81048143034445b80a0927b41046db48fd9546297447e48e38aae15441558e0f1f16238a415c5570aa220aa48fc05b00b2141a48ec5570aa2171415b8a930b91245e2d0838122b2172248ac41f08321fc2489d06b0721243669c848b1a7d23be2db9284888b11146a148cf919e090c40e48ed824204ac62242298afe08a42b148e98af6460241ac1fd0ab6155443385230b860c546c2482b881e20d2414c01f02311cee4158828829f1cec0aa814f1795239e343827c906b0e0c41a408f811e0522471c5070b89238606a81fe91b711c477c82dc87970d4c1e54891932e29a444848c9a20e35c2460d1f9065636c4265459f8b3e1684242468f819e494a03fc1a100fd14e60e0868f0a7122fe2be92330ce61284212481d849233aa3aec75d103a2e520f4c1e31a0233840f48be690c318dc8a984268d0f155473c43938b420e4c2e4444590c21a1c62b44258bc6179c2124411882239f21d4c30707523934222451f88a2113c038451d8a3a147a222c307088922de06888b6898707bc26148b58b3207146fe48b188e234ca451c4330e9b18043a648838a02220a44ec4b50b2a36b21ffc75907fd176e31887808bab071419385d50bae176c6b5921e8bab0c9c767920d0e6a17546e0489b8aee37021b2c3c10afe0d920cdc00d0336196244bc61f201d0fa68fc8db107d122460148a709107476c8d883fe8b47) (ReplayFast.packedGroup 6 0x23cc01b89450c3e42bc4908ef9127e15cc3928ff9059e1e6c49b8749077249cc32544bb9c221cd439b87490f3a00dc8578ef90e4a3fe430f893112062a3c4c44495927223dc1928579006e259c30f8ef912c212cc45a8724879f01cc25d8495006e11ac3ee874b1df247d425e83cf0d2a250a1e7c7dd079e35344b244bd85122ffc46c810a897712bc01b846b0fba1d2c77c85430d2a0f3e3a58037079e384476f896712c224942e9850504a62a021e7c74b0b1637ba1c8c3cf072112e67968386872b25dc4b5895b072a265225bc0eb1d523c943be43c385422a7a1a9c83f057103e607c872680e7020c24a848908ea0cc41d783c306a632ec6b08bb7025a02ec0b186bf1caa025c8a080730156302a000c001122d028600080a0894b00044774229800208a223ec001118110460008410810b0004042446180021c3a04ec0010139117e000907082e700040b94135800204d2176c00105d910ae000842a80bb000402e4459800246da218c00124dd1096000915e882f00043f84403800244321bcc00106f10ff6000910887eb000448443dd800241ba1bac00120e5022e000808a85cb000420b423d800236d2046c001011907660008562837f00042fb412984ba097c45240838252020c4b484af08fa256474587330e4212bc23d897508fa256414c8e410df6264a041c12908ea12bc23d847d053239042ec81bf0c0a0f6c721871f03b208f4409859b0ad2150c04184fb0dfd08f64a68e2312ad07667dd87eb0a8615a483d8f390f1625344a98775124506fe4a589630b26252c4ae8e49014a0dd20d7c50f12b504a623a84af025226844b481af133a187c0df85d912d20f6c4d0829705b648341ee41bf933a0f6c4d0899924821e643cb87211bea3a2c7f5895908f225d421887d3196506be4b483db134212bc0d7857f218e0b6c2ec899308f20a5c313920d12b106be4cc858b12d20f6c6cb862b052a1e5c9068df512b2118c40781bf0a9249c44994191920e35dc49a412988ea04a41ed84af032207642ec82db08f20b5c74581af0e6e0b8c3ce85d91c1212bc23c8293000217641028287122a02248cd81b3047a0b944ca42db800215fc24382db0656457c2d08e990996427c45b823100bd07661ed85430ad2204c16b847903b10b5e4ab8f6912b50766721871f1f4a07644cf419188ea04a41ed84af032215fc16b90c70bb219bc16d8aab08f20a4c2cc862b1b2e48343cc89230f022542149c9070aee0a4a16dc0010afe121c46085a1116e3a620c8c475025212bc0c885428527256c03d850e832312bc0c884790ad2181456a81f19026256a0c8c4af090e06fc3028ad512ee24d4318820300f614f2094c96b095e06444b3861f1eda257423c894b0252165c83e8d7f0f3615042b785d90daa258414980a5213e07c40c68962832325ac31584af0bb23fe40c88aab08f20b6a0c8c0010f2e384c3cc872112d618ac257895d090e0f7c087832b08060b8c0c8857f099506462578543037e06421d6c29104a61b221cac6fb1b9a1dca125ce95031a13ec30c824a85cb063428941df8afe431a0e6c7790e2d06fe0e682e51f923edc143826103be046c8438319037e3f320e6c32b05ca3f24143811b03be06fc0e68df122d2200c8968912839b081413e84d710162a6402f41298252150c33e86d703990e46150865c86fb00042d085550ac20df21c1c5550ab6170a1bec91707210c6e083827e85e30a1c3fa42e5850e17b216dc94b124a23dc8d58fc2859f165c14b85d4845b15dc2ba88f284571e4c7018952844b383441341e18b12490a0efc9a50cb90766711897683a3372442c41cda0f618142fd89668383187c4e84191a0f641dc0a7c605124904a62c5859712a9041e2f4886482070a3c0a740f58f421dfa04dd0070f5100f601e81d881230bec09440818c621782035c42507e9003e30286dc801318243b0400180022de2003c3b9090d0006000805500ae001c00784a102d1001e000805700b6001c0048461001f000466b8007123e012c02384b709721ef43e787c10f8a13fc57d4009800e000448f804b0092011c2f585f10972002443c800f093e2224450400f800200242f885eb10f2015c02d800708ba12ba004c495000e000448f849300b6117c0048a4d00960124525837c8013335c003891f0096011c25b84b9114e231446b8acb15f500065bd800f000201ac0048b9d14960b3a007c009001d01ae1448090801315442f280090ce60242004c001000e0b6c54a800905563d0451f4001813602440008009000e12dc25c85e50a5e38bc25b8007097214bc47180070aae12e425b852f0aa21724502806b215e040c2ab8007097212dc29785510b92281403390af1b26020446a4091801211c2040c381015900060008091028200242ab855101020e0c07a8ee90b8d03d60038f8b0a0d02060838007096e12e4297808101e9041e0488009000e238c00384b7097214bc04d40818be612dc25e8081030d0246048809a81eb001c2f982391ca22cf45a98b232052074447840918122000400384b709720c7c88282b88123024404dc0070aae15442e290cc8123001c000831f001212e425b852f10561574545891d04de03d45ce9111012100062ab855101361714000409b800e155c25b8551097214bc2e48b9d0aae154400384b9096e14bc2e48a050376))) (q (ReplayFast.packedGroup 6 0x1a60758c83029a2f9c0b080e3184603bc07680db003e009c0698d0b008e02ac0348065019a34242458307022e0fe420f90a11a1a49b403982dd0e1a28fa069c3391a1d034605880c301560e0468440c7823e049462a80c595c2308a04cc0dd20b6087c93340838d4630d202dc161065e122c90140538b4a38040ec8dff02e9013e0b3816500e1012e2e084b0803b04341378bee8037112c31b801b0ea6179c602865d003a172c1e383c905a5007600e844b003619740de86370ea6179c602826900e62294027401d8896006c32e82ad0896006c2e5849d0105006e01b804b0036145c225801308ea016c00e8a471476014c519401d802611d4225801d0132004c00d8939044e0074225852b0c6e0f240cd860d002611d402d804b0036145c1ed80f5051e092c4a0404b8026385c00d8227148a00dc527856f147a0074225847500b628d428782810189006e01b801308ea112c02d82270a560b8400e85170a5a385c3d08fdd00360f2445280f505a60a3c0258ae1242e07744b440c580261e84167801a81331e84258405b877248ba025c861028a00d68dc82ee803b004c11384fb0896130470b8035008e18dc025842707ae11e428b801d1082212c3138468803b112c0098e17044e13ec01a80470c6e012c21383d70a2e00741478edf0e6a1cdc3a4879d1c06223471988bc803b096c22584c1008e012c4308497003900d642b889906e6234a00ec045008e0a8c74d83d480271fac00e8013078200d431b864d00b2016c24384ae80b315fc2d084591d3100d600e80350782455402c84370035016602c801d00260f040ef80cf0132125c23c80c5210a0fc404240c58a4236f427e82c302661d8a04cc059006a020e26087a080b300d41e080590fd60b6c257805b803a004c0b280cf0a5614b454b40598afe0f040ef8035094e0b143df83c1006a129c3f58486806b0074009852d0a561154063864f0a52112c3f583c100b243ec01a8e99090e0e4400540598fd60074009852d0a561154063844b085a0f0446e848700b221ec42e826d10bd016602588de8047011c42c401d8782077c8aa80230fd601643d080130a4245541e081df00461fac02c801d225e017c0e98e9b054a0aac13d40598782006c46e87bb0f8a1ed43ed8053859a1762011c0130a420cb41e081df085a112c32684a10926386c1f491550026148427d83c103be1764029822b00461ef43e287b50fb6177c3384053934225d44ac85711325008e3eb87bd0f8a1f043dd87b50c06034a00dc0830961004e00d87a11b020f04428801306ca015c02c805b1531006e6c083c110a2004c1b284b108aa114c00d80591531006e6c083c1002612c4229885106ca15fc1af80d110d206dc8b782dd00463b32009c0130cba0f04134805280270f042bf85c31b02115422985cd03f6007400d8105153241ac16e8013229e0602029cd810afe170c02991550cba020c0de805b003a006c54c826120d613dc16e4053855a3c22027c65d055a12c2019c409080e0f8c1f28405089e18dc228835102d6112c1fc836b071a154c2b0832b0ce6013c2368d591a1a354c6a58c6f0f6e0b9c062822f00661be437e8e5501320664029811d024230dc68e82631ea10266228816b089e031c3d88099176914f624b8e0f1be2236a29dcbe1048a2f1a126c10f049914a61ee8db88a0f11b408644cb80e612aa261c41d02190d360d8834c8983011c7574399851248ca145c3990fc60a2a1a4c589069112f61438fa105e2039449e44bb8bf6187c90744b980e612a224ac4730d8905e6282861f248e0814147817909dd11ae1ed84c288bf40b475243f3806e38fc16b86151df21f741f9895d124a24e44b083df0f02117a1f9cef90c2a00dc1f98973126225144c483d90bb61fca1f9cef90c2a00dc71f82d707e6249c49d896f040612cc01b8e3f05ae1fda22fc7331dbd0fce1f98ef90c2a24ac7a9892087e71d2c10183d90bfe3eb2069c4b50c5a034c3b9434da09e1c6a1a0c2ad104d0b5e0e089770c46267a149c00d0c6e09847db865708a222aa0edc34d06820762040c073093e0b1c22684490b9a13ec4338493085a020433084751d3249742ce81db0bf61894322877b1c26199c7e88281056a0ae4147902b0a76003410289bb12d6104414988de83b7259c1ed82d71416299455381db1d290b5e3158295241a0b5a149ce990cc202241438292879f124c03942c780e602044568493058d0e462e5912906a50b1e7c784b904450206039844b1f1e0b1c22a845309260e44057896b015e181421683cf126a25dc101810f15ee02021e7c287023605cc8a781b7209a185c005439180e6112c163842d0f1225742c58ad50ba60fca163c22b00e6124c7e7844b133625944b8842d04db0f641f985990bb108ae115851700e6127c22984550b9908ae039849314e61154229844b093e219c2e684d520ce193c329864d056e0ae4147828108be0d4c143826d06ea0b1c16183d10456074c81f800a845714fc30686650f0a0bd41158528859f03d41dc83c9078e0e44431424b8c4e380c90687992012283a0eec575059e07742cc824b14aa17544e0424b9c061e6c3cc87970eaa1b846fa824b1dbd07765428a7d144a07744e342cf93f227c44ec8e030f2e384c6bb89a68497177c125424d8c4a0932039c073079e11ac3a584950976) (q (ReplayFast.packedGroup 6 0xb842ec42d5809215f40ef911505a900264988903131225140bd83db00110b8614b8493036a1bb4224844b085a0b8401982db85b60c4402942e18c3e0a5c7fc87971bea0b8490a895485c3384434a42dd88f200ca16dc943131e0b84297898709fe36aa0dac44b085a259c0da896b08f6385c4b28e3f12d21a244758962836b112c4b3861f085a0a5416d89690bf623dc17386450c9213ec12782dd12ca162c25d8501024a0a044b18925040a18f40da42e78ef20bd47f142dd889a112402482db12d2172c1dc83c1129637ec49c42db91ee10b42258967052a0b7416d85d885bb42bc7f889650872258216dc2950896259c2268449124a187c21686151df224e44b08253040615e421c817b0c5e25942108963009215f427d8e80824b180430f869880670bac01940cd8ab61554066808a8243261c497890112ca2b144a1405f884a0ec402c812500bd005e00b812085a7005c1e742cf802e132a027c017009d0b3600b8700858f005c25c4081802e0202149c017052504a600b81288587005c1634073802e01ca139c0171069098e00b880884b7005c28e424b802e147a124c0170a4508ee00b85ce8463005c1df422b802e19e2113c0170f41018e00b8062843f005c6d94209802e22ba0f6c0171155078e00b83ee83bf005c2e641dd802e22920bac017110d052600b887c80e3005c4394057802e21b202ac01710d1012600b88668057005c0154047802e01c2022c01705a5008e02c847c8033121421140179d36015c02a801702d2008a00bc1750092125c00c8017008a011c0a484e28093005c00c81490091074e24d84a11ac506d602e8236834f162c17f417f82fe12320cdc36b07a5064e0e2889c8303490430f845e80930114023804918e6055c64a41759d36008e022802282e7163491a40538c3e428c27740338c7a16947008fff09f206d418f8033089a05cc33c80711d120e3406584d4806700cc91381371ffe45dc7ff8033244e04dc327843080673ffc18f8e01036a18f42d284f900a645dc0388517081200cc1d9878322c20e1a029c4090bce1694029838d1fb2154c0ba40539d42179c7ff80531c6a16ec0bacefd1ba9014e2f38fff239e0864195858300a500ce2f38033071d05ce7ff8e01036a18f42d284f908963c1c2268ffd0cf20e344d485530f46413c2f384dc82ab0bac28a412782da10ba092c23106f9048624b83ce823f1cd43cd8abb08c5043609580c10f0d04160d481ad0b6503d64868cae81df32bc45d8c8e8003000442c40ed98be052c65440e38a5210547c740d3850e05ca062cae10226082411b408783da03ea024c437018a021c5f6804700920a6c4134049810e2fb40238bc7170601245f08bf304922fe4150802903aa1e9a062c08717da012415682a30052078c3d540878092011c29d4029805232840628c55010e034c4388c8302b234041518cfb0242343c064803f053e196c6b8906d222233fc6118d0b17423424472821d005e19441838d1110921cec40d816f1e95034e6878d0d01a600a465080c5010e11c423782891c7e00dc776848311920faa069c0291942031462a856b17ce05740438f8b231a367467d818f048a3382062c087018a342406b881081a318dc32c85310ed103160438811018a0a7c68080ab190603240ad8be6818b02ac6418ae1184604cc0b0808719fe031c3a28cfb024e200435a86f70226406401283f91a1e10742078d071a16010c17e8f8b02d2383c05880c9018a212417484df0e75031e05581331f32044a062c36b06da343c8a3841d116502ae0758f80810f021c0148ca0810f343c24b8d0c80f30d3c8934039801a0ff2014cd0d02c200a443780d3005231540b084db10de343c3358c2301ba038c8b68d090156021c068814b007e031c59f80391a22172c0768e630d423f543558543074216ac2d6809700f21cd47f54039805231540b084db10de343c3358c2301ba21541378cff018a45b468480ef01ea342c9368039041e08842b28cc481eb050c249865322ed03be0628161005221bc26d8c551a1e45b4684808701a2031c06e90530d6e1afc0b184890916342c0a18653110a482468391171a0903b60d381a1198a413c67040c58052058443780e3018a33ec0b0802909b621bc0718c551a1e45b468480ab010e034401f8855018e122c685910f04de308c3fa8cff0de61ae482d8e27198a370c39d40e3805a034e8368ba0818b00a462a8d0f02c221bc26d808701a2031c67d916d1a1202ac01f881f198a398c827873a81570c1c17d83011a16341c68280698712102c7ab40299a1e034c685802902c202ac6418069091634248b68be702aa3404792826f057101a60698d0b00d20fe420e8d0715c2308c01780ed05fa010c02380c702c20314269914501c605b2076c0c3017602d46848ba1217a2f9a062c0690832107c0558c83018a33ec39d81ad1036344411d81bf04e63b52071c0731a1903160148f248157034c034841d1a0e107c0148f2501c603140a68be71a1602ac24580ec8157342c06380ab01db444468440e399f6066439d81ad103605bc0c98d1109d62e9a055c0c3005e38b2034c1190053034c68580c7003e03ac641814d17ce034403483811a12122c014811700ca02a2014cd0b060e0dac0718c2301b6009c1fc841f08f242841ee802924da25fc1d486111c41) (ReplayFast.packedGroup 6 0x32ac0c58ebb1e4e322c0a68f2517e6007c89c418b881e03066998073021d029e06180bb016a34b45d490bd17e5024e18381cd208a34b2002cbf31956344c014814d09ca34d4645800519da079407590ef1a6200b45f98051035232ac09580c11d5220dc03680651a560bf40c581f7014e122475d85a90335001607590ef1a6232ac0148075012600b40d480c11d5220dc695882103161aac2448ebb2282025419887df043200146d742019b3611da0f8c0c3016a34cc69690d917e507be689819f035a33b43b78d3683c3010c02890e71a55077e26684e6839b0bf41818d2b057e34a20e5c503208d06d612e9255046906be15e82f905a1062e02182fd021905fe31a863d08b9043e087897d02fe257c302818b15aa260a0c5c18b067e28fa0c5c17f11f624a46bb878b0406257c3028a3f07b63e8c4bd818b0b46260a0c5c17f11f624a46bb878505ea043c705897c830f13ec8ea410f830e260c67482990bde18e431d897b12da043c0c582870f52081c62485d8831705fc0c389830fd625fc2fd8ce90c7625b431c897b1252080c12985d905220f7c8de4187947e21ac0bf895f08e218141ed8faf12520984069914f209e2b842ec8e87030e25ec6738c4d047e3f1a0c3c18b031a3a1c4bd4181811225620bfc86b130105f6050837f079505e600a898c80af01540398056823f02244ba878912b904162518072802b02244d0856f12d624d400a84bf0c3a04140bc855b120e047c1008abc82f326841ed84251e72256a08fc08908e202244d0856f002a25ac08284bf00f61ee40d74015823e00dc00a4121838a176200ac907126a17644cd89a100f600540c8411f933625ac49a874b023e2ab4505879113a500563678014823f0f6c25985051065041625f86e5011300dc144874b011204840bc811f0912379c3ee89391446041401b8966820b2b0428285670966162c920825708fe2a043cd8303025e1d243ac8dad088213142d88ad3020a1cac1d181cb0fce439208fc74b024200dc51f808902f2047c2c289670662159c259858b0c3e49d42fe850504ae11fc3cd8797150210cc21f843d05961d243aa87591bea041426285b123962b4c1cb83a70de207840be832106520d8c416906d10b621fc1ae888a82fb1d7c23181cb07c21f9c416411f947e24e4192811f0eb24234282896682f3048477c896082431d2c01b81210fba3ebc498412185121d2c044803702421b4c77c8de7046605f40bc85050c3e162c92082111be61e6c12383ff13ad05f63a5803702421b4c04482891bce3be430f858b1be624fa090c0890e96048477c817d091205b42ff861f0b160f6c93a845b02fe11ac0c082570f361e643cb85dd0b5e1b546fa82131fd6152c4ee417d82423be43a580890b1600dc4988723066504863a58295088e051c80640898e9600dc09083310c2a28fc0c3817d0c2a0a2471785e90bb2366c71f81b506de0224712894a836b017c242417d8e9600dc09083310c2a28fc0c3874b051238bc2ec85990bf242bc01b8a3f02fa18ac01b90af12620a246cd89890e9617642cc8e0707b61e7a0bec3db0c3e243c21a927502fa3eb40f7817f0f32177438a877904264a0c3d68716830f265c4b287c90f8e187c21a817d0bfe0f6c0da846a82430a248cd874b006e07c40908ef90fba061c10b81cd002e002403984a32036098c4cb8965125e187c0ef83db042a3eb2131c1651df20a248cd87dd030e1d2c71788bf0bd2176414b8533054a3aa44734247934648dc4d5421785121d2c01b9233132e187c2ec8965246e250a090c75b0e960484147821682431d6c144846f09e2466c14581871b0637c416f8120842f2594381894283e307c41f9875a83e300dc1f9846f112228ba0efc5ff0c0217f450e41cda042432403941b583de07340bf41b38e0e174c928412787b212d431686a6813f28fc093835480c7120c242841d2471014e14c915c809318e46744033844e172c25881fd03f60152007c68704c6280a004c1b5089610b40048033001e1b8c4cf899b134215a4475899505ba07c2007c03300121134224844b1c2e0124007895b08f20ee403185a11d3213541c6861b0dca0814208400f801200cc70b89a1089a1124024800f078249740ef85870b3a0c9c70b8995096a13ec2ec8e950ea2184c483400f8066385c0da844d0892252400781df072e27bc2ec400f836a00cc70b83db001211d44a483231342112c4cf85ff089a1124024842d09f6014c559898d148214944ca804f03ba12d4256840d080a2b74160800f082e085c49a40538bae1884559899514822632019c033093e12646b14033813e00cc22684490c3e06d42ff842d03be13ec322877905ea38da019c009013e187c0da85ff085a06cc4cc82d508f200cc4c9850100a619143b582470ef50b560da809f0c3e17fc004842d12b241f43cc87470c9219141278501132618f402e82f10e9a24ca0d9c1b51fbe027e00481b508963e944ce4009836a1124225842d0e9618543ee82891df21bb400483991b1a1d041478147013e0b6c4c4839b1289027e00487dd1df2363414486772336061c3a5844b0c5617642a786750bc618543a0809f028e0e6422482dd174e102c0d98161054a057c40388f4836706cc7d4917520b20ae2004cef905121f7430a874b036a1134224844b085a127c250800905aa)))) (q (q (ReplayFast.packedGroup 6 0x1be1528c2d181e0ab4146404d854a0ab406a82ab009a190400b8cd91b7601bc055844480df09e41068f8107a901767ba8084809b013411388e1054a059402e810b055603540db80690cde14ca026c2ab054a03540348cd900ba37947c382ad011201340024069a2960bca02ec16505560ab402e82a50f29017682687f4809b01ec02688f112060a54922404d852a4682021c2ab000900fe0668378807b18dc0b58658807305ac5554027803e02a2002c005004e025c6554027800a009c5f980b9016602dc6968ba919fe34d424e8d33014216e40be4027a0da00145d480bf1a5a444469a40058072009c01f920b00d200f469a8d331d76010c5f9800518c2055c29e8c8a807f001463080391852037408e80fb004e34c40028c61009a0fec695803d1a5a0c1c01c8c29023a00bc01f86b91c4e01746898099033e06b46668ced1a6e05bc276405d800a318401f8039185200bc08e80271a6200f469683070d72389c02683fb1a560fe40348ebb055a00a40d5819d021901360138d3100d200f469683071d76010c5f9800518c200e461480dd023a00fc86f804d0d761cb4221815d04aa405a026c00518c200fc01c8c29023a03740138d3100d200f4696830721be3aec0218bf301fa05741289016807b010c00284e5009a34ac187803d00d2122406b83cd066201bc0218bf3000a318401c8c2901ba047407d81570d72322c35691410259013601e804300d212240138d31000a318401c8c2901ba047401f82fd00de437c02e80d7009a34a40138d31000a31841fd82fd007230a406e811d1cce1ca404383310a12492c69b406f872e009c69880391852482c1f68d33069608040e7403d80862fcc0138d31000a318401c8c29023a0dac048806f1a560fec272815701ae322c049920b062a013403c803d1751024e0218005004e34c4630806f1a560fec1b580391852024427280d701ba047401f90df009a34a411786f90d6e03ea048c0271a620bf4695806f86f634d2021c0431a69013618a80da8087009c6988043060e4444696404380d2009c0618d2b222234b475d890b0192009c698800518c20fec01c8c29023a00bc01f8c8b202a0dac8368ba90182024403783191a6e02a401080430d261bdc0c7809305d1010e021804c8123030403480271a6200e4614800518c2036c06e811d005e00fc03b90df019e0aec04840db8332013409f8046819f00bc0919136818701a4013800518c2033c6558ebb22da030a067c38920290306013800518c200e4614811d1a52482c19b81ca80d334cc0348335021d01a601380c0808706ac1568cfe804f036c0138cab008612240028c61007230a408e802f007e13940a58c8b22d200a40998e63004e32ac0028c610296322c0678d2d1a6a139417d83011a5601a46944133833a068c676904f1999009e01380db800a31840998cab0296322c27280db20da34cc23880f91b3611bc3238df10cda441c58d91f71e1504ce46480371161036e06d8d751955036e09980db191504ce6ba80ce825b2ea48218d32819f34d48b6805d800a139201cc0cf000a318401c8c8b00ba03240ab8bf2821b34dc6d28cec80bb34cc06786431a6900e669980cf01ca49ac01c8d35227624f201ccd35019e04b402e8d2b0836033c09c803902150176002805d05c60fac086412d892e34ca06fc0f9001a4302067c0cf1a6a001406f812d05a612c48b684e4825b037c860800d021b34cc07cc6c708e1037e6458cab01b700140a58c60819f32ac0028c61221e030e0a58c8a80bb34d4206805c814f06d402340438186010c6964097817607c45d4409389c233b2021c0bb016a010c5d48bf3075e4042021c0bb016a2ea481f8bf2800b001469a4027894234ca002c339004e00145d480b3017e02f45f98d2d19fe0e046e44027804e2ea4002c005019e34ca013c0df1a2634c409780f91916001409980431a56107404991471e66009c06d8c29208a34b404b81cb066e34a40f0804d21bd025e0168d131a6204bc90581e121ce01348918bf30d3a0cc48b3404381f2322c03b802d01be344c698812f000a010c17e80a71042389c34f86ab0d721ce404b8331021a2b84614920b21e647646998ccd041e125c81c81851b8605b469b84bf19da1384286410d81be344c698812f05fa00b402180a71c4e1ae407c8c8b208e2b8461440a781f2322c03b80df1a26001409981a9035a2b840268cff1a6e029c0ba8d2c81f302ac00240cf819e203206fc0df17e600141518d2502b602ac64540df800a03244068d32814f34a490586b0800b00147068cab014e0ce475d8c8b029a44445f940a786720302026cd13034a06ba002ccab014e0fe4207841d083e34c4695812d00860bf45708c29005e062c68980df175200140868cff1a6603e40cd804d09a5066e0cd920a835f07bc66640f9985234c417e833101f2482c1a583571a5a10a41768bf281f304b407c8440800b34c417e8043195604b42448ebb1a66001488881cd17e60cc41a591411a52482c35586ef035d001675d9111000907366898c29005e34c426380d91a6e488c0d6869f15221ce490591f5102e12fc2d4851081bf062c570840f083a34ac655841f01be3aec85e8d3317e6410c0a68c8a81bf30a469882fd07f234cc06f920b06b2066e3748073147d037e85080db01be404c645418b881e) (q (ReplayFast.packedGroup 6 0x18e431d8e0d235a065c037409f81de17bc04f88150c76383436c88270086030413b82a91a2a2fb40ae8c5a8183027c40a86d90c72495c06040ef813e205431d85ef01de03d605f901906cd027e02586330c76115c04f8d5e81df3ddc36c827e81db325463981571815039e0768c8881130224279407b811201ea072c0890a69037e04487d081bb02244ce40db8112241206bc08912e90356044896881a302244c940cf8112251a066c0891331031e04487d4817b02244d040b78112262a058c0890c3502ae5c98b8d02962e42053c0bd1cc901e60448078803b00740a94001850e000204ecef1202a12c2047cdc3212639ba038c579032500fe01f8ef080d3209c36c88cc80cf38040c38ffe80c702ac82f82ce80a706dc1a2833d013a0fd42df834f0a6d012e04484708063350c0f38c06800300c402580190132019c00c803100021a1c0258099215e28fc0318466809f011c10f89ac8063000410280190d0e09f42e584d5001a443c11b9129047a10441e88f270db20e1a015c42b12f1000602790af0032012c570802b027a026451f806708ce11dc06f81d10afe0002015c053009e081411a800d005600c2033c9c9147d014e027813b054241347d0404f840a003411b82390786097c015c27302e1006602780190056003407c86c4809f0064015800700d208141e38129059e1fd411a8043009e05940dd8a030063413413e4007800e120a015c019040a0a6439f80570dbe246412f8129008e0edc240401980a600641e483bd078a42bc2428dd480330814015827d003209740da830d0fe900660478205005609f4754806903ba011c18783b7003100ae0478205001a15840e481c700e2019c06c803104e6011c0c182c9046a08e401582a101ca3e82033c2050ab6155404780b1016e019c06b82a3008e26b45014067840a023c03381b503b9019e2ad808f0aaa02c405b80c700ce029a063c00d1c5e09d4066823108ee0da205bc31d0b89029e102808f014d02c604780b103ba3ba415a40b1811e019c15781690252015a047c25f00ae023c066827504be0bc4098813910b1023e102827d04be0bc409c835307ea097c1788101011d01a610280691afa08140348237028608e40dc820880d304f40348209040a39ec0da40699cf6012a018c1bd0d95003e018804305520a8c034857d001e363a034c63f006204fc0618043016e0aa46cd82a30052093c1358fdb0a7206e4058806910322402058c08d1b36043c002861f021602c43828960816f0a8c92340b18a0a1c241108c3a8063030c021810f02c20aa41518029000a02c40338199037209740468601016e01a476480310f4a241430f873d091e12441a3843d087e3a4a058c63f01860aa4002813f008600a4151826b041e05a43478295016203245d68bf903aa01d404a86af0dd60a12061c66f05520014151816700863364061808d016e30b411087e919a1030e66c82050bb2190427a81e8818307a42ec40bf820603ba05cc0430051005600a8a9c80c7018c2cf8228816f369c78a80e704f102ce8b48580815b1fd4050c21d011900ce113801b04d2099c01981dd22520262019c26903ba00ca01bc037002611d204cc0730961025e6bb87850e5e181c1ef8e290a9242da049c78b0e8e228a02cc0970126016449740938112024c4994097811224ca046c023126a18ac0118935011202344994093829e008c56a893481230024255408d9ade249202cc08d00b224c2046c0130dea006c490860d1dea249a02cc92500463f7c49a404980b2470a011c023125e38fc49985690092248c40989248093169c011892f0cf6246c04640238122249c04989230092008c4908e3f0fd624cc77b8930804715fc01140938122249c04980491259024e274818d0bb1024631d809119d224ba048c5d91dd6248c371810f1c7e24cc1ce878f03663e42046c935011a3ef4496408d9262176444188f0811705940b380430492172a043c0ad0b42022a026c261006a0a1c15c8057107a089c1788205027209f47748686809700d4143811a806b1fac02181fd03f6013402584d900690216150834080f3005c2384063802e11ca02fc49f0209015e15880430565015629d8bec806b010c02681fd03f6012c01a86c480970154039804b0cb901360fd81fd0086013402b81fd008a14ac026838304d20a841538035006e010c13d8f9d0c8211c40a9404d84d200d40fd803703ba08c424a403583f607f431b824b006a0a9c150804504d208ec2f4804d061e0fac7938278809b18dc0fe81fb049600d4134823b0bd2011429582a1054e0e0c13b4035806a07ec0fe824b0cba170400d8043021e19bc07a403583fa07ec125865d0b820a4c00d803700860a7401a84670cbe03444af8d930dce042201ac1fb03fa092c32e85bd03da16dc01a8111011a07f40fd824b0cba07b48a980350ec616f42db808b053a1704083801b04fa1584031403583f607f4125865d03da453429586371d620a4c00d8037008610740a28035083a16f42db808b070a129413a805f0a0d010e0218139009a3fca037c8cf109d010e15582ad054a010c66c80c71b76213a021c2ab054a031c15282ad0556010c037881d18b501be66c8dba808701bc03c821d008501e6120824305560ab415282f119b20a546dd829113c240140558c5080df01bc02680d51021) (ReplayFast.packedGroup 6 0x8601082b8802b00c400a8fc11d15005600a8031019a3e945304015806200544cb83db019a3da44cd401592fa00c42328fdd002a3ebc02c40318dc625f200ec299003900be0968580802300440018043016604cc00b80090192027407c4011800607ec0fe804300de00c4159802f222202fc00880848063012c0188035147e010c4e44031806a000c0218457005e103c025815322d20d0a017c0030165009614089771e8e2522010c00300ad004608a80110565000e020803d053a0a8400187fd00422b843fa8de4800700f4020829d054200bc021829d000a00c402082a100062b840568c1280070a740028031000603dc10e829d0542042a001c041004a000c5708c34804b00c4020803d104a067c5708c1e800700940a680b5006204ac14e804100a20a840298c11187203ac3fa8ea91c1a20dc1fc8c3105fa016c0b18e631cb61b0c0018253014a1fe202dc06500da09d40418c370eda0fd426b405395c20102017c1371b72031493b4025806200f4020882517c2067c0218bd5025606dc14e80050542014c5708189177e1fd410e8de5005e00946dc8c0280a71d740298852805f00bc0288651181a13445fe830307da03fa020c03d036e021c018807f013e31440cf80410086311403a8b8f017600b44768bc700b61a747318e5522820cc4244846f18dd016e0218859070e01fc6228075171e02ec01888ed007a06dc14e82a104ea02c472a86bf02c6016c050832f012a0e940fe80a8814306dc06c916303fe028463a85b903b60c14633405b98da032c02d40b18086216413a807f178e01d45c7803d036e0a741509141066202c404a80a118d631b4065d163061631d2058c043070e03640fe832f073e02a62a18c6e81430e1c0db81ff012a31ac3a783f4810f032c0ff80a9010e0084474409fa09e00f203fc07f008600c401e809f1b5e09140a5851322d231fa04fc043006200f40db809f09ae202c30b8245209e144a04fc043006200f40fe857b048a413c0438512812b0bdc18383090602011c636836118ce04f426887c280eb41b4021807480a7458c029407f808600f41508825118d00f603f8031008600f464c829d000a086c046403d80620a74002803d0436023403fc29d0542211a03acecb10b100f601e8cc1006201fc3f78043000200c414e800515c201d203fc4d700fe2f6c06580a9003e09140898c4680ff09146238ea9029a31f201ec29d1b7600946d4916917b601fc26b8113007901fe14e8dbb1b5245a45ed8177004a06c40ca803502a2311c66e81191046107c41b81bf238a02c203ac0a1183100f60a88c4680630a840188ba5008632948368bed029a321c1508043007a00c438e8ba480630a840218ca5053200c4244803d1a3e0ce43058d1d22222fb40a68c87090a0ddc1bf82751d520fd43a181d880630a840218031007b316c65283ab029645a4643403185420a740028043194a02ec01e81630d7e395401881d7198e06dc361802d15c206243fa8dc31bca3d7467580251b5201d4031810e80eb046441b8419083e345c0df807f099e348201ec8b915c22342018d0db012a321c03a916917d9007600e8633013e48aa00ecfd3003a103c319868b0ab63a3c72084b701f60c6a00ec09f1c823a3c018803d02d646b4319868b0b4e156c2a7811b00de0adc00e827f0bd217d432a84270626040200ec281013e1b64025801c806318cc34585a70ab6390404f8f89200a09dc36c8df10bea038402580570062054a070c65501c2109a080c655084e3c7c6de91e2807b05ac1548e0f1f1621d401e40c9877211e425640798192009c7c0406f80f2040404482a7053a010c143813105da15548b488cd041609fc19c8dbb020e444451f899f011a094c03783390c1504c602580f880f3022414e829500f2350a080c29d026a0a74080863b0d163bac6e48089008604b4098810e826b4574099c1fd008603048b480a910522332098c089053a010c2a7855b0ab2169c17680bf1d96012c4e480d90fb21182096c82721fa02fa059c043016504a60ac8c72824f16446cb4031818600c2091c9fb1402279c09389f2806305047f982a31ae203242ec8029009600c208ec001050e0064045411b84c212f2088c9031eda23e2086c5cb03be1722085c7f5011904261c58880820b4a1c4b5410380ae030c15a40b981ba034428088050bb1028e23c8956812f025c0fa85d8812f040c1408097017200a402b85a90e22032c7ed8581104e003409a40978172040c01482a102120a0404b81050ada267c2ec80dd0f961f342c5862b1c120dc40e282830f3624c436a8759069a3d840f585b5118e028c05a81a10612223c1d5410985022b843fa893105060372081c1030b5202e4084802909ae02fc7548826821316a401484d722d2032c59888cc820b0a541488a0a8207001414e80288203010c26b829d0182045c8b488cc816702cc30740978bb20a6404f810112e603bc04b879507ce105a04bc931012e0372080d11d12fe255c0e281f50ada05cc05287650da20a447b040fd801a038a07ac299013d02be0778ce8813f02bc04f8e70815f02bc72087fb102a17644aa898f0d0a25c2057c7fb015e040440a80fd01ea38344264101802e027c34640fd813a405403940fb9e4e49a479240f9996e3d946a140ef8532027a060c225017d027e077809f049e))) (q (q (ReplayFast.packedGroup 6 0x256c05d8edd012900560018051120e15dc00c899f0c4217ec0068015021e198c3c587190e8e13244b5401980060134046801d132a006427d806d131a2af4483401d80060134008808702f100662ec8003002201040268003120e00c42bb81c50f1a47ac44e895b009e2522001c025000600ac08f801d00310096015801d000625dc00cc4830016383470c40038032000c01485d903ea00ac00e80d311f2241c2a688f68033006401b802d016a02cc0128057037a08ac30b802f01310096013802b00e60a1c0468601050200b405980b503e600dc00c801d007202f40128349075e265404c85a502fe104a01cc02b003a009c0398287011a180401682a7050207cc01b80e505ae17642c784890cfa0a5c0d384bb0f3232bc68a8371018e037c3a38259021100b6013802c806f009c021802d8052040c1408046804f176400e802702ca010c06181d302ce00a432e81f509f6096c483880511fd009e015866f018232bc6a28027119638c4888916901e203cc04c837510890066015801d005a0b5c0728039011a00dc14080550b1619f400c87990f2e1b84709803f01ba0a541264055803a017c05e404781ca00742ec8073008e034a01bc0390056007401682d7000a01ec02a810300ae07cc02181bd006e0e5c44a809880ab162c015801d005a0b5c33e879b0daa00e4046828f01d617644da8066807300ac016801d050e176404d8039005207d403389068073000c034402d8056007401c80551f1e121c01640558056007424382ce80731764015801d02ca030c0e981672032405432e84fb04b60e5441880cd0f361d542e880a500a900ae031806500b600e4015405b80ee0074031806b00b501de00e810500b501ae046878b0f0a1cbc4b5817907b63a2c7e2895b02aa2652032c5d900c6016c14b8065000a00e4046860713c90196031805b050200ac046860715aa016a015c637001a081420b81490056453a031c05b0ad2018c2ec8073052e225c914861f0d9a1e6c14080650eb2463c0fa808d00520d6c00181e312c5018e00e805b133e241c031808d1aee1e2c3a390ed09f602b47ff805f80be256a031c01d120e267c14385d90cde07d43bb8029132a000c0f1405b803a016c05e8063052a035402585451ac602342018aaa80b7016c05e4063817a018c02dc0dd0172187c06d805b0bb1018e22580bd00c6060471b87970eae0352031c46508f201ac031800a80e7025c4814067920623e452188f680cb35bc47b405f803a0394409896a80b73fe414b879b00ce1b544da8180808f07d49148906806f03940d38036807f0184332403780f60012016c3870db2088a00fc06500b6011a005c00b005a2b84021803705460a7c7c0801f224a0b6201bc00b005a325403c80d8805b32540948d4500160a7c00280ed00160a8c68f800b008600a401b812f00161fb464a81a9007e00b403b81d5014e0c1c17e90151e52356a01fd06d176d00de005808903a63582005c089059e00dc005808900123e3a01bc03f006e022402f8090807f00dc0448009058d00de8368089007e01cc0708271015600dc07380031086075406d82c301d100de138808900060a6c25682c310861f8404680d304a600dc06e40e180e602247c782c680e7009c044805f01d100fe044807301c212a4102803f0aaa1002070c073001a038c07440738446022407e8072818b00440814069808601a200cc97301ae0c5c4bb400f80061764007802903ea23d2007c95b000603840468205009a0a1c00c800112ae0314007827d046e23d40028029100607545db40e18bb203844ad40eb830223d4092895681c306048c788f481b335140ad8c0a81a717640fa80da8153004402c80a8803b16a400e4015823a0052066c5a9024d032e0868014809b013400a400180020052047c08f002900ce0198014806b00d400a401980320052003c007002901260248014806f00dc00a408b81160052009c0130029006e00d80148103020400a401180220052064c39300290316343801480bb017400a40bf89aa005205dc1f9002902d62d484d6816716a4405406b8b5201aa058c227002902be37a8014815b16a44ea40a9a4ba0052050d21b0029027e3f28014813b480400a40958f7e0052043ca41002902168e18014810737dc00a407f884a005203ace39002901be742801480db148400a40658a36005202dc519002901662d0801480a7167400a40518af60052027c3b1002901161dc80148083172c00a403d815e007600e85d8804f045c08c8065004d007600e804101de0a6401e80f501de0a643468481008300540778299059a03d47208eeb011a010406880dd0a020eb2020c10f20ee49ec3c6895312ae1d548ed403d9db648aa01ac287003100c60c880bc80471a6c704401592ca00544cd8fa50199005600a801d132d005600a848902da18fc018802308ae12040778299019a181483486911a7a0a44091820313bd008e14c80ef059a005406686c1004500c600a848902da18fc14c911d08ae444c2a18d3b052227ec06688a9002b005401e8031006a266a00ac04112fa00f4018801513360334302826d085a013c04c82cf090e0ebc1dd83b5008a008414082871e8e2852027c16702ca023410280c3229e034c143865d009e466c29384e6808300c47d7899a807b00544b840359486265a018c0f512f9) (ReplayFast.packedGroup 5 0xa5c39887370096000c06b8483000a142c04180ce800f000401e80bd000e06042cb8009090a49d40058797028e1a5a004c001000e0604193803d017a187c06d80030cde487c3cd87970e1637d400285d91f2201f41cb80b70012022c04c400580020604193803d01ae121c00290b8800f000401e80bd052a000c000803d017a036c003814700160034241804b1fc61e6c007807f0876033a007c003000200f405e80db038617642cc800f016e12cc2b98dad00230124067400f8bb20724001800b0002036c05080d100e2033c042809520da4494261400d8006001c0a3800b000200f405e80db008a11e400b80d7001a003c2aa85d90b321a943cd8015016e00440688071003a033a008c0030022027200ac0030002036c25985731b5a02a4067400f800200f405e861f0d020004001807f019e001c0a3800b08f2035c1ef8f190f2d0036000812101b5001e000803d017a111c06a40018002005433d800d09060222002c1470015000600180070162006400082810009001e2ec8003002a19ec040800d00020a1c04680110b320a5c00382b70066070400c91ab0cfd001e00a82970b3200340008287011a181c140867b000609bc315800b0cfe121c3cb80a91c2608b433240018006003400a80c5051e176431585991ff21e64370800705860004010808d049e00cc00c8125151a25ca003c015000619ec062862b0bb200440b080070016051c485815f001e01140644007800602c400c8167002a19ec006919b0022121c0038059019601743ef401d858a0252002c577002a0014143806123250066006811100290036006810f0bb2000c00d80150b320a5c70486830d3623dc0a385770b36002c13280a2801b003404680190c56005200cc0151ade176400a918f11ed0036244804b002a19ec001800d009a081431585d90cde35bc0118dd9028e23dc0058577090a0b9413280951289005601e8019003a000c00a8995133e17ec0088087131a15bc6ed878d0e92000c0088087131a043c029899f120e012c00f8287006a00043d880bf013e406a00fc90700060044043898d011a05ec0498cdb12ee18f4047401d800600544ca8019133e0044043898d120e0074046807b00621e2c36d803a803b004401a8001008205940b3801e802b00644cf8015131a007408783f712d500764838015131a006425a899f000617642ca802512b602a44a48325003900962ca8907002a263400c84b5133e0c9c00ec6130ea2465200ac907096a000c0088051002a00c43c6801d00de256c193889b0bb1007600a80310f1a01ec2ec801900961d544838577133e188400180110b2a071403886691292)) (q (ReplayFast.packedGroup 2 0xf405e8003000e0374002801b01ae18a41ef866f241a00240c080af016d0026000800701ba000c0028013019e00f405e801b01ae0f7c76f87370f3a18a406f80c70cfe151c19d80d4800b000400380dd007a02f406d80030096176414b80050112121403a80d11c061e6c0388010800b000401e80bd0bb2) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24132 : (runProg 6 (evenMask 217) (s24132,get4 s24132 0) p24132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h45 h46 h47 h64 h78 h79 h86 h87 h91 h93 h96 h106 h109 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u29 := (R u93 Z1447 93)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u125 := (R u121 (R u117 (R u93 Z3149 93) 117) 121)
  have good : Claims4 f s24132 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4210 u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1235,(R Z5303 u87 87),Z1235,Z1235⟩,⟨Z2213,(R (R Z7026 u64 64) u128 128),Z2213,Z2213⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z206 65),(R Z4562 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1500,(R Z5780 u106 106),Z1500,Z1500⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z7340 u47 47),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z469,(R (R (R Z4764 u14 14) u78 78) u86 86),Z469,Z469⟩,⟨(R u4 Z1831 4),Z6266,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2671,(R (R Z7659 u64 64) u128 128),Z2671,Z2671⟩,Z3674⟩,⟨⟨(R Z911 u86 86),(R (R Z4887 u14 14) u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2012,Z6725,Z2012,Z2012⟩,(R u117 Z2784 117),Z3866⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4270,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1305,(R Z5378 u106 106),Z1305,Z1305⟩,⟨Z2236,Z7112,Z2236,Z2236⟩,(R u57 Z3001 57)⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4604,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u96 Z1637 96),Z5864,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2493,(R (R Z7433 u64 64) u128 128),Z2493,Z2493⟩,Z3353⟩,⟨⟨(R u4 Z554 4),(R (R Z4787 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1871,(R Z6386 u46 46),Z1871,Z1871⟩,⟨Z2703,(R (R Z7732 u64 64) u128 128),Z2703,Z2703⟩,Z3719⟩,⟨⟨(R u4 Z980 4),(R (R Z4903 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2044,(R (R Z6828 u64 64) u128 128),Z2044,Z2044⟩,(R u117 Z2835 117),Z3970⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4472,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u27 Z1346 27),Z5687,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2264,(R Z7198 u46 46),Z2264,Z2264⟩,Z3060⟩,⟨⟨(R u4 Z351 4),Z4678,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u65 Z1692 65),Z6022,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R (R Z7500 u64 64) u128 128),Z2576,Z2576⟩,Z3471⟩,⟨⟨(R u68 Z590 68),(R (R Z4844 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1951,(R (R Z6490 u64 64) u128 128),Z1951,Z1951⟩,⟨(R u53 Z2725 53),(R (R Z7791 u46 46) u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3763⟩,⟨⟨(R u68 Z1016 68),(R (R Z5152 u86 86) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2070,Z6910,Z2070,Z2070⟩,Z2904,(R (R Z4028 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4526,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1433 96),Z5749,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2294 u106 106),(R (R Z7256 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3158⟩,⟨⟨(R u1 Z404 1),Z4713,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1764 u106 106),Z6130,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2623,(R (R Z7577 u64 64) u128 128),Z2623,Z2623⟩,Z3575⟩,⟨⟨Z758,(R (R (R Z4862 u14 14) u78 78) u106 106),Z758,Z758⟩,⟨Z1972,(R Z6642 u47 47),Z1972,Z1972⟩,⟨(R u117 Z2751 117),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3809⟩,⟨⟨Z1132,(R Z5207 u87 87),Z1132,Z1132⟩,⟨(R u57 (R u45 Z2100 45) 57),(R (R Z6970 u64 64) u128 128),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,(R (R u57 Z2929 57) u61 61),(R Z4141 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4218 u87 87),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 Z1271 121),(R Z5310 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,(R Z7034 u47 47),Z2219,Z2219⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z213 65),(R Z4567 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5785 u106 106),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨Z2454,(R Z7359 u47 47),Z2454,Z2454⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4768 u14 14) u78 78) u87 87),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u4 Z1837 4),Z6302,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2681,(R (R Z7677 u64 64) u128 128),Z2681,Z2681⟩,Z3683⟩,⟨⟨(R Z916 u86 86),(R (R Z4891 u14 14) u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2021,(R (R Z6747 u64 64) u128 128),Z2021,Z2021⟩,(R u53 Z2807 53),Z3875⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4286,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1319,Z5405,Z1319,Z1319⟩,⟨Z2240,(R (R Z7136 u64 64) u128 128),Z2240,Z2240⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4609,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u96 Z1644 96),Z5869,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2502,(R Z7450 u47 47),Z2502,Z2502⟩,Z3373⟩,⟨⟨(R u4 Z561 4),(R (R Z4792 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z6402,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨Z2707,(R (R Z7747 u64 64) u128 128),Z2707,Z2707⟩,Z3727⟩,⟨⟨(R u4 Z987 4),(R (R Z5066 u86 86) u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2052,(R (R Z6847 u64 64) u128 128),Z2052,Z2052⟩,Z2859,(R (R (R Z3982 u14 14) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4494,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u27 Z1358 27),Z5701,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2273,Z7218,Z2273,Z2273⟩,(R Z3075 u64 64)⟩,⟨⟨(R u68 Z365 68),Z4682,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1706,Z6038,Z1706,Z1706⟩,⟨Z2585,Z7523,Z2585,Z2585⟩,Z3527⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4848 u14 14) u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1959,Z6514,Z1959,Z1959⟩,⟨(R u53 Z2731 53),(R Z7799 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3780⟩,⟨⟨(R u117 (R u93 Z1069 93) 117),(R Z5180 u86 86),(R u117 (R u93 Z1069 93) 117),(R u117 (R u93 Z1069 93) 117)⟩,⟨Z2076,(R Z6928 u46 46),Z2076,Z2076⟩,(R Z2909 u128 128),(R (R Z4035 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4534,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1439 96),(R Z5757 u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R Z7274 u46 46),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4722,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1790,(R Z6158 u47 47),Z1790,Z1790⟩,⟨Z2639,Z7586,Z2639,Z2639⟩,Z3586⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z4866 u14 14) u78 78) u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1976,(R Z6658 u46 46),Z1976,Z1976⟩,(R u53 Z2755 53),Z3829⟩,⟨⟨Z1146,(R Z5265 u87 87),Z1146,Z1146⟩,⟨Z2138,Z6983,Z2138,Z2138⟩,(R u121 Z2934 121),(R Z4164 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4238 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1290,(R Z5353 u106 106),Z1290,Z1290⟩,⟨Z2223,(R (R Z7067 u64 64) u128 128),Z2223,Z2223⟩,(R u121 Z2974 121)⟩,⟨⟨Z225,(R Z4577 u106 106),Z225,Z225⟩,⟨(R u27 (R u15 Z1570 15) 27),Z5811,(R u27 (R u15 Z1570 15) 27),(R u27 (R u15 Z1570 15) 27)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z7387 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,(R Z3263 u125 125)⟩,⟨⟨Z523,(R (R (R Z4775 u14 14) u78 78) u87 87),Z523,Z523⟩,⟨(R u68 Z1853 68),Z6342,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2692,(R (R Z7687 u64 64) u128 128),Z2692,Z2692⟩,Z3691⟩,⟨⟨(R Z966 u87 87),(R (R Z4895 u14 14) u78 78),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2026,(R Z6776 u47 47),Z2026,Z2026⟩,(R u53 Z2817 53),Z3879⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4294,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1329,Z5659,Z1329,Z1329⟩,⟨Z2245,(R (R Z7157 u64 64) u128 128),Z2245,Z2245⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z334,Z4615,Z334,Z334⟩,⟨(R (R u96 Z1654 96) u128 128),Z5958,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2506 u128 128),(R (R Z7478 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3380⟩,⟨⟨(R u68 Z574 68),(R (R Z4796 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1924,Z6426,Z1924,Z1924⟩,⟨Z2714,(R (R Z7762 u64 64) u128 128),Z2714,Z2714⟩,Z3735⟩,⟨⟨(R u68 Z1002 68),(R Z5087 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2059,(R (R Z6873 u64 64) u128 128),Z2059,Z2059⟩,(R Z2880 u64 64),(R (R Z4002 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4501,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u27 Z1396 27),(R Z5708 u106 106),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2278,(R (R Z7226 u64 64) u128 128),Z2278,Z2278⟩,Z3094⟩,⟨⟨(R u68 Z372 68),Z4689,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1734,Z6082,Z1734,Z1734⟩,⟨Z2602,(R (R Z7538 u64 64) u128 128),Z2602,Z2602⟩,Z3536⟩,⟨⟨(R u15 Z710 15),(R (R Z4853 u14 14) u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1964,(R Z6554 u46 46),Z1964,Z1964⟩,⟨(R u117 Z2738 117),(R (R Z7822 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3786⟩,⟨⟨Z1087,(R Z5190 u86 86),Z1087,Z1087⟩,⟨Z2080,(R Z6942 u46 46),Z2080,Z2080⟩,(R u57 Z2916 57),(R (R Z4041 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4545,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u93 Z1479 93),(R Z5770 u106 106),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z7290 u47 47),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4752 u14 14) u78 78) u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1815,Z6174,Z1815,Z1815⟩,⟨Z2659,Z7603,Z2659,Z2659⟩,Z3633⟩,⟨⟨(R u65 Z843 65),(R (R Z4872 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2000,(R Z6678 u47 47),Z2000,Z2000⟩,(R u53 Z2759 53),Z3837⟩,⟨⟨Z1155,(R (R Z5272 u87 87) u106 106),Z1155,Z1155⟩,⟨(R Z2159 u46 46),Z6999,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z2942 121),(R Z4178 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4247 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1296,Z5369,Z1296,Z1296⟩,⟨Z2228,(R (R Z7094 u64 64) u128 128),Z2228,Z2228⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z254 u14 14),(R Z4588 u106 106),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5849,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨Z2485,(R (R Z7410 u64 64) u128 128),Z2485,Z2485⟩,Z3339⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z4780 u14 14) u78 78) u87 87),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u68 Z1860 68),Z6358,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2698,(R (R Z7722 u64 64) u128 128),Z2698,Z2698⟩,Z3710⟩,⟨⟨Z970,(R (R Z4899 u14 14) u78 78),Z970,Z970⟩,⟨Z2032,Z6800,Z2032,Z2032⟩,(R u53 Z2821 53),Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4303,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1339,(R Z5668 u106 106),Z1339,Z1339⟩,⟨Z2256,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2256,Z2256⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z341 4),Z4662,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6002,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7486 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3417⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1943,Z6469,Z1943,Z1943⟩,⟨Z2718,(R (R Z7786 u64 64) u128 128),Z2718,Z2718⟩,Z3756⟩,⟨⟨(R u68 Z1010 68),(R (R Z5138 u86 86) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2064,(R (R Z6883 u64 64) u128 128),Z2064,Z2064⟩,Z2895,(R (R (R Z4010 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4513 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1409,(R Z5715 u106 106),Z1409,Z1409⟩,⟨(R Z2290 u106 106),(R Z7245 u47 47),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u68 Z379 68),Z4698,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1760 u106 106),Z6110,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2609,(R (R Z7560 u64 64) u128 128),Z2609,Z2609⟩,Z3550⟩,⟨⟨(R u15 Z717 15),(R (R Z4857 u14 14) u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1968,(R Z6614 u46 46),Z1968,Z1968⟩,⟨(R u117 Z2744 117),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3799⟩,⟨⟨Z1098,(R (R Z5198 u87 87) u106 106),Z1098,Z1098⟩,⟨(R u57 Z2086 57),Z6957,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2922 57),(R (R Z4046 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4551,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5775 u106 106),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2432,(R Z7304 u47 47),Z2432,Z2432⟩,(R Z3209 u125 125)⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4759 u14 14) u78 78) u86 86),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u4 Z1822 4),(R Z6222 u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,(R (R Z7632 u64 64) u128 128),Z2665,Z2665⟩,Z3644⟩,⟨⟨Z864,(R (R Z4883 u14 14) u78 78),Z864,Z864⟩,⟨Z2007,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2007,Z2007⟩,(R u53 Z2763 53),Z3858⟩,⟨⟨(R Z1208 u32 32),(R (R Z5276 u87 87) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2189,(R (R Z7008 u64 64) u128 128),Z2189,Z2189⟩,Z2946,(R Z4189 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4213 u87 87) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5306 u87 87),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2215 u47 47),(R (R Z7030 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z207 65),(R Z4564 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1518,(R Z5781 u106 106),Z1518,Z1518⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z7342 u64 64) u128 128),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4765 u14 14) u78 78) u86 86),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u4 Z1833 4),Z6270,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2672,Z7661,Z2672,Z2672⟩,Z3675⟩,⟨⟨(R Z913 u86 86),(R (R Z4888 u14 14) u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2013,(R (R Z6730 u64 64) u128 128),Z2013,Z2013⟩,(R u117 Z2785 117),Z3868⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4274 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1308,(R Z5379 u106 106),Z1308,Z1308⟩,⟨Z2237,(R (R Z7117 u64 64) u128 128),Z2237,Z2237⟩,(R u57 Z3002 57)⟩,⟨⟨Z281,Z4605,Z281,Z281⟩,⟨(R u96 Z1638 96),Z5865,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2495,(R Z7441 u47 47),Z2495,Z2495⟩,Z3355⟩,⟨⟨(R u4 Z555 4),(R (R Z4788 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u53 Z1874 53),Z6394,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2704,(R Z7738 u47 47),Z2704,Z2704⟩,Z3721⟩,⟨⟨(R u4 Z982 4),(R (R Z5057 u86 86) u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2046,Z6833,Z2046,Z2046⟩,(R u117 Z2843 117),(R (R (R Z3978 u14 14) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4473 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u27 Z1347 27),Z5689,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2266,(R Z7199 u47 47),Z2266,Z2266⟩,Z3072⟩,⟨⟨(R u4 Z352 4),Z4679,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u65 Z1694 65),(R (R Z6026 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,Z7506,Z2581,Z2581⟩,Z3472⟩,⟨⟨(R u68 Z592 68),(R (R Z4845 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1952,Z6494,Z1952,Z1952⟩,⟨(R u53 Z2726 53),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3775⟩,⟨⟨Z1023,(R (R Z5153 u86 86) u106 106),Z1023,Z1023⟩,⟨Z2071,(R Z6913 u46 46),Z2071,Z2071⟩,(R Z2906 u128 128),(R (R Z4029 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4528,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1435,Z5750,Z1435,Z1435⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R Z7261 u46 46),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4714,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1765,Z6142,Z1765,Z1765⟩,⟨Z2634,Z7579,Z2634,Z2634⟩,Z3577⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z4863 u14 14) u78 78) u106 106),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1973,Z6646,Z1973,Z1973⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3823⟩,⟨⟨Z1134,(R Z5251 u87 87),Z1134,Z1134⟩,⟨(R u121 Z2123 121),Z6976,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2930 121),(R Z4146 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4229 u87 87),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5311 u87 87),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2220,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2220,Z2220⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z214 65),(R Z4571 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u93 Z1533 93),(R Z5786 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2472,(R (R Z7361 u64 64) u128 128),Z2472,Z2472⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z4772 u14 14) u78 78) u87 87),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u4 Z1838 4),Z6326,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2683,(R (R Z7681 u64 64) u128 128),Z2683,Z2683⟩,Z3684⟩,⟨⟨Z917,(R (R Z4892 u14 14) u78 78),Z917,Z917⟩,⟨Z2023,Z6753,Z2023,Z2023⟩,(R u53 Z2808 53),Z3876⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4289,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1325,Z5406,Z1325,Z1325⟩,⟨Z2241,(R Z7142 u47 47),Z2241,Z2241⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z329 u79 79),Z4610,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u96 Z1646 96),Z5870,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2503 u128 128),(R (R Z7452 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3375⟩,⟨⟨(R u4 Z563 4),(R (R Z4793 u14 14) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u117 Z1900 117),Z6418,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2709,(R (R Z7753 u64 64) u128 128),Z2709,Z2709⟩,Z3729⟩,⟨⟨(R u4 Z989 4),(R Z5076 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2053,(R Z6853 u47 47),Z2053,Z2053⟩,Z2865,(R (R (R Z3984 u14 14) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4496,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u27 Z1363 27),Z5704,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2274,Z7220,Z2274,Z2274⟩,Z3076⟩,⟨⟨(R u68 Z366 68),Z4683,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1712,Z6042,Z1712,Z1712⟩,⟨Z2598,(R Z7528 u47 47),Z2598,Z2598⟩,Z3528⟩,⟨⟨(R u15 Z706 15),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1961,(R Z6522 u47 47),Z1961,Z1961⟩,⟨(R u53 Z2735 53),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3782⟩,⟨⟨Z1077,(R Z5184 u86 86),Z1077,Z1077⟩,⟨Z2077,(R (R Z6931 u64 64) u128 128),Z2077,Z2077⟩,(R Z2910 u128 128),(R (R Z4037 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4537,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1444 u91 91),(R Z5760 u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2388,(R (R Z7282 u64 64) u128 128),Z2388,Z2388⟩,(R (R Z3183 u46 46) u61 61)⟩,⟨⟨(R u65 Z424 65),Z4723,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1808,Z6162,Z1808,Z1808⟩,⟨Z2646,(R (R Z7587 u64 64) u128 128),Z2646,Z2646⟩,Z3603⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4867 u14 14) u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1977,(R Z6662 u47 47),Z1977,Z1977⟩,(R u53 Z2756 53),Z3830⟩,⟨⟨Z1151,(R Z5267 u87 87),Z1151,Z1151⟩,⟨Z2145,Z6990,Z2145,Z2145⟩,(R u121 Z2936 121),(R Z4166 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4242 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1291,Z5356,Z1291,Z1291⟩,⟨Z2224,(R (R Z7081 u64 64) u128 128),Z2224,Z2224⟩,(R u121 Z2976 121)⟩,⟨⟨Z228,(R Z4579 u106 106),Z228,Z228⟩,⟨(R u27 Z1571 27),Z5812,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2481,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2481,Z2481⟩,Z3321⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z4777 u14 14) u78 78) u87 87),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u68 Z1854 68),(R (R Z6346 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2693,(R (R Z7696 u64 64) u128 128),Z2693,Z2693⟩,Z3696⟩,⟨⟨(R Z967 u91 91),(R (R Z4896 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2027,(R Z6790 u47 47),Z2027,Z2027⟩,(R u53 Z2818 53),Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4298,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1335,Z5661,Z1335,Z1335⟩,⟨Z2248,(R (R Z7162 u64 64) u128 128),Z2248,Z2248⟩,(R u121 Z3026 121)⟩,⟨⟨(R u4 Z335 4),Z4619,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5962,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7482 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3382⟩,⟨⟨(R u68 Z577 68),(R (R Z4797 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1928,Z6442,Z1928,Z1928⟩,⟨Z2715,(R (R (R Z7765 u46 46) u64 64) u128 128),Z2715,Z2715⟩,Z3737⟩,⟨⟨(R u68 Z1004 68),(R Z5127 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2060,(R (R Z6877 u64 64) u128 128),Z2060,Z2060⟩,(R Z2881 u64 64),(R (R Z4004 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4505,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u27 Z1398 27),(R Z5710 u106 106),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2285,(R Z7235 u47 47),Z2285,Z2285⟩,Z3098⟩,⟨⟨(R u68 Z373 68),Z4692,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1736,Z6094,Z1736,Z1736⟩,⟨Z2606,(R Z7542 u46 46),Z2606,Z2606⟩,Z3538⟩,⟨⟨(R u15 Z711 15),(R (R Z4854 u14 14) u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1965,Z6562,Z1965,Z1965⟩,⟨(R u117 Z2740 117),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3787⟩,⟨⟨Z1088,(R Z5191 u86 86),Z1088,Z1088⟩,⟨Z2081,(R Z6943 u47 47),Z2081,Z2081⟩,(R u57 Z2917 57),(R (R Z4042 u14 14) u78 78)⟩⟩,⟨⟨⟨Z175,Z4546,Z175,Z175⟩,⟨(R u93 Z1485 93),(R Z5772 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R (R Z7291 u47 47) u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4756 u14 14) u78 78) u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1816,Z6210,Z1816,Z1816⟩,⟨Z2660,(R (R Z7604 u64 64) u128 128),Z2660,Z2660⟩,Z3635⟩,⟨⟨(R u65 Z845 65),(R (R Z4873 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2001 u47 47),Z6682,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u53 Z2760 53),Z3839⟩,⟨⟨Z1182,(R (R Z5273 u87 87) u106 106),Z1182,Z1182⟩,⟨Z2160,(R (R Z7000 u64 64) u128 128),Z2160,Z2160⟩,(R u121 Z2943 121),(R Z4181 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4249 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1299,(R Z5375 u106 106),Z1299,Z1299⟩,⟨Z2232,Z7098,Z2232,Z2232⟩,(R Z2998 u106 106)⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4594,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u96 Z1633 96),Z5850,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2487,(R (R Z7422 u64 64) u128 128),Z2487,Z2487⟩,Z3341⟩,⟨⟨Z546,(R (R (R Z4781 u14 14) u78 78) u87 87),Z546,Z546⟩,⟨(R u68 Z1862 68),Z6362,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2699,(R (R Z7726 u64 64) u128 128),Z2699,Z2699⟩,Z3712⟩,⟨⟨(R u4 Z973 4),(R (R Z4900 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2033,(R (R Z6805 u64 64) u128 128),Z2033,Z2033⟩,(R u53 Z2822 53),Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4305,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1340,(R Z5670 u106 106),Z1340,Z1340⟩,⟨Z2258,(R (R Z7172 u64 64) u128 128),Z2258,Z2258⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z345 4),Z4674,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1659,Z6006,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3420⟩,⟨⟨(R u68 Z586 68),(R (R Z4840 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1945 u46 46),(R Z6478 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2721 53),(R Z7787 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3758⟩,⟨⟨(R u68 Z1012 68),(R Z5147 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2065,Z6895,Z2065,Z2065⟩,Z2897,(R (R (R Z4012 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4515 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1420 u32 32),(R Z5716 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2291 u106 106),(R (R Z7247 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3102⟩,⟨⟨Z387,Z4702,Z387,Z387⟩,⟨Z1761,Z6114,Z1761,Z1761⟩,⟨Z2610,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2610,Z2610⟩,Z3566⟩,⟨⟨(R u15 Z719 15),(R (R Z4858 u14 14) u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1969,(R (R Z6626 u64 64) u128 128),Z1969,Z1969⟩,⟨(R u117 Z2745 117),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3801⟩,⟨⟨Z1099,(R Z5201 u87 87),Z1099,Z1099⟩,⟨(R u57 (R u45 Z2089 45) 57),(R (R Z6958 u64 64) u128 128),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,(R u57 Z2926 57),(R (R Z4048 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4552,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5776 u106 106),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2433,(R (R Z7306 u64 64) u128 128),Z2433,Z2433⟩,Z3211⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4761 u14 14) u78 78) u86 86),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u4 Z1825 4),Z6226,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2666,(R (R Z7642 u64 64) u128 128),Z2666,Z2666⟩,Z3647⟩,⟨⟨Z882,(R (R Z4884 u14 14) u78 78),Z882,Z882⟩,⟨Z2008,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2008,Z2008⟩,(R u117 Z2780 117),Z3859⟩,⟨⟨(R u96 Z1226 96),(R Z5281 u87 87),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2198,Z7010,Z2198,Z2198⟩,(R u57 Z2947 57),(R Z4190 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4214 u87 87) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5308 u87 87),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2216,(R (R Z7031 u46 46) u47 47),Z2216,Z2216⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z208 65),(R Z4565 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R (R Z1521 u14 14) u29 29) u32 32),(R Z5782 u106 106),(R (R (R Z1521 u14 14) u29 29) u32 32),(R (R (R Z1521 u14 14) u29 29) u32 32)⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z7350 u47 47),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4766 u14 14) u78 78) u86 86),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u4 Z1834 4),Z6274,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2677,(R (R Z7666 u64 64) u128 128),Z2677,Z2677⟩,Z3677⟩,⟨⟨Z914,(R (R Z4889 u14 14) u78 78),Z914,Z914⟩,⟨Z2014,Z6734,Z2014,Z2014⟩,(R u117 Z2787 117),Z3873⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4277,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1310,(R Z5381 u106 106),Z1310,Z1310⟩,⟨Z2238,(R (R Z7127 u64 64) u128 128),Z2238,Z2238⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u15 Z301 15),Z4606,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u96 Z1640 96),Z5866,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2498,(R (R Z7443 u64 64) u128 128),Z2498,Z2498⟩,Z3357⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z6397 u64 64) u128 128),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2705,(R (R Z7740 u64 64) u128 128),Z2705,Z2705⟩,Z3722⟩,⟨⟨(R u4 Z984 4),(R (R Z5062 u86 86) u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2047,(R (R Z6838 u64 64) u128 128),Z2047,Z2047⟩,(R u117 Z2844 117),(R (R (R Z3979 u14 14) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4489,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u27 Z1349 27),Z5697,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2267,(R (R Z7201 u64 64) u128 128),Z2267,Z2267⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z353 4),Z4680,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u65 Z1698 65),Z6030,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,(R (R Z7511 u64 64) u128 128),Z2582,Z2582⟩,Z3489⟩,⟨⟨Z595,(R (R Z4846 u14 14) u78 78),Z595,Z595⟩,⟨Z1954,Z6506,Z1954,Z1954⟩,⟨(R u53 Z2728 53),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3776⟩,⟨⟨(R u53 Z1027 53),(R (R Z5155 u86 86) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2072,(R Z6914 u47 47),Z2072,Z2072⟩,(R Z2907 u128 128),(R (R Z4032 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4529,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1436,Z5751,Z1436,Z1436⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R Z7264 u64 64) u128 128),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u65 Z418 65),Z4717,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1782,Z6146,Z1782,Z1782⟩,⟨Z2635,Z7580,Z2635,Z2635⟩,Z3582⟩,⟨⟨(R u96 Z803 96),(R (R (R Z4864 u14 14) u78 78) u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1974,(R (R Z6650 u64 64) u128 128),Z1974,Z1974⟩,⟨Z2753,(R (R (R Z7851 u46 46) u64 64) u128 128),Z2753,Z2753⟩,Z3826⟩,⟨⟨Z1135,(R Z5261 u87 87),Z1135,Z1135⟩,⟨(R u121 Z2125 121),Z6980,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2932 121),(R (R Z4150 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4234 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5312 u87 87),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2221,(R (R Z7036 u64 64) u128 128),Z2221,Z2221⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z218 65),(R Z4572 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1539 96),Z5807,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7366 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z493,(R (R (R Z4773 u14 14) u78 78) u87 87),Z493,Z493⟩,⟨(R u68 Z1848 68),Z6330,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2690,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2690,Z2690⟩,Z3686⟩,⟨⟨(R u27 Z935 27),(R (R Z4893 u14 14) u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z2024,(R Z6761 u47 47),Z2024,Z2024⟩,(R u53 Z2809 53),Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4290,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1326,Z5407,Z1326,Z1326⟩,⟨Z2242,(R (R Z7144 u64 64) u128 128),Z2242,Z2242⟩,(R u57 Z3013 57)⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z4613,(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨(R u96 Z1649 96),Z5872,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2504 u128 128),(R Z7457 u46 46),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3376⟩,⟨⟨(R u4 Z564 4),(R (R Z4794 u14 14) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u117 Z1903 117),Z6422,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2710,(R (R Z7758 u64 64) u128 128),Z2710,Z2710⟩,Z3732⟩,⟨⟨(R u4 Z990 4),(R (R Z5078 u86 86) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2056,(R (R Z6855 u64 64) u128 128),Z2056,Z2056⟩,Z2871,(R (R Z3987 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4497,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u27 Z1364 27),Z5705,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2275,(R Z7223 u46 46),Z2275,Z2275⟩,Z3086⟩,⟨⟨(R u68 Z367 68),Z4685,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1726,Z6077,Z1726,Z1726⟩,⟨Z2599,(R (R Z7530 u64 64) u128 128),Z2599,Z2599⟩,Z3531⟩,⟨⟨(R u15 Z707 15),(R (R Z4850 u14 14) u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1962,Z6526,Z1962,Z1962⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R (R Z7816 u47 47) u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3783⟩,⟨⟨Z1082,(R Z5186 u86 86),Z1082,Z1082⟩,⟨Z2078,Z6934,Z2078,Z2078⟩,(R Z2911 u128 128),(R (R Z4039 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4538,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u93 Z1474 93),(R Z5768 u106 106),(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R (R Z2395 u106 106) u109 109),(R (R Z7286 u64 64) u128 128),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,Z3201⟩,⟨⟨(R u65 Z427 65),Z4729,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1813,(R (R Z6166 u64 64) u128 128),Z1813,Z1813⟩,⟨Z2649,(R (R Z7596 u64 64) u128 128),Z2649,Z2649⟩,Z3613⟩,⟨⟨(R u1 Z819 1),(R (R Z4869 u14 14) u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1984,Z6666,Z1984,Z1984⟩,(R u53 Z2757 53),Z3833⟩,⟨⟨Z1153,(R (R Z5270 u87 87) u106 106),Z1153,Z1153⟩,⟨Z2151,(R (R Z6991 u64 64) u128 128),Z2151,Z2151⟩,(R u121 Z2937 121),(R Z4174 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4245 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1293,Z5359,Z1293,Z1293⟩,⟨Z2225,Z7087,Z2225,Z2225⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z249 u14 14),(R Z4581 u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u27 (R u15 Z1572 15) 27),Z5813,(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩,⟨Z2482,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2482,Z2482⟩,Z3331⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4778 u14 14) u78 78) u87 87),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u68 Z1857 68),Z6350,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2694,(R (R Z7704 u64 64) u128 128),Z2694,Z2694⟩,Z3707⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z4897 u14 14) u78 78),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z2028,(R (R Z6792 u64 64) u128 128),Z2028,Z2028⟩,(R u53 Z2819 53),Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4301,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1336,Z5662,Z1336,Z1336⟩,⟨Z2254,(R (R Z7166 u64 64) u128 128),Z2254,Z2254⟩,(R u121 Z3027 121)⟩,⟨⟨(R u4 Z339 4),Z4652,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5974,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7483 u46 46) u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3412⟩,⟨⟨(R u68 Z580 68),(R (R Z4798 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1931,(R (R Z6446 u64 64) u128 128),Z1931,Z1931⟩,⟨Z2716,(R (R (R Z7767 u47 47) u64 64) u128 128),Z2716,Z2716⟩,Z3738⟩,⟨⟨(R u68 Z1006 68),(R Z5131 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2061,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2061,Z2061⟩,(R Z2883 u64 64),(R (R Z4008 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4509,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u27 Z1403 27),(R Z5712 u106 106),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2287,(R (R Z7237 u64 64) u128 128),Z2287,Z2287⟩,(R Z3099 u128 128)⟩,⟨⟨(R u68 Z377 68),Z4694,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1744,(R (R Z6098 u64 64) u128 128),Z1744,Z1744⟩,⟨Z2607,(R (R Z7545 u64 64) u128 128),Z2607,Z2607⟩,Z3540⟩,⟨⟨(R u15 Z713 15),(R (R Z4855 u14 14) u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1966,(R (R Z6565 u64 64) u128 128),Z1966,Z1966⟩,⟨(R u117 Z2741 117),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3789⟩,⟨⟨Z1090,(R Z5192 u86 86),Z1090,Z1090⟩,⟨Z2082,(R (R Z6945 u64 64) u128 128),Z2082,Z2082⟩,(R u57 Z2920 57),(R (R Z4043 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4547,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u93 Z1487 93),(R Z5773 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R Z7292 u64 64) u128 128),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z436,(R (R (R Z4757 u14 14) u78 78) u86 86),Z436,Z436⟩,⟨Z1817,Z6214,Z1817,Z1817⟩,⟨Z2661,(R (R (R Z7629 u46 46) u64 64) u128 128),Z2661,Z2661⟩,Z3641⟩,⟨⟨(R u65 Z849 65),(R (R Z4874 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2003 u47 47),(R (R Z6686 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u53 Z2761 53),Z3840⟩,⟨⟨Z1186,(R (R Z5274 u87 87) u106 106),Z1186,Z1186⟩,⟨(R Z2161 u46 46),(R Z7005 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z2944 121),(R Z4182 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4266,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1300,(R Z5376 u106 106),Z1300,Z1300⟩,⟨Z2233,Z7100,Z2233,Z2233⟩,Z2999⟩,⟨⟨(R Z277 u86 86),Z4597,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u96 Z1634 96),Z5859,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2489,Z7428,Z2489,Z2489⟩,Z3351⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4782 u14 14) u78 78) u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u68 Z1863 68),Z6378,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2700,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2700,Z2700⟩,Z3713⟩,⟨⟨(R u4 Z976 4),(R (R Z4901 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2038,Z6812,Z2038,Z2038⟩,(R u117 Z2833 117),Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4306,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u27 Z1343 27),(R Z5671 u106 106),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2259,(R Z7184 u46 46),Z2259,Z2259⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z346 4),Z4676,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u1 Z1663 1),Z6010,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7488 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3465⟩,⟨⟨(R u68 Z587 68),(R (R Z4842 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1947,Z6486,Z1947,Z1947⟩,⟨(R u53 Z2722 53),(R Z7788 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3759⟩,⟨⟨(R u68 Z1013 68),(R (R Z5150 u86 86) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2066,Z6899,Z2066,Z2066⟩,Z2898,(R (R Z4016 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4516 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1431 96),Z5746,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2292 u106 106),(R Z7253 u46 46),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u1 Z389 1),Z4705,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1762 u106 106),Z6122,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2611,(R (R (R Z7565 u47 47) u64 64) u128 128),Z2611,Z2611⟩,Z3570⟩,⟨⟨(R u15 Z722 15),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1970,Z6630,Z1970,Z1970⟩,⟨(R u117 Z2747 117),(R (R Z7842 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3803⟩,⟨⟨Z1101,(R Z5202 u87 87),Z1101,Z1101⟩,⟨(R u57 Z2093 57),Z6965,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z2927 57),(R (R Z4122 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z4554 u106 106),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5778 u106 106),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2435,(R (R Z7319 u64 64) u128 128),Z2435,Z2435⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨Z464,(R (R (R Z4762 u14 14) u78 78) u86 86),Z464,Z464⟩,⟨(R u4 Z1827 4),(R (R Z6230 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2667,(R Z7649 u47 47),Z2667,Z2667⟩,Z3651⟩,⟨⟨Z885,(R (R Z4885 u14 14) u78 78),Z885,Z885⟩,⟨Z2010,(R (R Z6710 u64 64) u128 128),Z2010,Z2010⟩,(R u117 Z2781 117),Z3860⟩,⟨⟨(R u96 Z1228 96),(R Z5284 u87 87),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2210 u47 47),(R (R Z7015 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 Z2948 57),(R Z4206 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4217 u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u121 Z1270 121),(R Z5309 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2217,Z2217⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z212 65),(R Z4566 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5783 u106 106),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R Z7352 u64 64) u128 128),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3257⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4767 u14 14) u78 78) u86 86),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u4 Z1836 4),(R (R Z6290 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2680,(R (R Z7672 u64 64) u128 128),Z2680,Z2680⟩,Z3682⟩,⟨⟨(R Z915 u86 86),(R (R Z4890 u14 14) u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2018,Z6742,Z2018,Z2018⟩,Z2806,Z3874⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4278,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1312,Z5399,Z1312,Z1312⟩,⟨Z2239,(R Z7134 u47 47),Z2239,Z2239⟩,(R u57 Z3010 57)⟩,⟨⟨Z304,Z4608,Z304,Z304⟩,⟨(R u96 Z1643 96),Z5867,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2501 u128 128),(R Z7449 u46 46),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3359⟩,⟨⟨(R u4 Z560 4),(R (R Z4790 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R (R Z6398 u64 64) u128 128),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2706,(R Z7745 u47 47),Z2706,Z2706⟩,Z3726⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5063 u86 86) u87 87) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2050,(R Z6845 u47 47),Z2050,Z2050⟩,(R u117 Z2846 117),(R (R (R Z3980 u14 14) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4490,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u27 Z1352 27),Z5700,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2268,(R (R Z7214 u64 64) u128 128),Z2268,Z2268⟩,(R Z3074 u64 64)⟩,⟨⟨(R u68 Z361 68),Z4681,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u65 Z1700 65),Z6034,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2583,(R (R Z7521 u64 64) u128 128),Z2583,Z2583⟩,Z3491⟩,⟨⟨Z599,(R (R Z4847 u14 14) u78 78),Z599,Z599⟩,⟨Z1957,Z6510,Z1957,Z1957⟩,⟨(R u53 Z2729 53),(R (R Z7796 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3778⟩,⟨⟨(R u117 (R u93 Z1067 93) 117),(R (R Z5156 u86 86) u106 106),(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨Z2073,(R (R Z6916 u64 64) u128 128),Z2073,Z2073⟩,Z2908,(R (R Z4033 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4530,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1438 96),Z5752,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R Z7271 u64 64) u128 128),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨(R u65 Z421 65),Z4721,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1787,Z6150,Z1787,Z1787⟩,⟨Z2637,(R Z7584 u46 46),Z2637,Z2637⟩,Z3585⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4865 u14 14) u78 78) u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1975,Z6654,Z1975,Z1975⟩,⟨(R u53 Z2754 53),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3827⟩,⟨⟨Z1137,(R Z5264 u87 87),Z1137,Z1137⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z6981 u64 64) u128 128),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,(R u121 Z2933 121),(R (R Z4151 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4237 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1288,Z5352,Z1288,Z1288⟩,⟨Z2222,(R (R Z7052 u64 64) u128 128),Z2222,Z2222⟩,(R u121 Z2973 121)⟩,⟨⟨(R u65 Z219 65),(R Z4573 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1553,Z5808,Z1553,Z1553⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z7369 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u27 (R u15 Z512 15) 27),(R (R (R (R Z4774 u14 14) u78 78) u87 87) u106 106),(R u27 (R u15 Z512 15) 27),(R u27 (R u15 Z512 15) 27)⟩,⟨(R u68 Z1851 68),(R Z6338 u47 47),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2691,(R (R (R Z7686 u47 47) u64 64) u128 128),Z2691,Z2691⟩,Z3690⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z4894 u14 14) u78 78),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2025,(R (R Z6763 u64 64) u128 128),Z2025,Z2025⟩,(R u53 Z2810 53),Z3878⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4291,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1328,(R Z5653 u106 106),Z1328,Z1328⟩,⟨Z2243,(R (R Z7151 u64 64) u128 128),Z2243,Z2243⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z4614,(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨(R u96 Z1653 96),Z5954,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2505 u128 128),(R (R Z7460 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3378⟩,⟨⟨(R u4 Z566 4),(R (R Z4795 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u117 Z1907 117),Z6425,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2713,(R Z7760 u47 47),Z2713,Z2713⟩,Z3733⟩,⟨⟨(R u68 Z999 68),(R Z5081 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2058,(R (R Z6862 u64 64) u128 128),Z2058,Z2058⟩,Z2878,(R (R Z3988 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4498,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1394,Z5707,Z1394,Z1394⟩,⟨Z2276,Z7225,Z2276,Z2276⟩,Z3092⟩,⟨⟨(R u68 Z371 68),Z4686,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1729,Z6078,Z1729,Z1729⟩,⟨Z2601,(R Z7536 u47 47),Z2601,Z2601⟩,Z3534⟩,⟨⟨(R u15 Z708 15),(R (R Z4852 u14 14) u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1963,(R (R Z6530 u64 64) u128 128),Z1963,Z1963⟩,⟨(R u117 Z2737 117),(R (R Z7817 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3784⟩,⟨⟨Z1084,(R Z5189 u86 86),Z1084,Z1084⟩,⟨Z2079,Z6940,Z2079,Z2079⟩,(R u57 Z2914 57),(R (R Z4040 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4542,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u93 Z1476 93),(R Z5769 u106 106),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z7289 u46 46) u64 64) u128 128),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,Z3203⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z4751 u14 14) u78 78) u86 86) u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1814,Z6170,Z1814,Z1814⟩,⟨Z2658,(R Z7601 u46 46),Z2658,Z2658⟩,Z3620⟩,⟨⟨(R u65 Z840 65),(R (R Z4870 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1998 u47 47),(R (R Z6670 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u53 Z2758 53),Z3835⟩,⟨⟨Z1154,(R (R Z5271 u87 87) u106 106),Z1154,Z1154⟩,⟨(R Z2157 u46 46),(R Z6997 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z2938 121),(R Z4177 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4246 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1294,Z5361,Z1294,Z1294⟩,⟨Z2226,(R Z7092 u47 47),Z2226,Z2226⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z250 u14 14),(R Z4585 u106 106),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u15 Z1573 15),Z5814,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2484,(R (R Z7397 u64 64) u128 128),Z2484,Z2484⟩,Z3337⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z4779 u14 14) u78 78) u87 87),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u68 Z1859 68),Z6354,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2697,(R (R Z7717 u64 64) u128 128),Z2697,Z2697⟩,Z3708⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z4898 u14 14) u78 78),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2030,Z6798,Z2030,Z2030⟩,(R u53 Z2820 53),Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4302,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1337,(R Z5663 u106 106),Z1337,Z1337⟩,⟨Z2255,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2255,Z2255⟩,(R u121 Z3028 121)⟩,⟨⟨(R u4 Z340 4),Z4658,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5986,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3413⟩,⟨⟨(R u68 Z581 68),(R (R Z4838 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1937,Z6450,Z1937,Z1937⟩,⟨Z2717,(R (R Z7768 u64 64) u128 128),Z2717,Z2717⟩,Z3739⟩,⟨⟨(R u68 Z1008 68),(R Z5134 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2062,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2062,Z2062⟩,Z2892,(R (R (R Z4009 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4512,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u27 Z1404 27),(R Z5714 u106 106),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2289 u106 106),(R Z7244 u46 46),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u68 Z378 68),Z4696,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1750,Z6106,Z1750,Z1750⟩,⟨Z2608,(R (R Z7556 u64 64) u128 128),Z2608,Z2608⟩,Z3543⟩,⟨⟨(R u15 Z716 15),(R (R Z4856 u14 14) u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1967,(R (R Z6566 u64 64) u128 128),Z1967,Z1967⟩,⟨(R u117 Z2742 117),(R (R Z7832 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3791⟩,⟨⟨Z1093,(R Z5196 u87 87),Z1093,Z1093⟩,⟨Z2083,Z6953,Z2083,Z2083⟩,(R u57 Z2921 57),(R (R Z4044 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4549,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5774 u106 106),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z7303 u46 46),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z440,(R (R (R (R Z4758 u14 14) u78 78) u86 86) u106 106),Z440,Z440⟩,⟨Z1818,(R Z6221 u47 47),Z1818,Z1818⟩,⟨Z2663,(R (R (R Z7631 u47 47) u64 64) u128 128),Z2663,Z2663⟩,Z3642⟩,⟨⟨(R u65 Z851 65),(R (R Z4875 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2005,(R Z6694 u46 46),Z2005,Z2005⟩,(R u53 Z2762 53),Z3854⟩,⟨⟨(R Z1207 u32 32),(R (R Z5275 u87 87) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2162 u46 46),Z7007,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R (R u121 Z2945 121) u125 125),(R Z4185 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4269,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1302,(R Z5377 u106 106),Z1302,Z1302⟩,⟨Z2234,(R (R Z7106 u64 64) u128 128),Z2234,Z2234⟩,(R u57 Z3000 57)⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4599,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u96 Z1635 96),Z5861,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2491,(R Z7431 u47 47),Z2491,Z2491⟩,Z3352⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4783 u14 14) u78 78) u87 87),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1864 68),Z6382,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2701,(R (R (R Z7731 u47 47) u64 64) u128 128),Z2701,Z2701⟩,Z3718⟩,⟨⟨(R u4 Z978 4),(R (R Z4902 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2042,Z6823,Z2042,Z2042⟩,(R u117 Z2834 117),Z3966⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4310,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u27 Z1344 27),Z5679,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2261,(R (R Z7187 u64 64) u128 128),Z2261,Z2261⟩,Z3052⟩,⟨⟨(R u4 Z347 4),Z4677,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u65 Z1689 65),(R Z6018 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z7490,Z2560,Z2560⟩,Z3470⟩,⟨⟨(R u68 Z589 68),(R (R Z4843 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1949 u46 46),(R (R Z6489 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2724 53),(R (R Z7790 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3762⟩,⟨⟨(R u68 Z1015 68),(R (R Z5151 u86 86) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2068,(R (R Z6900 u64 64) u128 128),Z2068,Z2068⟩,Z2901,(R (R Z4026 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4520,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1432 96),Z5748,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2293,(R Z7254 u47 47),Z2293,Z2293⟩,(R Z3104 u128 128)⟩,⟨⟨(R u1 Z392 1),Z4707,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1763 u106 106),Z6126,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2613,(R (R Z7566 u64 64) u128 128),Z2613,Z2613⟩,Z3574⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R (R Z4861 u14 14) u78 78) u106 106),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1971,Z6634,Z1971,Z1971⟩,⟨(R u117 Z2748 117),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3806⟩,⟨⟨Z1130,(R Z5204 u87 87),Z1130,Z1130⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6969,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R u57 Z2928 57),(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4555 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5779 u106 106),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2444,(R (R Z7331 u64 64) u128 128),Z2444,Z2444⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z466 u14 14),(R (R (R Z4763 u14 14) u78 78) u86 86),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u4 Z1828 4),Z6234,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2668,(R (R Z7651 u64 64) u128 128),Z2668,Z2668⟩,Z3671⟩,⟨⟨Z888,(R (R Z4886 u14 14) u78 78),Z888,Z888⟩,⟨Z2011,Z6713,Z2011,Z2011⟩,(R u117 Z2782 117),Z3861⟩,⟨⟨(R (R Z1231 u86 86) u87 87),(R Z5292 u87 87),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨(R Z2212 u47 47),(R (R Z7021 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 Z2949 57),(R Z4209 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24132 ok24132)
