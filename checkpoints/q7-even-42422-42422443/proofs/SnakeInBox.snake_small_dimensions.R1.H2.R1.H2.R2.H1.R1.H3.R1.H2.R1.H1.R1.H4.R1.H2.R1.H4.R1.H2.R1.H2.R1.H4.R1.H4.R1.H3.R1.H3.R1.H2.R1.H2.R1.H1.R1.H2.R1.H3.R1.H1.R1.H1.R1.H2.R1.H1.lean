import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s26460 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 12214902838) (lf 548869) (lf 548869)) (node (lf 10773348927599102173188) (lf 17047486590) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 13758980235) (lf 124807187660848) (lf 13758980235) (lf 13758980235)) (node (lf 16980549813) (lf 7231952435987167510576) (lf 16980549813) (lf 16980549813))) (node (node (lf 1646745) (lf 1080977169192976462) (lf 1646745) (lf 1646745)) (node (lf 846773498378748044) (lf 981886979388637242) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 103367511405016791359471638) (lf 6051198665889813790732) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153061709118619886) (lf 17181671518) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10403111059) (lf 123157517418550) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 9371927891819419615318) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892579) (lf 140750105985038) (lf 1892579) (lf 1892579)) (lf 3260709)) (node (node (lf 102815008776331) (lf 125356405981236) (lf 102815008776331) (lf 102815008776331)) (node (lf 175926021586976) (lf 124804502716436) (lf 175926021586976) (lf 175926021586976)) (node (lf 16980484325) (lf 720660609083113498) (lf 16980484325) (lf 16980484325)) (lf 3342687))) (node (node (node (lf 1204363) (lf 15301910628) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 123157382594612) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062970472097415308) (lf 107764756799556) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577781975) (lf 891809490222497840) (lf 16577781975) (lf 16577781975))) (node (node (lf 7453250302387237781643) (lf 123159664713814) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 1008919579919499340) (lf 12282405043) (lf 12282405043)) (node (lf 1549287205854838808) (lf 6789122472035066576908) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3195139)) (node (node (lf 10256777027746147745798) (lf 963882481047224396) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416639145) (lf 1035953273654001764) (lf 12416639145) (lf 12416639145)) (node (lf 135805189808295) (lf 990876590349172756) (lf 135805189808295) (lf 135805189808295)) (lf 3391803)) (node (node (lf 14832378005) (lf 12482936890) (lf 14832378005) (lf 14832378005)) (node (lf 97926681115941660810297348) (lf 1022407285701640218) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114718415) (lf 1153011675298037792) (lf 17114718415) (lf 17114718415)) (lf 3457387))) (node (node (node (lf 1105927) (lf 1144013270325116980) (lf 1105927) (lf 1105927)) (node (lf 7046897705) (lf 9371864823832450269238) (lf 7046897705) (lf 7046897705)) (node (lf 7583948817) (lf 1022424880303865918) (lf 7583948817) (lf 7583948817)) (node (lf 1024123) (lf 140752253812792) (lf 1024123) (lf 1024123))) (node (node (lf 711647915559436422) (lf 1080989262411497477) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101716973740181) (lf 1144037464345657420) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224362949183415074970) (lf 140750105968652) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244301)) (node (node (lf 5972893719) (lf 126454441230420) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150620029082) (lf 1022407284762116108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 909411) (lf 1153018271562596372) (lf 909411) (lf 909411)) (lf 3211591)) (node (node (lf 88521357582479) (lf 13825114190) (lf 88521357582479) (lf 88521357582479)) (node (lf 127007486189767) (lf 124807187529760) (lf 127007486189767) (lf 127007486189767)) (node (lf 974947) (lf 855771896439357472) (lf 974947) (lf 974947)) (lf 3375485))) (node (node (node (lf 598041) (lf 1144016568389681159) (lf 598041) (lf 598041)) (node (lf 11879669925) (lf 1026943872557416502) (lf 11879669925) (lf 11879669925)) (node (lf 981902380672499858) (lf 140752723689542) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141304224719037) (lf 1153030369009254462) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 9731956877) (lf 1835166) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930775) (lf 8855473096552094679118) (lf 34638441930775) (lf 34638441930775)) (node (lf 1576329145188270158) (lf 1153003977508569102) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3162391)) (node (node (lf 1269787) (lf 138553498779772) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 103363623280654) (lf 8523341879) (lf 8523341879)) (node (lf 1958059) (lf 693636812966674454) (lf 1958059) (lf 1958059)) (lf 3424599)) (node (node (lf 15100813471) (lf 119861129461846) (lf 15100813471) (lf 15100813471)) (node (lf 598085) (lf 124809335046180) (lf 598085) (lf 598085)) (node (lf 2056371) (lf 1153018272636338212) (lf 2056371) (lf 2056371)) (lf 117656804573189)))) (node (node (node (node (lf 548871) (lf 13825064965) (lf 548871) (lf 548871)) (node (lf 12148088997) (lf 138553901154406) (lf 12148088997) (lf 12148088997)) (node (lf 14698504387) (lf 140749300326448) (lf 14698504387) (lf 14698504387)) (node (lf 8523800663) (lf 1153022671488221232) (lf 8523800663) (lf 8523800663))) (node (node (lf 1006739467) (lf 117653516222469) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877562298508) (lf 1008923976758116410) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 135804250415255) (lf 666609716973174796) (lf 135804250415255) (lf 135804250415255)) (lf 1148555360443678910)) (node (node (lf 14161240211) (lf 1144014371514466358) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 8855473100950141190230) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 57731139018789) (lf 1153029266276384782) (lf 57731139018789) (lf 57731139018789)) (lf 3227943)) (node (node (lf 10805797013) (lf 112162400469046) (lf 10805797013) (lf 10805797013)) (node (lf 13356277955) (lf 1022408384944848918) (lf 13356277955) (lf 13356277955)) (node (lf 2072813) (lf 990893083426488346) (lf 2072813) (lf 2072813)) (lf 3424613))) (node (node (node (lf 1597587) (lf 16912449541) (lf 1597587) (lf 1597587)) (node (lf 1035927981128999046) (lf 7527109351664846848054) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 6375989263) (lf 118759873077336) (lf 6375989263) (lf 6375989263)) (node (lf 17249001657) (lf 140752253747248) (lf 17249001657) (lf 17249001657))) (node (node (lf 1207006482449645572) (lf 1080981567373705302) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12550856883) (lf 1026932871938080844) (lf 12550856883) (lf 12550856883)) (node (lf 14564384921) (lf 1153011673955860492) (lf 14564384921) (lf 14564384921)) (lf 3416479)) (node (node (lf 118208171532435) (lf 1080976071359070284) (lf 118208171532435) (lf 118208171532435)) (node (lf 833265998702641304) (lf 1135033564967960678) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9076870067985174806694) (lf 990879888884105236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3350935)) (node (node (lf 12684796045) (lf 126456320278586) (lf 12684796045) (lf 12684796045)) (node (lf 8412634141899923931268) (lf 1022421579353014298) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584161841) (lf 6789194540624220913696) (lf 7584161841) (lf 7584161841)) (lf 3457393))) (node (node (node (lf 581639) (lf 1035927978779656246) (lf 581639) (lf 581639)) (node (lf 11879653541) (lf 963870381587464246) (lf 11879653541) (lf 11879653541)) (node (lf 12396716463577138528272) (lf 140752723623998) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 2072827) (lf 120959031279678) (lf 2072827) (lf 2072827))) (node (node (lf 927828394254614662) (lf 1135039056553410672) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103916265447589) (lf 1008923978100293710) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853197) (lf 120955675066380) (lf 14832853197) (lf 14832853197)) (lf 3162383)) (node (node (lf 3825475609) (lf 981902377114878038) (lf 3825475609) (lf 3825475609)) (node (lf 12685107381) (lf 103363489062924) (lf 12685107381) (lf 12685107381)) (node (lf 811051) (lf 828743702276407316) (lf 811051) (lf 811051)) (lf 3342663)) (node (node (lf 105014032031895) (lf 125358150811726) (lf 105014032031895) (lf 105014032031895)) (node (lf 127008023044291) (lf 1022435873407041568) (lf 127008023044291) (lf 127008023044291)) (node (lf 679987) (lf 1153029267484344352) (lf 679987) (lf 679987)) (lf 3473789))) (node (node (node (lf 1187975) (lf 963882479503720524) (lf 1187975) (lf 1187975)) (node (lf 11476967565) (lf 9371972910223507357750) (lf 11476967565) (lf 11476967565)) (node (lf 12544308436063486623764) (lf 140752723837016) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9445872513900345131196) (lf 891820484667686980) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11879456909) (lf 17046945918) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091763) (lf 1035945568885194836) (lf 105015777091763) (lf 105015777091763)) (node (lf 141302345441441) (lf 6789122473134578204686) (lf 141302345441441) (lf 141302345441441)) (lf 3326231)) (node (node (lf 1270064574753816586) (lf 1080990365010231398) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 140200551833759) (lf 140752723230734) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056363) (lf 720658410730946582) (lf 2056363) (lf 2056363)) (lf 3277145)) (node (node (lf 1335331) (lf 131955757547606) (lf 1335331) (lf 1335331)) (node (lf 860233) (lf 1022418281623388198) (lf 860233) (lf 860233)) (node (lf 9224480056518695862450) (lf 1153029267752779812) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 113260301967438)))) (node (node (node (node (lf 548883) (lf 688133) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 139654889193596) (lf 56628540153895) (lf 56628540153895)) (node (lf 12249124496039062568972) (lf 103366441852984) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7986667575) (lf 990896383437815856) (lf 7986667575) (lf 7986667575))) (node (node (lf 9597722763) (lf 15033491540) (lf 9597722763) (lf 9597722763)) (node (lf 16174686377) (lf 8855419042361449857082) (lf 16174686377) (lf 16174686377)) (node (lf 972895731106496662) (lf 675616916899020812) (lf 972895731106496662) (lf 972895731106496662)) (lf 17249067233)) (node (node (lf 10182981044251920580612) (lf 981886983952089146) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772813353) (lf 1035951074228093018) (lf 31339772813353) (lf 31339772813353)) (node (lf 1099008066820260036) (lf 120955809284110) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3375413)) (node (node (lf 10403094669) (lf 119858981978166) (lf 10403094669) (lf 10403094669)) (node (lf 14161600707) (lf 1022421579084578838) (lf 14161600707) (lf 14161600707)) (node (lf 7584211023) (lf 891797394923503642) (lf 7584211023) (lf 7584211023)) (lf 3178857))) (node (node (node (lf 106501) (lf 17046683655) (lf 106501) (lf 106501)) (node (lf 3288670247) (lf 1008908583326662710) (lf 3288670247) (lf 3288670247)) (node (lf 130855776895174) (lf 12617277534) (lf 130855776895174) (lf 130855776895174)) (node (lf 16443449529) (lf 140750106329144) (lf 16443449529) (lf 16443449529))) (node (node (lf 13758505101) (lf 1135026961925505114) (lf 13758505101) (lf 13758505101)) (node (lf 12550824083) (lf 9371909871923351961676) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 990888684440387596) (lf 1794139) (lf 1794139)) (lf 3178761)) (node (node (lf 7895918115861830975622) (lf 981897979068366926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104751532957909034) (lf 1144052858850623612) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 108807456308923179341512744) (lf 7231862348601457147924) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3547567)) (node (node (lf 846764701211852940) (lf 113263388508236) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1630279) (lf 124809334964250) (lf 1630279) (lf 1630279)) (node (lf 1153054011731837104) (lf 1153018272367902752) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3424627))) (node (node (node (lf 1630343) (lf 1144014369366392839) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 8043744286519220420662) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 124807723860036) (lf 5839167571) (lf 5839167571)) (node (lf 2072701) (lf 140750643232836) (lf 2072701) (lf 2072701))) (node (node (lf 3288473615) (lf 12080889908) (lf 3288473615) (lf 3288473615)) (node (lf 103915996881045) (lf 8855419053356566134862) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980386013) (lf 140746884448268) (lf 16980386013) (lf 16980386013)) (lf 3293455)) (node (node (lf 10805780631) (lf 1080981568917209174) (lf 10805780631) (lf 10805780631)) (node (lf 16980091067) (lf 1022425976460066828) (lf 16980091067) (lf 16980091067)) (node (lf 1958125) (lf 140750106034196) (lf 1958125) (lf 1958125)) (lf 3244369)) (node (node (lf 855771900802187414) (lf 139651802185806) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8486466154191170060422) (lf 140752723378208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2007267) (lf 140752253616160) (lf 2007267) (lf 2007267)) (lf 3383707))) (node (node (node (lf 1187973) (lf 1144026463994478597) (lf 1187973) (lf 1187973)) (node (lf 15906250917) (lf 9372080996614564446262) (lf 15906250917) (lf 15906250917)) (node (lf 52232775721031) (lf 17181925596) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089087) (lf 120959433162820) (lf 2089087) (lf 2089087))) (node (node (lf 1543675923) (lf 1135006072748081204) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 131956428636244) (lf 135802505339063) (lf 135802505339063)) (node (lf 140752589652128) (lf 1153009475066789902) (lf 140752589652128) (lf 140752589652128)) (lf 3178785)) (node (node (lf 14698143899) (lf 1144046257351671920) (lf 14698143899) (lf 14698143899)) (node (lf 139650796044446) (lf 103364025933844) (lf 139650796044446) (lf 139650796044446)) (node (lf 7584194637) (lf 1153018271696814102) (lf 7584194637) (lf 7584194637)) (lf 3440987)) (node (node (lf 12013838499) (lf 126458467762266) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 1022424878693253158) (lf 14564270277) (lf 14564270277)) (node (lf 8389566517) (lf 990888686185218086) (lf 8389566517) (lf 8389566517)) (lf 15033679879)))) (node (node (node (node (lf 1138823) (lf 14630469637) (lf 1138823) (lf 1138823)) (node (lf 10847144912192639614982) (lf 8855355988668131672116) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 990904631520952460) (lf 124809335210040) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023607) (lf 7969876242132420296752) (lf 2023607) (lf 2023607))) (node (node (lf 11476787339) (lf 139646433132549) (lf 11476787339) (lf 11476787339)) (node (lf 3691421747) (lf 1135030263882940474) (lf 3691421747) (lf 3691421747)) (node (lf 1108003719927611542) (lf 693631315408535564) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17248952545)) (node (node (lf 12147957909) (lf 1135009371282964538) (lf 12147957909) (lf 12147957909)) (node (lf 11511025036863824265240) (lf 8855464095949909688410) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1892455) (lf 140747018665998) (lf 1892455) (lf 1892455)) (lf 3277113)) (node (node (lf 14832328845) (lf 138550679928886) (lf 14832328845) (lf 14832328845)) (node (lf 46734412128323) (lf 124809334931478) (lf 46734412128323) (lf 46734412128323)) (node (lf 17114734831) (lf 140747823972378) (lf 17114734831) (lf 17114734831)) (lf 3309929))) (node (node (node (lf 1155205) (lf 123157383012404) (lf 1155205) (lf 1155205)) (node (lf 3825541157) (lf 7896125297933001785398) (lf 3825541157) (lf 3825541157)) (node (lf 130855776862350) (lf 17181409379) (lf 130855776862350) (lf 130855776862350)) (node (lf 1153056760913395896) (lf 882806689014251576) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 9961593089371192508422) (lf 126458870685798) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11363716797751741530148) (lf 1026943874033811532) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 104576584825607806998102042) (lf 828739304229896204) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3293449)) (node (node (lf 1253401) (lf 117658348077140) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 1022398488668962828) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 909421) (lf 7010555462912068419604) (lf 909421) (lf 909421)) (lf 3260741)) (node (node (lf 990895282853150860) (lf 15034056780) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 98531217821732469624815622) (lf 1022408385615937568) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140753663525040) (lf 1153022670414479392) (lf 140753663525040) (lf 140753663525040)) (lf 3252619))) (node (node (node (lf 204817) (lf 981886982408585274) (lf 204817) (lf 204817)) (node (lf 1532075) (lf 8855401025763917086774) (lf 1532075) (lf 1532075)) (node (lf 14430134467) (lf 1022435875957178438) (lf 14430134467) (lf 14430134467)) (node (lf 208915598884972) (lf 17181671612) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 139277) (lf 13825720398) (lf 139277) (lf 139277)) (node (lf 9002839869819446395028) (lf 1135030265225117774) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364451415) (lf 1153002877996924942) (lf 69825364451415) (lf 69825364451415)) (lf 3227925)) (node (node (lf 14563877013) (lf 1080983767940464730) (lf 14563877013) (lf 14563877013)) (node (lf 2072765) (lf 124803965845516) (lf 2072765) (lf 2072765)) (node (lf 1941675) (lf 140752253517844) (lf 1941675) (lf 1941675)) (lf 3424597)) (node (node (lf 1318945) (lf 15435874388) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 124807187562532) (lf 4899528773) (lf 4899528773)) (node (lf 2023635) (lf 6789194542823244169252) (lf 2023635) (lf 2023635)) (lf 3506559))) (node (node (node (lf 1253521) (lf 963883579015348302) (lf 1253521) (lf 1253521)) (node (lf 12684927117) (lf 9371864826031473524794) (lf 12684927117) (lf 12684927117)) (node (lf 52232641470487) (lf 5903597691702104670220) (lf 52232641470487) (lf 52232641470487)) (node (lf 14093884496544365527102) (lf 140752253927494) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10134659219) (lf 927841589400289334) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 1144046255204073556) (lf 100617327796375) (lf 100617327796375)) (node (lf 843875) (lf 990888684574605326) (lf 843875) (lf 843875)) (lf 3326241)) (node (node (lf 14698111115) (lf 112162266251316) (lf 14698111115) (lf 14698111115)) (node (lf 4228259873) (lf 1022425976996937748) (lf 4228259873) (lf 4228259873)) (node (lf 16175177957) (lf 990900779739562006) (lf 16175177957) (lf 16175177957)) (lf 3162463)) (node (node (lf 1351717) (lf 15302656100) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 124805710594086) (lf 6107553867) (lf 6107553867)) (node (lf 2072821) (lf 103365233934374) (lf 2072821) (lf 2072821)) (lf 131951999639664))))) (node (node (node (node (node (lf 90119) (lf 12483338298) (lf 90119) (lf 90119)) (node (lf 12148056227) (lf 138553766936676) (lf 12148056227) (lf 12148056227)) (node (lf 13893198019) (lf 1022424879364341808) (lf 13893198019) (lf 13893198019)) (node (lf 16443547829) (lf 990893084902883376) (lf 16443547829) (lf 16443547829))) (node (node (lf 1646761) (lf 1080977169327194190) (lf 1646761) (lf 1646761)) (node (lf 1062952877965000868) (lf 1026922976333430842) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 119311441748167) (lf 6493920523659648335884) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445881521099734106302) (lf 17181671528) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12013723795) (lf 1035927980457377846) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 1026943874704900182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1859779) (lf 1153025967741452302) (lf 1859779) (lf 1859779)) (lf 3309861)) (node (node (lf 120407194820747) (lf 138550545711156) (lf 120407194820747) (lf 120407194820747)) (node (lf 1441185969377509408) (lf 140752723279892) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 15906676941) (lf 1153009475872096282) (lf 15906676941) (lf 15906676941)) (lf 3514795))) (node (node (node (lf 1335435) (lf 15435874309) (lf 1335435) (lf 1335435)) (node (lf 819747502366670982) (lf 8855419039062914973748) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1695823) (lf 124807724630084) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 1153030368069730352) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155085) (lf 1026938371845161046) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 8855365009061525962828) (lf 12550840499) (lf 12550840499)) (node (lf 1549287205720621080) (lf 990879888347234316) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3227907)) (node (node (lf 84023517546404981246148614) (lf 981896879556739148) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639129) (lf 1080989269927788644) (lf 12416639129) (lf 12416639129)) (node (lf 1108016365720846534) (lf 1153006176934510612) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3440955)) (node (node (lf 12684894349) (lf 117660227125306) (lf 12684894349) (lf 12684894349)) (node (lf 125907840311491) (lf 1022413882771505178) (lf 125907840311491) (lf 125907840311491)) (node (lf 1144046262788341966) (lf 7305658338692754096160) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3285391))) (node (node (node (lf 122887) (lf 918834384642424837) (lf 122887) (lf 122887)) (node (lf 11342766245) (lf 1008919578443104310) (lf 11342766245) (lf 11342766245)) (node (lf 7583932489) (lf 1022435875420307518) (lf 7583932489) (lf 7583932489)) (node (lf 1040507) (lf 101162049847352) (lf 1040507) (lf 1040507))) (node (node (lf 7600770206283894702214) (lf 1144039658738401380) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915996995749) (lf 8855464088253328293964) (lf 103915996995749) (lf 103915996995749)) (node (lf 1126020317460381850) (lf 1153025967607234572) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3260685)) (node (node (lf 2214797333) (lf 131951999451220) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150619963546) (lf 1022408384273760268) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 909387) (lf 846777894947979284) (lf 909387) (lf 909387)) (lf 3227975)) (node (node (lf 105014166282391) (lf 117661569302606) (lf 105014166282391) (lf 105014166282391)) (node (lf 127008023060679) (lf 1022421579755667488) (lf 127008023060679) (lf 127008023060679)) (node (lf 974931) (lf 855771897110446112) (lf 974931) (lf 974931)) (lf 3391869))) (node (node (node (lf 598057) (lf 927853678659469317) (lf 598057) (lf 598057)) (node (lf 12685025451) (lf 1035951071812173878) (lf 12685025451) (lf 12685025451)) (node (lf 48933972254741) (lf 124809335472216) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304224653501) (lf 140752253861950) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805715087) (lf 15436333158) (lf 10805715087) (lf 10805715087)) (node (lf 31339772698647) (lf 9372026966613175435342) (lf 31339772698647) (lf 31339772698647)) (node (lf 141302345474265) (lf 7305604285601620901902) (lf 141302345474265) (lf 141302345474265)) (lf 3211543)) (node (node (lf 50031738707987) (lf 139653010407550) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705591) (lf 124807187382286) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859787) (lf 6493974572352735019030) (lf 1859787) (lf 1859787)) (lf 3178841)) (node (node (lf 15100813465) (lf 15034138710) (lf 15100813465) (lf 15100813465)) (node (lf 5973286981) (lf 124805576458276) (lf 5973286981) (lf 5973286981)) (node (lf 1859795) (lf 990893084097576996) (lf 1859795) (lf 1859795)) (lf 131950455947269)))) (node (node (node (node (lf 155659) (lf 13825515598) (lf 155659) (lf 155659)) (node (lf 15369314469) (lf 139653412798566) (lf 15369314469) (lf 15369314469)) (node (lf 14698504331) (lf 140752723509296) (lf 14698504331) (lf 14698504331)) (node (lf 8523800631) (lf 882808892869345328) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812045835) (lf 117656804573268) (lf 1812045835) (lf 1812045835)) (node (lf 1062952877964951692) (lf 8855401027962940342330) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 118211661586583) (lf 1153002877862707212) (lf 118211661586583) (lf 118211661586583)) (lf 17249067261)) (node (node (lf 7748434236364146507923) (lf 918836589168787514) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 9371981935014948159574) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 107598678076773038304280644) (lf 990900779202691086) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309863)) (node (node (lf 10805797005) (lf 113261912113206) (lf 10805797005) (lf 10805797005)) (node (lf 13624713411) (lf 1022418280549646358) (lf 13624713411) (lf 13624713411)) (node (lf 1941709) (lf 828747000811290650) (lf 1941709) (lf 1941709)) (lf 3457381))) (node (node (node (lf 1597603) (lf 16912523388) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 7600896327959819272246) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 52232104501263) (lf 124809066807384) (lf 52232104501263) (lf 52232104501263)) (node (lf 16577667257) (lf 140749300285488) (lf 16577667257) (lf 16577667257))) (node (node (lf 1207006482650996740) (lf 1135024762902249558) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 12282388643) (lf 1080976068271833164) (lf 12282388643) (lf 12282388643)) (node (lf 15101272265) (lf 6494001588452941152268) (lf 15101272265) (lf 15101272265)) (lf 3514795)) (node (node (lf 118209782145171) (lf 1135019266887614540) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 1144040764222718054) (lf 1531963) (lf 1531963)) (node (lf 62129454243941) (lf 720657310548230164) (lf 62129454243941) (lf 62129454243941)) (lf 3408193)) (node (node (lf 14832279693) (lf 131953878499386) (lf 14832279693) (lf 14832279693)) (node (lf 1026930679425286276) (lf 1022424877887946778) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13577312605488510992432) (lf 990888685782564896) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3482023))) (node (node (node (lf 1171591) (lf 1035927978913873974) (lf 1171591) (lf 1171591)) (node (lf 12416524453) (lf 981884780365381686) (lf 12416524453) (lf 12416524453)) (node (lf 1513271052682723344) (lf 1022425980218163268) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 2089211) (lf 104466221875262) (lf 2089211) (lf 2089211))) (node (node (lf 1187857) (lf 1144046255673950320) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 8855401038958056620110) (lf 103916265447573) (lf 103916265447573)) (node (lf 16980353243) (lf 120955675148300) (lf 16980353243) (lf 16980353243)) (lf 3211535)) (node (node (lf 5972959257) (lf 123159664902230) (lf 5972959257) (lf 5972959257)) (node (lf 12685107381) (lf 124807187365900) (lf 12685107381) (lf 12685107381)) (node (lf 1007659) (lf 1153022669609173012) (lf 1007659) (lf 1007659)) (lf 3457357)) (node (node (lf 105014032031887) (lf 126457662455886) (lf 105014032031887) (lf 105014032031887)) (node (lf 127008023109831) (lf 124809335013408) (lf 127008023109831) (lf 127008023109831)) (node (lf 111830139851395718072385586) (lf 891800694129475616) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3506557))) (node (node (node (lf 1253511) (lf 123158993625164) (lf 1253511) (lf 1253511)) (node (lf 12684976269) (lf 8855473083357955145782) (lf 12684976269) (lf 12684976269)) (node (lf 12544308434414017740820) (lf 15235514462) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445872513900345000124) (lf 891820485338775620) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11879587985) (lf 927840489888661556) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957911) (lf 1080981565829988436) (lf 101717107957911) (lf 101717107957911)) (node (lf 140752589652184) (lf 7010483402019495477262) (lf 140752589652184) (lf 140752589652184)) (lf 3162395)) (node (node (lf 10671579283) (lf 1135033560538775654) (lf 10671579283) (lf 10671579283)) (node (lf 105015844192414) (lf 140754333843470) (lf 105015844192414) (lf 105015844192414)) (node (lf 1663147) (lf 1153009475603660822) (lf 1663147) (lf 1663147)) (lf 3342681)) (node (node (lf 2617548835) (lf 138552827412566) (lf 2617548835) (lf 2617548835)) (node (lf 7047159881) (lf 103365233893414) (lf 7047159881) (lf 7047159881)) (node (lf 2007157) (lf 120957285761060) (lf 2007157) (lf 2007157)) (lf 10603888645)))) (node (node (node (node (lf 548899) (lf 1089620) (lf 548899) (lf 548899)) (node (lf 10846928731713944436742) (lf 9371765743541136310324) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 121509793849541) (lf 124807187726392) (lf 121509793849541) (lf 121509793849541)) (node (lf 2089207) (lf 855780692532379696) (lf 2089207) (lf 2089207))) (node (node (lf 10403029131) (lf 125353251864660) (lf 10403029131) (lf 10403029131)) (node (lf 16174686353) (lf 9371927876426256826426) (lf 16174686353) (lf 16174686353)) (node (lf 1108004270019068054) (lf 1153003977374351372) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 141304358904033)) (node (node (lf 83418980840614172431630340) (lf 123157785854010) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655849) (lf 1080987070501879898) (lf 3825655849) (lf 3825655849)) (node (lf 1099008066820260004) (lf 120955809366030) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424565)) (node (node (lf 12684845205) (lf 15033876534) (lf 12684845205) (lf 12684845205)) (node (lf 14161633475) (lf 1022424877619511318) (lf 14161633475) (lf 14161633475)) (node (lf 8523735143) (lf 120956614672410) (lf 8523735143) (lf 8523735143)) (lf 3211625))) (node (node (node (lf 172037) (lf 17046757502) (lf 172037) (lf 172037)) (node (lf 3825541159) (lf 8855274924974350483510) (lf 3825541159) (lf 3825541159)) (node (lf 113813011087502) (lf 15235252318) (lf 113813011087502) (lf 113813011087502)) (node (lf 17248755897) (lf 855785090578890808) (lf 17248755897) (lf 17248755897))) (node (node (lf 1679501) (lf 1144034161180262490) (lf 1679501) (lf 1679501)) (node (lf 6863008549520194945170) (lf 1008926176989364300) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12765696389844703002698) (lf 1153018271025725452) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211529)) (node (node (lf 7896026202252887867526) (lf 123159128031310) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11585104751532957909018) (lf 9371981942711529554020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13282128667113555558440) (lf 1153011674492731412) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3178821)) (node (node (lf 990879889287708812) (lf 13690896460) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 56630687948871) (lf 124804905369626) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507124990128) (lf 990893083829141536) (lf 132507124990128) (lf 132507124990128)) (lf 3473779))) (node (node (node (lf 204807) (lf 1144014369970962486) (lf 204807) (lf 204807)) (node (lf 3959775267) (lf 1008923976489680950) (lf 3959775267) (lf 3959775267)) (node (lf 6107603027) (lf 124807723941956) (lf 6107603027) (lf 6107603027)) (node (lf 1711436586065756268) (lf 140750777450566) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 139279) (lf 12215107638) (lf 139279) (lf 139279)) (node (lf 6936804533563976614036) (lf 1026943874168029262) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16980353229) (lf 6493920524759159963662) (lf 16980353229) (lf 16980353229)) (lf 3326223)) (node (node (lf 12416393367) (lf 1135024764445753430) (lf 12416393367) (lf 12416393367)) (node (lf 1548469) (lf 1022435872064864268) (lf 1548469) (lf 1548469)) (node (lf 1941731) (lf 990899680093700116) (lf 1941731) (lf 1941731)) (lf 3260753)) (node (node (lf 855771900802187406) (lf 14362001492) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8486466157489772093574) (lf 1022408385884373028) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2007251) (lf 87967910314016) (lf 2007251) (lf 2007251)) (lf 3408255))) (node (node (node (lf 1253509) (lf 113255335444485) (lf 1253509) (lf 1253509)) (node (lf 12685025421) (lf 918836584202731578) (lf 12685025421) (lf 12685025421)) (node (lf 65427317923927) (lf 15234564190) (lf 65427317923927) (lf 65427317923927)) (node (lf 14093884496544902529118) (lf 140752253911108) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1812111379) (lf 1144013272002838580) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 139653010145364) (lf 101717107859607) (lf 101717107859607)) (node (lf 140752589619360) (lf 1153011674090078222) (lf 140752589619360) (lf 140752589619360)) (lf 3211553)) (node (node (lf 12550627475) (lf 1144052854421438588) (lf 12550627475) (lf 12550627475)) (node (lf 139650796011678) (lf 124807187431444) (lf 139650796011678) (lf 139650796011678)) (node (lf 8389501029) (lf 990893083158052886) (lf 8389501029) (lf 8389501029)) (lf 3473755)) (node (node (lf 12013854883) (lf 131956025983066) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1022425978204897318) (lf 1663051) (lf 1663051)) (node (lf 7852564565) (lf 792724800862027814) (lf 7852564565) (lf 7852564565)) (lf 15033680007)))) (node (node (node (node (lf 1204359) (lf 14630821978) (lf 1204359) (lf 1204359)) (node (lf 100616656707747) (lf 9371864822732938641460) (lf 100616656707747) (lf 100616656707747)) (node (lf 1062962225558880396) (lf 124806918635576) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114783975) (lf 882802290967740464) (lf 17114783975) (lf 17114783975))) (node (node (lf 13624270987) (lf 139646903238740) (lf 13624270987) (lf 13624270987)) (node (lf 3959857203) (lf 1144037463137697850) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 6051252709085342334988) (lf 1777753) (lf 1777753)) (lf 1157564759124345056)) (node (node (lf 810731505810817156) (lf 1144016570537721914) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107974313) (lf 9371972930014716657754) (lf 101717107974313) (lf 101717107974313)) (node (lf 57731273252903) (lf 5903633724897170210836) (lf 57731273252903) (lf 57731273252903)) (lf 3309881)) (node (node (lf 14832607387) (lf 139650191573046) (lf 14832607387) (lf 14832607387)) (node (lf 55531042086981) (lf 124804636852246) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175194319) (lf 6493992592248802672672) (lf 16175194319) (lf 16175194319)) (lf 3342697))) (node (node (node (lf 1220741) (lf 1026919677798285319) (lf 1220741) (lf 1220741)) (node (lf 7046766629) (lf 1008918478931460150) (lf 7046766629) (lf 7046766629)) (node (lf 1071970524325265550) (lf 17181728956) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 135256306548920) (lf 990900782021263416) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1216014781417381894) (lf 138553498591356) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 11363716797751741530132) (lf 1035951073288568908) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1126020867820241098) (lf 1153022669072302092) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3326217)) (node (node (lf 1677910037) (lf 119857371365460) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559987) (lf 1022399588180606988) (lf 105016045559987) (lf 105016045559987)) (node (lf 893027) (lf 7305703368091958116372) (lf 893027) (lf 893027)) (lf 3293509)) (node (node (lf 88521357615255) (lf 126457528238156) (lf 88521357615255) (lf 88521357615255)) (node (lf 98531217821735768226848774) (lf 1022413883174158368) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974965) (lf 855787294031331360) (lf 974965) (lf 974965)) (lf 3449251))) (node (node (node (lf 335889) (lf 1035930177802911802) (lf 335889) (lf 335889)) (node (lf 1400971) (lf 1008926175512969270) (lf 1400971) (lf 1400971)) (node (lf 14430134419) (lf 124809335324742) (lf 14430134419) (lf 14430134419)) (node (lf 1711436586065756268) (lf 17181409374) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3288604689) (lf 1294420) (lf 3288604689) (lf 3288604689)) (node (lf 9002857884217955877012) (lf 1144037464479875150) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825364451407) (lf 5903633721598635327502) (lf 69825364451407) (lf 69825364451407)) (lf 3277077)) (node (node (lf 12416458905) (lf 1135026963469008986) (lf 12416458905) (lf 12416458905)) (node (lf 1564735) (lf 140752723214348) (lf 1564735) (lf 1564735)) (node (lf 1958115) (lf 140747421237268) (lf 1958115) (lf 1958115)) (lf 3473749)) (node (node (lf 158331889188880) (lf 16107044948) (lf 158331889188880) (lf 158331889188880)) (node (lf 598087) (lf 1022424878559035428) (lf 598087) (lf 598087)) (node (lf 2023603) (lf 846773497975144484) (lf 2023603) (lf 2023603)) (lf 3539327))) (node (node (node (lf 1384593) (lf 981897977524863054) (lf 1384593) (lf 1384593)) (node (lf 15906349221) (lf 1008919578711539770) (lf 15906349221) (lf 15906349221)) (node (lf 52232641372183) (lf 7305550241306580729868) (lf 52232641372183) (lf 52232641372183)) (node (lf 115457101795695841518534718) (lf 140750776680518) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10403094675) (lf 100066162016310) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 1144052852273938516) (lf 105015642742935) (lf 105015642742935)) (node (lf 811075) (lf 1153018271159943182) (lf 811075) (lf 811075)) (lf 3178789)) (node (node (lf 14698373275) (lf 113261777895476) (lf 14698373275) (lf 14698373275)) (node (lf 3825606689) (lf 1022435872601735188) (lf 3825606689) (lf 3825606689)) (node (lf 16980517101) (lf 140752253534230) (lf 16980517101) (lf 16980517101)) (lf 3244383)) (node (node (lf 10773132748219717271556) (lf 15436873830) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13893214411) (lf 124805710676006) (lf 13893214411) (lf 13893214411)) (node (lf 2007269) (lf 140750106181670) (lf 2007269) (lf 2007269)) (lf 138549069406332))))) (node (node (node (node (node (lf 155655) (lf 12483354682) (lf 155655) (lf 155655)) (node (lf 15369281699) (lf 139653278580836) (lf 15369281699) (lf 15369281699)) (node (lf 14698537163) (lf 124809335144496) (lf 14698537163) (lf 14698537163)) (node (lf 2023543) (lf 828759094768107568) (lf 2023543) (lf 2023543))) (node (node (lf 7379454317793767374980) (lf 1135020364855738446) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062946280492531852) (lf 1080966172667183162) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 119311441748119) (lf 7231790286609372577804) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153061709118619838) (lf 17180721246) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 14161207443) (lf 1080963976731164726) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1144037465016746070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1859747) (lf 7305793436785970806798) (lf 1859747) (lf 1859747)) (lf 3162407)) (node (node (lf 120409073901723) (lf 139650057355316) (lf 120409073901723) (lf 120409073901723)) (node (lf 1597507) (lf 1022405086409916438) (lf 1597507) (lf 1597507)) (node (lf 1941733) (lf 990888685379911706) (lf 1941733) (lf 1941733)) (lf 3375461))) (node (node (node (lf 1597579) (lf 15436128358) (lf 1597579) (lf 1597579)) (node (lf 1035920284480454790) (lf 9371927873127721943092) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6375989319) (lf 108864268427334) (lf 6375989319) (lf 6375989319)) (node (lf 16577650871) (lf 1153040263674527792) (lf 16577650871) (lf 16577650871))) (node (node (lf 1206973497100812292) (lf 1035945571099918422) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12148170915) (lf 981896874993287244) (lf 12148170915) (lf 12148170915)) (node (lf 15101272279) (lf 1153009474932572172) (lf 15101272279) (lf 15101272279)) (lf 3260675)) (node (node (lf 10256777044238889312262) (lf 123158993813580) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12416622761) (lf 1135032465456332900) (lf 12416622761) (lf 12416622761)) (node (lf 1108016365720846502) (lf 6493974571253223391252) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3473723)) (node (node (lf 14832377997) (lf 119859250413626) (lf 14832377997) (lf 14832377997)) (node (lf 125907840344261) (lf 103364428587034) (lf 125907840344261) (lf 125907840344261)) (node (lf 1974385) (lf 747685505382268960) (lf 1974385) (lf 1974385)) (lf 3375473))) (node (node (node (lf 188423) (lf 123157517230134) (lf 188423) (lf 188423)) (node (lf 11879653543) (lf 8855364996966898057270) (lf 11879653543) (lf 11879653543)) (node (lf 7583932433) (lf 124807321206846) (lf 7583932433) (lf 7583932433)) (node (lf 1007707) (lf 891817192441036862) (lf 1007707) (lf 1007707))) (node (node (lf 927820697673220230) (lf 1135033558256893959) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915996995733) (lf 8855473095452583051340) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709890977997) (lf 990899679556829196) (lf 123709890977997) (lf 123709890977997)) (lf 3293453)) (node (node (lf 3825410069) (lf 138549069316180) (lf 3825410069) (lf 3825410069)) (node (lf 9224218816401005428890) (lf 1022413881831981068) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 909355) (lf 7010591491709087449108) (lf 909355) (lf 909355)) (lf 3260743)) (node (node (lf 105014166282383) (lf 119860592590926) (lf 105014166282383) (lf 105014166282383)) (node (lf 118211393151171) (lf 1022424878290599968) (lf 118211393151171) (lf 118211393151171)) (node (lf 974899) (lf 1153025968949411872) (lf 974899) (lf 974899)) (lf 3416479))) (node (node (node (lf 79791760605869320014184452) (lf 112155823800325) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879669901) (lf 1080987068085960758) (lf 11879669901) (lf 11879669901)) (node (lf 12544308436063486623812) (lf 124809066037336) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141304224522429) (lf 140750239809598) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11879456911) (lf 16107421808) (lf 11879456911) (lf 11879456911)) (node (lf 34638307581975) (lf 123159664312404) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709890961569) (lf 693632414249074702) (lf 123709890961569) (lf 123709890961569)) (lf 3227927)) (node (node (lf 50031738707979) (lf 1135032461027147876) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015911309471) (lf 1022424877082640398) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859755) (lf 6789122477532624715798) (lf 1859755) (lf 1859755)) (lf 3211609)) (node (node (lf 15100813457) (lf 125358687682646) (lf 15100813457) (lf 15100813457)) (node (lf 7047028805) (lf 140752723410980) (lf 7047028805) (lf 7047028805)) (node (lf 1859763) (lf 828752498369429540) (lf 1859763) (lf 1859763)) (lf 139647037456389)))) (node (node (node (node (lf 548875) (lf 13825064967) (lf 548875) (lf 548875)) (node (lf 15369412773) (lf 138554572243056) (lf 15369412773) (lf 15369412773)) (node (lf 1679437) (lf 140749300523056) (lf 1679437) (lf 1679437)) (node (lf 7986798679) (lf 103365905023024) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812062219) (lf 119852807913477) (lf 1812062219) (lf 1812062219)) (node (lf 1450033) (lf 9371909862027747311674) (lf 1450033) (lf 1450033)) (node (lf 135804116066455) (lf 5903633720499123699724) (lf 135804116066455) (lf 135804116066455)) (lf 141304359002337)) (node (node (lf 1220629) (lf 927843788423544890) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 9372026971011221946454) (lf 1515577) (lf 1515577)) (node (lf 107598678076773038304280612) (lf 1153030365788028942) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326247)) (node (node (lf 12684894363) (lf 12214501430) (lf 12684894363) (lf 12684894363)) (node (lf 14161584323) (lf 103364160151574) (lf 14161584323) (lf 14161584323)) (node (lf 7584211047) (lf 140750106083354) (lf 7584211047) (lf 7584211047)) (lf 3506533))) (node (node (node (lf 7158066364012550996100) (lf 17046683653) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 837769591886659638) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 14765490275) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248985305) (lf 140749300367408) (lf 17248985305) (lf 17248985305))) (node (node (lf 1155211) (lf 1144031962157006934) (lf 1155211) (lf 1155211)) (node (lf 12282388627) (lf 1144026463994544204) (lf 12282388627) (lf 12282388627)) (node (lf 15101272217) (lf 6789194529629104635916) (lf 15101272217) (lf 15101272217)) (lf 3547567)) (node (node (lf 118209782210711) (lf 1144026466142371916) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576050203) (lf 1135039062526099568) (lf 34638576050203) (lf 34638576050203)) (node (lf 62129454243881) (lf 720657311219318804) (lf 62129454243881) (lf 62129454243881)) (lf 3473729)) (node (node (lf 14832607381) (lf 138550948364346) (lf 14832607381) (lf 14832607381)) (node (lf 1026932878448541828) (lf 1022425977399590938) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 141303419363505) (lf 792721501656055840) (lf 141303419363505) (lf 141303419363505)) (lf 3359091))) (node (node (node (lf 1237127) (lf 1144014369366392837) (lf 1237127) (lf 1237127)) (node (lf 12416589993) (lf 1080963973643927606) (lf 12416589993) (lf 12416589993)) (node (lf 1513271052548505616) (lf 1022435875822960708) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 2056411) (lf 140750240579646) (lf 2056411) (lf 2056411))) (node (node (lf 1140973581) (lf 1144046255808168048) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 9371909873022863589454) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103322218701) (lf 140752253452300) (lf 139103322218701) (lf 139103322218701)) (lf 3244303)) (node (node (lf 5973155865) (lf 1026938373388664918) (lf 5973155865) (lf 5973155865)) (node (lf 1548475) (lf 1022421578413490188) (lf 1548475) (lf 1548475)) (node (lf 614443) (lf 855787293226024980) (lf 614443) (lf 614443)) (lf 3178833)) (node (node (lf 105014031999119) (lf 131955220676686) (lf 105014031999119) (lf 105014031999119)) (node (lf 7896134315035445444742) (lf 124805307940896) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2023669) (lf 1153030366995988512) (lf 2023669) (lf 2023669)) (lf 3539325))) (node (node (node (lf 1384583) (lf 1026932871938015237) (lf 1384583) (lf 1384583)) (node (lf 12685025445) (lf 9371981917422762115126) (lf 12685025445) (lf 12685025445)) (node (lf 12544308436063486509076) (lf 15235514472) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 9445872513899808129212) (lf 1153030369411907652) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 792721505079378060) (lf 98966650388532) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 105015777091751) (lf 1144031961552699476) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709823844512) (lf 7305631307199385174030) (lf 123709823844512) (lf 123709823844512)) (lf 3244315)) (node (node (lf 10671579275) (lf 1144040759793533030) (lf 10671579275) (lf 10671579275)) (node (lf 139650796044470) (lf 1022405086275698708) (lf 139650796044470) (lf 139650796044470)) (node (lf 9224444023323630321834) (lf 7305658333195195957270) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359067)) (node (node (lf 3422904355) (lf 139652339056726) (lf 3422904355) (lf 3422904355)) (node (lf 13490512069) (lf 124807187578918) (lf 13490512069) (lf 13490512069)) (node (lf 8389566565) (lf 6789194543922755797030) (lf 8389566565) (lf 8389566565)) (lf 10604306516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14362386518) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 918833285667848244) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121509793800333) (lf 1022421581366280248) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023655) (lf 855780693203468336) (lf 2023655) (lf 2023655))) (node (node (lf 13624254603) (lf 125351037140999) (lf 13624254603) (lf 13624254603)) (node (lf 131953274978448) (lf 1026943872825851962) (lf 131953274978448) (lf 131953274978448)) (node (lf 9076770979996205891734) (lf 6493947545257412608012) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249050865)) (node (node (lf 10182981059645284720644) (lf 1026922980225876026) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825639465) (lf 1135030266030424154) (lf 3825639465) (lf 3825639465)) (node (lf 1099004218327990436) (lf 140752253468686) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3522869)) (node (node (lf 14832328853) (lf 126456051843126) (lf 14832328853) (lf 14832328853)) (node (lf 8338874188302428700867) (lf 1022425977131155478) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523735119) (lf 140752253567002) (lf 8523735119) (lf 8523735119)) (lf 3228009))) (node (node (node (lf 303109) (lf 819754097288069172) (lf 303109) (lf 303109)) (node (lf 7046766631) (lf 9297996782744185028662) (lf 7046766631) (lf 7046766631)) (node (lf 1071970524325265550) (lf 12617318499) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 140753999134936) (lf 855785091249979448) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1171471) (lf 125359358771207) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 8855419052257054507084) (lf 1482805) (lf 1482805)) (node (lf 12765696389844703002650) (lf 7010591487311040937996) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227913)) (node (node (lf 7896026205551489900678) (lf 1080977170870698062) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11585104751532957843482) (lf 16845865059) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 13282160193960348811304) (lf 6789194534027151147028) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3195205)) (node (node (lf 990895282853200020) (lf 117661435084876) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 98530627489893313900199942) (lf 140752723329050) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153054011731837104) (lf 828750298675085344) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3506547))) (node (node (node (lf 598023) (lf 927843786880041018) (lf 598023) (lf 598023)) (node (lf 3959775243) (lf 8412679167994082541622) (lf 3959775243) (lf 3959775243)) (node (lf 6107619411) (lf 140752723673156) (lf 6107619411) (lf 6107619411)) (node (lf 1711436586065756268) (lf 120960776110168) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214731789) (lf 12483543098) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759972) (lf 1035951073422786638) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1135030266232520908) (lf 7305577264003856629774) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3178773)) (node (node (lf 14563877015) (lf 1144031963700510806) (lf 14563877015) (lf 14563877015)) (node (lf 16980091061) (lf 124809334849548) (lf 16980091061) (lf 16980091061)) (node (lf 2056429) (lf 1153029266679037972) (lf 2056429) (lf 2056429)) (lf 3342673)) (node (node (lf 855771900802154638) (lf 14630469716) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8486466157489704943750) (lf 1022418281489170468) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007219) (lf 140748226543648) (lf 2007219) (lf 2007219)) (lf 3441023))) (node (node (node (lf 1384581) (lf 113258758045774) (lf 1384581) (lf 1384581)) (node (lf 15906349233) (lf 1008918479199895610) (lf 15906349233) (lf 15906349233)) (node (lf 52232775720983) (lf 17181728862) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902529086) (lf 140750642544708) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1812127763) (lf 837769596852715574) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669463) (lf 1144039658134208596) (lf 135802102669463) (lf 135802102669463)) (node (lf 1153045214430691488) (lf 7305658328797149446158) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3244321)) (node (node (lf 14698111123) (lf 100067638165556) (lf 14698111123) (lf 14698111123)) (node (lf 4228325425) (lf 1022421578950361108) (lf 4228325425) (lf 4228325425)) (node (lf 7315693645) (lf 828744801788035094) (lf 7315693645) (lf 7315693645)) (lf 3490139)) (node (node (lf 12013887651) (lf 138553095848026) (lf 12013887651) (lf 12013887651)) (node (lf 5302231115) (lf 1022435873809694758) (lf 5302231115) (lf 5302231115)) (node (lf 7852564533) (lf 1153018272770555942) (lf 7852564533) (lf 7852564533)) (lf 126454441230343)))) (node (node (node (node (lf 1335431) (lf 1835141) (lf 1335431) (lf 1335431)) (node (lf 127004935774371) (lf 1008919578308886580) (lf 127004935774371) (lf 127004935774371)) (node (lf 1062970472097464460) (lf 104466221916222) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114783959) (lf 1153029268558086192) (lf 17114783959) (lf 17114783959))) (node (node (lf 11476885643) (lf 139647037456468) (lf 11476885643) (lf 11476885643)) (node (lf 3959873587) (lf 9371972912422530613306) (lf 3959873587) (lf 3959873587)) (node (lf 12691760790363645214744) (lf 6125039685380314759180) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3162371)) (node (node (lf 1237015) (lf 927853684028194892) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 9371981937213971415130) (lf 101717107974297) (lf 101717107974297)) (node (lf 108203214782563297027211302) (lf 6789077440436839301140) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3326265)) (node (node (lf 10805747853) (lf 112162668904506) (lf 10805747853) (lf 10805747853)) (node (lf 97926090784102505085681668) (lf 124804636934166) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114718439) (lf 7231862355198526914592) (lf 17114718439) (lf 17114718439)) (lf 3359083))) (node (node (node (lf 1351813) (lf 1026919680147488820) (lf 1351813) (lf 1351813)) (node (lf 3825606697) (lf 8412634131997808754742) (lf 3825606697) (lf 3825606697)) (node (lf 7583948877) (lf 17181409403) (lf 7583948877) (lf 7583948877)) (node (lf 140753998905528) (lf 120958627856440) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 113810124972175) (lf 139653010145285) (lf 113810124972175) (lf 113810124972175)) (node (lf 11363716796102272647188) (lf 1080987069562355788) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1126020867820241050) (lf 855787292689154060) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3178765)) (node (node (lf 2214797335) (lf 15033679956) (lf 2214797335) (lf 2214797335)) (node (lf 105016045559963) (lf 1022401787203895308) (lf 105016045559963) (lf 105016045559963)) (node (lf 893003) (lf 990888684977258516) (lf 893003) (lf 893003)) (lf 3342661)) (node (node (lf 88521357615247) (lf 138552156323916) (lf 88521357615247) (lf 88521357615247)) (node (lf 113812943986883) (lf 1022418281220735008) (lf 113812943986883) (lf 113812943986883)) (node (lf 958547) (lf 103364831281184) (lf 958547) (lf 958547)) (lf 3187075))) (node (node (node (lf 598033) (lf 1080966172666970117) (lf 598033) (lf 598033)) (node (lf 12550758563) (lf 8855419040162426601526) (lf 12550758563) (lf 12550758563)) (node (lf 14698569923) (lf 124807858077766) (lf 14698569923) (lf 14698569923)) (node (lf 208915598835820) (lf 17181409384) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 270353) (lf 14362591318) (lf 270353) (lf 270353)) (node (lf 9002857885867424645268) (lf 8486529207877977800782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825364418639) (lf 6124994650483552600078) (lf 69825364418639) (lf 69825364418639)) (lf 3293461)) (node (node (lf 14563942553) (lf 1144034162723766362) (lf 14563942553) (lf 14563942553)) (node (lf 4228341815) (lf 140754333827084) (lf 4228341815) (lf 4228341815)) (node (lf 2056431) (lf 140747421319188) (lf 2056431) (lf 2056431)) (lf 3490133)) (node (node (lf 10805829785) (lf 16912449620) (lf 10805829785) (lf 10805829785)) (node (lf 5973286983) (lf 1022425978070679588) (lf 5973286983) (lf 5973286983)) (node (lf 2056419) (lf 990888686051000356) (lf 2056419) (lf 2056419)) (lf 112159246352389))) (node (node (node (lf 1646737) (lf 123159127842894) (lf 1646737) (lf 1646737)) (node (lf 15906152589) (lf 8855364999165921312826) (lf 15906152589) (lf 15906152589)) (node (lf 65427317907479) (lf 990869992742436876) (lf 65427317907479) (lf 65427317907479)) (node (lf 141304358953151) (lf 140750776762438) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12013707411) (lf 963870386419318838) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 1008926177660452950) (lf 135802505322647) (lf 135802505322647)) (node (lf 811043) (lf 990893082621181966) (lf 811043) (lf 811043)) (lf 3195173)) (node (node (lf 102815008776339) (lf 12080283700) (lf 102815008776339) (lf 102815008776339)) (node (lf 175926021652528) (lf 124809334915092) (lf 175926021652528) (lf 175926021652528)) (node (lf 16175177933) (lf 140747555536918) (lf 16175177933) (lf 16175177933)) (lf 3277151)) (node (node (lf 10773348921001831055364) (lf 16107962480) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13758980291) (lf 140752723427366) (lf 13758980291) (lf 13758980291)) (node (lf 2007221) (lf 120957419896870) (lf 2007221) (lf 2007221)) (lf 139648580960263))))) (node (node (node (node (node (lf 286727) (lf 13691297868) (lf 286727) (lf 286727)) (node (lf 125906229436579) (lf 131956831289446) (lf 125906229436579) (lf 125906229436579)) (node (lf 13893197963) (lf 124806381764656) (lf 13893197963) (lf 13893197963)) (node (lf 8523800679) (lf 828759095439196208) (lf 8523800679) (lf 8523800679))) (node (node (lf 1138699) (lf 1144027564110495822) (lf 1138699) (lf 1138699)) (node (lf 1062952877965000844) (lf 1144016568389894202) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 119311441649815) (lf 990873291277369356) (lf 119311441649815) (lf 119311441649815)) (lf 1153061709118554302)) (node (node (lf 12013756563) (lf 1135007172259708982) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 9371972927815693402198) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1876069) (lf 882783598598979598) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 8043618172539877081226) (lf 102266795671606) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4765294659) (lf 1022407285433204758) (lf 4765294659) (lf 4765294659)) (node (lf 16980484301) (lf 1153018271965249562) (lf 16980484301) (lf 16980484301)) (lf 3391845))) (node (node (node (lf 1335443) (lf 16107217008) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 1080987067951743028) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302181903) (lf 124807858847814) (lf 5302181903) (lf 5302181903)) (node (lf 17249001689) (lf 120958090985520) (lf 17249001689) (lf 17249001689))) (node (node (lf 9887797105876965343236) (lf 1080981565829988357) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12148170899) (lf 123158993207372) (lf 12148170899) (lf 12148170899)) (node (lf 14564384969) (lf 738667311011233804) (lf 14564384969) (lf 14564384969)) (lf 3326211)) (node (node (lf 100615985488019) (lf 1035940075085283404) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416622745) (lf 1144039664711090276) (lf 12416622745) (lf 12416622745)) (node (lf 1108012517094375590) (lf 6789122476433113088020) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3522875)) (node (node (lf 14832607393) (lf 15033909306) (lf 14832607393) (lf 14832607393)) (node (lf 918844288368394372) (lf 124807187480602) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584211049) (lf 1153012774809681952) (lf 7584211049) (lf 7584211049)) (lf 3408241))) (node (node (node (lf 319495) (lf 1026920779524898870) (lf 319495) (lf 319495)) (node (lf 12416524455) (lf 9371873831031705026614) (lf 12416524455) (lf 12416524455)) (node (lf 1513252360850833424) (lf 124807321288766) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 1007675) (lf 972881985733853246) (lf 1007675) (lf 1007675))) (node (node (lf 927828394321764486) (lf 1144040758115811430) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 99517816152213) (lf 1144027563506171982) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305051) (lf 882782499758440460) (lf 15101305051) (lf 15101305051)) (lf 3326221)) (node (node (lf 5972893717) (lf 139648580960340) (lf 5972893717) (lf 5972893717)) (node (lf 9224227823600260169882) (lf 1022418279878557708) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 811083) (lf 990893083023835156) (lf 811083) (lf 811083)) (lf 3293511)) (node (node (lf 87421577519247) (lf 15034073166) (lf 87421577519247) (lf 87421577519247)) (node (lf 127007486173379) (lf 1022425977802244128) (lf 127007486173379) (lf 127007486173379)) (node (lf 811059) (lf 882793494874718240) (lf 811059) (lf 811059)) (lf 3441021))) (node (node (node (lf 1106053) (lf 963882476215304197) (lf 1106053) (lf 1106053)) (node (lf 12684976293) (lf 1144037462869262390) (lf 12684976293) (lf 12684976293)) (node (lf 12544182333624451366932) (lf 124809066119256) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9445872513900345131228) (lf 140750239891518) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10805715085) (lf 16912728188) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 1026938369496236116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 141302345474209) (lf 6493974567954688507918) (lf 141302345474209) (lf 141302345474209)) (lf 3277079)) (node (node (lf 1270046982567772170) (lf 1144039660281905252) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 140200551866527) (lf 124809334865934) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056395) (lf 990879889018322966) (lf 2056395) (lf 2056395)) (lf 3227993)) (node (node (lf 1008894837821472912) (lf 126458199326806) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 729161) (lf 1022413883576811558) (lf 729161) (lf 729161)) (node (lf 1728691) (lf 140750106165284) (lf 1728691) (lf 1728691)) (lf 1294469)))) (node (node (node (node (lf 286739) (lf 13825531982) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 139654083887216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5167947789) (lf 140754334122032) (lf 5167947789) (lf 5167947789)) (node (lf 7986798647) (lf 140750106263600) (lf 7986798647) (lf 7986798647))) (node (node (lf 2885902347) (lf 119855827861588) (lf 2885902347) (lf 2885902347)) (node (lf 1369155862660448272) (lf 1008926175781404730) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1108004270019068102) (lf 6493929530858903093260) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 17249067249)) (node (node (lf 10182836929063844724740) (lf 102265185271866) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825655861) (lf 1026943874973335642) (lf 3825655861) (lf 3825655861)) (node (lf 107598678076771388835266596) (lf 1153040261392826382) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309873)) (node (node (lf 14832378011) (lf 117659958689846) (lf 14832378011) (lf 14832378011)) (node (lf 13624729795) (lf 124807187447830) (lf 13624729795) (lf 13624729795)) (node (lf 8523751535) (lf 1153029267081691162) (lf 8523751535) (lf 8523751535)) (lf 3457383))) (node (node (node (lf 1089541) (lf 17046741118) (lf 1089541) (lf 1089541)) (node (lf 2751782949) (lf 8043618185729653817398) (lf 2751782949) (lf 2751782949)) (node (lf 131405532684431) (lf 15235514556) (lf 131405532684431) (lf 131405532684431)) (node (lf 17248985273) (lf 103366441893944) (lf 17248985273) (lf 17248985273))) (node (node (lf 1187981) (lf 123159933149274) (lf 1187981) (lf 1187981)) (node (lf 12550824099) (lf 8855401037858544992332) (lf 12550824099) (lf 12550824099)) (node (lf 1008925627905540248) (lf 7231916387398939181068) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3383707)) (node (node (lf 6715326495144419672198) (lf 113260301549646) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 32439015923739) (lf 1144046261780856944) (lf 32439015923739) (lf 32439015923739)) (node (lf 62129454227497) (lf 1153009475469443092) (lf 62129454227497) (lf 62129454227497)) (lf 3522881)) (node (node (lf 14832607373) (lf 139650460008506) (lf 14832607373) (lf 14832607373)) (node (lf 1026932878649892996) (lf 1022435873004388378) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 140753663541484) (lf 792721502327144480) (lf 140753663541484) (lf 140753663541484)) (lf 3391859))) (node (node (node (lf 1368199) (lf 1144014369836744758) (lf 1368199) (lf 1368199)) (node (lf 828759099802173604) (lf 1144014369366638646) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1728595) (lf 124809335308356) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 120959433932868) (lf 2056379) (lf 2056379))) (node (node (lf 2214731791) (lf 1144052852877934716) (lf 2214731791) (lf 2214731791)) (node (lf 134702591025301) (lf 1008926177123582030) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101305037) (lf 140746884366348) (lf 15101305037) (lf 15101305037)) (lf 3260687)) (node (node (lf 10268893333) (lf 1035945572643422294) (lf 10268893333) (lf 10268893333)) (node (lf 16980091067) (lf 1022424876948422668) (lf 16980091067) (lf 16980091067)) (node (lf 109412288176133264657432618) (lf 120958896734228) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3211601)) (node (node (lf 720663361889681550) (lf 138552290541646) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8486430125394151096454) (lf 124805308022816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056437) (lf 120957017325600) (lf 2056437) (lf 2056437)) (lf 3359103))) (node (node (node (lf 1646727) (lf 1080976068271767557) (lf 1646727) (lf 1646727)) (node (lf 11879620749) (lf 9372026953419035902006) (lf 11879620749) (lf 11879620749)) (node (lf 1761367) (lf 17181728988) (lf 1761367) (lf 1761367)) (node (lf 9335178535360133824700) (lf 972885278631592004) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1204243) (lf 1035926880945750068) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 1144034160575987796) (lf 105015777091735) (lf 105015777091735)) (node (lf 1153045214430691488) (lf 990879888481452046) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3277083)) (node (node (lf 12550660251) (lf 1135039058096914544) (lf 12550660251) (lf 12550660251)) (node (lf 1144019321196298398) (lf 1022408384810631188) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 8389533805) (lf 990888685111476246) (lf 8389533805) (lf 8389533805)) (lf 3391835)) (node (node (lf 11208532131) (lf 15034171482) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 1022421580158320678) (lf 14564270279) (lf 14564270279)) (node (lf 8389566549) (lf 7305703377987562766374) (lf 8389566549) (lf 8389566549)) (lf 119857371734106)))) (node (node (node (node (lf 1335429) (lf 14362001415) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 1008918478797242420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970472097464516) (lf 1022424879901212728) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023639) (lf 1153025970023153712) (lf 2023639) (lf 2023639))) (node (node (lf 10403045515) (lf 131948912214021) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 1080987068354396218) (lf 1466419) (lf 1466419)) (node (lf 1108004270018969750) (lf 693631314737446924) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 17249050849)) (node (node (lf 12147925139) (lf 1080966175754420282) (lf 12147925139) (lf 12147925139)) (node (lf 3825639449) (lf 1144037465285181530) (lf 3825639449) (lf 3825639449)) (node (lf 9003074083391570215076) (lf 140747018584078) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424567)) (node (node (lf 12684845197) (lf 131953610063926) (lf 12684845197) (lf 12684845197)) (node (lf 1613893) (lf 1022435872735952918) (lf 1613893) (lf 1613893)) (node (lf 16175194343) (lf 140747823890458) (lf 16175194343) (lf 16175194343)) (lf 3260777))) (node (node (node (lf 565253) (lf 98961684070405) (lf 565253) (lf 565253)) (node (lf 3288670245) (lf 918834385179476022) (lf 3288670245) (lf 3288670245)) (node (lf 130855776895118) (lf 15235252328) (lf 130855776895118) (lf 130855776895118)) (node (lf 140753999134904) (lf 1153025970560024632) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1215980696489771014) (lf 125359359058020) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 31339638464533) (lf 9371927886321861476428) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696388194831515674) (lf 828739303558807564) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260681)) (node (node (lf 7896026205551422750854) (lf 1135020366399242318) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11585104749883086422042) (lf 1022395190134030348) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 13282160193960214593576) (lf 846773496901402644) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3227973)) (node (node (lf 990895282853200012) (lf 119860458373196) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 98531217785703672605851654) (lf 1022407286104293408) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140753663541424) (lf 828750299346173984) (lf 140753663541424) (lf 140753663541424)) (lf 3539315))) (node (node (node (lf 204805) (lf 102260219002885) (lf 204805) (lf 204805)) (node (lf 1400995) (lf 8486466144289054965814) (lf 1400995) (lf 1400995)) (node (lf 14698602707) (lf 140754334285892) (lf 14698602707) (lf 14698602707)) (node (lf 208915598884980) (lf 140751985410136) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 3288473613) (lf 13691502668) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 1080987069696573518) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232909938767) (lf 666610816484802574) (lf 52232909938767) (lf 52232909938767)) (lf 3195157)) (node (node (lf 12416393365) (lf 123159933337690) (lf 12416393365) (lf 12416393365)) (node (lf 16980091061) (lf 124803965763596) (lf 16980091061) (lf 16980091061)) (node (lf 1941707) (lf 891794096388620308) (lf 1941707) (lf 1941707)) (lf 3375445)) (node (node (lf 855771350710796430) (lf 1835092) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1646665) (lf 103365099675684) (lf 1646665) (lf 1646665)) (node (lf 2023651) (lf 140748226625568) (lf 2023651) (lf 2023651)) (lf 3473791))) (node (node (node (lf 1646725) (lf 963883575726948357) (lf 1646725) (lf 1646725)) (node (lf 15906250893) (lf 8855355991966666555450) (lf 15906250893) (lf 15906250893)) (node (lf 48934106488855) (lf 17181728872) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902398014) (lf 120959567380550) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3422773267) (lf 918834390145531958) (lf 3422773267) (lf 3422773267)) (node (lf 105015642841255) (lf 1144040757645852756) (lf 105015642841255) (lf 105015642841255)) (node (lf 827491) (lf 1153012773601722382) (lf 827491) (lf 827491)) (lf 3277089)) (node (node (lf 12550627467) (lf 102266661453876) (lf 12550627467) (lf 12550627467)) (node (lf 4228325409) (lf 1022424877485293588) (lf 4228325409) (lf 4228325409)) (node (lf 8389501005) (lf 140750106050582) (lf 8389501005) (lf 8389501005)) (lf 3539291)) (node (node (lf 8338730055520019054755) (lf 139652607492186) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107537483) (lf 124809335062566) (lf 6107537483) (lf 6107537483)) (node (lf 7852433461) (lf 828753597881057318) (lf 7852433461) (lf 7852433461)) (lf 131951999623280)))) (node (node (node (node (lf 1597575) (lf 1835143) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 981883680853753908) (lf 127005875314855) (lf 127005875314855)) (node (lf 8707854107422429315212) (lf 124807321976894) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114783927) (lf 990900781484392496) (lf 17114783927) (lf 17114783927))) (node (node (lf 13624369291) (lf 981902375571374166) (lf 13624369291) (lf 13624369291)) (node (lf 3691405347) (lf 9372026955618059157562) (lf 3691405347) (lf 3691405347)) (node (lf 12691760790363645214744) (lf 6493974566855176880140) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3187075)) (node (node (lf 10256632912558071889926) (lf 112160789921868) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416639157) (lf 9372081016405773746266) (lf 12416639157) (lf 12416639157)) (node (lf 131407143297191) (lf 1153003977911222292) (lf 131407143297191) (lf 131407143297191)) (lf 3359035)) (node (node (lf 12684894357) (lf 113262180548666) (lf 12684894357) (lf 12684894357)) (node (lf 97926681079912863791333380) (lf 1022405086678351898) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911055) (lf 738678306127511584) (lf 16040911055) (lf 16040911055)) (lf 3391851))) (node (node (node (lf 1613957) (lf 1080962874132037637) (lf 1613957) (lf 1613957)) (node (lf 7046832169) (lf 8855355989767643299894) (lf 7046832169) (lf 7046832169)) (node (lf 7583948873) (lf 17181925564) (lf 7583948873) (lf 7583948873)) (node (lf 140753864687800) (lf 120958627938360) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 113810124955787) (lf 139653010219134) (lf 113810124955787) (lf 113810124955787)) (node (lf 101716973740197) (lf 1135030265090900044) (lf 101716973740197) (lf 101716973740197)) (node (lf 1126020867820175514) (lf 120958896668684) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3195149)) (node (node (lf 3825410071) (lf 125354929586260) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150620029098) (lf 1022405085738827788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 892971) (lf 792714904586289172) (lf 892971) (lf 892971)) (lf 3162439)) (node (node (lf 105014166282395) (lf 139651667968076) (lf 105014166282395) (lf 105014166282395)) (node (lf 118211393167559) (lf 103364831240224) (lf 118211393167559) (lf 118211393167559)) (node (lf 958515) (lf 140750106132512) (lf 958515) (lf 958515)) (lf 3219847))) (node (node (node (lf 335897) (lf 1144016568389681157) (lf 335897) (lf 335897)) (node (lf 12550758539) (lf 9371927874227233570870) (lf 12550758539) (lf 12550758539)) (node (lf 14698569875) (lf 124807858159686) (lf 14698569875) (lf 14698569875)) (node (lf 141304224719069) (lf 1153029269497610302) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 401425) (lf 14631026778) (lf 401425) (lf 401425)) (node (lf 1499191) (lf 8855464089352839921742) (lf 1499191) (lf 1499191)) (node (lf 1576329145188302926) (lf 7305586271203111387150) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3326229)) (node (node (lf 14564139161) (lf 131956429013104) (lf 14564139161) (lf 14564139161)) (node (lf 8523341883) (lf 1022405085873045518) (lf 8523341883) (lf 8523341883)) (node (lf 1958091) (lf 6493947550754970746902) (lf 1958091) (lf 1958091)) (lf 3539285)) (node (node (lf 10805829777) (lf 17046683732) (lf 10805829777) (lf 10805829777)) (node (lf 7047028807) (lf 1022435873675477028) (lf 7047028807) (lf 7047028807)) (node (lf 2056403) (lf 792723701350400036) (lf 2056403) (lf 2056403)) (lf 9060384773))) (node (node (node (lf 1384601) (lf 1080977167783411717) (lf 1384601) (lf 1384601)) (node (lf 15906349197) (lf 963872580610719802) (lf 15906349197) (lf 15906349197)) (node (lf 103367511432038939215151174) (lf 5903624713299868942348) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141304358887615) (lf 14764802142) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14161191059) (lf 981884784928833590) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 8855419057754612645974) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876195) (lf 1153022669206519822) (lf 1876195) (lf 1876195)) (lf 3227941)) (node (node (lf 120407194820755) (lf 15033860148) (lf 120407194820755) (lf 120407194820755)) (node (lf 175926021652512) (lf 124804502634516) (lf 175926021652512) (lf 175926021652512)) (node (lf 1974509) (lf 6493974574551758274586) (lf 1974509) (lf 1974509)) (lf 3318163)) (node (node (lf 88255274414891845003001860) (lf 16913268860) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698520779) (lf 103365904982064) (lf 14698520779) (lf 14698520779)) (node (lf 16980549861) (lf 846777896827027504) (lf 16980549861) (lf 16980549861)) (lf 12080685108))))))
set_option maxRecDepth 524288 in
private def p26460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e543cc87b90efe1b0435c80a5000601926aac82f0b3216ba463c82b1ef2355430c8fcb1e1e231a3e7c6551e061f3a463c03f118e3f1c72f48c78d06231a72fce670a12397a7e5c6190d0615cc2f88f0f105e3f2679f8fc786be200a787c2a904b23c3a7e2c4d90ce535564158d550a123ee4146835b0ae600ec2f886411f8a35726aacfb9051a0d6c2b9803b007e17c43208d551f8b195415b8fb78f9a1ab41be48c79f6e231a7cec4631f393f0e24185e89f830acc2f44fbf8bfa00ec01e82a1063e0b627dec22f17f53e6e7cd80649f7701947cd80aa9f5b00e401e82591f591a0e2cc86829f7300e401e85b10ac20a127dbc5970b5d3ed62cb85249f67184c7af4fb18b3616ba7d7c617094a18d2288c4ff0bf614427d6c34d0511315e3d5878a96bb315c2078b5c8d3f010c34f4fab8c96193c1b646b58f721ad403246f98eaa076c39486f89f0301947c081fa9f5317b42b984f705b207e428686550f131e243dd87c69f4f054c0424fa5890e07527c7cf8f09413e8e3b186e18f7a1b827d0c4ad01093e1e0ad8f868f5f1f143d785ca8d6f1adc0324f9f83b63e367c686e49f3b3e7408887650daf1efc36b4f9d87c6128a7cdcf8b0d653e6607881209f2f3e5c56d84d716093e5e26c84db15913e5656784dd15f93bd60aa812e8d7f3bd435f471786be2842173c2e70faa1eec38b4f938bea1ec63dd87b10b951d9e3dc87669f231bc4364c7bd0d913e3e3b38f8d8f721bd251ac35f06c228d27c5c7bf0d7d3e260ae8f8781d602127c2c6bf0f7e1b8a7c1c06503fa3e0637e86b28d6f1adc08887a30db53bf625180651dfa1da27bdc065089a3dec35a4f7f87ce052c251844d1efb1d9c7bdc7b90ea13de62ae85ae8dff1ee437f4f778c96193c1b84f7582be0212329ce930bde14f43294f678c9a12fc25e855f1ecd3dce0b78e9b869a3a6a7b8c2b1055e3caa7b7c25303f53db607581e68ec31eec3b047278e621c9a3c7c7ab0f1d3dae1e585228f9f1f3c38f86758c8619d42e283309ed33b0c3e04f678bb21a22784c64706ba3c22260c5630bc61302745c64f1d160d1474682af05623cba375c7bd0dd53d9637b8f639dfa0192745c64f0ad6097412f8e8a8e371dfc38d4f618afa16ba3d0c58f0ce5153e3d0854e9ebf16643404f5d8c3a1a027adc6410c1219da796c64f0bce0abc1588f2d09853d6632784c702f612fc25e856b0bce0d1a354c6a90f853c6e32283f70aee3c6a7a3c16f1e8d3d562c58f549eaf09641a68f5581660a1a3b6c7d10ed919e632186789ea7165433c4f518b321a1a7a7c3811e9b1f0c3e2872a9e97182c33b4f49820204da7a3c64f05520d941a04f458c9e0d9c3444f43816a073a24bc625025a0c2a248c4970bb212427a0c407080600b279fc6430ca63c4479ec6430c0e164c33a451d89f2147279dc5010b3e0f2c31085289e7315dc32ec5ef0cb91e7612185128d5f1abc3ce854e9e6f153c3e087d10f391dd6280850504491aae35587749e3b193c78e4f358aee3cce26d86431e62194c3e086af0eda1f3c3974f3189b60fe42ca86430b7616f43398ec109651dbe3e2876e9e5f102c796c40900593cae20083fd00593ca63398ec19d821dba793c34f0b120a0a792c5030a0a00b2791c60909ba19ca3a5c7ab0e953c860be818100593c7e2d587c30f8a1e9a34fc69f0d9202e23d2ce8f0f493c761a8866e9e371f4c354876f0f9e1abc3e086530b7a12ca78cc58f1e2f190c33a4f1589fe161476d4f1381660a12788cf030f9d3c3e1a6833e9e1b03a414a4f0b81660a22784c29d06613c1e22b8625025a1262339c6430ce53c163b68f038fa21f02780c0f902353bfe02782229dfb1e8c35b4efb87120f3a77cc03d048607bc10742dd85de0ca2169c2d30baa0b7277bc6d71deb1efc3794ef388ae12f2778c0ff01fa17a2777c003000a059a776c2a3067d3bae097862502613ba615083049dcf3b9c6d482411b5d3b9e11e823f1b6d3b96280851f0ad93b8e2fe82d69dc3013c12b82249dbf091412182829dbb0fa41f08dc69db7193c12c856c9db30fec2b64ed7809e091c0424ed58b52375a769c3291da317f416d4ecf85920ca2766c19d03460b6a37ec7bf0df93b261218ec89d97056c0f34ec9809e07bc1134ec7809e0914114473f8f7a1cfa391c259051206641a2465b8e46196c3e086af0e3e1eb419885490b951c8e29d853f0b960cc43d887bb0e453b1603c84ae9d2f115c3268e97098610241e74ec38fa21c7a760c6a90fa53a2674484c29d7f0f140164ebd861e0dfa75dc12d09253ae605a81d29d6f13dc2ba839b08da0adc2874eb58eda114c1cd86af0eae1192759c6490b120d642fc86689d6313fc2884eaf8dca1ee43664ead8c4a17a2397c6430b2a0fe433985c309651ab6356872e9d57196429f83309d53193422b840509753a8e3268e969d3f190c75447218c863a8c35787c11d3e1c8435487d31d5319dc33c85bb0a72195274fc3330b7e3a7a753c7d31d4b1f143904ea38c861c7c3e783330b8a19da750c29b06613a7e19a853f0ca93a76321876d0ede1abc35487c10fa6194c29c86729d3709641a14e9985520dca74bc4051d2b115c261479f8a9e1f4c3e2879e9d27191422984b29d230e241f685fb07553a3e3e887ce9d1b13042f383449d171304744c45d08be00b2743c61f0d11) (q (ReplayFast.packedGroup 6 0xa6c199450b8aea142a75dcebb1d113f8e10682d49fc3133c27a46538ede1aa43294fdf8d421b2a091c0f102463f7637086a69fb717fc7584fd989a219aa7ebc5870ccd3f5604b80c29fa7184c3404fd188ca3f263ae878c9e1710147854fbb9e0a19527d4c5a11eb93e6626985870cd93e1e2c384d30ccd3dfe22a8f6f87ee12ca7a5c4c509753c2e26384ba9d9f0fe42594ebb88ca1d643b84eb788ae12ea285c39b0a153aae3098e978b421a02749c0e5018d10ce2af84329d1b0e241e84e8987ee3a4a42dc0311f751f463208fa88e47193c391465b8c82196a3e2c6411d5517d62fa8eb68f7f012c7e447bd89fe216a329c6410ca51eee3268e888f7303747bf47b780a23a5a3dac64f1d191cbe26d872e8f67189475d47ab808a3e623d4c24d1f0d1e8e01a8f6e85bb054c16e479b8b163c2a3cbc6431e951e1e1258ece866b191c19a450b89ee142a087c033021d07f601a81fc83ff00d40ff41fb806a07ea1cfc037073d0e7601b839c874300dc1d040a9806202a2052c0310149029e01880a6815700c40554123808a048a090c045024104960228124823f011408f41138066044a05bc043016d02e602180b88177010c05d4215808e085210bc047042d084e02382128433011c10c411580660452100c035040104460198110876f01241db43b980920ee21dac04907690eee02483ba8cef190c33b47838f8a1e1a35cc7d10d711a963d186a48e731e8c39c47018f461c02361c7a30d851d4e3d187968d9f1e8c36747458f461d4a3a1c7a30e891a8e3dc86a28e6f1ee439b47098f721c22372c7b90dc91b663dc86d88e631ee43a147158e621c523aec7830eb9153e3d5854e8f031eac3d447138f761c4a3acc7bb0eb11ca639487808e7b1ca439e47998e521e6a3b5c7290ed51d5639487548e931ca43a4477f8efe1e62387c77f0e1d1c2e3bf870a8e071dfc38146a18f7e1a8239ac7bf0e691a763de869c8ef31ef43bc47058f7a1c122e5c7b70b951eb63da85ca8d771ecc2e546b98f5a172a032c6bb00c91ace35c80648d631acc03246a78d62019200ac6a700291a9635280148d471a8c00a46a18d4200527e7c39b0aea17cc20880a3051207e42874f538c863d4a198c64706610ce632383388667191c19943378c8e0cda32cc6410cb119ee321867a8973191425c44b38c8a12ca25ac645096912de32284b68a1b13dc286450f89ee143a77ac04d1de93d5e2c58f569d37193c74d4f738c9e3dca7a8c64b1ea13d7e3258f5e9ebb192c7ae4eeb809a3baa7e6c2431dfd1e7627f879c9e0300ec7804efb80a23bea793c2591e4d3d260268f489e4716547914e958c9a3a52779c64d1de53bb63278eec844b013c1124227809e089a115c04f04550f4602883d087ab01441ea43cf80a20f3a1e6c05107990f4e02883d28d0b192c34246878c961a1a340c64b0d011a2632586889d0f192c7434229809e08a225fc64d097d12f632684bc868f193c1a344c38c9a130a25dc64d097519ae324866a83ef14140fb43958a060e52062c04b0189032602580c88a5314042944131809a04c2099c04d026504de0268136826b013409a40c78096031a060c04b0181030e02580c2823700ec08d412f809a04ba289c4ff0a25145627f85148a4f140429345258a021492291c5010a45083e01e820e875300fc1d443a7807e0e9a1d6c03f07590eae01f83aa875f00fc1d7433f8c9e0cfa1a0c64f06810d0e3278342868b193c1a2451789fe145a337c6490cdd19b6324866c8cd3192433446678c92199a58fc641163d212601e88489f9715e428844c18c9a13023bac04f0ee93a4601f8e908d3b1a7400a4fc98182026404dc09b0ad93ee61e88503072217a27dac5e902163e827d9c56504be09742f48fad88b2116c0164fa18aca3e827cec147006e3e727d0c56301423c927bccdbf1c620dec7074f6b8ba2175c31a4d338bf613fc2898637049634ca787c5fb0c692c7e3228643163d3c0e30b859b1d4314047b54e6780a2124242dc5050aca083c142463f8646216a31ec63d0b9a18fa72fcd5709e937a620380bf0141355e2558fa09aab05540a986389a6718d431b815f0651335e2cd88c787f610da42dc32101092126036801d041d211e66b84271aad1f3e74787848e3f19043e746838bda15cc32ac6410ca90c562808314805f379c6a882b71c61005e7bc80171f5a00bc2eb80730e3e1a0c4178fc718911c7e2eb8f5f06d901ce7df87fe805f3eb400b8501105600fc2888f79005e01cc38f479587f23a4a111c3b318b9019e01c803d0511005e415803f0a223de43ca871f1f5a019c00b80751f8e1ffc7df8223062a208441285730bda3cfa3e1c6110cb51e56415803f0a22019c00b8075005e088c18a87c31aa901ce3388073056a01d4194836d0be23f1c3ca830f1c6d1f0e2f88821100220942b983611e7d1e5642388490ae63cfa38fcfb3105d195e3208656862b18547da402f807e14440178d551f5a20840ec882b0ae617c43208039007a3f1c7e486550f821f0c3e887c50e3e1cac1c0828d050a0c541288ea110b51e2e131856c805f00fc288802f10410c562cb85b0805f20ac4638fad1aaa3f1c2b984f70be2190401d8039005e00f401f85a51f9236846f48d33195219540a180d50f921f0c3d587c50f161cac28683e51f720a341be83150a6a) (ReplayFast.packedGroup 6 0x342467f8ef90a4333cc15b850910750bfe0238cf7009234345b58b691a06055424383ef05fe04cc01490fd0a420f4217fc2ff05e618da8a2c405086d340e8a28cf1008e33dc0248d0d228e45040238cf7009234345b58b691a0600a40138103044e454404183d09a0705440238cf7009234345b58b69026604bc8a881c303e6340c1138245048e33ec1ba8cfea28f011c8a38cf6a29f166c14a5145809234345b58b69229e45448a280491a1a011c8a08cf6a2a3122c24685e8a29f011c67b914f0092343417c81f32282089a8a7c245048e453667d837b19fd452e37986d7021d45160238cf7228e45148a4c1530c79451e17f82f30c71451609980270c7a450e1238226a283148431a4f01829e3c0289fc5f10bda260289ecef90a4944ee2c183a30a2d44e62c58288a26f03a420d51358c5218bc2f45133809a012c0eb4f2d830a097c796513187fe131425f4f2d830a09741a3425f8bce3cb212ec56b04ba097c3dd512f82c2115425c465388a6136c32950358c163c5a7bfc3ff097516e681a8f7e8b6f16e42a885b6a25b0544098512b8caa44a67828ecea24f0a6430886b8a24b054c09a4f2d8986102c796512388ae123a890c3cb0c42123a7e2c6091f89414630c864f20a1447e1b08f16a23b04b4248511b9e2e151419851198a920cbc3d751178b323d7288acc570ee5444e15085e8a22307bc77f47a78bb60b523c1c7830f4d443e7478f16a21b0a9c08b82d6a2170a2c143820304b600b2884c619063e3ba2883c1f9050540c62c29030a20b04c41b48132a2070adc0fd510182a618c4315852505e643fe09990fd820a040c2f450fb876a1b4e3a486d2a1f3008c87bc0e321eb070406050eda1da1a9a879c155090e04c2210c5510abe106a20cc4210aae106237cc0dd0df2111a878c2af04ba0d12877c6f503b53b661d583a70b063b62876c6e1023d43ae01880d90d4d43a606a8031008a03c435b50e78ab215ac20e50e5859a046a21cc7490dd110ce21984388e1f1674344428f8d661c3c1474e859d0a38aa85ec08300fa169414a46fba17a1bea871c39d0e7a1b1a870ce23085633ea86fc08300fe12ba831c07f20c543768688110a1b71b2c86ccf8b0149435e14a824d0c7943561268294a033132480c48c78b42231a869c5510abe1072868c73d0dbd433e07990a09d0b16a4742469f811a1a7a866c2952197092414450c987be1ad27a6c08305293af675e8f4d218f15bc2f88654a18b0a8484b50c38aae15ac14150c18b1242fe300866e861308e401a8045027e3d8a180c3090bb60c0220fc58b083d42f63828214a177041c2f450b981e2044285bc1f1041d42d6087800b014942ce2fd85128e070bd417585e88d8b1c0c36250b18d820292857c0f30221026604c80c4a15b1b5c08850ab8016029a36ac0f102221b5437087aaa153085c38286faa14f1c0c36e50a38112428a852c5850ada09a4289506d821e41b409050a381721b2c7c580a6a143022c05281690dd61af2061c09101c2030a33ace8f1d8619d284fc5e50bae0c1a2e0c5c10b8e427678b8ea79d4e0cc283ec40509853afe7d6907d091e04a475f509b8492083a84cc299061e0ae284bc61906053b2e0758ecaa12b02f41b8509387f642462678e9ca11f115c249508d89b22c3a845c5391e2d42262e28330a10f03d408f5085811a02e2673c0dd01a6339a70cc3e707c23862698c033006e00d4698508398b22fd428d8c669eef03947bb87bea1031c0c35945378d661dfc29b507f80f2030283ecfad09253a361f68e8ca0f707ac0fd434384b20d0a83cc5d5068941de7888658a0eb054409a507381c6031a838c59f044214a2837c10f20db1b5c371506b853240ba834c2b71941419e11d8f62a0cb15d4821506380f20a52830c3f70821417e2fc8634a0bb16241a78668a08f1864823505b8aee196282cc1010261415e18f904e867f09641a6833ea0ab15841a350538b1219a2828c2a90bd1411e2fe90469d43167c3108ea0a09f0a84771504d8bde195a825c6010cd141261558224a08f0c7c31c504585420c7c16a44b588a612d2821c39b0a1d410610682daa05b0dcc1a5902ca07f092414a503d9e8215b27f1c6031fc540ee31085e8a013167c804500b8bf6402a81cc6130d0940de048802ca06b15dc7dd4b098c1e18445845033829e04ba818c20d0a2540be27c860f0f6140b61518340a05717c432b50298ad60a1a813c45508a62baa812c29d0665408e0aa8134a043091c114501f85460b5a7f6c34d1fd909ee13d856ca03b0544097501b841a1452745c17b1d1540661ff8e9ca02f16241ac866ea02b11442325013854617a2808c4d30cdd3bb612c8eeca01f080c141500d88a6194a7a5c3ff1e95402e30a8ffca0130f2c2185007871a0e9a802c61b0b3a1a0274ec58b01661072259ce9d096614f42a190018caa3c4433946538bde194c74e84b30fa64002801ce8f096640062a186729ffb148c29385510f3a3ff477f4fff9e2219523e5c75d0f953ff60f785129ff70a6c7b44fd787120f327b4c6551ed20cca266c4cd1fad3fe62ce861b07de148a7fbc76f09653fd62fe83289fe716042ff86669fe31efc21a43a58b060e947584fdb8b023f6a7f7c09701813e1e2fc8f869fdb09641a24feb86960d127f4c24d065111fe23f87610ee13f9e11a86b49fcb))) (q (q (ReplayFast.packedGroup 6 0x1ac48efcf8b22e5477631586311de1476e20691bea3b31afc05351d78de6076a8eacf630ed212828e9c74900c9474639f83baa39f103405351cd9ec6472e37b81daa39318b431390fc8517022c06c8f9b23210a061408559051509a6134856ca15b10e41dc449f893e42b43b2514ba296076a8e3c2ff041d471604480a4a3870e241f683a6a3830fc4257519181b246428dfc08b014d46a630e918c8e9f1d443a787311f1646a48dec3db076946ee09e8f9f024146e6066840f236f10a485151b5837641628d9c089019a02e28d8d0fd02613d463478f50a35f0fbc1e651ad88f60ed2178c0f9039a04c2174c2f105d217a28d5c61f0d0946a600680a6a193012486451a783e20aca8d2c3db084a111a85acf8b2169468e20a83a6a343185c30a83d0857f0afc10742cf82360b0416785e8a33f0e2474683cd233b167c29250af828642ba8cdc4290171466621380b88d6f00cc35b51978066051c1f386b6a32b072c7f751938112464620780a6a31f055482c518d8b421a22860c3691dfd3ec61aa90c08d8b0e341d6442f8af23ec2216c42d085e15b2054c0a90d8a41ea8c4c0f3056e043a8bfc02b004e0eac040811aa2f700ac1075179806a050402283eb20cd45b609e80f51f3e047a76fc1011de93b1603e8ec499ff08bc0f581fe8dab04ec36a40018e863d8c00083b4988f076c77b811098030ddc60f4bef88ee2e72570cedf044923d6600837b1825212604b8f2486df15948c64223863e340a100d1890b1217441ac86690d161a5434b856500ce19bc2f284ff0a06134c1d6884904020a248b782490446065416681171fda0dbc6198fa10dbb0134027909e86df09242b1856506de22fc36e8f2486df07642b1856506de1b74792804d0096073a36ecc3301410dbe1b788f5183d088e0ec85e50a0217440d882d720ae18cc1938ec90dba088c5f78f2502ee05b45704bef82e605ac570c36f15c22e4647a8b9097b3299c1ae8a9a9723246c1ae890891eb0d7c47a4ae1a2fa2dd46238b4d1882310c5f78b9107ca118c67f48f586c223d238dc35f06c228c236ec04d02023c940b6812e840313fc28183ad1092159403385e30bca17440cc80ad035609bc16d8ae1040220e4792810b16e6050c0268f2501de043c36d87011f7a2fb483d8bd88403179427f8503075a159403385e30a0214140278edf044e3c9416f80ef02160bcc5b98143021e1b6c36e87010e362f6410082390631080660d8bd504760802570c26f0aca019c2f185e50a0214147c1824d15c2013c11382f322fd3e0e8b68c1295c309bc7c148498aca019c2eb855b0ac6178c2f284ff0a0a17441438283033202b40d5917b22f2340c10788490c76020c03f8f25095e042c243843115c22fb28bcc5e50ba20b5c1869178a31316242e883590cde15948c481a5050e4624075858906b2174433786690d2a463c2b281a50512082414a518f8aca06948c6c28922de0a1a8c5cb6d028e2f228c4c3591781461e39f83b6a30b103c06c80aaa30704ec078811e8617175c2f281c503820c2a8c0c50917b145fe0858f24a2d70fa41f08c529f7b45ac7de8be29f07458c61b8bd916e6308c5f6916b07d2050c284804703d603747c1517d8296050c5bd517b8aca019c2f185e509fe140428285d1009e3b7c1138ef91e4a0b5c179810aa2f3458c2808505186e30046098ba716e6308c11f80db0496340c0a180f307ca0ad408786db1ec6011c0228bed171e45de1798226a2eb038404880c08447088c45f517381aa45c604580a4a2df13fc282909aa2db2dcc15b8bd8a2d708ec11a8bd2a2d307ac7c04c278a36309a8b3c6b50d621b0485ac6d72169459620a83aca2c700cc01b8b769867039414a4ae18a0230dc6008c33184e16a45705161859a340a8afc0910189301e2d4828e97cf2f9c603823117f52f9e11f823517cd4576373812095c3109428d8ae0a2b703cc7ce4c058b5230128acc1211f4612728abc0d50116029435fc6bf03b5340e27f85051a05455609e8120a2a701240228b94a293153425b5147978a118c5e4513d89fe140c1d550e98efe1aca818c52b18ed3e565f18b81056e306a68cc4ff0a022bd457c852b15ed343e3e98ea506652f565ea8509182d060e5e58c1906f630120bfc18302fe3c92111c5d70ab6158c2f18501009a012c02888b9093210ec450822310f9340e125820e99ff08d48744cf78ce23e5c7ca4cf398ba319423b8b9a99b30914112422389ba088a5b5c359151317fc337417582f205d4016483b8b423a1a290c6032061041e04f8107030d147e26c8a8880ab011402a8ce08a0f3be417fc5851d61044e0aa84870265015617f85fd008e33dc02a82f319fe0bfc0248d0d1e02336474885fb1a123be42908d1880ab0bfc0248d0d00aa3a44684405596d633640248d0d0a3e121c687846f008e33dc23180551076141c77c8cf30a12346202ac46308de00140298055056a044c36f876b09392dae17f85fd1e0122561c483aa907700240298055093a0e8439c87688a3f0bfc0238cf71a3220ec68788950102020c099802701f2147c11348959076343c68c8895229204ca44ac2ff0092343401480f907a2147e66c80491a1a011c67b851f0b9a17f474885fb227a342467984630a12225241dc0491a1a011c67b8d1905fe055409980f90bfa3a4431885fb19b2) (ReplayFast.packedGroup 6 0x496c2f7856f0caa1f043b68691069a1d341878a41099e424c0598a47197e4764942474d8bde15bc32a87c10eda1d32883ceef0d220a344d78f57137d1d363a6845302c212dc1f99091137d3bbe92d85ef0ade19543e3875908a64ab43e686ad0f821db4348926d220e0df41c084450292076c37886f50dd63bbc22186b50626266a883c5ef0ade19543e48c570b52142c4d7828d0f821db4936816125960d343e387130bde266c502909904b2161488352cb935e1d3674d923f13091a7e06984470d3e1d32964d23f04bd286e8488a1a8a270e6c28952c78baa176c31d52c589ae1e52961c6110cb54b0618782ba8a53013c0288528a57f15ac14252bd8286455a95dc171122d4a162299284a573036c14752a1869a4aca708d2a11c214ade7468430945707bc1124a29945210f45154e8b86963a2a95ac4c702f63bca959c4c7256305ec93952af81723e467c881daa3b3022c06a91d8a0df41bc08f514b81e6050c8a54ef79dee076a956c033006e11aa955c297068d4a4627c9290a553101425f4fc1805200ac7e052a7888647323c1c5f30ae21e0c285451388d6418408680a30361081e0b8845f040e12fc2ab8512a54b17cc27b83f70ae2315c951c54f0b4e142a822c5fd20894a861bb8daaa04b0d74812529f8ef213823d6c4650eba1eb294ec17109794a6e22b85e8a53304b40e842ad855a00b294bc3ab0831134e2c384d29b7b0dec6de529581ba46ea7e4cfc908d544c60b89130a527094478452918c1a1ec2947c4cf0166434a946c59d0c361492945c0fb02354a261f883a6a50f051c8ea528587f212da941c5570ad60a22940c03d00720a0293fc3fb083949f60148186a08304240c346038c0641021fac3f5082149ee0c88288a4f3080c1445277820247d293ac2a9067d3bb626780b30371097e1a48eec84bb097412f8344a4e712f425f85e70ad60d12938c3470ac215ac34485d9098549a62f9839b24d249b6229926ca4df185c2494fcf98ae1d2c7e7526d87ee12da3c1c7830b5549ae35c8784a4d34454287526787e20eaa932c6150a49498e1c583a6a4c301943aa8446a4bf07e492ec5fb20161456289851507da0e242c183a6a1d30fa4874525b8d221a5c508525982b2046a92bc247044949562af84c29fe315842b2856b1fe1494e0aa8130a4a3114c25b439387261182927c419083a00fc795524d8c8a114c3d7524b86c240d27fbcfc508aa13647fb87d2a49315fc2da47a78b9a1e9a807c257201d2a1e0a98130945b28b41af835d149d28b654383611459491e07c8130a48b02cc0f081b6a487182c7478ec31e2e15147844f2f8d061f047618e8f0bda15cc7b483350b8a151478b450d8ae617b428642a78bce0a9c79784c288bf131c9208175097a12fc22f840b0059490622e84090975107e1ff80b3083d48fe1b9836d247b05bc91dc2a31fd948e62bf923784b20a0a91ac6550f823b0c1af860b1e1215147ff52218f821514910523388ae1eca745c4c71d153d2e22b8f4aa2730aa41a2509b8b1644e484d8286a46305c42614fff9ffe3c5a917c2a91fd91e7e321879e813f159c04f52258ade48923a7c0d90e9d127e0a3849e815308bc05442cf82ae0b3a000c0490001311e0a18c46a203140488050a589fe42927d9c64f1f653ee60288fb8a2770d4c89d521387d6484a907c3dd241d46de06a91b6a02b17bc80a51bb81ea46ea88cc13d03b5147e28f8a8e8a97152c88c45c18a82170275dc4531d751ef62a987bca44f167491350358b1e40d290dc3dd243546260a29188a333034c8cc522d81ae029a8cdc0d32335467e1f6919ea327034c8c9522b827a455a851c0cd2145440e11c9102a43b055490e44d386ae134a15fc24b057d0bc60a782f0a3470fc48d1507b845e41ea5b5c58116d50dbe2a9836ea1cb055c87250c5863e4312838c62320e1339e06f8ce68f5704ec3d544cd8d2e133202ac04300a922561f68894a2bf03848af483b86d220ea914c3f122791c3e30d870ea037180c80d4fd787da3f5a7e6c1ef1f993bee1f68efaa44f186c291479f89f21e7c79e409f8212027c0c35205854e48127b8cf2b1ee205cc1a252259ffe40d2911c3590cd9480e309920283bb077c0ee8084a4433b0c198513b8c0608343cd913b04b6095c01682a7022e0b6a825c3ff099212fa1aac3552095427629c853f2139487e31185289eeb09347ba521d891204ca8f6c3a723da0eaa90dc471084a0ed2293c6210a4d486602281410d6907f60f581fc8137039404cc0c50132026a90bc6150a4548562528490a42709040a686b4a42315fc2d9520f88e21282906c0e51fdd482e7c591eea413185c24c409d813e02742b65207881a470a902c2a50059480e3478f5ea027193c8095201854a0a9c7a044d389a642fa76dcfed1db647fe0bb81731e491efe07287be899b17e426651fd819e1b3405d46af89f216343574a898b022a228fdc7c918ae143a7eac0e31fa947e612d80a0a3ef165c2d951a587c20e1c21291aca17304ec85c474fa34a10943a751f582a60bbc09751f3874e470c1c5843084fb1b7c3b584a284d309f413451f19f1646fa874d0e90a6542ee1e6919d07a1042608490baa3df022406680a6a3db160c28951eb870e46f28f4c4252379479e01b83e11ec547961f78084a33302348cc51e38062037409e804523c3)) (q (ReplayFast.packedGroup 6 0x3ec250eca27087a2872922c1851de5475630e85e8a2370b0c2f4510f8976066c26150b182f6132c939506f8c3a1a22825c14f248d1e7e2c9879ea0873f944924f299e523a227e4c5751f92410a1f9c3f31fd9409626d8794a037166c2d945498c861522806d09d24693f961a88f468b8f191c75285c69fbb13648064fb38b1e15bc7ff45cba21e1f022e0cec11d9d15262a485cb0f621c9c3ea911a8a9315242e04f65a49a1f4a723ce47134d3d360ea81d1012e0312784c595138d3bbe72b8e5108c6354276dc493092211641e74e87851207bc5704e4b9ba239041bd8e289c93457c0e74e4786be28026ddc3ff09923ada65ec61d0d092c1e03e8f4c948f187c1b48684944b0d9c0c292708b8f171c3d74a1b8c3a3d12428c451065921360b8904a906315f493f482d86a60a8c12c8edb0f36080c7b847c387362a523d1c3691d0d1de6078813b20dd1d367ee81208d4705740f3431d8542046418e82d68b4f0fc41d744df807e00f428b41638d32058a25bc39b160d11ce0ab811a87e705bc1b9433783b6011c7b2433581b2459a196c64106ba0a743e1416582ca0c5e2b185e885770a742f792c2854f0fac8ea416382c61a4450742a58c2e17f41518fb31fd5059615282a682c71d3492d86910ade17bc32a87c902c64b440b884c7097e1f1c0b282bb06b6157c0f092d71de64b6c4c2883313da0a6c22f92df1416088493242bb82e2131c0f092a9040f074c0e88f0122be06ca0b2c17105760ad42638171097e0fcc2d38171098e12f42e981e125ae20cc1038a0482c705940b18691062e0fe477743178d2227da0b2c74d062e496c2f7856f0caa1f043b6869102ca0cb492889f682cb4b440b2831706b6078492d86910e9a17bc2b786550f821db4761816308e60cd40b09299137e27dc4f692c5148d0cd619b85c9053612da18bc16324b617bc2b7874d0caa1f047618691062e15341f983310536286c92d856f0e9a17bc32a92d102c60c5c3e08ec30a9a0cd40b0869105750c5e0b192d124b617bc2b7874d0caa1f1c3898691062e094426f86a302c20cbc0f085ef130a26fc267858b0166424c84881b30ace157c2b1810d1e020af40e781f901360a12351c5ef0caa1f04761876d1ed23f942e484b7896e289226fc5ef0ade19543e0876d08e727dc22984b702c20aea18bc56f0caa1f047618331066a0a6c0b08985057726fc12ac4cf06a649120b2c74d0d22137c0b1925b0bde15bc3a686550f823b0c34881650a9a0fcc7849091148105963a6925b0bde15bc32a87c11d86058c348816504aa4b74197925b0bde1a443a6856f0caa1f1c38992d103c21f0476192dd02c226144df899b061e133c05982bb021a06ca12ac74d24b61a442f7856f0caa1f043b6832b06da27dc65e925082cb3c244cd41638d2221443a6925b0d224b440b2877902c60d6c0f085ef0ade19543e087c904aa1db4196926d13ed095630c840d1d861db42b786410d5e21344c2829b066e058494c89f7140a282c4f685fb0b0a4b1475889d12386094e2cf852282c717bc2b786550f823b0c0b1854d07ee0cc414d8a2482c717bc2b786550f9a1ab43e08ec30f921d2c62b8dbb04a6095418b898505363f942f7856f0caa1f043b687c70eb21f243a589f7105a20c4502858508a63a240b1843d0bf6196c35184e108e64b3c23243178a160e6c3d184111fca16a41be8381062e455a6ddcec306620a6c4c2477982ca496c3a686910ef221461fb89f68ef30c7c2f7856f0caa1de43e4484d98ae15bc2f7864109ee4a8a3bcc2b50ef2169e27b85a68ef30a841a98fe31409169e3a58c570ade17bc320850b0f46169c2a741658e9a1a440b284df86ba266a0b2c6910e9a496c2f7856f0caa1f047618dbb0eda1de43e387590f921d2c32085c709be391c426885114be284c2298e8902ca058c14d87b10662094c21e8e4914d217ec35184e108e611941cb82fe8d471dec3be86a30d860e6420884450149392622985ef0ade19543e686ad0f8e1d643e4874b07364b2c20884651c8a0e02723c29d0bde15bc32a87cd0d5a1f1c38987c90c8226144fb830f2132114c1be81f9205e4b2c505925d1409137e3a6925b0d224b440f08353247e137a3d1c2552086142c1cd852f0f46104437f8445216139160a591569b7715341fb8f0914bd1de6812926d14bd137e20685ef0ade19543e0876d0f9219047248dbb09c6392c723814b088a10f40ed86f10dea1de43b384e109be483c228847324da391432d832f23860a74952901b14d14b7e2f7864108a24a422e3c5490b8e0cc296ed0251fca284a96dc4c724b617bc2b7874d0caa1f04761869113360a7481281611de627b4961c45125854b4634888e89a9b42641be81f9051a0a1265ec2b506a6392427184e71c8e36ec06e814b2296455c6a681ab1979423e2528617211d1d363a68691135d1d36968874ca5b318642fe831f0c7538467088e02a5af00e401d81b2a5a31a4496852d587d24732969c4ad094a04ca968c35b1ee623a27f5c2a31fd54b361f486b48e9b1a444d7874d25994b3e1cb8eb0a59b1a4495089f68e9b1a443a689aea597315c2f785a90a15441e1f484468e9b1d3492d85ef0ade19543e0876d0d220aa47f6816124da4a14777c9bf148f424c4e8474d8d2226bc8838eef24b617bc2b786550f9a1ab41be83810292) (ReplayFast.packedGroup 6 0x1c6618c871920f52f060b18af495db05d42604ac78b52302a25dc5d70ab6158c2f185e50bba14042e882010c6e18ec5e0869b0956138c7dc84bb08622b1c68c8c72958f058c5768ac709ae2bba5e0c5d70ba218dc31d84a50d3523d647a8bc0980b3014636534b979e16a45dd534982c62be29a3cbe10a12313a9a2c56309fe154c281841d075947865e28b4f175603540a191e09093040442453438d3634660b18d18a657058c34d521f8b3e0f2c90f505f894a417a97dc56f1e654b0e30385c0a57738a473183791ba149560b79254a55f1614859525586ca0aa412c8346a48b0b2c1944ead855a3ab2688cd11084e39da904c3b31cf139ee02892fa9a2f39ec2138d169fbf014402684572411233630e84571105232e037806b095d1fde1f78113090e00a41e64685848e3bfa12ec7f704ba1a1495a895e9107013402884989103220c440802c8d0b09744af825d0d0a1fdc0bd8971144a254426e893484bb1fdc3428fdf119a0614465825c9fbf1fdc0c28fdf248a4aa44f484dd13993f7e26389fc8ff33f7c05c47f7952e131c3428a9f0fee29f426e891725ca2a2a3fbd2bb25511a1634287f90fed14562fd85148ff30d9c4d547f7922e1fe43fb817b04bb0d3412e4f5982f6289626392a88d0b1a145128f5912bd289648b86858d0a184c9954685944a19c42ec8685150a058c54b4a25830a28942ed85e724a9479604492aea0f310a4851506f86f23932819c0f9206540ee02891e48f5b17cc3d64e559d2a157c8374d4f9c9e353c2318e549e0f16241a7825920f219ba181c30303920c1a205cf0720763a5420592c285b7068416d43178c9a0c5c26141658bfa193422b861d02ca3a52970c4510c121522943c5d90d0148d6110921e8877101c05f843a9e6f03649434ea789ee15cc79b86828f133ce43c490648eef17b491a471f8e3e1ddc2df8ea68eef3c5c2dd871e8e4f0d8c81a46778d561f643bb87270ced4a6e2fe8fcd1dfe091c16a4093812600b2910c64d253514763c7851c857b043415e461b86be427497092210ca914962fe803d00760b6228ac61b0b3a489c28a8524a683011c8b4533f8b323d8292ad2550d113c4e2c58f12a67b172425c533b82de251a99cc417035e106a838d0710a154cde70e85091bc14cd612282949fab06f47ea4f07a4663c1c1f787b6a6670d7c7ff501587363ce43e59014a113278426e89c4a0e31e2479c49399276136449c50038b3610c2760c76d200519ce76086729e230584816479786c21e5a33bc35f0a8918867888678825718841e5900920e204ac7a045458cf219dc2a29088a663114c1cd846a9ea7136c7a947198e021c62797c35f1e5d3f763048fdca65f163c33c512b88a644aa289c4530a254cb61e38522a6574cac34445b18c1616c2995c17124a920b62c5882ca653058478253278ade1972782d26d1e0a3ce2416d28f10594c9602480470a394c8e1af8f171e224132339c59509b619ca990c3670d094c662cc9318a63f3a2488a9064a63b1684218531b88623eee1f783d09edf185c31d45c38aee170c2dd8fbb1edd4c662bc85aea083027482041878202025c0c353178b1e3fda98ac6130d163a5a989c6090f414c4634c8f0e8f5f0a642fb87aea61f0784986c699260d4c2e0ae808507de10ca88fc60b223d4c2625284eaa60f129427953058c261a228b4c22f22d1453e04480b68f7f03943df914f018d4c0e09a812f0c2e43f27c6c1db1f1a460a980c3f1007e012c0728f74a5ff38946a084631c3938de1bc8e36a0bb126c27946a5a0ba175419f43f38d4a1bbc0b3433f87e60cfa97ec45509ae3b3a94ec4d70b71153e1fb854e8df708bc37d5117898e4a7281dc64d207541962f990648a3b181c28e450b8be6142a15fc1f1057d1ed6265835102f60d142ea91170f694bee0258432a1db011c87652f98b12488a97bc36b0d0914567e685148c030d5c2688600a5eb01240228480a5e7114c2288b009d6f3d742af8581898e3ada26fc58109bd445e2ab866e8d271a4c88b52ed821a06d2836c13b20d949ce0b881cea0db03c483646218c424bb2336c4d10cd90ea61c483a8a2b30784939503d817a03b233dc59b207919ae0a091588c03180433545c18cf6136c2e052f186a6260a977c3eb0d691bee0f586fb03fd4bb61e58498a5d73cf4503500d881e476233dc59509b619ea2d8c29d06c64032138c5570abe16c2130c26104e215b2974c6210b2e0f0c29152e79e02073a3d6c4f707361eb2972c4c724b90a7e27e829f0d71053e0a78132a4e7131c0b89272a5c342747ff508b88a614ea81dc50120752c86590839b1575150600d92e08a77422c29d85411ffd4b8e2b78654a5c301ac08d50118b0e40427fec3c507293ac675891c31ff940ee22b903a95fb114c2288afca5bf05c4954522582a604ca8a4c58f24490ce68a48338a1630d44858508b8c821ebc3d887d30f8e422a96ecec11f894b6e2c78fc484a7188c12952d785360af285fc357217d4b3e837855f1d6d4b2e2b082869eff13247bf52c38bce0ab420484c2a5471f1c3ac8468a117422c32a5273836e4aa4938d15f03a505e60bc840b098514762c9851c929713644a5441f8992107a50eca1d142d0ab615582aca4bb05c4779525b819e076a390c35f0e41493675b855f1eb9491e2b584090816019c0164a278996)))) (q (q (q (ReplayFast.packedGroup 6 0x156c629884f117a050c0a38bc5189a070c31981351eba0dca527ca4f159a300a579c361132d2b361bc8bc514e3308c0d38c4e94db16a46294a698382079a527cc55049a054c5208bf1008e00cc4298c53065218cc11a8c4d028e1ac42f285d101ba03645e28b4f04de3b32520cbf10e0e0b7c6298235042607ac1118bda942708d4629498788de1404281847508f631347dd8c4a91870bcc16f9183172522f602382350d61214e629884f87ae2f8c1ef935918950b5e2f285d104da0b5c8b747d18286043a2fac16d1e4914361b08986897715942a9935c83033004609406780ce0d6c79088e880cf019c61d8067097631241a6836c80cf019c25d8181109e214c8ff84bb06da307a033c4bb0302140453684ff14d214342958a6f0ab6154c033826d0b65019e25d81810fa2284c2808a6d09fe29a4286852b14de1a5453884bb0302140453684ff14d214ac53785d700ce174431d849b0d061f1c3ac87c918ae156c2b185530b660a347db9229267229042fa8a4e8fa3060428685d700ce174431d922900ce17942e882d9097613fc53481ad268d143625d81810a1a0804538450d8976060427f8a69186e1a0c3e48c570a1a07e445e84bb09fe29a403385e50ba23e543e88a12917b06b463648418a0214141228226842300ec2828503012e03ec016418184220d340c0421189760604033836d182a0c3c1a989848303307c0c082108a4b06ac7d0421189760db20c0c0671826084425d8181061e21048ff41818bca15941a28c13042214042e8852505aa0b5c0c08ec911790846026804f042122f68198211971e0b8c5f640678422019c19ac5d70ba248a431a406780ce08442eb85e309fe48a444a86991a32319c62f8335091e31cc238842515990cd62ad85630861019e033821109760cd40408083065213fc28184d30759019e0338b308f732ccc5e34335a27a0842033c21124523dac10884ff112a019a16dc3e907ce319a033c0670a022caa033c69b097609f484188c305b60f7402485a5097609f40338fbd0422156c2b185e509fe154c28185d10b66093489e808106520eb4206841d066a3b3459943358296037445e8f7a85b72bcc26a855b0aa61a6c10885b3049a12ec13e85a5227a02041948af307ba01240338fbd072e179427f85d1081a0cd459981a705b50cd63dc80dd117a0cd25fec4ff0a0613241d64b339772146c5e74af3842213fc2818af315eb10341d64af389922b02461c69b0b4a084427f8503075a316c26482110a0613fc1d68c5b082a2d4406c840d00ce2f7401a84bb04fa2fcc0238c5f07d63ef41cb8af3066b17bc5938b17089a1a0c22987510f8e1ad43ac814708d50a0e1418c7680cf08449148f6b0422019c27f85630a0642441d640678402340c0fc8211072e1a6c1938067142215cc2f691fb0d05019e27f824b1a060b2410884bb04fa14044618b3300ce0fb46138c3684230cd4108889b8592340a108c89b09fe084457a8163164d2f8e1f283eb18992bee0ab924484fb14042829142842309f444d86991136178c19a82112686158c57b910f09aa4d1a57bc5630aa64ce2556c3cf18950cd619a9161066a2bec10884ff26c606ac9a38b26866b2bdc108833526c213fc57a918118450cd657b8211097614047648d03056a2ff4137916b13be158c2a9841b18c20cd45568b76866b458c5568bf1189a011c11a814706692ab65f1839b155931865a78b5308c62ce25fec55b0aa616cc13e4be389fe4d8457a4aada6c22ab257dc27d0d32226a57bc63311374d4c13e428397fa146c630421198ee18cc62984bb18ce0a0c1088081186e49149b342838aca154c125824d0506319c62985650aa60934125828526ca06a45c0421198a6319c1f1803704fa169425d85010a0a089c5fd8047269e20cc61b82110652491415a82c917022f8c0a3846322d2226c06580848423011c1f18037061a12ec27f85010272056c0ab8153179e2e045ce846315ea2bdc5278afb04220b9495c8fb680cf154c2b280670ab602141499210a6cf2e049b2c46313bd4d3e63b93438d2a09f2613cc2717d909f69a78d03056a0b349a18c53170231dc3198c6707c6051c231827d02294d0e9a782011a060b249a18c3aa69f4d949b38d19269d4d9e61b936526ce19940cd81ad0d3618cc68c8c5318ce2ecc8ad8b80a6cf4d94100869b1a3231b28a3d14716d92f9663b8c550a122f929b2c4ff18ee31545f28509140906060be81811e494d8e2b2855305114d866158c2308c62dca8ffc5650bca47fa2dac55b0aa616d2790c4bb0aca17942828503105e266c419835d135e3c841a3535f8aca154c142535d815a0a229adc5530aca0a0a9acc5010a06121c1e8535581d64d425e9cbd30a122fc266cc5010a0a33627dbcfb70d0512ee25d93530d3228028ffd1ff06894d4e2ad85530b5d427e280850519b2427a818c55b0aa616ca576c5050a062bb22c6c58d141512ee25d90310bae17449aa93530c6a4d5e0b189dea6a718cc9a98c76a6ab0c842eb85e50bba13fc28085d116662bd40b18c771ed612ac2528fb918c2146c3ba8bfca0634d3c818407780ee01bc2eb85e30bca17742e881a1031e3ed2818ca0f09fe1404593903116554d4e1118be50a1248a462a53518386079a9a7c2010d354d362eb85e30bca17742e881c3037e3ed2605c16315f5) (ReplayFast.packedGroup 6 0x3ef45ee822708ee0bcc5c348bd968245845a348498bae13fc28085d115d22b9c572852b0c6a1a6457541fb809a07ea260c14b027a2e5a24ac049008e2fca19ac021024e0302091cb4f18b50286598800681032ecc5ce929518ce2fbc62f4077800e212403b8081014206749a240a1807e156c2b184ff112a4d14527843101850206424833509ce001c9148077031e06940d084c1227a020404183ed05b6038c025803f0bae156c2f185650a0a140c05081e7005a07140e08de922a612543448a410eea019c5368bf9159a31945cd8c73188a2dfc11a82e5006203640a3812280ef212403b8b67034e2d8a424c33500ee001c5af8bcf117a2edc11d80350a0214141f4884924522f2457d8bbb16ee037c59586ff24322e145c9824722ed2e4e5dc907b171f0ad47804b2b80762e7c3608bcb09fe140c8b283ad167e1034045922c95f7140c57d80d9167e13fc8b28bca95f722f45db8cd9177203944249229179200ec5e783e9047600d4025803f0aca1794282850316562cfc048802d01de03e45c2814121da0b9416f82e317862ef41268afb052a0d14347836c96572ee40238b9f179e0fa45db823b006a13fc281808b16561ac47c591cf07592cae5cf808b177248a45e48141170a2cac2068f01056a02a2424cbcf07d22db45c78b3f01b22e4c4248145028e2ef49808bc8909322f45db8cd91772011c5e7823b006a00fc27f85030d623e2c4248b9f15ea46fa424ccd91772039402585050a06025c424802d170a03bc87682e5232a2f0a5c9cb8f117a4d7a5c7c04b0a06141401f8091005a03842f185e522be03045c780b502152e3e2ad85630a0204a495b4b778bae174424d863a917b2ddc5e784ff0a06092c6819161056a2db49148bc9028e2cc48b2803307d22cfc06c90b5117a1dd45dc4b318ac62cc2527c5050a06012c0488a4e866b0cd40034a4f805a17d62f185e5038206f408540a18096178c2f281e70142070408544c197fa130203bc0070a0201dc2118efb149d028605a81e680ef001c27f80a100ee22545e340b582d617d203bc00700ee02cc5954077955a2cac2b1855b016a10d403b4b77a4522d962eb85d10c751b4638586d088930bcc13e40a1800e0f6c0508bcb01a613fc281913d075a103420a8b3f0112029c363875508921694583934a814302840034b4f98c611dc5cc4b3388a211aa050c5630762156c05a843509fe140c59983ad00ef02d49a2818f0aca069c2b180a117fa00fc2828503099e44f4037807d010201dc016840d0bae156c2b28f551eda4d44094868921462b340334b338ac60694598ce9d165713fc28183ac958f2b1c63b4acd99ee2d5a556c4ff112929c66358c5b08f62e62536c0670bae178c2808efb093233da527c429084e3172520ccf3148211c423a8b949483316423d8b96942705448da4987809a040404948c387de4d62429c1210dd2003e3b584a0800f313c007800716ee06845e28853029631342718c5490a7001c5bb81a1178a06ac5a7819522ae2eaa427c0d523751c062eb85e3051f013402884948423012c81b41fb81f23c92007c00f189d00ee0258210801f31440fd8bc501ba003c5d5803b1726261c8dd403b801e17942e885d70bc60c5c0038b770076158c2a9804d01f23c9414780910836149610084d4851f001c5bb80f900760134007852483f7001c0d08b76825f3e2c8b8400f800e06545bb4007800e04bc60b810d047a08e460182d717b5001e0978c17028a001c5c980f103f62d3c147810f1426003a147c12f182e0adc5ed8279184507ee0038b9301e201140978c17028a043401980d9001e043c15b8bdb05ae0a3c601400f808a04bc60b814500661b6c8b58f62800f04bc60b81450066214c00386db0e02213c5b280430d621bf44618bdb056e043c00781fa8127141428180390125230e3808853109e2d94097810d05ae300c0218c17028a00cc6038c52909f1c0400386db10a601340978c17028a00cc27f88c3180629045ed803d10922eac079810f056a3be46118bf118a609e445e8b4f1f16213a520c0070db61c04429812f182e051401982b7021e00140078f80918704bc60b810d05ae2f6c8c48bab038e4832380c0cb01a6036406e8b65169e2f14052c09121e9001e509803310a604bc60b81451ec6001c00187010d8604346279103014a2f6c5a782d7034a06bc47a484f81ae45c2097c033109e2fc40238a131482300c118812f178a050c147ca6d22d60a3a097c12f14263e2c52788c3169d293e8b88bab031e313a520ca4116ca293c5a78089025e284c86c47d181e61f42520ca41149f09cc6114a418066213c5f88a1314822f6c117916b008e29c461191e10336313a520c04b025e3e2c01e8d0304de0ad45a790b522e204ec5d588491725284e06c80dd169e2f14461c1a31845213e1238774825f1b8c09788c304f904be086803317e2011c520812f172604ec509916b0d6203645a785e501be03746018bc5049a09bc0d1815b1da504d623787aa825f29043658153149e310409a8c03109e2b345a78aad16ca07340608021025d2b3609a8c03049a054c520810d0bca09bc1398ed2955b1b2c066914e909f1404281807d01ca03a45b28b4f2366108c2138aac826b293c62081350196035c06d80d1169e2f145b280910386030209acbf1149e31040a98a410066)) (q (ReplayFast.packedGroup 6 0x422a2acc5591fe12d1689e8ed89683155c9234b3d8c8a4a9259dc3612485027e2b1809e96733e448cd4b3781e2043a050c0dd0141224e2078892801b04ec078847b001a4572598cdbf06ee38c230dc6090c352cae2fc8f1c8cdf17e43374a8986a22a2257dce89222a142a317c1eb08990b662fe82d88c5318bc31490fc8f3b11ec8dd475587be20523a1c3f1112a470c1c491a1090e3a442c1879d21750ed60188754801b1b3c3a180b9001a0ed257ac03101b21aca575c15907e212bc318862b23ba0b3c872845923d92ba630c863a92030c048248304912703548df482f87c20fa4735482b806600c463f4827904e37141ba8db8904f0dec71b40d781a2035c63e4825802e176c2f388831ffa00b2410c96312020d8c489481d82a63fd4981481b839249da40ac03520cd16f60a0812088db10f453d446788da16f423348138d3216da405c0171eea18da403c5792165200e0a3847509423e8c3d547ff802e01347d3407581a6109c05d4073890e044c01483d080e30b848c1403f8aa21584144403d8f92196201cc6912641005e039880700e201d400b8295007200f401f858b0ffe0a12039c0731016005c21e88268fff15ac20d40738ffe01ca400c19b1c511ffe328881c8fcf184c7a24695856e366a328c6130d223a5a00bc01700e701cc41740178ca21a3c00b465180e201d41ac928106620a52108c2111a0e1094682457b89a21a5c97c45178b12199a25dc5f90d2e3f6220fcf8f03b50cc62bd85f90d2a19a2039c331104e01cc41584bb104200fc20f88130d2a39441cd8f99100d107e039835910550cc603880750b4a0a54039882b06b24a02039c6510b4a1f9c40a841f00e6200c32890c70f823b0c14d87e70b1616940388039007a01d47e3833104a21ffa20fc8250fce145c01f88131006200414e860b06c6422c20f881a904b1f9c32885a51029145e2f585ef0bda145c449481580e200e401e80750b1609643ffc29505091f9e3ff87e70ca2201c4098f390f823a3c92588008fff201c40988031e721f047478ae90ffe3f1c14d8651102617bc2b78f3f25c2209440a843d1d42202a574c65110061c9c7df88008b2f165c90b40178afe005a573c5ef09b644aa328c8270ca215fc00b869910391f9e92a87e6917b0a6445e4acd8856428a28bc03d007e160c28b4aad8b1e16aa536c3612291294e2c7856f200116e626c85b8949f0fdc7fb494d99a2103c73a48bd89ee3e4a428c56f0cb11a0627186809093066c75147758bde2142335c089019a436c8a74625853617dc2bb8f688bff18942fe82a1244117d62b78f3e89bf0d7c79e44bb8bfe137a24fc69720bd0ea61f683a8889b440c1a3d0a723110c2e0d9827f0369084621484271cd100ee01d80dd042206740d58bca842300ec108818b01ba0c2c1a34211807603742f185e5021608441a385e30bca042c01d80d3042206945b3434781a62d7a185c03b0072032c2f185e50096084408580b51fdd084601c85050a0608420fdc007072e14245e98bd505c62e1a01dc0d901ba2cfc0fd80d3166e07840fd80dd167e017401d84e916b500ee00383970ac6154c20d8b571676175c2f18b53092611d45ac830b167a00ec6308848861711d400384ff01ea19ac4a6839b124107ee22681fb16a22cec06e8b3f0bae156c2b185e30a02140c185849309760fbc1e7843700a2037459f85d70ab615942f285050a0607140de85f5017e2d341a38689005a3f1c033430b96ae175c2ad85630bca177428085030ba20f547dc843701060fbc0e2877516a62d345a1830b08ea0b94529444d81ba2cfc2268b5703f62d4459d80dd167e017406585d70bc6127c3518492893f2ce40788007072e175c2f285dd0a0217447dc83ef18c22d4c23a849e83f72cec25d8b5708f62ce40788007070e10940fd44bb81ba2cfc226c1a116a90b6e85687aa80b7017402d877f0a6507ee02c805d03f509f60e680c083f704843738743076902861ed8f6280ef0f7c7b14007800e48a400380a109fe140c8b2807681032f9c1378fbc80ef07ec13e823501022d9403b82db03f608b43ba42db80be016c5b78b431f7a340c15a90b523ad0b26072919484fb02045c08b6503f609f468182c9186d09f602f805b00ee3ef413e82df05e63e345ce408183f62d9400380a100ee13fc8b088951f7a065413e82f305b602048b08fbd04fa0bcc02d822d0476293c5c391bb17410b6e633823b17bd07ee5b2800701420b6c03b803f09fe140c22688bd22ca45845a98195175e478c5cb81fb035a12ea45ec44d14da316403b80dd18ce45f45bd803321922ba23aad1f10d61113600384ff0a062bd403b80dd0142001c16d8b65159a29b4573844900ee052c1868afb155a22f457586b100ca3e2c3aa91bf089a2de40ca8bac889b2cac89e819500fa020c22685a50b520a545d14b2b884a2dfa575c44900ee052c18688bd00ca1d545754aad955a001a57dc2db16ca29b42248077029600cc35a8ae98dea2ba2575cb51089a109c2d285a9166e2d1407290d495d3076c03b4ae7889201dc0a5830d000e13fc28183ad082a037493088bd806600d401888bd1671112624a844922a52b3600384ff112a01dc06e814b05b6317c0248acd16b22b9601891cc959b001c0508aad89fe140c8b246b781e61ada536caad000d293e280850522c2) (ReplayFast.packedGroup 6 0x159c20e48678b4a219c4dc4c6180a20fb4042467d8c96441433e90fc98bb03b404247398086337a08ac1431dee045203bc04900ed1ade0808132873b16142884009828642bc35b86db00121ce41ce4c5b808a00cc35381358dc204d42574c598b4a1a6a62ac15d23811576325855d0aaa19242d9869a98a726941b1899085170f841454c518aa6158c20d42fd85fa4872627c42723321b4c8f54c4d825e1b2a625c64b06e10b1e2fe82c70bd1312602480471b4508c66248c4b047e08c46fb4c4b989237b411a8e06989308cc120823d1be531161779224988305545ef4c2784824b323e5ce050b52390a38ccc9d18fe32346508c9b02760b8c11982b70e3100460e2907280173e74231800b00221f2a611c3db001b10940064c03999a103c73945178d1617e428b868b0bf2069c8294c019a2e10a42128d0c88ff115423f92fc8fcb1f9478b4bfd89fe16142b64b7987f216445bc4bf98bfa446a5f7c3db23592f6e1208033028a43225ecc4d508c20e4c0d5838d08352cce131827508592aee21391990da60eda543c03322cd28ae1ec8387084e464c1db86c78e921b1a4a5c101150d23060789154914f0574257461b853617c430d489989b23a22439c02310e5199e2a98666912f278c26c89ee911b182c303860914ad2226072808490ff21b44b1487781b2037463f4301809a013c180487380420aca438c52b157521be2f98eb524d921b64a5895690cf27f421e89c68d77114c35d446d88da29d2432cd8710c716a46cc485d8c2e18d242bcdc9194a46e46784853838e06c238dc71b17b1210e12091e2906f3e5c41b483f805200ac159483799ee2c5a418c351097520962f885b08d1b17f418f86368c031a34300417d856205f41a042479dfe091c31b482387363f44832481987522092408c3610c160a7459d909d0f82196229ac5f705364b82009c51b0a6a1e4439f8705076e004c10b4807881e322a3f5c59307e91f962c9858f140d1f8e126824b05011f860a088528fbf03648df467b868a43c42f282b10cf51f7626590168f97464420790e28f8b13fc2fd85e88f1b0a8416a475f82b2470205dc42901751d761b681d08d8b18542fd863687530ea436285a7091d191632284db141519163ae8a470c8a1a444fd475d8c8a238a38accd722ea20c2322d0050b3a1e8c301c69111c1172e1ac83308af7090c5154579a366022486d45299d5e46ca1a4c25b015a05b46f4412b8c46167c294921f044204ac5d58407201104ae311859f0a5204aa151c3492476096415186030b0a083493d454f8af216ca217c6450a9d0f563138c14807b15ec01e83d48163185c2529310807b172c058803d118215cc2f68bef0f1a1d745fc8896807b172c0588699007a0e969478f60807b00f443685730bda2fbc3c6875d17f22192058c03d0bf610bc26780b10f8a1c541d287ca8e2b00c444b85ef17f21d7c5dd80b30e2a20fc65f8c01069a21723e5c6991fc2204c3d4863c8f8b01b403587e30d323c3c31e86190a420ca2058c49b094a1f1434c880701624cfc3ef87e51fba1f823e2c0370066225c45384670eae424c3b692c510fd02c625584ad099e1a644098f610492434c0588084885f219443787dd08a61a64403842f1846082c5ce45cb902216fe2f78bf90f964b8a1fac35f1e2e1f4c75286a90cae16fc3e243d58af6208c1fa888d0fbe131c1ea88990c0e164c40c8699112e15bc3f585f1106e2f6c42b865906be172a3f5c56f0b26181c3ef85f526660d6c42b8bd30fd520662638031006633346ac81a91cb10f5641186910ca24934439924111120f5490443f58af617bc01b8033209a1f1c3ac8467255a2ccc24d844f1032131c7858f7f10523bec603886707ea21da414c03717fa393a01ec577007a300a2bdc57b105110be787842f2632181430c886310e2210c1b085c098470a4c2db4c1786c23cf260acef124b1304e186863c980f185c8914c03806200dc8304c01806a00cc96b4bfd806200dc0198cc50352354a5fcc45325590fd62bb86550f921d2c018803707e900f63a5803c97e717bc22992ad0eb61d2c5f8c031006e15dc8304bef806a00dc2f6850e879f0b8c3bc40b5845208ac041802b079d005e00b80b497db005c9a64be3802e47fa576c01715d9059600b816483bb005c0ee4bdf802e40ea5eec0171d59102e00b840a8257005c0954bdb802e3a2a416c01710592f5600b930a8cf7005c33d42ad802e0ab2152c01705492f4e00b8f2c88bf005c22f4bcf802e3dc25e2c01724012eee00b913a976f005c9024bb3802e3dd20bac01702e905fe00b817e975f005c8854bad802e3afa5d5c0171f591ef600b87bc9747005c7da4ba1802e3e825cfc0171cbd18fe00b863e973b005c6ab4b9b802e3e223d4c0170f512e5e00b8f40972b005c7954b93802e3c923ddc0170f752e1e00b8ed6805b005c0164085802e02125c0c64b23a9178600b85e105620abc12c867a96ff18849714b7b8b3a0892050c0490141200e1f3880296f319047534b77806a4d022b4c5ef225515662b485588eab01243aa4aeba4522baa3bbc5730eed2d8e2f9933096b315d49344b3782762cda039c3ef00e509f6072827c8073184c01c4b5788b23ff218ec5fd06392d4e2fe901e96a317f48094b4f8bfa443216ac5fd05a92d362e785d10ba617341674b478bde))) (q (q (ReplayFast.packedGroup 6 0x106c82090c107a60fc43d1919f04623414257806b005a0e346b282b5079e34dc686803325a9104e20980710c66189c3458cc7036206e426a8171231e05ec76290df0b4a0f349828295073a0a046e4836a882701c42d28ec521be0f341f891f310cd0f3e1188ca107a634746a48ceb150e0f3a13fc27f26390f3614a8b5e8727162c86f8ec518aa106c13fc29519b501c6038827f04e606bc602427f8d2209fa1c5c501179a2ef45e38b8517721ee423d82e314ad09fe86f8ec500e216941a982950f7908a60228738813f0fc493140718d2201c204cc037006232ba038c071032e026204ec3f1071a47b204cc09900e218b43138229013a066c20c409d9d8a1a2419e858b0c9602742d290df052a04241f884af00d6066c80c8da31d3a027c0158d9b1a360eaa133c3db07d23882114c19b21a502662d290df1d8a0a5431686270c9601c408488670b4246341c59195073a10dc8a2809881b7055435b40999b360e4c38c40718c5a01c413381a3013219fc2ce85a122be074c0d48d4322be437c3138633120208a40d181d30c6609cc118827904fe09ac0d780da8133192c04c8155239236f206dc3d31a620f3413d87f11aa502669828ec500e209ac325827f0ada068c86f868b0c66238413f826b04f209cc32583690132073c1fd8405085a135491381a91aa608a420980db06f61f2c71d8d730f3a3622209cd3d1bba3614701862f1be10c2626a8d391aa5099e0388279255e02cc2d3423783de2dea038c23700e21684210886680e315442b085a521be3b1414a82850b42167413d867f0c5a189c319864b18aa1d7c1f88ca1095e04e40aa8d6903a23f3406382311a0a01c4133840d0612104c1bc837b1969104e6e6885a861331cc0198dcd2399099e1f885a7074e401c2908e9b1ac901c66828231194220ac68e8d1719d636ac35a86a70d9a1b8405d8070846f18b43138413073a437c762864b0b4a08dc2c5841b07fe0d4c69342378c5a189c344867d0826437c762864b0b4a0d4c1ea8267052a1a2c3138cc703661354258863307a632141a9862d046e328418486950b521b6c8e68045000a32448508d608db70f841bd8d3e8d2b34d48e68045000a323c8508d5e8613328468e8edd07a6321468b8d57008a03c418486b50db61b0408786951936461469d4cc79d8a229c0ae81e71b32219a133c353073a437c3258267198e10144334d27998e0a546cd4cc78e32471c01383928f1709d43c54237998e08dc6ec823b1c0d1fc63f880a08e332fe46934413a1be18b431386331d8a192c2d28c550ebe0fc41c584af081a162c09c815508264abc8f6889500560ff49138295044a08c46828689194210c404c87191b82373621f89329b8332048e6471999423414118871919d6216a209c64b04ce104c0d9438b87e2169c1d392af0716099a6a1c1551b8134de69b837b1a85372e12488889b93415c85b8ef9060d371e12490b71df2425a6e2cad3087a2ae2686cd0d1c5d370e2a98565050d370632581312046187c87e4dbd82621e8c0994cdb8aae40a25afc55125950f367fc83cc87a7141c66d427b87de0f4a133c26704f519f60aa867c813319fc3258099039d28ae00387b916be2f1c5158b3e879b192c9469227079a3b926dbc58b083932662d48c989b5736ac1ba837b1b8136ae70983771b5910d65cb84349b53376c6ff82b71a6d368e5ca8e9c9b3b434c4334d9b8aae4afa6ccc08300de2f540e2918c9a33050c0a48d189a7334e47084d6d86ea35b269cc5a91b350be617c81f3045534960d98273036931fe6b2812d1b3131f663e8c7e8d2b349434a8da899eb0124023804319e93216019803700623212693d1c7216e34e268dc16b040a00b239cc0490e71336e66d8d1b027e349a50ec5a5143932366468d9b86f20dec71a4d2d845a08a41184cc7846e34b2657ccc7195d328606f8ca0990300cc01a803119013666012927c85ef07cc17b82b29a8b10cc1f78d449adb16a46e1482f87b620ba681cd03047209046f54d698c3e24026b2c5031f81358e06e8045027a479c8e54d3f9a7e38026abcd630b5235a26a9cdab0b52373a184c13f23ce0c246ce4cdd808a33726a4c5a91b7a345a6a2c5a1086e10cc20183d0814303740ed86f50dee1ad4050882e9a0b01146824c7d86f60de46a24507828631f211bc23f046e08f42838de4998f16a46634d3f8b5238e269dc5a91b8d34b62838d2c9a7314142f445078a0e08c269ac3e107d2386a696c2390482377a68ecd250b5234b268ccd350b52352268bcda90b5236da686cdbd1c190f361c783cc9a0f05dc0164d058092011c6b64cdd808e010c66e487190e22ae2681cde3047638fa679c04f048a021264dd069193533ae76e83e907b6467c6e54a6981c605445344ce981b203746524cdb828a050c09d8d6480e333ac66d807119d1337e66891851ce92226025888899af361c669ccb311263872662c04f010932b634d8cab8c264632641c3e907b639f21e7cc831966323c6558633079e32b265fccfb214632ca650c0dd01b2327a63cc0dd01b2034c63c4c7f98fe34d264ec03300aa32746788dd71b721b340698145184d32766c18cf123323732346c6190d19323670383771c2931fe1bb8d3898fb052409e8d1c98ef012c070808498e734fc6418cd3159a34ea633ce091b620ddc70b4c658aaa) (ReplayFast.packedGroup 6 0x3f4c2ad80c70c6208ac81182fb10e633d4118422b80d6004417f8bef16f6184c7e9855b018e18c40aa910504d2009c4999005148e08ac62a8873835e09bc4394c5580d60bfc008915f200a09ec0aa8bef16f644140138a47045633d43098fd30ab6031c31889330052468c118c719079e08c4019814301412fbe00881a512652dee8d5902301b649c2499c011179a0bfc035900520723aac8af826904f634940e18c9090e7379c6fd8e311aa218bc6c647cb895a03a414a8273049a145a17fc06b1d5600448af900504f60bfc64846879d5613c460089328a2f184c7e984ab0f96158467984c58baa0c1c1a292f685ff004405982fe879b034c06f8cfa85ff01ac0088517098a0f3417f45179d56457a262c3cd00d613c464d43cd80220694008806b01ce169481c8fd3037e157c25f81e121be0a5428b42ff802206640e74095812a0bfa194c19b1ef109fe1b393210d0e176c82a40118652057c0358fd3002210841f884af099e434a008c06b2072184c7e9855b002217f406390051d5609ec13f905706524084682832502be15442b085a5050e0a241e6820d160e222476280eb0b4e00f4639843d129a215c09780a10a5a14bc56e44178d5e26a2194c06b0022184c2fe8636818f192c0aa80c684ff0d4c00840c9884a2fba063d0fd2209004600885a500d63f4c21083f1018e418c94784ae818f01ac7e985610aa20a1c0358fd30022108419490d3018e133c76240c7a0723aac06486130c96031c0628a47004a0084439926704fe1f12064c6130c960cec1b380c701923b140128021098a2dec933432980d640e420b80111fa6434c0cd8328882f184c3258155220a00a40828103184d0ca603580111fa6434c17481cf099e2382174c55f0aa20ba462a841a85d3139486940118b4a01ac81c801106520ba48318c9d200a3aac13d8b07095e131c26882c902c2300420b891d12623c1449b42e98b4a01ac64e903900220ca416482691fa6156c2a886130c96291c0df906318f23fa41e9819b05d2215c0ed86f31f1633048c28e5090af215c6ea4c9d80d600441948fd30ac215442d287d1105f03ac14a818d21951f46583906309e212ba194c06b00223f4c2b08551179a066c14342e987e2169c2fd82e90c6d04be0a1813d1a3d004603590051d5609ec81c83290bf618c42d38011195e32d425584ad036209b464f9005148e3b1c6428ce9105e04bc0e68cf5193a30043e881430292352a3e8c82f03b61be437886f30dee1b247c587d119be103c40a8ca8993b3274697412f87a6073c6828889045a47343588d83025e329265ac01100d63f4c2af83290ba6130c2fc84d5036532be0358329002218c41e7873910ca34648ab401180d63f4c2af90051d5609ec19485d30bf6169c26190390b4a00443c380eb052a437c2728c0318e730044d8478780d6145c2728430865301ac8028eab04f616941948c9b0f0e31cc64fce931923300446c47878652326c03584ad03623f4c2ad8c91079e1ce443287871a86455c91581431a3d1e1e7e985610aa2291c3c38284993701ac7558866865301ac81c86130b4a0ca427281e50f9610c2174d0070b4e0ba46994c9180d6184c31b432982ba184c86f8ec50c6e0ca41b486a298e712b43098c7301ca1f2a639cfd30ab6184c3258a4721fe073a3e5c4ab0f95309e3e2926697fb057c2574bcd80d610c25e3cdb91ad60b8c6d34bb98c6247741678c1508c20c9400f8b9c974717ec2c190b31de2439431b47d19b1e39b48cc8d088b0f10642c38ff3083a0ff41d546d9861e1b643e8451b8a3638b25bdc4610f892d162e885e50bc62e8a543c58b050d295e6be85a91ae1146e6fa851b1c45260605981b2920308cc6fc48cb8bf2414a28bc06b0a2e216e26a84308fe334548518ccc8f97202c03682948f7303a44054739996616a466847199a8216a46ae46db960e12ba34ac15925120ebc80380290f8a0b1408d467d8bfa0b2c31b46278bf216761ab8c14886338a42d48e82882f24bc21e891e88274cdc716440581ca202a1e7ced51b610e4e6b68daf1afe327c61386c1237d09fe264846084ef106487383fb07e22d141c4843084d307248c7414f808a35e2038c5530ac6105a035c06b016601c2084c0f9029d025604f8bfc80e301ac038864b0b4a1a44319862d1d8a437c465810903220674134867f079e05645ef862d0c4e10c42ab8563012a100c14a83d51de2403c01642698d221a2c0d581910b4a3d9c786830882131a4446585a51d8a437c31686270c6601ac038864b04ee19fc1c9839d198e09a413f82950c9623d40849195086e35142ab90c3172e4a348078ef884ff1a444334269882601c403586910c66189c34585a50c5a09dc325867f07260e7466390df1e1a23d40da84d5080a09fc1348d0d0b5236a47058ddb0a122602209c07100d61a4431986270b4a18b413b8cc721be0f3e8af838d039e19f478688f484ef4634433426584ca09dc77243938b4e027c852427f9dc60b4c2f2826880d71a44038864b0c4e18b403581590ebe12bc037827f0b16106c2b1928308020ff41ea8ef1040600b213fc5a500e23b1486f806b02b22f7c13f8866871b249421e893280d7169476290df052a01c42d28ec521be0f349828413072606c480c858b0c5a189c319864b1eaa370c66d8ca11eae096c12b867d0212)) (q (ReplayFast.packedGroup 6 0x12a4253846f07a602ac7738d1d0756355c3d58c5b0dd210fc39484e0815711bc319800d035a06bc0cd88e1060a199425381d1016a135420683d31942059426280ab237609ea055c6bf0155131664791571abd05962d4837b1aea362c9158cb8816b185c22b849906d23a543db81650aae15ac28a80b52519127e07a915488b3011c6f744319f4a10ca201c7fd264a1fd2182c00d0cca3162156c2ad06090f562f285e0879b037459c43b58b1e2dfa1abc1c517d908c60a182308177034c05d4187838e061a0fec22f03f90c2e2528c06861305449aa42e98c2e127a0b2c8cd02c908de1218236858b100c5ab426b8aea144a127c0d5076908c606a91e4845715ac5e7414f95b610f456040d1886601b421b805117890036470800d0c6610c204ec4230679003604e81a31c9602740d4809d0456038402581a3001a169425384a90c2e18b4042822d01a209ac1858aad00d6354c602855d22be0ea48c6842d105207340a7422b813a068c00681bd0166219a114c3590d350346059809d813a0034779822910b603440cf80d1013a08a46a98c050b4a157434d862d094e185c1ea869505a20b144148d0317021214241814f845601240a7422b84620282114c617049e03441158228849f19840688617040219242ce422b8ba2199a114c6490c4d027606885a5083231941f8913d0c2e0ba41f8913d0c5a0f5416882c506ae02745c041dd8cb217bc95141bd8866121c0e740d183ba06f4068842308de10cc243833c837b06f40eec0d1001a06cc0e287d0837b219c068800d081a01546ac8e411c5233346ca87f1079a10fc3ef8033047a05147cd40d78c2e0c2431b40d18b4a07740688359195903460de81dd08461694006846f038a070c127869b0ce208ac0688229098a035c8b8929f0d79093e316901683bb06f40ee81c5179a187412742b38276316a0eec1bd0b4a1574316800d08b214a4026812d091212140948ba10bd20774127cd9d0d11077634d83570cc62cac25391a7056607740f9824e8a53116400681d688b306f40e1846f01a2219c2068bb9098a41e45bd441da4ce225422c8498837b00340d940d19c4e16a473f400d81a206f400681cb25750f2619e8d1508523a02068c17101a108a66588d6f1a7a08a467c433d999a356468a82291af50b0e6778d291ace328c114c5290f55034600680d10376121c0cb82c30b0e215c601822885873744114840d10b508a66008933058503460c68197032600341148dd101a234547408ccd2386300c8db422988de103411443098c2e174c7488498858738ac8708cbe84532ee4114914d06f619ac65d422999e219ac652421b839207564138c66816b3be4142400d801a072c0de8bcd0c3a463434492cf22be15442af841d0d160c22006c18d001901b621980991f8500360c981710c2e18b4006843309060f14254806c8133158c2ad843680db1574316843300a20fbc0cb806d18b900360cb80ed001a12a425381d50aba07241e9833d0b4a05b405a85e70906401c6a98099060e013c042821b1755026604c822906da489c69680a0816b072419e88830932005c04285e900da0f2405a8369155902d641f8bf9016a093a006c1970952129c0ea855d039203b420c82c3090610340e48ce71aa600341bd8acc8587220c24c8085071201b20eac2c309120752161c62d0952129c0cb80ed03aa01342428017010a2fbc325870f1702315417c82c3049d31560b78c7f00db01b40b5816d002e00b42f481f303e2093a611c24f0586469a5e6c5a517992ee66588d6f19f234f45dc87aa97df16945564bcd8c5a2ab25dcd20b0dc52b366588e2719f22b3470f400d9ae633f46a38e3f1c76003471e4ba38b52323213bd27f21a6155413b4b7b8b52344a006c3df00192ab680b869a926745341bd90a3197521ce67890a319490d5e1ab869a84cf099c37c482f884a388a3e8ce411c520dd473145879fe60fc42c385a681a3356468a8e791c5235ec74080d118451f2e212842919a91e96664840f1ce11e1e1af899c8db736ac7028e3306f236d2343cb03211a2c9a317cd811b6a34ac6cf862f1b4919f678c87a51559145e28185010ac6156c98d44c58b52332a1d5cdd30b5236b21b9cd2122e2321a17fd13906e509ee64c8c948463052409e8d72845736142d48d928417050c6a340c7880e47e2035c20b255d00460358eab00d6169400881590456412c063823103221f2c36d423180d608ac0638011209608c47e9855b0c9606b42b08551051209ec8ee90e484f73f4c12482370c2606b40ca8561098a18da118c5a500d6004411580c70fa2412c7e9855b0abe15842a8861302b2192c075819f105e3db425f8bb90a2d031e00880c70356004403580c7045606748af900504f60bfa063c06b1fa615842a88011018e06b414340c7802208c403580c71fa50bfe0358686846301ac7e9855f0aa2107411842e98cfa2e8c92c8029075508c6118806b1fa6157c25f8551244613c442d4231802206240358fd30abe12fc1748786845701ac7e985610aa200440ac85a5148e04241158b07046206540d681ab03420a246e581ce846308c40ce87d084633f4c2a885610fa2067c07590cc845700445e6806b1fa606b40d58b5e818f064c5af401180d63aac499801105fe05540358bef16f6441401491a304d2457c802827b0c26) (ReplayFast.packedGroup 6 0x2aa0b2c8bf0155041e2cc8a1a81fb04b41b640d79fbe02ae1488293010901b603680ab01a300344fe40ab8b321a3c924409986d20262036c06d11c102762f88a2080db0d341ac89d700da027458f806d0936280406880ab01ae2acc58a8acf151e15dc2f78f0306be3cfc58840d788a6035c2f7904d0f8e1f043ac8e8f08ca0e5c7e580fd06be3cf40838f031641041e550839b15a503f63e18a7481af2afc54c8ad90b363c0c59484f90b26181c06b854f1649035e22985f3073615d443787ad08ca0cbc217875a815715f40558ad914f641341af87c11d1e3cf48fb8ad481a328044f784db204a027c33b8a98815715f480d409f9e62195c3e0876d1d1e1cba04ec617094e193422b8dbb24ba05c488781af013e3f2c6cd8305062a1edc24c83ab244218b41384099825a4422036c34d013a00341ac895f00da115c326925d02e206bc74a8fdf02f210246cd81f9165e2bc454b8b2d157a20443c48a65164617ec5ee406d965a01b4507809915e10276114834d07fe3e1c0068b2d15e200340368a0f0133026454b8811209a29943e0812b1d1e4baa036caf1162601b454b409986be26aa036c45300da026456b86771d9d0266036845315c644a4826406d965e136c56b400d80da0804006806d04da158c2a98007072e4ce404e84ff013218cc0558c1918da4d1c6e2931d19b209cc2438bf716aa427c5cc840f05c628f2055c19b1d2a135204ec5a50d36026600383970bae13fc2e884a7012a02645f28dc480db0d64036409580961012036c00d012a0274906809d03d201b48d485a50d3602540688ea3001a039402583fd0b4a2c1c8ba80c1176609d41a98021080e035c92c80aa81a307a4751809d0b4a003404a80e507fa45d414a80c104ea0d4c0358025080e3c0493380ab8aa206ca04ec1e900da46a42d2869b084611bc2198487013a065c0cd8193067902760f48ea303d201b48d4800d012a0ff42d2869b0866121c211846f04e60d3463c8267081a0bdc43981ad025e0e4c0ed406d812a07a400685a501561a6c33f806d04ea3dda036c5a503d20254055869b0c3a192c33f862d001a0ff404e88c7228a10dc0368273182a135419d8107036502ae7d48400813b17f434d867f0c96034204ac1e9001a169404a80e5052a09b41168245049a09cc1a6809d0336064c0c681710592061c64083d3195a31c40b28b3301ba341464191cc813b07a404e91a90b4a32b4751800d012a0d341a9827301ca0a541228b07009611bc30b880b0b9e174c2ea8b33092e12640e08f011a4a1354206871b198639943a78e60813b00342d281e9012a039414a824d048a09b40e681c51d460d4c13182750c2e4abc20e809d09aa349492c80fd01fe0c1c24c8fab085902761fd9338812b07a42198487012a10c40c681d6812b07a421983c500a202740cb819b032606340b6816b005a31e40f484330796120c24384230b4a11bc13b91c3190a0b0c1e4862d0d3618cc33f8b810c96141c0f981f503e2337404a8d03254e21c4055409d83d206f40d381a3001a07a40de80eb033e10cc0288bd50492320424383ef02ba33cc66e822d0f5207641ad8423051a169423782772386027434d8671089a110c222837309c21e921b9c77b0efa1b9435a86c306e61eac0a28d72889b0e0439586a910a226f2200c34d06e10ff60ae8f6c85ef00342d290631eda09d474e827306a60d3430b85670abe0ff420c92670bf6410460a8d2483d32384433800d0b4a07a407280c5052a09d403580250802499c99c41e983d20034253826d1d3a09cc95783fd252d07a6206800d051a16940d3819b035a06bc0e9835b0b3a18b434d86330c9619fc50d81cf239209b40268485090e0d4c3c58b81172a0bdc0f4844d0c5e161c4e78f4f10a111364e386270cc2211c22692bd19c919863e58425028631ec8ec8ce28c4f10a42138847089a36442f0c14323b1113665b8c89192e1134653459d834e066c0e784871802271a2c3c429084a33b2133c2671d5210c47d48433090e24944b18961127a255c48984451ba235ec2f785b122da3c122aec457221d14a62b78f1f10a10ffe22b83ff221d02ae68990a31995003600680ab0aa6178c2b192290a521556332910f0aa34ce426a4529958e02aa28acaf709a90eae094812d07550b6e1ed82da8a270f6c55d44c58aaa159c20d4459811a0f321e7c38707b20ee21d5cbf9234d0e4e37886f30dc23e2c1c991ef04f633821c9cc8b0f56324a182c3531df105966978db91ad636845e382b70ef102ae00681a7015605941e74267909213520b2c0ab02ca3a14243800d035a129c2378305035e320c38c81430066328413383930b5220bc711804903b64734378852d23a10e4e73e894d074e076c1c286f10e7e47a2182ce85081a06bc133c71902861ce418285a9105e099a182c74f1cf90596006819b02c90be620a91c282cb02ac0b2427b8de21bcc3708f8b215604820b2c00d02ca06bc39c4165879e11bc432884f14ad03b609080b5a3be1b8a055c00d034e18b4319800d0cca12a425381ad035e066c650830511c202ac0948485025a121c5c0922705f234b405a8e5509aa1034076882b1a2e34746248145072503b66508d190db6323463e8ba307d200cc13391cd084a116205ac04d06ce07340768c23010902ae1828671001a06bc65081ad0c66))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc44d8007072e175c2b185e309fe140428185d1094a12ac3408fbb0a2e130c0338c75080e2b1c66c8095050630045f28adc8153336424a400b80162d92049c1ab0445002e049916102ae002c003839709fe14042828503028203ec94582b5063e450c16e8071032201b4016808717c22d545fb840f0151050604981f105ba06dc1658f010282001c5e58bb1201a2d5216ec1f105ba088c04942dd835a024a0f8c2dd03e22f2a16ec2dd012645840058007006e13fc06e81f118c62f84636814b0476142445a91cc83e306ac049c00b000e0e5c16e81f100e20c542c3800709fe01b404980ef0a9e318a18ac49903e307c40058007072e158c27f85530a0a140c0cc841b00da05d429241f1864607c416e85b5000e00dc13681af0b3a0c5466c85991f7a0cda0f8c3210016158c2f185650bca120c1a284c326b607c43458f5509a9120e190800b000e0e5c2b185e30aa61552190c55b0aca17942ae834526b63f4c0f84081800e13fc434888b0736228a005c00b16c901a60c084831785002e034800b22c202049b14223a2c24d8a040c00b035613b2005c06901020b740038c2b1696002c5b940818b6a0b7428085050982261c01d85670446450c040853703320c822b3cf6b0d3201a49ad8551849a3c322a7cf9d16f91306034832283e3088c0f84323800e30ac5b9915b174d01a65b2806905ba14042829161059606b47809257028200ec7de85370641050626081408643001c01b91cd179501a60348b64862b0b740038bc90afa2db216ec3e1000d07c616e806680d301a40f88007072e45ac2c342dd86da10dc2a741f180d2065c24c4069800e0e5c2b3916b0b6a1a4434c8037033606bc190826d0b3a33647de8599008e01a42b68bc90aa23bf2034c007072e158c2a993390bca0c7c1918fed049a2c1c14a888900d20c5416e81f10a9d16d68be918a8b3b001c06e8877179215f60058b3e83e3019c00384ff06be07c2190c1af000e0e5c8b580370a021414650832122862f9c2cc80470ada2f245b685510af915b62808505228616640238007006e15b22ccc00716862fd40058b6e864306bc190831f0f79161e0038c6316fa002c5aa457d828e3bf22b6d17d2399159e27a81ad09ea15760d78557800e31a41f1800718d22e0c0058b5a85bb175c2ee82dd18662d122a8c007072e451a2a7c00718862dd48ad8ba882832f240a08b848a6f011c0228b888a2b14545de813f1709145609e8149171514363c389be8a0f0e344af4077846a01da270c2411201082e2708149041513866d981451a51124e2e685d3092512a621490848933001c5be8bb122b6318a24bc4250852342a226c3e70899120e516816306be0d845148a32889b0f841f48e6e88630f9c2238f7d0861110e25484a7010910861d1842085cf0d8430582e7223d10ee0968e48885b0804216443786be1432218c3e7094110be1b38f50885b09642c48b5f19b615b220ec15121fd06161b28184844311541104407880e136c26c8aca880f2b4426e8afe880b422426c84db138510060b18aee87ff0d844c8416b8c46094c8ce83c702d508a630484d904510cee26d833a87fb0d7c29a433b87f20cea1e0c59f0782485a10ec615043a467210fc615043d0fee0a990fe87a71d9c250433b8cee4cf419d43c98c0e0fd21d6c5ef0bda2a0a1d5c59f24c906160c2913317a50e4e72b8d7708ea396a04ec5ef013907ce2fb81f286e7184414e87b0867b0d3c1a1433b86be343c33c431583a60b740e7417f8bc6175c0bf4305906e396a0bfc5e502fe0c5a10fc21f23390c062ab855f0b5d0ab618082ac802708d400942f790a241344a142c9800e0e5c62842c3847a08fc71742ab8aae157c2d942938c32098a148c66f0d3509de5af921084eb41bc7074273875e0eb4041917a804f009c08d4271873a083a133c2ab0c321f12131c5fd222508a62c78f288443163c96e84b883eb17e482841f38536171a0f8c90f122a0e6c48541e9829e2cba0c3d2c705a905e67808e4882db095c0164165847e3d8a094d0631fd1041e0678f912109035e52184db14b5034600383e507b2317a036c891116e0e6c435400d801a0804036400d894e01b489e80070ac613fc2a9800d112222dc1cd933910d5003606884a700da44f42ad8553001a035c08381290c6616cc003803709fe09b41fe916b18da30646818bcb268e052406e88b50a6d04a603680d718dd041e03680d715da034400384a7095211bc00b81070c661a3c5d88c6d18320f941208165069a04a20b2c007006e00ec5cc804502d904a62808129206205940bc410780da035c576810681af01b42b1855d01ad05b609f80f50e9904a62ad88c3025210ec5c941078c2e01b42f18883000e174425380d7020e02543dc8b6716aa46e4635410780da16d406840d7894e01b489e851480db041c03684a9094e003406b89fc820f05b41a881070fe6061a083c9d702da03441a5810724aa061c45d88bf115e211441c81bd8c160d8414c8b4682db0d640b64179912202aa0b5c221005905960b2816b06be05e42f785b1209a1f047478ec31e7a15145888ad50c8a298a0b6c06d01a2480c0de8f0302da22ec45f88051172071630387ea837b03449018187117622fc457809f10f9061e068816d00d905e658a845316524b0c56c416d8952129c055416b900a) (q (ReplayFast.packedGroup 6 0x48c105c69109e508061a58b5283db135c2b441238246131c46f417f8b7617bc1fa8a808247131c26884cf024605fc0f6892b128a114c1fb896f1232163c2b88ff712a60d7c1ea83230402101c4b5820b0c0e1e7c3e9876f03e649b4478854b05420c7c1a985f31fc62592100c35f08a6080448387d70faa1f4c305829d0e961d643b78ea503e60ce4478816106a60204290896483db0fec7ee81ed06de24a448589210b1e4bec48e8407124e181c99141ed87f63f742f78b1f0aee3cd40f68917126a2544408835f120a3cfc203896883db3ce43e08e8f1e6a10240f68403080e2362201cfdd11b907b679c87c90f1e1f043e38f051fba100c47180f78b1e1d645f9857707ee17bc22984f90c0e1abc3d89323011e07b407b816707e61bb41cc876708ca11ac1f381470941102692588d287f7247c79a83fb121e250c497858f01260fd449c8607080e25020bfc4d111ce048c26384d1163e133c46d88d711ca3ce43e087c71e0a058479a857707ee3f742f78453083648bc79c87c11d1e05fc204924b1d42240a20dce8f09f2181c79e86af0f620d6c12892aa8813492c47e44078b3e402489083cb246a116c5cb4123824613ca1eac3d51d110fee47d8811121d0dbe494891f06de23dc1b1890a87ab1aac3ec932e87174ca4816428b8c2e2eac145436f8bde452447b436d88aa17021abc84f19650d164c5898f1d422652191c4db126d001e003841c8643001c1fd42c7800e0b1a149c0070525098e0038262862f001c89a41f5800e07d218ac00723610bc600390fe85bb001c40e42d9800e18a2130c00704c10b5e0038702859f001c2ff42cb800e4c0a164c0070f7d026e003809a8517001c5a84287800e0b3a142c00723b90a0e003915084db001c87e426b800e3bc2127c0070bd1088e26d86730f290886609837c8417246426f896a8403447c48341fb8b1e14a20f8c3870771079e0d487c11d1e4c4c4a441a9a5c6431c2f78a1e8347009401584090f75067e2ca911e8307163c3108850830348ec094417fa49623e20bac609129d055e2f7857720e23ffc30489e48247058c4a340ff911a3c5a07dc4d9044103460668578802f129c00b40a98afe0f52049cf1b0b861e82040c5f304d501c607f8bd880d3052c20f406780660a2a020c64f0cf500ee26b847e802f124c42e40138be6208a005c3df0025001e003803b002e01bc020800a800f019c003839700e2005c01d8051009a1294538808080cf002c01d801709ca01bc020c5d70bc6220c453403b8076005c028804d00161c040d282c91482020201dc007072e01c400b804d00a21c040918080802f00ec00b8c2e8077005c00580410bca06840d282c90076019c00584e5002e154c2e886331d9619a40bf84d4808301045b240679dc60dba020c017185e002c0ad85d100ce139c0d282c900823db40bf852480cf002c0d081a50aad010600b803b8aa6002c2b281a5050d005e00b800d001605742eb855b0ba200ec31b84e90346069c0cf8aed1d8a079c1ab85170d1220dc635403b802e18cc01d8c6e802f002c0cf80170016069c003839700e209b427f81a318c631b45aa8b7d268e103c2318aa8802f15942a985d70ba218ec44d80168077069c0054017850a068c005c1f101261794054806705aa09bc005804f02ae01440688041009a005c0258a2b00760654617403b800e00dc01d85150d623e2c0344067815207c4049800b0a82005e36e804f009a179427f82d705b23e0c41a883d03f630da005c0a9185e002c00b809303e202a42f28195035603ec16a8b4f04922e8466c80e508860a0c033415782ae090411a8be882af306c1198bfa80cf07c42b280a90bca0d1461981f10126427c0c180a90d1e0db40ab806681f7005c05481ab06dd01a60038b4b11262e9a00bc09303e20b5c0548f83000e0e5c2b285530a0214148b58017036a06e44c38ae117c2082c5fb803b16ed005e00b809303e202a416b85650f35005e100801709aa17942e885e30bae14142818175062d005e0058183012607c405484a509c61a6434880670a2e2f8c03480fb04de06dc00b904b06e2427c0abc437183d03ee5f185010a063eec2f282d51e02427c420838b06da0602034cbe3000e0e5c03881b50372261c00b909f06d601a2049c00b0c6631bc07d80a9012503ee05481f10bca088c768826f037207c405485e504463b4413782c902ae02a42a985d1001618cc33481f10bca088c768826f01f606a45fe40fb815201bc07d4157801618cc0f880a90bca088c768826f0ba2175c2558156844707c4054916f26c6002c319855b0aa616bc2a881f18016060c054863311e906a626a80a91fbe03ea0c1c0a9187503ee282850309aa05d40d840a98a02140c005800d1f7607c406881830c66088c0d480a904da03ec0c9824e85073c0408482f12189093e0038bcb1832340c5aa8bb10292103c1274223830607c4005863301f61404281800d1f7602a41368007006e0e5c5e5820b1a0602820c1c00b03e218cc07d818283e331bc07dc1ad01f50036252800c81f703ec0058007072e175c2b185e30aa6174431b84e30aa9055e04a800718ea2da48dc8b5a81f7066c07d4141801a2ff207dc00b113618cc280850301f600347dd8449035e4d7c66c8fbd000e00dc5e88b83176a2d6c0a1828a81f7002c319855b0aa6) (ReplayFast.packedGroup 6 0x24c0478e5a8127066c0d7808f03ce37546ad8d97199e024c2f0408f9272023c46e410b82fe06b482590452212312c085417f86a6415a085c31f054217f430c83b3062a0dc418382371fa5023e7ee88de80730ffc04084a5093600e400884c7099e091c4ef83ff0102126c25280390022131c267824713da0ffc04084a50072004424d84ad0352131c0bf84e30956133c12392f30bde0ce44cd86410c224b8c3e387c10eb21d843b6829f08ca11a497a92c5043a05bc19581cf137e17bc97187c10b7e15bc32083f71e0a0e6407983f3011e1abc4e8810b14150ce600889f6848f10242c784910bde4b8c3e387c10eb23a3c1bf92db08a628e4232839707360e7452a417f898e0ffc04084a5007200440d4849b0c8205fc267824712ba24b44aa89471e0a405479c84530bde05844b387c7205a1c4c479830f053241ac15c925f12d9091e23f840682ff133c484858f0836124201cc3ff13b606a41ff8081098e0ce42528039099e05fc57f841d161905fe1ff8081098e06a419c803902fe283a10ed2d305620cfa085c615017a02fc042859f043a49942919335048e2e1c1e385d30baa3de401681ad021505fe7ee817e86731294271849b120a0ce4328900508910ce64a18959083e25c20d4c3ff01021294271849b099e131c0d4865120724014008835b06722c241e0836f0bde276a1e0ca8b152229f401d89a886df0ce4584829d13e6409c32d4339949a296451f8a5d148a17bc94e41a986de131c26783ff010212941fd845b0672277c2528339035215bc24d86410bde4bcc1e0886114f22a3442f83f70c224b8c78290150f8e1f040b08a9d0eba1d643b0829f023a4b4c232848101de0e641d883f32016023c20b43c186ba0a742f7856f0eea2ac432c865b0f8e181430787591616119424184b68673163c23f83c10672293c4088a7e88b7266c252858f092217bc97187c11d1e124c22d8a50892718247ee8c531e31124651b8a4b149e29221fdc4a509220fec54f8af90eea2c321fdc3fb092329bc5268a59147e29742f785b886df131c1ff8081094a138c24d836f0ca24014008890508932c244ac8951126a00ec4b4436f87fe020425284c7099e0dbc22489470bde4bcc484891b065a2552224c4070bde106c5c8914886df25c41b78959083f3f744a8441b91fe3f7447e44079272247c049893a880715dc2b98ac2880343142bd9044876718642fe8315221100ee1d9803a87ff07cc25684ab0156204a1e5c57b060d0f0e81991251dc50a964cd835d135d089e015822683e702040abc69909e503de1b088fe815302a419f4081841603dc04084c709a227d2091c1611d71020626880f7141a03dc26884cf137a134409180f7054a02040ab89dd045226b438b83d509b627ac3d985e7139e08a44f5911d079607cc3038a0883e708a44f5911d077e04b430c84531e321f4c3b781f324da05840e780bf017a2eb431f898325e2080c16a415781ee13440ab408189a203dc26789bd09a203dc152815713ba28d44d684531332182c92587d70faa1f4c3a587590ede07cc936898325e20584040852114050a9607b84c709a227d407b84d1141a048c92a84d1099e03dc4de84d1024603dc0ab89dd0786134426784c7163e05bc229899924961f5430582a50c2e260c2fb906b117a28242418a02878708a44f54157981613ca07bc4c701ee055c4f9417f898e27ca0abc0f7098e048c267815702fe27dc1e4812d092226dc4d283c30c0e27c41e5843d13890f264d283c30c1227821e1c58f07e905fe20d815781ee048c26381570352163c0bf92e30f823a3c1e1872713210f0e9258a2e8783292c4088a8083532a4c5778a5f08020d7415d93071601055e263816f02ae06a42f783ff229226421bfc58f07fe27843048f168353292c92587d30d5248ec0d44157880213ca07bc123099e100c22480f7141e055c5558a770bde3f741af8aaf0cae027c09687c11546124474783cb1e7a2b120abc57713b617bc0ab8f331e0a058494c835b1e7e27342038a0682af3f744f440f78892100c09184cf083e03dc4d98fdd25f626d40968491133a055c1e589b082af163c1e489ba81ef131c09184d1163e100c224841f25f6133c2498bf31e0a058479c87cd0d5a1f1c3ac85ef01ee1ecc09692990ba612440e7835b238617d40ab880d13960f0c574839d061a18fc4e4837f019611348388b630a5e0a9e0a191cc82af04b424885d3212a0efc31f8f6e81ef3ce43e087c70eb23c145f985ef08a6024c2c78a4f092a101440b835f01ee279c1e0859f23e60e744f2815707360a9a24ac58f149e268a249c58f149e4bec4e9812d092226841fa860713820f2c4ec44498806106e92a81228807131c2688123099e13cc20d844908064d22224c4d1099e131c09184f30836107c22d8448890717ec2c28eb0854f2d8c297844508ca051c153447f8bde29b222dc5ef1fba4bec21b91490bea0d12224c437131a15bc83b9034883f4d5c279441b88364d244ed841d9fba17bc579841d147e29642bb8f351e7e29147508a6a883b2bcc3058b47052e0cfa20dd357083a17bc97187c11d1e163c58f911f1312163c2f792e30f823a3c88f87c71fba114c97d856f02de0fdc20d8344883b2634204d24b0fa61aa44284403932e0fee40889aa86df29344088a84867328dc4088a728247))) (q (q (ReplayFast.packedGroup 6 0x4961168e091c5a01ec041807f170e37d4023824b1bc200d41918db1196603540a08e25024a07ac04b86b11f1638a410a8d87039206546b882b31a8107ae6d88061027a052c0a18d711c4a350440d82ef039a03e47158d870212044c67d846f1c46146c10a842b0d8e0eea092c3231b6232cc06a824b1bc200d403d808300fe2e1c6fa81eb008e38b41168097181e385c1098cfb024a35c40e38d87028238941f482e5028635045758413042a1b0437f8b8f19fd0b9606a83371be905060a583eb2399049603d808300fe2e1c1258de11bea0c8c6d88cb31c2e0354716813d05ca050471291790dce04941abc4751c5505060418097028209d210ad1731965084e06a8df5008e38b404480b70d9a1c24109821505be0b9428c851b1ae201cc712814b25dd0ba61748d868647383c0d38e288563121414340979c52025c053c3231b61025e1ab828f0762361c0cc8cb301aa076c3798f8b05620d5c1d88d8703b2029c6b8809720fe4c1c82c43b186ae0a3c8ab8cb3074b06bc7074357814e35c41ab81c71b0e0e946a08143076206bc8ab8cb28763029c6b883570753073413a43a5814e35c41ab81cd074706b413a435799f60d5c0d58cb31c5610a4068435799f60d5c6c38399819e35040a181db0de21b2484284291c550d5e0538d710336072413a42ed828611620f9c19503560d5c6c340a783e638a40d58cb303e60e646d880dd027a38a40ed86f31f160e8c8c880a71c3a10348e18e231c561e7417643a39c52022c176c1951b0d07ce1cc8db101ba38a409e8c0d1812350407882ed1966076c62386f10de61b847c586d722aa460c59b84510c220a642fb86b90eae471467d804b03e6126c8c2846485db350407883991b6203746068c090746389471583a52232452c37891bb0f3a45b462386c908f211f471182990bee0fbc35c875708ca358c11683111c12057c63b82ec874b0e7471443a3873241721cec1991b0d0e661748d8701ea38a42728e2b1c4a11d42de86e31f160dbc0d28cb286df03648b84323834e383a176c4a919f50bae8e18e1c85d3063c71442b1a38a33ea09ac1350de10a5611d82351bc237d41768fcc851f303c0a58149027a050c7128e091ae23504145d03301f2412c17a82eb169a1214127422b833238a2102cf79103609d2058c34d016243c40b788e102e702c412c834d0f36081405984cf02e63bb48bf841882e70dbc0f2834d04b21e6c81f8f56816302c40adc2b102e63fb2058c0b3069a096484d822b1e2a1e6c7ab82490b16056c7f685db055202c42d68d3282b702cc1a68259213608ac78a817302ee108401640b18456418c14a811b01d644dc0d883a31a0d00f634c846f094a185c34980b105d23ebc31e85d30bfa0a3c0ad930d261e0c8c2db83010f524ba42c0803d12e60e644a3895d12ce1ff414543238d323ebc25286170ba60a3c986863d261e16dc18085810f520e740ad83230aee236c46f8ae711b10c8e98681e1094a1a647d785d30c2e0dbc05882e90c7a056c986828f091e0ec41d485eb08de0efc2db8301089a1ea41ce92e90b020f0c19183a512890f0e180858112b50efe05882e912c90e961cd895b1d120e943b980470a3a23121d2c3f708a63a2475d87730ee21d2c3ac846b028e12843b489650aea2bec98f841101b220520adc4a50c2e1a647d785d3051e056c1d283be82b7056c98643c1894a49ba1dfc3ff09e9056e25286170d323ebc2e9828f0c7a0ba41b7881301d6174c2fe815b1fd21ecc12685eb010a0c042c0839d1256247c49186570f821db4812891c874b1a4c1b786991f5e17f4252863d02b6174c4098fe90f6624b21cec3bf20050e662bb913f0ca90dfe252829e86df1a641d2436381ba4b5202ec05d03b50ce602180d515c909b61368ef486631294008432f83e613ba156cd5506290a962148230853f0134733429187ee2cf41288fce85171f1c3ac87c90e96315c22985770bde0e6c832850b16c64184232823b07d23cda12dc68b1d65094e7f68e991d35091e14892f8846f0cbc25c40fd83a603f40e7421d86c60a7427b85f30f621f5478c41e7843a0d4425d81e682d7094c028816a83cf08740f390431475079e4da8609046e079c78c87d30ede1f542c7821d04b21ed4123923d1f6248ec268816115662a9c43684b4848f0d44304864304b6114412388bd0f5e0a2c2a38a8909a23fdc559428b89762ae212dc6090c862a9c5528a1509a2115445e8a891551091e25d8a16846f08741a8833110622af210ec99d043a3ec426889b8843b25e40f389b50a6a26ca0f3c67106c214341a888d71e8e262209bc13702060f0a0d4c691207105fe0b88a2482db080c14540fb82c203ea097c70f23520f42085c4370549024e12d816c811f46bc729403987fe02042718039011e133c2639255148e129424d80930216277c2f792f325c61f1c3ac8465137e0e5c1cd839d1409042e2c783c9021617bc7ee845325c626d43e3875908ca0e5c1cd8fdd073a2792085c9b3149e274a049ca47141e27cc4f48fdd13b5023e01c82df07fe020425684a509c6023c154834d1b7e03747f6819520b235446bb812f1f19023e267803907fe020425684a509c6042c04781ab01264964014928900423c0430c8371055a0a145ae88d6811f138c25284ad098e042c047809380222392047c8e511d2) (ReplayFast.packedGroup 6 0x1b67ee8874801b00343458832801b1a5c0258051086621f4028801f009601bc2fc820b053e003480883a704223f6c036420b93ae22843ee8609044622ba102c163113907ce24b8d10833716940c9d315032616847ae819b0ce2276c0b189fc8327066c506819b032620ec4d589db13d217bc228832d132d066e32889d70b424c141ad865103e6066c41d8993040a3a8415d89e2840b19442b786471076275c4c989fb264e17bc14e87c71ed240bc0b0844f08a641f44f741f38ca227fa0f5c1e1041506fe2fe8bb7049d066e0c981978ca2269a0c9c5a10fcd059e25f84bd0abe4a1a0afc3510cd905660b7827e826b1c943eb854482470204276411f847a09042d540ed84da122481140b582024072053c0f9026648741584097808e3f9a004ce29014e059c0ac811f1966035405a8d8702460a3c04b8e29032a35040768d7101e200240ed8275188e05ec26484cb0de60d6c489892512c21b5c3128b368013056471480ed1ae2002471280b51b0e06546a0815f023e32cc06a8123051e025c71581db026a16dc253895f002221fa0b3c0b51002361a0acce2903b23de405a819b1b0d047e714839d016b383c10d80b481db00247128123181e081205ac0091c4a048c04b8c0f1966059c0ac81d51ae202d4704811f01da12ba08fc3d7108638b205acc0f02460024712816703aa35c407a8cb3051e07ac04183d7016a38b408f91e3047608d416f8de1222237d20b3c1bf1966022c0b08123051e350407981f31ae2065c0f583d719ae478c36086bd0dca1bac08f819302cd07ae0048e25012e03b45fe41979c1235040f98d71037e334c36081eb0dca065a0f9cd41037e05840048e2503b2048c04b8c0f02aa081470481f301ba05840048e2507de38b47118cd717b61b02102c1550c5618c415682cb090a0b5a0dfccb302c2002471281d90246025c60783f1037e35c40aa81d503e712bc00681b0837f03d40048e2507e20374091828f012e03b486f8bfd0ebe38246a08f9f023e06fc16f8df503d646fc20685a7074e1b1411341eb8db21b02076c0f502460a3c23780ec83ab0564825903301f23c04775848504c5064e189835d1c12385c14a8e2c828343ec8424009824600242378e2b08ea35c482584711c46126c0ec8141196607546c3894b065238a20a0ce2b02460a3c004846f08e2388c06e81db0de61b5c23a8d712096350424d822b1b0e42bc97f82f91c5100260048e2307ba03740344009824638a414781d900ba05046b880091b0e066c102400981ba126c0c981d5196635040798069188e018c97f8009238507566a080f302460a3c06a91d9188e10348e192fe832706b4707414183e6075202ec6e90dc21dac378805d0941048e0918e2507ce0c8c6d88141196603540f58d711c5611d4034414183260c8c6d881eb1ae204f40a086e1042b1bc4092414183d635c41918db10f56127c0a08d40832707ac6b8812306ae3892092c0dd03b5048e1918db103d635c409e80dd024a350410a81eb1ae204946a083231b6203740918cfb0326072c70b83771c12057c715813d012e11ec71181db07de04d20c9ce2b03d635c40928d41064636c406e80971b0e452c8b6879d2376388c23783ef17fa0c3c70441259c56048c67d83231b6204946c381cb032504960ac83231b6207ac6b8813d012e0494659884f23b211bc207875f1c3904960f58d71024633ec1918db1024a038463b8bdf07e2388c70e847b234a10e424f41eb824633ec19181cd03d6350471483a31b610b96238806883d70c8c6d880dd03d60c8c6d8814303b507ae1918db1028604340918cfb1c56071c6c386f30dea1b5c3b390af03d6389497f8e29241e388c8e1840d082a476465941eb824633ec0e383231b623e2c04b815503d6003425783f119ae086e0d78e2883d70c8c6d88123075233ea091c3231b62048c6c381eb039235c409e8e2b1c5206641598cb28327064c13a41eb8246361c1918db1100209d20eac7ab1a81048e19181d5024607ac1918db1181e03e410d814b0292389470482fd0562311210dc08d064636c41e68e2a8427003425741eb86460e646d841d582c23d0a091c323024506fe1718197827a421a092c2e503aa07ac6a08125032e38940a682131b0e06fc0e481cb1b6235c47158cfb08ea033c10acf9f118107ae1098d87032a38a20cbc2131b0e04940f58cb30316065c1868f7883d707ac0928215090e35c4172813f04350b9610982e8843738ac1098d871b62086c0e58cfb056702241e64215812e437a109c213012e437c0068e0e8427084c2068125045a38940a683231b62085465980091c51085619191d91b61002620684150356387497f8d4101ba3864004421383d604941918db10292084c65991d9081e0baa109c125064636c41598e2883d707ac10a8d871c460494186822d03b20b94659833719f60f6c8f182131ae10cde0a483db06710ace0ec82b285cb38a40ec812505670c340d78f78842b38a410a8e23033207ac6598e2b1ae211ec10d81cb19f610ac8d986cd0dca23040ca8d40843707640eac125061a075210ac125061a0c8c10d4213839a07520f5c3231b61049609283a51c5105060c88d86824b38241918db1196603541258de1006a01ec041807f170e37d40238e2d045a0504712812507ca0f7c70e8e230712092c041863123d9)) (q (ReplayFast.packedGroup 6 0x2c9c229801309364b1a03dc35905f200ac2c48355217e134412d9057144e134c324830d00f607e41068203057e024c0b6812902ee0c5c03680ad03d20a344eb8a9b162e299c1898b2706ba0a440b0872d036207641c141e9804a0084056808482ef0be42c4802b217e13441aa8a2706b2192418b806d13ae06e40bb860b0c0e296c5308a63263e3a8406b41b98b1e2a545478a3105221f5c88f417786be3c643eb8c5720ca10f4569834911c104a617c802b0b120d5485f84d100f6024c0b6820d057e0d6482b84d30c9226cc0948643062e113c51d8a751572182c10e416d84b23fac0bb816c8253192401584d30b120d5412d82f9217e134403d8203041a0afc049831700da24b42d2834903d1024e12d8589005642fc26884d302be00ac513825b00f608342c490bf09a204a4343887f247a07e41ac90570126060627b89d71536299c5828afd20ca17cc3238611053a49aa049c02b144e096c2c490bf09a204a443f923d00f608343438093057e080c0fc835905f2415c2c7851f13ae0d7c832878503023a3c07f4181a5360eaa094c58905f200ac2698a27217e134412d835920ae01ec0fc820d0237275c0af81290ae206041fb931f0235060658b8b0f14b617cc28787cf0f2d04a64eb815f073604a4587415f83ce2b02094c39b07ee046e59393171605024e2c4802b217e134403d820d03f2096c51384d305f220dc2d281e91b8a079c21e89d7263e2b3a03dc02b06b2148476882a1052e096c2c4802b217e134451384d305f20d644eb8a011372190c4fc899313de13dc2f982910c161aea035c02b06b20824035832505a501ae03d802b09a6162485f84d105f21694041820906b20ba403f825b0bfa06ac0d0811705124a0c3f1809305aa1e9c91f85210c76179c1d784af072a0b143fb8f4d0a0d00ae1ac822706b21624337811b015a0aec058815b05f216941ac84d103323fb487882a9003a00ac5838f0d030201ac1d792c702be437a015c2bb0236066419e835b05f213440ad80ad06b243c400e8fed0552179c2ed8295015e028c015858f016242c42c48f270252079c0dc848301fe1f5c3a581f5072e219c00f829f072907d62b8841107ee27ba0dcd0b7057e437c9634129855243c400e85e70bb61694094827302bf0b14433412980d6120c13a82cb0b463c541c7848e82370d6415d815b05f21694324842d20c6046c58382590b120a24124801b01d606c40b781b909a22382015c2bb00561a9415d802b067e0bf415d80b1025209cc17c85a502be091c32f815b06b219242ed82af216e0afc124842d0c7602b486f81f5003904a617c85a502be0aec123865f00560bf4058825902b60d642c492370e460a242ed82af015a007458381291e1a0ebc31d90df03eb0b140f4415f85761624268815f1e0e058c99d402b85763f94129816105520bf4058815b21620be42d283590b121924418866f03ea1c8c0cc81f91df210b41468249041e00ac23082ff1e7607a217fc58d05fe0c1a189c9d7164e2d64560430793aa2adc58d87830a562c7217fc947125a2d644b342fd96d6134450042bb85760d644658697044e280215dc2f906b20aec2fc88cb0d2e404417e82ff06be26e44eb845307aa136c1af8897138e25fc75085f7053627ec303854885ff0d64465869713dd0bf61ac88cb0d2e269a17cc3590976172c4fe42f59dc23a1a175c2a10bfa412c18a82f51dc50ba618d82090f1901060b7825900810b2e13a806e848f0d642c48246857717e43ee42b1894a07aa156c34b25610a7e8e18510844f1a2c4654173844e05ca14ac259069e0bfc19e426b89ce138c09141bf84d611ca006c00d037d048e006812282e700340b940b1801a02c2147c00d065d024e006809281030034040416d801a05b2054c00d015100e60068038834700340d1427f801a10d213ac00d088502ae00680aa84db0034927424f801a1ee2020c00d008108ae006840a844f0034416421b801a2f52108c00d1681082e006845e840b00345e24167801a2eea07dc00d176d02160068bae80df00345d6406d801a2eaa028c00d173d013e006863e809b00345ce404b801a2e6a016c00d0f51007e0068b96803b0034016401b801a021200cc4c702cd00360068e7b101d0036006804b00a23002006c00d0d22207a006c00d0036007400f8019117e3f744eb4019803e22fc006801b003a0064026805125f622a444585970ca6181c452404d8036003400c801d09b60144027804d053e3cc430b86330a4e220c22785e709660c1c30586071095007e006801b003a0064028804d003e4854028804b115a3cd44da84cf03e5007e006801b003a006410284d707f2012c0268fdd1e461f4c3f6876f03c244bc0e7401d80320fe4025804d119e22ec1bf88ab0d321fec46481e101f6073a00dc00d003622c445d801d0ff5006e00d89d7111e00743f6401b801a006400d88bf115e3f7c4508f230fa61aa479c886b109a1fca00dc00d00320144025804d003622cc3f781e1039e05840b78859003e485444f401f89ba1c8200ec04b009a0784939401b80a2012c26381f28033012c02884330036006400e801f110e221443e806d10f601bc34c888080df012c028843310ea012c028843300de21e430485ef0b1e15bc99992a110a901be97287e880db012c0288433110e0134036921510f1) (ReplayFast.packedGroup 6 0x2efc5ff8f0102a203ac1228b7100360adc5eb826f169202b461083ed184a012457a40ad89f613dc23183a0810b02b407f8beb05e6021207fc0ad01fb08d461a40ad81fa2efc16f84fd09f202b45f582170e0a018207ec2df09fa13e40568beb042e1c343a484fb01fa11bc2438c3123d2309207ec2df09fa13e40568beb042e1c1c023805f16e200cc27d8a13174a03cc3508087011a43dc5b040ad85e60bec6088c1d015a2efc07e8a13174a055427d84f906ea2ffc61c80eb048a13a45ef8a69184a144c5b040fd815a2efc17d8c1d05e6304402f8b710066014c27d84f908de04b42438c25009203f461083d907721cfc35380cb185a139435140fd87e203ec1ba8bfe81f7091402540b5890e3094024805300fa0f7c8e940ad85f63074179809b86ee304203ec4fb09f211bc2438c2507be0ee202fc05f00fa024c5df405f80be02166088241186901f602f8c1105be13f427c80610e0a085c5f582fb00f70ddc60e406180a6085202fc2ef05e64314780405389fa13e402f8053177e050c0a4813d16e230445c6806105be0bcc7808beb2152026a030c053177e04f45c6814316e20524608814b185204e459a80a680a702140298059171a04ec0c48b7080b306ec05a4053810a016403084fb174a014c608814d028a04fc6148b71171a40cc0848c31038211bc2438b61184a015e215814080a72e940498b7102762e340a38c2901e6015c029805f09fa13ec0568b4901ce03ec3c887050d3a02345b081c100f601f45f540fb986a018402f84f909ee14ca056cba501262dc461a80f300ae014c030805f09fa13ec27c84f701161a843c98532813713f427b80ac810b02146148147013502b615a82cd015902160428b8d02762dc402c805700a613f427d8189033a2e945a480f501161a7435e9170818f022c060c19d169102de0c48ba4815b07fc5eb408585be016402f84fd09f202140dd81c1174a2d8404680ad17d6085c36880b6815b0bcc608814501372dc4049c1a11859021616f805700a6017c27e84fb09f2024c5b0808501de040407c8ba516e202340a286a118221c1c179821717d5021616f806100be04e459a84fd09f613e489690f31dd611bc2428c2504c60ee43a3870b042e0212049c06100be04e459a84fb09f2038c19a912d21e63bac2378485184a098c1dc87470e1601f4042cbeb05e63044780814516e101f627e84f9042e0b7c06080211de901ee17990f90d0901be84081fe80030374212800080db004c508406b86ba0c3c6a6402b869a48e200bc1e109e100464d38011002626b2008c8d5002200ac4d18017133e26bc79187d30d5226847ee8f39134a44c44ce402b802e267c46a8011135e00f44d5856f25ca269426d85691341005e46a81e1002e268c00fc03d094a048a00bc011135e23540f0803925be26947ee89a0802300440cb899e8023480c4d089a713560cc400f87c10eda269c34884230022269430992c51346235465e9005051e070c00b8eda803f26ac00f897700564c9c4d6402b8c02269a00fc9a71356431c4d684cd087a2672008c01f11aa480c4d5801103d6269a00fc9a70d223ada009c02b09a6096c03789bf003e00ac32482f90b4a162485f84d104b60a4c037835900d6004c0d58025032a48ec0d084d303ce01b40f48c33018e169407e850680df007c015825b06b201f403d8013021a19244ef806f140901f6106904480f7162401590bf09a2275c17c802b003e16241ac90bf002606ac01281952476096c2688a270c9201ec1498b0f1c8e08a41ea88e11606136c036834915a501ee00f802b002604341ac864900df0e6c2f99045052607e42278fc8803f16241ac802b217e004c0d5802509a2134c17c806f03f2083403d8617003e219a037c02b002619241ac858906aa42fc0d5828100de068426984d105f21694012801f007e026c0ca825b247e074c283406f8bb6176418b87a6804b095c93c401f8056162485f8013022e06ac08c806b09a2134c17c85a506b2192400f8025010a1584290806f00f607e403e8391077a0a1c257818680fb0a040498b07050101be01282c5078a0ebc2d3807d00de1562049c88904fd02160158589217e004c0d583590c920a240fc820d058e01b403dc0130212162401590bf0342065412d84d1144e134c17c811b247e074443f401f8c9216240158013022e007c85f8195035601ac1ac801d010a0d2416491f88027096c2c4802b217e134451384d305f20d6482b807b04020b4c77181f9041a176c00980930b1e079c05689d7023606e48328cf710fe0d7c3c283491d1e03ec07f859f265902b6343811a81270d64015807b05a608342c490bf09a2096c593802b09a6162485f8a2704b60d64268905700f60b4c0fc8013012608040c0409389a2057a009c02b09a6004c12d80930b1242fc2688ac0812700ac269801313660d6403d8ee3052e0b4c10682f90b1242fc2689057144e163c55c84f70be628ec559860b1eca447a009c02b09a6289c2c490bf09a20d6482b807b169e3b8c169820d0406004c04985db13ae2984587860b044623845698349040a2062049c2f90026163c015835900f60b4c10681f90402162485f84d120ae289c4eb81b920ca0d7c3c28e8f1e7a19e439380d71d42298a009c58906b200ac51390bf09a2096c03d8ee305a607e410689d7162e)))) (q (q (q (ReplayFast.packedGroup 6 0x470c20686f908463f5c23791bb04f6016c5d2403789f613e423b83b8806b13ec27b803507c20e7c2078b49185a00dc0d28bbe806f30d406e84fb09ee00d41f0839f081e2d2401b8015171a011402984f921d208fc11d80fd17fd017e5a481ab185900d601a8bbf0e6a1bcc02f803501ba2efa02fc01522322e3202dc1911691010e0ca8c2c806b1ccc01b804300b630a4231803516e1016e39b86c100b6038c0738b6123262d2202dc15d07c21ccc39f8037002a2e3402d8c25234a30c202dc73d0e7600545c6804500a613e427b8bdf045a019402d8c3480871cf436f8015171a010c85c8b7080871ccc01b8035802a2e3402284fd09f606740c48b49174a022c07a869c802b00545b8809300c1005602f806100b22e9401a8c21006e13f427d80f300de07045b08043011a1a7435087330d9604fc6148c2d09ca005445383ef2332309200ac035184213ec01b805f00c201645d280f300de07045b0804309fa023434e8733027e30a400a874909f211bc24383cf184901be02f806100b22e9407980351842014c27c907508de01bc3a083cf184a121c614846321ba04fa037c05f00c201645d280f3006a308401b84fd09f61cd409f8c29090e30940248c2d0d42022c0d28b4880c301d402f806f174a072460e8c3100c22dc4084809108de01f4612406180ea01bc5d281c716c200d4610806118520f8c5df8053015a1cd4379925a80df00d4610806118520f8c5df806f16e2118c05690d1215d01be01a8c2100c230a41f1807500be014c27c810908de01bc5b081cd183a0214048c05f02122efc59a8f010bfa0a0c160809a80df017c084846f186200d4610806118520f8c5df803700a62cd427e84fb09ee010c0678f01056a17f402b8c25091a122c14182c705822f5c608823900dd02162508c250ec61cfc0f840619862055402f80610d6e2e945df8133005201d401a8c2100a6021461287f707de108c0838b61039a30740be812f0215021602984fb09f20f640928425230e1bc2030cbbf006a308427c846f090e30941ec81f10e7e018203ec03518420f6427c81f10e6201d45df81c716c210ac8fe407b80a6049203acbbf006a308402f805309f201d46149023090e11bc61283d903e21cfc10a407580be40cc5b880351842014c1f18463015a1cd439e87650dbe1274857846f1e922e9201ac03517fe13e427b80750ea630d411f83e90b5214c203acc350ed201d402f807b20ea11bc8198b71006600d45ff80df00a608fc1f480b5094230a203dc075006a2ffc59a8bbf06f20dec60e8c1118720b648fa4075806a2ffc02f807500b2072403d407580ea30c203dc07b177d01d65d2807518520f9c03e8c25010a07045b08429240e1a7a042cba500ea30a41f3803517fe037c02f8053177e02140e68b6105da10a40468b7101720424366846f07a5021603d8bfe80fb01d461483e700a613ec90d84710e7e1d8c2504075806a2ffc02f8b3502aa02445df8075174a01f45b880a7010901d602f84fb0202036c0e38c31022611bc5b08c2523d21b4c03a407d81222efc01a8bff0146023403e40a381e602445df803307e2055402f805309fa13ec0518b61024a1bc434e8049008e30945f587f70e8602f466240a385da30c2048c05f09fa13ec27c805903822e946188b610a26010c0468c250176044c36580ef01f21a840198b70810b0dec608407d96c2073403dc379183900d603e803500f611bc5df8c2907ce03746148069177d01ee03d8b610086017c0848b71006601f45df8035185203740428c1100a643bc9098c3480f7028c5a4807d177e0214608809104fa01ea051c05f021201f405180a516c2030c7a481b08187042442940a5977e017c0848b710462108c2138fd7184900d603e8bbf010a30441f88c3502aa037402f805309fa13ec12083e9006a2f5c124801b111203a45b08b49008600c48758089016a1a740778132806b090402f8035016a036c0848ba516e20d1c09c407d810a304402f84f909ee029461483f1009603ec61a84e104922fac5eb807d02122dc415b86fa80fb00d427c84f700fa02d402d8746814b03ac0a880851822014c1f380c319e6006c5f5822d0492011c61a8bd7022e00d43cc877f00ca2bd40698b49014a2d82061c4fb07da30d461281170f221cfc90d8c30810b017c59a84fb09f2054c12680850ffe31841f88c2501862efc02c8ba505ba144c0e08b60818709343ff83d7018503f61378bd6818730a406e82e51861021607580e501d22efc5b08b490112014c1e68c3080bf03fc5f580fd00be2dc4019811b184204a40a980ff17d6011c0428c2905be014c27e84fb09f2085c38687050e161d240a0824b07ce43ac3598b49019603740698c61177e2d8461281c10186108c1db414185be13f427c80ff17d6085c38386fd09ee07f45eb411b825203fc5f5814116e203e408d822f21ca2f5a0a0c08518520f8c07f8beb05be13f427c80ad0e761c2c10c413f87c602b209cc4fd09ee0adc0ff4129810a30a460882df09fa13e407f8beb0466085c3868799022e30d208dc2df09fa13e407f8beb042e1c1402380851852014c01b83e30d4e30b40d081ab177e03545a4411789f213dc12083eb0a6503fe17d8c1d05e630440428c2905be014c27c84f7186a09041f585330f261e643bf87350e3a0c641bb8375056a) (ReplayFast.packedGroup 6 0xc25589d6800700dc0038dbf187e000c179804f0c620c7c6fd8e5d0196014c7808047046a394c6a883df00660a9a001c619000200dc0038dbf1c6205241bd8e0f000617f42fd8f011aa2037408a8c47005e03cc6e382691b19000e0038dbf1cb602541278d0105663302000c0011cae001c6df80dd008600341f781551cba1a3402d8f011aa200cc0a181db0de21bcc37a86c91f161b5c010801b071239441f291cd012e000c00280551bf6464408782f3198200bc1218c76803743cc01b801b235e3eec0b58087017e02e46804021800e36fc6a881430d1a18641f78037187e00a40778103020a049c85d810f0f8a01ec024400d82aa00dc0038dbf187e042406d81330fee01cc6a88d8d0052008408181050b3e18541d5914b0f8a440400680499df200ba021c0071b7e03740008e5702aa00dc00d8e5300920f6c03e81090266010c6a8802903b61be401986f10dee10348e6873f0e8a4a242258e51070e01d41db407d9ca60f6c03e405b848208d402d407d800e36fc06e80071b7e1a347808d510286076c37a8e5d0d1a3c046a8803317b6025c02dce3105e637ea000c0071b7e052c24d80370036396c02d8eef00ca394c1ee8471000101967eb8e8d1d2245041d5405b8212411c7804037987e016c03e8e53091a122c03280371dde3c0407c85fd050e18e201bc03713ad01960038dbf00b6395c237801b00ca10340a580dd08610196032807d88de006c02d8e5707ba001c6df814b1cb6000625087630e7e0eec3b4874501ba000422580758a5a397202dc07500b501ee31882d701d901d60038dbf187e05240a180431c623544096828a806f001c6df80371aa2050c279805b890e394c23783db0036001c6df81250df21bc4206873f23d646f47288385251100de00384f3090e394c1ed8049090a12246df80dd09e230fc07c81d5050e3c040d5812d1c620b1c66080431bce00c401b404382aa001c6df8c3f0292050c71880a71aa1006e021801b000e396c03d84f28087006c21180071cb6010c1479253005246bc02d4043800e006c2118e5b187e13cc21284291ca634048d787f7039a0e4472680431661006e00d8d510846001c6df8e5b00ea01f46c681b101e603742128429188e394c6808fd701c23bbc86f8c4080fb238472d81c70852340203ac01b1cb6275c03a807b890e016a03ac6171dde01d4748863480eb016c72d406181ba0f9c034401b81f2396c61f8f010bfa006c82381090c2e18e4143848b00b5006e78084231cb630fc00d805b884a394a00dc487235e1fdc1c88292800f00d4003805b0036395c6a8814708de0f9c25087651f1639640d2836f1981016e03a800709d6016c68081a50cd6330202dc05b225a018483a407591c2016e72d81c11a02016c72c4065a386394a02dc429034a03446604007800e015e2728e58800f016c02c8d8d000e121c729846f1cb60f6c03281c11a02034c8cc8c4f00ae1b2c72883851f1639640d28cc123b64a22032ce5b000e121c729842507b6016c02c8049090a12242378c3f1dea03b481980290206354403a83090012037c6138e5123d61d240198631058638c40a2806480eb393465e8341104101be0d28cc080b7001c09688e0808718c416b400782a2396c5098007026204cc0e08d01008635443af8e5100b646e4660405b800e284c0a8813102660704021819d1aa1010e02d8d8d01e634040468a471cb633040ef80431f2e0c140b481a30dde46bc3678c012365010e86f821a800f284c6c68e5b00b6001c811804300c3038c19a4043998200a468080432366108c215808e8087330468080cd1899001e5098d8d00b6330407c8d5102a230fc0e0812700aa34040668061210a1b340218e310c6218ac00340619cb6108c21587f71ca5010e019830d028a010c35a83d7095d017e06c8cc080b7069472c405387de18ac19082f305ae0e4485d404b810213ba021ce310482397201bc239239900d60d08e58803736340c78e58802b0924025400f801e00cc018805f16e1003e0078bbf01ba00d46108015171a014c27d8c3100362dc407881db0de21bdc39f86e10e8a03248aa8c2508de00da00dc043003500de7eb91c3084610348838c3480372e9400d808b169200545c68035184230b420a81ab23862dc4612803708f630c200dc015171a03d402284fd09f61a84379800f00f62efa007c0351842003c61483f1002a2e34022805309fa13ec0ae8061174a03d40378b490062036404586a10d3a1af402d8b6101c6006c11686b107b646fc9038c2480b700545c680f500b501be0d28c2c80c300d4610800f18520fc400a8b8d00c211bc45384e5186211ec612889523863f5c2c1818b24fd018600a8b8d006a30840c48b7101e200cc02284fd09f61eac37186a1031e00dc61288952386160c0c58b4924fe02247ea8b60806f13ec27c82da801f003c5df803716e200545c6806101ea02da030c00f177e00dc5b8806f00c206240638ba480df00545c684751861018600a8b8d008a13f427d85bd0dc61a8401880c080b7034c01a8c21002a2e34022805309fa13ec350805b0dc6108c2138121184a11bc7eb4037806e30c202dc4fd09f61fe201bc01510062e32007c3e7002a2e3401b8b71186211d400a8b8d0f561ba4029800e806f03741f38035184200545c6805303b61bc439f8037184a)) (q (ReplayFast.packedGroup 6 0x16c537809f1fba41345228a590f823a847478af31e7a29aa02dc06313e6283c826809f1fba0d8430587c1139a27a47478ea10fc900ee472805d00b61a440f5849b200a064c5238063056227a403f8775152229f401d89a880ff291403f8a6a812f02c453e403f807e03945af4081894a020203fc03b14b9014697381b280531a640008029034e00e2014c699005201fc03c81e300a100a64098029005901260178948808f0dac0d4402f91c20124023802f012e026c04f892e813723840248047005e025c338904d013e1f0447c876d1d1e2cec1b081bd0c163c5c48688eb0a863c44928409781ee23fc4ea89310c1617bc2ca85b11ffe025c488402f91c201240238671005e03dc47f89d50bde16c48a4891101522562017cea111c2012401781c50136243c47d8c17007a1f4c35486711286431c96488ec813741343e08e8f182e234a017c8e1009219c4481894106c206f430585ef11de3ecc2d88969135200bc1c5892680930124050809a8093012404f88d88143071400888e101423cf43e986a9209a0bdc82d802f136502861ad9274813704ac471404991be23847a5830b2386423c0248f01094a115c326809b0416131c1338ef302c202846a7818d003d02864878f2f127d026e47092b511bd025e2bb8173124502561a6800081271f343ed8e9e804b2d3c012409183c2007a003c4f7000d005626c801480331a4400c403f807e2d7a02ec0610122184c3488e9702b20174049856f11ba236446f81ed11b5024e348815911c90186252806081231a440ac805e80c31a44030828e811f0b3c82280050406082a046c0af2079022e326911702e2174c2ec81d100ae13b2015c30f21320df40fc828d0055022614c92c0804f009c10540878b4a021603d8000810741344be401380264caa03ec0130e2d01ee009869a80ef004c4fa40758026260a039c01313d501c600989dc80df004c4cc4067802627fa032c013139d018e0098a0c803b004c4de400f8026280a005c623209e412c1b88ee8800b0c7c0028353209d001618f86190bfa18ec00281ab063e018c1688b4f0d1a080c30c857f0ebe09dc2d6800b0c9a0844130400b802601c426a84c504c5001618f806305a22d3c18e868d0d1e082430c857f05424b643af8ec517be165c032904b000a09bc17a840106060c240db40058b2e018c1018ec5041215fc2d282df0b660aac002859b003a0314112800f106e07cc6fe8e7f001639da032c6190795018e18f83530f19018634884a51eba1a4c0f290d700c2069c0d28b5e80c31a44984405f8026239a02ec69102f6006202dc69102e2006202cc54d046d015e0aa82f0800f11442f9800680ab0d7c00840538292047c1b1403b8c1a00ea027c353000101261678046807f40fc01f4047a11e4b942638ef300b23b7c2764045836a05e40db40438b2a0cea020c353004b162c059802504d900de2d28122806b48f40584033866207aa018c32702322d4a017c4cf0e2900b60ab8699005a069c000402d8d3213aa014c4ab015500861758136803700e427840158c12115476087c10cb214e429e8ff6801f11741ca400d869a0102003c64706e500161a981e8800715bc2014001800200140008e59034a017a000c0071cae003c72983dd0006354400680011aee03c43f0400f800e395c0018d51001a003c72c8eef000235dc8e1840d082a33041f380150036363401086c10ea247bc2238d0108463f52010c0071cae00046bb80031aa204ec1e9401b81e246fc7c285bc802b001c72b80611b7d003e0008d7700061b546a8400d800e395c0008d77000635440788045001a465c0008d7700063544078813b001a044436f876b000e395c03184a2801b001c72b80011aee11dc729846f000601947774007800235dc0018d5101e204ec61e800f001a36fc06e8007188e076c37886f30dc21b5c3d59183166e11442fb82990622449c38882b904763972003c00d1b7e03740008d770006354409d8033008a001c8e6400d80ae00046bb80031aa204ec022800d01060fc41f78e511ca6397472c801523060b7c00d818f1b1a06946608067047608d46f391111bf5006e6df82df1cba00046bb80031aa204ec0198045003637ec8888de70476028200dc13b0066011411a80a0802b39740008d770006354409d80330dc61b9c36b801500ee1d546fd8de703de2cdc15a8270802b037406c806f1b7d00360008d7700063544078813b001a229c23781210dce006c00a906c803700046bb80031aa204ec0198045005a002472e80df07d2059200ac0011aee000c6a8813b00660114718802f002a002406f823d000e3d8a006ce59003636346df8199198200046bb80031aa204ec72d812511c20a943788d010dc2072c3d591831c9a11bc170800c8037000c0b081b11b7e03740008d77003611bc8dd401b800635440008d771d8a2ff400d87791ef209bc017401b800235dc7188c3f05be0b8c6fd8f791d8e4cd42cb830104c900365fe8e30800700d46df80031cb200046bb813d008a06ac660803101aa076c37a86f7000e1ad40008d77008a30fc72e8241102a38c46f3828521c9001e1f48e5c800700041c98e571b7e00046bb813d00ba127c6c681951cb100060038001000613cc4eb400581ba36fa001c001006e001c6df8155000604240998d5101de037462340038002) (ReplayFast.packedGroup 6 0x7c40b91cc804f00742c78a4f002a0784013801f1385009e146856f0cb21f0402a8e8f1e7a009c2c78a4f03c202444c789e7043e00dc046804c802b0054010c00d00210056005856f0656271c00c8e47002a25fc50085f1104a3cfc4c9812b13f500564f1801514010066014800b8336002c01989c680170024005803d13dd002e005801925c600cc04e4019887a00740598033001600642c587cd0d5a1f04761876d0f8e1c4c02e80350092264c3d18369025a275c2af928502c200840eb8db7034e00fa01ac9e30ade018a00cc03d12fd002e1a980010d22066c433805d0022059c059856f0cb21f043b6835300021a4415a819b001227bc040846f0132275c4e3899313f2114c5bc9285087e11041ae825100160a34543400980460064004802300530d4c04340098046002402e8044801340640118051010e00a40d380088053007421e802302e24aa492e846d029e287430d8ac88013008c0288035203200740438171096215bc0d781ad0cb2275c3e686ad0052014c00490bd00f6391c10982208053348c64588071a5e39140144053851a1ce400e8445219e218a028c023003101262f88011252601aa022c03501290076022801d137d0116002803d1371007600289b903c2007400f89b4803b26e4011801d13663f744db403d8066020a013cb3b0021006680c80830032219c0414023807a008c97280048047082c01184c7008a01240028171039e457c06281b7036601e41a98026808b001402484c702e201148ac8353040d011600291170bb2193426384ed0ba6015c105804902e212fc2b585e7039a0bec0fb8203008a09e4028404982fe0012023c4cf130100f60f08004805f003400240298cba1f1c3ac84668043074400240198336001200bc58f213a0e041be80530cf9002e32e87cd0d5a0e04034914b03b900160058017000a01744a3801300020d34002401780be006400b85f114a618240174017802e234200cc07f0009005e00288e100be0d2c00092d10142002c00c864f002e008401489d5129217bc3048fb306b6442407b402980be0d2c000800b11c24b4405080290d064134151893e8053163c3e08e8f1f8a237200cc2ad00be2384002834b0002139c01c400580220014470801900be0284968801511b90016470803d0032001402f89f706be02844ea89490bde18247d98028807b180c00cc00106a623440028019008e187c02f804911be19042f8829b11ba115401e92e30f8e4a4480288e28093006403088e08033017c00288e111d2028c2c783f50c120124474805f11c2028c1af81830136022a002c05f000a0064474861b005f00bc46e4019800a017c005856f053617c40528f6902c20062052c35b03522382005c05f00522382002c0470016029446882cf00090296051800b91c2017c42887c11d1e2344023832b059e0d4c052800106b61a44968800b1e323cf40ba40a58c9a0b3c1a9831d0765006600c88e0808f0294195804711c10296469805f014a16c447440a580be17bc46d40a38052017a050c05f005e4b4203fc5a500fd01762d2805c807f169401f40039026000a014c0290005023e0478002800b0014001404b8b4a012a04bc157000500b601680028027169400940898156000a042c3010005020e901800280f7169483140659e06000a01ecf5f000500d62d2807a801b48f4006402b93c6275c7ee89ee801b019492a803d006a10bc7b9800d06b6020c3e387c10f9a1c4c74786ad010a26144cd85f10055020e8158082810b264c784911e80cb00d434c8094807b3dcc1b3806d06ca01bc305835b006a02a40328067254200f403b836d00e500d67b9923d069a0174042816f000602242c7836506b64acc04b806f00ea01dc81a8299061e1f4c173876f006a3fb408e801d0bce0f04039889900e1025e01a856f0b1e025c4ba8991131217c45278f351e7e0d1204bd149206a17c43e989790d52416a044c05d06ca0d6c001806d133605bc91e89850be2431c75e834d0f8e0764000871300f609ac976808880ff01fc04b809b805e017a04bc05d11d101fe02e88e900ba01fc045c8e909b2237203fc8df11ba13744708f5911b1017602e88e106ce01fa040c9ef138e4bf44f1407f869a01fc12f80b080ff06a46558343000605bc1c6406383da275a020c4cf0081016e3488bc080b31a449ab403b8b920162006c57f001900c601e8080802f0d2c01840038006276a005c31f0015000e4fe88e50076016c03185ef002e000c32a87c11d1e01fc263817f24ba27a479189cc80ff018c03f89f315ce273203fc0630bde022c03f89e88117018c92a812b00aa3cfc503407f9fba27ca001c9fd002e239401d805b0006424c03185770a7214fc82692550f8229dc1af86748007018c2bb89fd002e000c26784c70115000e031857713fa005c472803b00b601fc92e9131030a26d4001852114ee0ff450c407f80c615cc2bb89fd002e23940f0808b00fe025c58c817302ce2a44511861b003e2bfa04bc0630ae614e429f904d013e1f0456f867502ce025a045c063156a027c551407f80c60d7c4e6809f02e62a4200bc06311ca078401c88e502c6005a02dc1e100b6131c0bf925d222e022c227835b00fe058c278407f80c617bc82687c11d1e01fc565819f14b101fe03186091e463d6c29d8a45053a097202dc06313e6))) (q (q (ReplayFast.packedGroup 4 0x78400b801f14a1005e1a9831f169e010400b401380320032005c00d0016006c009804e8037002c4ef400d801a002c4ef8009001600344fb800125c61f043b6801500264a140b08a010ade114c0f0804b093607740868047002f10f400e400d80024b8c3e08e8f002a108c004924b1e46003401483b51ea6035c52884a5004d003697187c11d863a3c2c884230ade00a47ff83b51ea617143028021002e27bc202816103c200c425287b30876174c2ef81b3037e2ba2000c00d002a006c2f7800b00660d4c4eb8001006a007479a89de806b17b412a816702c2016c02183ac806717c42f7897c803717bc00489d4802b002400a801b0066002c004801513ee15bc97187c11d1e492c0148f191e7e18244f889e102562642019c009002a2712014c00d00a9006e2f789d4802f0d7c1994015802e005400d802783c200da00dc1e1007205bc1a6815b247a49640da4017802a005c0f080590035005e00480550b1e00540f0856f004e424c00b828d00421c7c1288f551e260d4c0fc897b0be2431c14d8ffb0f8e058438982bd008d005e849805503c2008400f858f0ade1c7c404880d138610143048677026a024c01d87810d5a005a013c01500aa163c0f0856f003a293c32c87c90f9a1d2c3c086ad17e2009c0fd837d07020fa4222811f0292) (ReplayFast.packedGroup 3 0x3400080670016004c2c9800f1e11004e4f789d7013e4c8c4e38607001f01944fd400580420012006c00b0056019a005ca01001300040414007895600b2000c005000e002c0048001004201b4033807503c20ff4006400780160004036858f000e1f54010807d00ce3c5c304800e800f0004033800706a600240008023001e01dc114801d063e133c012400f83c20004006c01f00e5001e000800700ce0244039400780120004010806f000e1484007400b800200f4033400980e20006004801500024b8c3e08e8f001a48f4005801313aa01547a94013802a000497187c11d1e002c791924b001a00242b78ae70026)) (q (ReplayFast.packedGroup 1 0x24000800500ce00bc008800b12fe28041a98521011e27e43bb89928017002450088250c36264c4f1845711c205c41159233246218b40424005800a) (ReplayFast.packedGroup 0 0x50002002400380890005002600284ad000200140f18096800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26460 : (runProg 6 (evenMask 217) (s26460,get4 s26460 0) p26460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h30 h32 h40 h46 h48 h64 h78 h86 h87 h96 h104 h106 h111 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26460 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4194 u23 23) u87 87),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z890 u22 22),(R (R (R Z5297 u23 23) u48 48) u87 87),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u117 Z1907 117),(R Z6454 u30 30),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2979 121),Z7635,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z172 68),Z4538,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1123 86),(R Z5543 u106 106),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2213,Z6734,Z2213,Z2213⟩,⟨(R Z3258 u111 111),(R (R (R Z7850 u46 46) u64 64) u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4959 u15 15) u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,Z5795,Z1388,Z1388⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7000 u30 30) u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3493⟩,⟨⟨Z639,(R (R Z5202 u23 23) u87 87),Z639,Z639⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z6162 u116 116),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u117 Z2784 117),(R Z7304 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4230 u23 23) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R (R Z5375 u48 48) u106 106),Z958,Z958⟩,⟨(R Z1976 u104 104),(R Z6537 u30 30),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z3039 121),(R Z7671 u116 116),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z225,(R Z4596 u48 48),Z225,Z225⟩,⟨(R u121 Z1265 121),(R Z5656 u48 48),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2267 u48 48) u60 60),Z6782,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3319⟩,⟨⟨(R Z515 u15 15),(R Z4993 u15 15),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u124 Z1429 124),(R Z5838 u48 48),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2659,(R Z7064 u46 46),Z2659,Z2659⟩,Z3591⟩,⟨⟨(R u78 Z691 78),(R (R (R Z5225 u23 23) u87 87) u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1736,Z6238,Z1736,Z1736⟩,⟨(R u117 Z2846 117),(R Z7410 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3806⟩⟩,⟨⟨⟨Z88,Z4310,Z88,Z88⟩,⟨(R u4 Z990 4),Z5453,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u40 Z2040 40),Z6570,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7729 u46 46) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z328 u87 87),Z4677,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1317,(R Z5692 u48 48),Z1317,Z1317⟩,⟨Z2346,(R (R Z6847 u30 30) u64 64),Z2346,Z2346⟩,Z3375⟩,⟨⟨(R u4 Z555 4),(R (R Z5016 u15 15) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1496,Z5974,Z1496,Z1496⟩,⟨(R u53 Z2726 53),(R Z7117 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3644⟩,⟨⟨Z736,(R (R (R Z5258 u23 23) u87 87) u106 106),Z736,Z736⟩,⟨Z1797,(R Z6310 u30 30),Z1797,Z1797⟩,⟨(R u57 Z2920 57),(R Z7458 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4419,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u86 Z1103 86),(R Z5488 u48 48),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z2131 u106 106),(R Z6650 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3197,(R Z7781 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R (R Z4930 u15 15) u23 23) u48 48) u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1347,Z5743,Z1347,Z1347⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z6916 u64 64),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3422⟩,⟨⟨Z599,(R (R Z5040 u15 15) u48 48),Z599,Z599⟩,⟨(R u32 Z1560 32),(R Z6061 u30 30),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u117 Z2745 117),(R Z7186 u116 116),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3719⟩,⟨⟨(R u78 Z788 78),(R (R Z5277 u23 23) u87 87),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u40 (R u4 Z1831 4) 40),(R Z6386 u46 46),(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u121 Z2941 121),(R Z7511 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4209 u23 23) u87 87),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u86 Z901 86),(R (R Z5305 u23 23) u87 87),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u117 Z1914 117),(R Z6489 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3011 57),(R Z7642 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4553 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1127 86),(R Z5552 u48 48),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2225,(R Z6745 u111 111),Z2225,Z2225⟩,(R Z3263 u111 111)⟩,⟨⟨(R u65 Z431 65),(R Z4965 u15 15),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,Z5807,Z1392,Z1392⟩,⟨Z2576,(R Z7015 u64 64),Z2576,Z2576⟩,Z3501⟩,⟨⟨(R u78 Z679 78),(R (R Z5210 u23 23) u87 87),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1689 65),Z6182,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7349 u46 46),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4245 u23 23) u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u87 87),Z5419,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u40 Z1986 40),(R Z6549 u30 30),(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u124 Z3085 124),(R (R Z7684 u46 46) u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4608,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u121 Z1274 121),(R Z5666 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u124 Z2278 124),(R Z6805 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3331⟩,⟨⟨Z532,(R Z4998 u15 15),Z532,Z532⟩,⟨(R Z1441 u96 96),(R Z5845 u48 48),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2665,(R Z7078 u46 46),Z2665,Z2665⟩,Z3613⟩,⟨⟨(R u78 Z695 78),(R (R Z5230 u23 23) u87 87),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1761,Z6258,Z1761,Z1761⟩,⟨(R u40 Z2878 40),Z7423,(R u40 Z2878 40),(R u40 Z2878 40)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4350,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5464 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u40 Z2053 40),(R Z6598 u64 64),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7737 u30 30) u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z333 u87 87),Z4716,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1325,(R Z5718 u48 48),Z1325,Z1325⟩,⟨(R u78 Z2383 78),(R (R Z6878 u46 46) u111 111),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3382⟩,⟨⟨(R u4 Z563 4),(R Z5021 u15 15),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u86 Z1531 86),(R Z5989 u30 30),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u53 Z2732 53),(R Z7126 u116 116),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3651⟩,⟨⟨Z743,(R (R Z5262 u23 23) u87 87),Z743,Z743⟩,⟨Z1805,Z6330,Z1805,Z1805⟩,⟨(R u57 Z2928 57),(R Z7467 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4480,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1108 86),Z5498,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2159 u46 46),(R Z6686 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3206,(R Z7800 u111 111),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4936 u15 15) u23 23) u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1368,(R Z5756 u106 106),Z1368,Z1368⟩,⟨Z2499,Z6935,Z2499,Z2499⟩,Z3430⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5047 u15 15),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1598,(R Z6098 u64 64),Z1598,Z1598⟩,⟨(R u117 Z2750 117),(R Z7200 u116 116),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3729⟩,⟨⟨Z811,(R (R Z5281 u23 23) u87 87),Z811,Z811⟩,⟨(R u40 (R u4 Z1837 4) 40),Z6406,(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u121 Z2945 121),(R Z7545 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4080 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4213 u23 23) u87 87) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,(R (R Z5312 u23 23) u87 87),Z926,Z926⟩,⟨(R Z1949 u46 46),(R Z6493 u30 30),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3015 57),(R Z7656 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4564 u48 48) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1221 86),Z5562,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2237 u111 111),(R Z6762 u116 116),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z462 u14 14),(R Z4971 u15 15),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1396,(R Z5818 u48 48),Z1396,Z1396⟩,⟨(R Z2607 u116 116),(R (R Z7031 u46 46) u111 111),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3563⟩,⟨⟨(R u78 Z683 78),(R (R Z5214 u23 23) u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1700 65),Z6198,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2809 53),(R Z7380 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3793⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4251 u23 23) u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),(R Z5424 u48 48),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z6557 u30 30) u111 111),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u124 Z3094 124),(R (R Z7696 u30 30) u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z269 78),Z4644,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1280 121),Z5679,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,(R Z6825 u46 46),Z2295,Z2295⟩,Z3351⟩,⟨⟨Z541,(R Z5004 u15 15),Z541,Z541⟩,⟨(R Z1469 u30 30),(R Z5852 u48 48),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2689,Z7087,Z2689,Z2689⟩,Z3620⟩,⟨⟨(R u78 Z699 78),(R (R Z5247 u23 23) u87 87),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1765,(R Z6278 u46 46),Z1765,Z1765⟩,⟨(R Z2907 u116 116),(R Z7433 u64 64),(R Z2907 u116 116),(R Z2907 u116 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4367,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,Z5473,Z1023,Z1023⟩,⟨(R u57 Z2086 57),(R Z6618 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3158,(R (R Z7747 u30 30) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4921 u15 15) u23 23) u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1331,Z5728,Z1331,Z1331⟩,⟨(R u78 Z2390 78),(R (R Z6883 u64 64) u116 116),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3388⟩,⟨⟨(R u68 Z577 68),(R Z5025 u15 15),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u78 Z1536 78),Z6002,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u117 Z2737 117),(R (R Z7136 u30 30) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3691⟩,⟨⟨(R Z754 u111 111),(R (R Z5267 u23 23) u87 87),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1815,(R Z6346 u64 64),Z1815,Z1815⟩,⟨(R u121 Z2932 121),(R (R Z7485 u46 46) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4509,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1115 86),Z5508,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2194,(R (R Z6700 u46 46) u64 64),Z2194,Z2194⟩,⟨Z3211,(R (R Z7812 u46 46) u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z389 1),(R Z4950 u15 15),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1374,(R (R Z5770 u48 48) u106 106),Z1374,Z1374⟩,⟨(R (R Z2504 u104 104) u111 111),(R Z6945 u64 64),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,Z3469⟩,⟨⟨(R u78 Z629 78),(R Z5053 u15 15),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z6129 u30 30),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u53 Z2756 53),(R Z7237 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3737⟩,⟨⟨(R u65 Z845 65),(R (R Z5287 u23 23) u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1859 68),Z6418,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2953 57),(R Z7574 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4095 u15 15) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4221 u23 23) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z943 u23 23),Z5359,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1972 u104 104),(R Z6518 u46 46),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7662,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4585 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1239 57),(R Z5570 u48 48),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2241 u111 111),(R Z6777 u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u78 Z478 78),(R Z4977 u15 15),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1418 u60 60),Z5824,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2613,(R (R Z7036 u64 64) u116 116),Z2613,Z2613⟩,Z3585⟩,⟨⟨(R u78 Z687 78),(R (R Z5220 u23 23) u87 87),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1717,(R Z6218 u46 46),Z1717,Z1717⟩,⟨(R u117 Z2834 117),(R (R Z7397 u64 64) u116 116),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4288 u48 48),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),Z5445,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z6565 u30 30) u64 64),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u124 Z3101 124),(R Z7710 u116 116),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4656 u48 48),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1310 u30 30),(R Z5687 u48 48),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2321,(R Z6837 u116 116),Z2321,Z2321⟩,Z3357⟩,⟨⟨Z546,(R (R Z5012 u15 15) u106 106),Z546,Z546⟩,⟨Z1473,Z5958,Z1473,Z1473⟩,⟨(R u53 Z2721 53),Z7109,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3637⟩,⟨⟨(R u78 Z704 78),(R (R (R Z5251 u23 23) u48 48) u87 87),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1789,Z6298,Z1789,Z1789⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7443 u64 64),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4392,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5477,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u121 Z2123 121),Z6634,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z7765 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),(R (R (R Z4926 u15 15) u23 23) u87 87),(R u40 (R u4 Z347 4) 40),(R u40 (R u4 Z347 4) 40)⟩,⟨Z1338,(R Z5736 u48 48),Z1338,Z1338⟩,⟨Z2413,(R Z6900 u64 64),Z2413,Z2413⟩,Z3415⟩,⟨⟨(R u68 Z587 68),(R Z5032 u15 15),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z6022 u116 116),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u117 Z2741 117),(R (R Z7169 u46 46) u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3710⟩,⟨⟨Z758,(R (R (R Z5272 u23 23) u87 87) u106 106),Z758,Z758⟩,⟨(R u4 Z1822 4),(R Z6362 u30 30),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 Z2937 121),Z7501,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4520,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1119 86),Z5531,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2202,Z6716,Z2202,Z2202⟩,⟨(R Z3235 u64 64),(R (R Z7829 u46 46) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4955 u15 15),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,(R Z5785 u106 106),Z1381,Z1381⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6978 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3475⟩,⟨⟨(R u78 Z634 78),(R (R Z5196 u23 23) u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1614 32),Z6142,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u117 Z2780 117),(R Z7274 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3750⟩,⟨⟨Z864,(R (R (R Z5292 u23 23) u48 48) u87 87),Z864,Z864⟩,⟨(R u53 Z1885 53),(R Z6438 u111 111),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7595 u30 30) u116 116),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩,(R Z4108 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4198 u23 23) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z895 86),(R (R Z5301 u23 23) u87 87),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u117 Z1909 117),Z6462,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2981 121),(R Z7639 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z173 68),Z4540,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1124 86),(R Z5545 u106 106),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2217,Z6736,Z2217,Z2217⟩,⟨Z3259,(R (R (R Z7851 u46 46) u64 64) u116 116),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z427 65),(R Z4961 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,(R Z5796 u48 48),Z1389,Z1389⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7008 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3495⟩,⟨⟨Z640,(R (R Z5206 u23 23) u87 87),Z640,Z640⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z6166 u64 64),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u117 Z2785 117),(R Z7306 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4233 u23 23) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u87 87),Z5393,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1977,(R Z6538 u30 30),Z1977,Z1977⟩,⟨(R u121 Z3040 121),(R Z7672 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z228,Z4600,Z228,Z228⟩,⟨(R u121 Z1268 121),Z5659,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z6789 u46 46),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3321⟩,⟨⟨Z517,(R Z4994 u15 15),Z517,Z517⟩,⟨(R u124 Z1430 124),(R Z5839 u48 48),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2660 u116 116),(R Z7067 u64 64),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3593⟩,⟨⟨(R u78 Z692 78),(R (R Z5226 u23 23) u87 87),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1744,Z6246,Z1744,Z1744⟩,⟨(R Z2857 u87 87),Z7416,(R Z2857 u87 87),(R Z2857 u87 87)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4321,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R Z5457 u48 48),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u40 Z2042 40),Z6582,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7730 u111 111) u116 116),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z329,Z4692,Z329,Z329⟩,⟨Z1319,Z5694,Z1319,Z1319⟩,⟨(R Z2347 u111 111),(R Z6855 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3376⟩,⟨⟨(R u4 Z557 4),(R (R Z5017 u15 15) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1497,Z5978,Z1497,Z1497⟩,⟨(R u53 Z2728 53),(R Z7118 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3645⟩,⟨⟨Z737,(R (R Z5259 u23 23) u87 87),Z737,Z737⟩,⟨Z1799,Z6314,Z1799,Z1799⟩,⟨(R u57 Z2921 57),(R Z7459 u116 116),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4469,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1104 86),(R Z5489 u48 48),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2151,(R Z6674 u46 46),Z2151,Z2151⟩,⟨Z3199,(R (R Z7793 u46 46) u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4932 u15 15) u23 23) u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1349,Z5749,Z1349,Z1349⟩,⟨Z2492,Z6925,Z2492,Z2492⟩,Z3424⟩,⟨⟨Z618,(R (R Z5041 u15 15) u48 48),Z618,Z618⟩,⟨Z1566,(R Z6062 u30 30),Z1566,Z1566⟩,⟨(R u117 Z2747 117),Z7190,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3725⟩,⟨⟨(R u78 Z797 78),(R (R (R Z5278 u23 23) u48 48) u87 87),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1833 4),(R Z6394 u116 116),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 Z2942 121),(R Z7518 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4210 u23 23) u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z903 86),(R (R Z5306 u23 23) u87 87),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u117 Z1917 117),(R Z6490 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z3012 57),(R Z7644 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4556 u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1128 86),Z5555,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2230,(R Z6747 u64 64),Z2230,Z2230⟩,(R u124 Z3291 124)⟩,⟨⟨Z436,(R Z4967 u15 15),Z436,Z436⟩,⟨Z1393,Z5810,Z1393,Z1393⟩,⟨Z2581,(R Z7018 u46 46),Z2581,Z2581⟩,Z3505⟩,⟨⟨(R u78 Z680 78),(R (R Z5211 u23 23) u87 87),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1692 65),Z6190,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7351 u116 116),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4246 u23 23) u87 87),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z969 u87 87),Z5420,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1995,(R Z6550 u30 30),Z1995,Z1995⟩,⟨(R u124 Z3088 124),(R (R Z7686 u64 64) u111 111),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4616,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u121 Z1276 121),(R Z5668 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u124 Z2285 124),Z6806,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3337⟩,⟨⟨Z535,(R Z5000 u15 15),Z535,Z535⟩,⟨Z1447,(R Z5846 u48 48),Z1447,Z1447⟩,⟨Z2667,(R Z7079 u111 111),Z2667,Z2667⟩,Z3615⟩,⟨⟨(R u78 Z696 78),(R (R Z5231 u23 23) u87 87),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1762 u106 106),Z6262,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2881 u64 64),(R Z7430 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4352,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5465 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R u40 Z2055 40) u48 48),Z6602,(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7738 u30 30) u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z334,Z4718,Z334,Z334⟩,⟨Z1326,Z5721,Z1326,Z1326⟩,⟨(R u78 Z2384 78),(R (R Z6879 u46 46) u116 116),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3384⟩,⟨⟨(R u4 Z564 4),(R (R Z5022 u15 15) u48 48),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u78 Z1532 78),(R Z5990 u30 30),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u53 Z2734 53),(R Z7127 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3675⟩,⟨⟨Z745,(R (R Z5263 u23 23) u87 87),Z745,Z745⟩,⟨Z1808,(R Z6334 u46 46),Z1808,Z1808⟩,⟨(R u57 Z2929 57),(R Z7472 u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4488 u48 48),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1110 86),Z5499,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2161 u46 46),(R (R Z6690 u46 46) u111 111),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3207,(R Z7801 u116 116),Z3207,Z3207⟩⟩,⟨⟨(R u68 Z377 68),(R Z4941 u15 15),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1370,(R Z5757 u106 106),Z1370,Z1370⟩,⟨(R (R Z2501 u104 104) u111 111),Z6937,(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,Z3441⟩,⟨⟨(R u78 Z626 78),(R Z5049 u15 15),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z6100 u64 64),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u117 Z2751 117),(R Z7201 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3732⟩,⟨⟨(R u1 Z814 1),(R (R Z5283 u23 23) u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),(R Z6409 u30 30),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2946,(R (R Z7562 u46 46) u116 116),Z2946,Z2946⟩,(R (R Z4081 u15 15) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4214 u23 23) u87 87) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u23 23),Z5326,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1955,(R Z6494 u30 30),Z1955,Z1955⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7657 u111 111),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4566 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1224 86),Z5565,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2238 u111 111),(R Z6763 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3298⟩,⟨⟨Z464,(R (R Z4972 u15 15) u48 48),Z464,Z464⟩,⟨(R u32 Z1399 32),(R Z5819 u48 48),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2608 u116 116),(R (R Z7032 u46 46) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3566⟩,⟨⟨(R u78 Z684 78),(R (R (R Z5215 u23 23) u48 48) u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1703 65),Z6202,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2817 53),(R (R Z7393 u46 46) u116 116),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4252 u23 23) u87 87),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),Z5427,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z6558 u30 30) u111 111),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u124 Z3097 124),(R Z7702 u111 111),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4648,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1282,(R Z5680 u48 48),Z1282,Z1282⟩,⟨(R Z2316 u46 46),(R Z6828 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3352⟩,⟨⟨Z543,(R (R Z5005 u15 15) u48 48),Z543,Z543⟩,⟨(R Z1470 u30 30),Z5856,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2690 u60 60),(R Z7094 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3632⟩,⟨⟨(R u78 Z700 78),(R (R (R Z5248 u23 23) u87 87) u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1782,(R Z6286 u116 116),Z1782,Z1782⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7440 u46 46),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4368,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1041 53),(R Z5474 u48 48),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u57 Z2089 57),(R Z6622 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7753 u30 30) u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),(R (R (R Z4922 u15 15) u23 23) u87 87),(R u40 (R u4 Z341 4) 40),(R u40 (R u4 Z341 4) 40)⟩,⟨Z1335,(R Z5732 u48 48),Z1335,Z1335⟩,⟨(R u78 Z2394 78),Z6889,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3390⟩,⟨⟨(R u68 Z580 68),(R Z5027 u15 15),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z6010,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u117 Z2738 117),(R Z7148 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3692⟩,⟨⟨(R Z755 u111 111),(R (R (R Z5268 u23 23) u87 87) u106 106),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1816,Z6350,Z1816,Z1816⟩,⟨(R u121 Z2933 121),(R (R Z7486 u111 111) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4513 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1116 86),(R Z5522 u106 106),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2195,(R (R Z6702 u111 111) u116 116),Z2195,Z2195⟩,⟨(R Z3232 u64 64),(R (R Z7814 u46 46) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4951 u15 15),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,(R (R Z5773 u48 48) u106 106),Z1375,Z1375⟩,⟨(R (R Z2505 u104 104) u111 111),(R Z6958 u64 64),(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,Z3470⟩,⟨⟨(R u78 Z631 78),(R Z5056 u15 15),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z6130 u30 30),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u53 Z2758 53),(R Z7244 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3738⟩,⟨⟨(R u65 Z851 65),(R (R Z5288 u23 23) u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z6422,Z1871,Z1871⟩,⟨(R u57 Z2954 57),(R Z7576 u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z4096 u15 15) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4222 u23 23) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z945,Z5362,Z945,Z945⟩,⟨(R Z1973 u104 104),(R Z6526 u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z3036 121),(R Z7665 u116 116),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4586 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1242 57),(R Z5571 u48 48),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,Z6779,Z2242,Z2242⟩,(R Z3314 u96 96)⟩,⟨⟨(R Z490 u106 106),(R Z4978 u15 15),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1422,Z5827,Z1422,Z1422⟩,⟨Z2623,Z7038,Z2623,Z2623⟩,Z3586⟩,⟨⟨(R u78 Z688 78),(R (R Z5221 u23 23) u87 87),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1729,(R Z6222 u111 111),Z1729,Z1729⟩,⟨(R u117 Z2835 117),Z7399,(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4291,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),(R Z5447 u48 48),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2029 u111 111),(R (R Z6566 u30 30) u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u124 (R Z3102 u116 116) 124),(R Z7714 u46 46),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R Z4668 u48 48),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R Z1311 u30 30),(R Z5688 u48 48),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2342 u111 111),(R Z6838 u64 64),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3359⟩,⟨⟨(R u4 Z548 4),(R (R Z5013 u15 15) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1474,Z5962,Z1474,Z1474⟩,⟨(R u53 Z2722 53),Z7111,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3639⟩,⟨⟨Z732,(R (R Z5253 u23 23) u87 87),Z732,Z732⟩,⟨Z1790,Z6302,Z1790,Z1790⟩,⟨(R u57 Z2914 57),(R Z7444 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4402,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5481 u48 48),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u121 Z2125 121),(R Z6638 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R (R Z7767 u30 30) u64 64) u111 111),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R (R Z4927 u15 15) u23 23) u87 87) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1339,(R Z5737 u48 48),Z1339,Z1339⟩,⟨Z2415,Z6902,Z2415,Z2415⟩,Z3417⟩,⟨⟨(R u68 Z589 68),(R Z5034 u15 15),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1553,(R Z6026 u64 64),Z1553,Z1553⟩,⟨(R u117 Z2742 117),(R (R Z7171 u64 64) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3712⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z5273 u23 23) u87 87) u106 106),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u40 (R u4 Z1825 4) 40),Z6370,(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u121 Z2938 121),(R Z7502 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4524,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1120 86),(R Z5535 u48 48),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2207,Z6724,Z2207,Z2207⟩,⟨Z3237,(R (R Z7831 u64 64) u111 111),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4956 u15 15) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R Z5788 u106 106),Z1384,Z1384⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6981 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3488⟩,⟨⟨(R u78 Z635 78),(R (R Z5197 u23 23) u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1623 32),Z6150,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2781 117),(R (R Z7289 u46 46) u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3753⟩,⟨⟨(R Z885 u22 22),(R (R (R Z5293 u23 23) u48 48) u87 87),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u117 Z1900 117),(R Z6442 u116 116),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7596 u30 30) u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩,(R Z4116 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4200 u23 23) u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z897 86),(R (R Z5302 u23 23) u87 87),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u117 Z1911 117),(R Z6478 u46 46),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2999,(R Z7640 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z174 68),Z4548,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1125 86),(R Z5547 u106 106),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2219,Z6740,Z2219,Z2219⟩,⟨(R Z3260 u111 111),(R (R (R Z7852 u64 64) u111 111) u116 116),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4962 u15 15),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,(R Z5801 u48 48),Z1390,Z1390⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7009,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3498⟩,⟨⟨Z641,(R (R Z5207 u23 23) u87 87),Z641,Z641⟩,⟨Z1659,Z6174,Z1659,Z1659⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7339 u46 46),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4234 u23 23) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u87 87),Z5396,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u40 Z1982 40),(R Z6541 u30 30),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u121 Z3041 121),(R Z7681 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4604,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u121 Z1270 121),(R Z5664 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u124 Z2274 124),(R Z6792 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3323⟩,⟨⟨(R Z518 u15 15),(R (R Z4995 u15 15) u48 48),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u124 Z1435 124),(R Z5841 u48 48),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2661 u116 116),Z7070,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3594⟩,⟨⟨(R u78 Z693 78),(R (R Z5227 u23 23) u87 87),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1750,(R Z6253 u30 30),Z1750,Z1750⟩,⟨Z2859,(R Z7420 u111 111),Z2859,Z2859⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4344 u48 48),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),Z5460,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u40 Z2046 40),(R Z6590 u111 111),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7734 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z330 u87 87),Z4703,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1320,Z5698,Z1320,Z1320⟩,⟨Z2376,(R Z6859 u46 46),Z2376,Z2376⟩,Z3378⟩,⟨⟨(R u4 Z560 4),(R (R Z5019 u15 15) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1498,Z5982,Z1498,Z1498⟩,⟨(R u53 Z2729 53),Z7119,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3647⟩,⟨⟨Z739,(R (R Z5260 u23 23) u87 87),Z739,Z739⟩,⟨Z1802,Z6318,Z1802,Z1802⟩,⟨(R u57 Z2922 57),(R Z7460 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4473 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1105 86),(R Z5490 u48 48),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z2157 u46 46),(R Z6678 u111 111),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3200,(R (R Z7795 u64 64) u111 111),Z3200,Z3200⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4933 u15 15) u23 23) u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1358,(R (R Z5754 u48 48) u106 106),Z1358,Z1358⟩,⟨Z2493,(R Z6929 u111 111),Z2493,Z2493⟩,Z3425⟩,⟨⟨Z619,(R Z5045 u15 15),Z619,Z619⟩,⟨Z1591,Z6070,Z1591,Z1591⟩,⟨(R u117 Z2748 117),Z7191,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3726⟩,⟨⟨(R u78 Z799 78),(R (R Z5279 u23 23) u87 87),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1834 4),(R Z6398 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 Z2943 121),(R Z7520 u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4211 u23 23) u87 87),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z908 86),(R (R Z5308 u23 23) u87 87),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1924,(R Z6491 u64 64),Z1924,Z1924⟩,⟨(R u57 Z3013 57),(R (R Z7650 u30 30) u116 116),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4557 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1182,Z5558,Z1182,Z1182⟩,⟨Z2235,Z6749,Z2235,Z2235⟩,Z3293⟩,⟨⟨Z440,(R Z4968 u15 15),Z440,Z440⟩,⟨Z1394,Z5813,Z1394,Z1394⟩,⟨Z2582,(R Z7021 u64 64),Z2582,Z2582⟩,Z3506⟩,⟨⟨(R u78 Z681 78),(R (R (R Z5212 u23 23) u87 87) u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1694 65),(R Z6193 u30 30),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2807 53),(R (R Z7361 u30 30) u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4249 u23 23) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,(R Z5421 u106 106),Z970,Z970⟩,⟨Z2016,(R (R Z6553 u30 30) u46 46),Z2016,Z2016⟩,⟨(R u124 Z3090 124),(R (R Z7687 u64 64) u116 116),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4620,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u121 Z1277 121),(R Z5671 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u124 Z2287 124),Z6818,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3339⟩,⟨⟨Z538,(R Z5001 u15 15),Z538,Z538⟩,⟨Z1461,(R Z5848 u48 48),Z1461,Z1461⟩,⟨Z2673,(R Z7080 u116 116),Z2673,Z2673⟩,Z3617⟩,⟨⟨(R u78 Z697 78),(R (R Z5233 u23 23) u87 87),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R Z1763 u106 106),Z6266,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2894,(R Z7431 u111 111),Z2894,Z2894⟩,Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4365,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5469 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R u40 Z2056 40) u48 48),Z6610,(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7740 u30 30) u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4720,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1328,Z5724,Z1328,Z1328⟩,⟨Z2388,(R (R Z6880 u46 46) u64 64),Z2388,Z2388⟩,Z3385⟩,⟨⟨(R u4 Z566 4),(R Z5023 u15 15),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5994,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u53 Z2735 53),(R Z7128 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3689⟩,⟨⟨Z748,(R (R Z5264 u23 23) u87 87),Z748,Z748⟩,⟨Z1813,(R Z6338 u111 111),Z1813,Z1813⟩,⟨(R u121 Z2930 121),(R Z7473 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4489,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1113 86),Z5502,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z2162 u46 46),(R (R Z6694 u46 46) u116 116),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3208,(R Z7802 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4942 u15 15) u106 106),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1372,(R Z5760 u106 106),Z1372,Z1372⟩,⟨(R (R Z2502 u104 104) u111 111),Z6939,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,Z3445⟩,⟨⟨(R u78 Z627 78),(R Z5050 u15 15),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R (R Z1601 u87 87) u96 96),Z6110,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u117 Z2752 117),Z7220,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3733⟩,⟨⟨(R u1 Z828 1),(R (R Z5284 u23 23) u87 87),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u68 Z1848 68),(R Z6410 u30 30),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2951 57),Z7567,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R Z4084 u15 15) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4218 u23 23) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u23 23),(R Z5353 u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1968,Z6498,Z1968,Z1968⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7658 u116 116),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4567 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5566 u48 48),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2239,Z6767,Z2239,Z2239⟩,(R u124 Z3301 124)⟩,⟨⟨(R Z466 u14 14),(R Z4973 u15 15),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u32 Z1405 32),(R Z5821 u48 48),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2610 u116 116),(R (R Z7033 u46 46) u64 64),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3570⟩,⟨⟨(R u78 Z685 78),(R (R Z5217 u23 23) u87 87),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1706,Z6206,Z1706,Z1706⟩,⟨(R u53 Z2820 53),(R (R Z7394 u46 46) u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3795⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4256,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),Z5429,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2026 u104 104),(R (R Z6561 u30 30) u116 116),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u124 (R Z3099 u116 116) 124),(R Z7703 u116 116),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨Z281,(R Z4651 u48 48),Z281,Z281⟩,⟨Z1288,Z5683,Z1288,Z1288⟩,⟨(R Z2318 u46 46),Z6830,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3353⟩,⟨⟨Z544,(R Z5008 u15 15),Z544,Z544⟩,⟨(R Z1471 u30 30),(R Z5914 u30 30),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2691 u60 60),Z7107,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3633⟩,⟨⟨(R u78 Z701 78),(R (R Z5249 u23 23) u87 87),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1787,(R Z6290 u64 64),Z1787,Z1787⟩,⟨(R Z2909 u104 104),(R Z7441 u111 111),(R Z2909 u104 104),(R Z2909 u104 104)⟩,Z3840⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4380,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u53 Z1043 53),Z5475,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u57 Z2095 57),(R Z6626 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7759 u30 30) u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4923 u15 15) u23 23) u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1336,(R Z5733 u48 48),Z1336,Z1336⟩,⟨(R Z2395 u106 106),Z6894,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3412⟩,⟨⟨(R u68 Z581 68),(R Z5028 u15 15),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u86 Z1544 86),(R Z6014 u46 46),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u117 Z2739 117),(R Z7151 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3696⟩,⟨⟨(R Z756 u111 111),(R (R (R Z5269 u23 23) u87 87) u106 106),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1817,Z6358,Z1817,Z1817⟩,⟨(R u121 Z2934 121),(R (R Z7487 u64 64) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4516 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1117 86),(R Z5525 u48 48),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2196,(R (R Z6706 u64 64) u111 111),Z2196,Z2196⟩,⟨(R Z3233 u64 64),(R (R Z7817 u64 64) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4952 u15 15),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1377,(R Z5778 u106 106),Z1377,Z1377⟩,⟨(R Z2506 u104 104),Z6964,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3471⟩,⟨⟨(R u78 Z632 78),(R (R Z5193 u23 23) u87 87),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1611 32),Z6134,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2759 53),(R Z7246 u116 116),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3739⟩,⟨⟨(R u65 Z854 65),(R (R Z5290 u23 23) u87 87),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1874 53),Z6430,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2955 57),(R Z7577 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4103 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4226 u23 23) u48 48) u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z947,(R Z5366 u48 48),Z947,Z947⟩,⟨(R Z1974 u104 104),(R Z6533 u30 30),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z3037 121),(R Z7666 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4588 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1248 57),Z5576,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2264 u48 48),Z6780,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3317⟩,⟨⟨Z493,(R Z4991 u15 15),Z493,Z493⟩,⟨Z1423,Z5831,Z1423,Z1423⟩,⟨Z2639,Z7042,Z2639,Z2639⟩,Z3587⟩,⟨⟨(R u78 Z689 78),(R (R Z5223 u23 23) u87 87),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1734,(R Z6226 u116 116),Z1734,Z1734⟩,⟨(R u117 Z2843 117),Z7403,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4292,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),Z5448,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u40 Z2033 40),(R (R Z6567 u30 30) u64 64),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u124 (R Z3103 u116 116) 124),(R (R Z7727 u46 46) u111 111),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨Z316,(R Z4669 u48 48),Z316,Z316⟩,⟨(R Z1313 u30 30),(R Z5689 u48 48),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2344 u111 111),(R Z6839 u30 30),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3372⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5014 u15 15) u48 48) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1476,Z5966,Z1476,Z1476⟩,⟨(R u53 Z2724 53),(R Z7114 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3641⟩,⟨⟨Z733,(R (R Z5256 u23 23) u87 87),Z733,Z733⟩,⟨Z1792,Z6306,Z1792,Z1792⟩,⟨(R u57 Z2917 57),(R (R Z7451 u30 30) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4405,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),Z5484,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2126 121),(R Z6642 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z7768 u30 30) u64 64) u116 116),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),(R (R (R Z4928 u15 15) u23 23) u87 87),(R u40 (R u4 Z352 4) 40),(R u40 (R u4 Z352 4) 40)⟩,⟨Z1340,Z5738,Z1340,Z1340⟩,⟨Z2418,Z6904,Z2418,Z2418⟩,Z3418⟩,⟨⟨(R u68 Z590 68),(R Z5035 u15 15),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1554 32),(R Z6028 u64 64),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u117 Z2743 117),(R (R Z7172 u64 64) u116 116),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3713⟩,⟨⟨(R u78 Z785 78),(R (R (R Z5275 u23 23) u87 87) u106 106),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u4 Z1827 4),Z6374,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 Z2939 121),(R Z7508 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3926⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4528 u48 48),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1121 86),Z5538,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2208,(R Z6727 u46 46),Z2208,Z2208⟩,⟨Z3244,(R (R Z7832 u64 64) u116 116),Z3244,Z3244⟩⟩,⟨⟨(R u65 Z421 65),(R Z4957 u15 15),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,(R Z5789 u48 48),Z1386,Z1386⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6988 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3489⟩,⟨⟨Z637,(R (R (R Z5198 u23 23) u87 87) u106 106),Z637,Z637⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z6154 u46 46),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u117 Z2782 117),(R (R Z7292 u64 64) u116 116),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3754⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5294 u23 23) u48 48) u87 87),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u117 Z1903 117),(R Z6446 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7627 u46 46) u111 111),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩,(R Z4119 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4206 u23 23) u87 87),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z899,(R (R Z5303 u23 23) u87 87),Z899,Z899⟩,⟨(R u117 Z1913 117),(R Z6486 u116 116),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z3010 57),(R Z7641 u116 116),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z175,Z4552,Z175,Z175⟩,⟨(R u86 Z1126 86),(R Z5550 u106 106),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2224,(R Z6744 u46 46),Z2224,Z2224⟩,(R Z3261 u111 111)⟩,⟨⟨(R u65 Z430 65),(R Z4964 u15 15),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,Z5806,Z1391,Z1391⟩,⟨Z2560,(R Z7013 u111 111),Z2560,Z2560⟩,Z3500⟩,⟨⟨Z651,(R (R Z5208 u23 23) u87 87),Z651,Z651⟩,⟨(R u1 Z1663 1),Z6178,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2787 117),(R Z7342 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4238 u23 23) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z967,(R Z5399 u48 48),Z967,Z967⟩,⟨(R u40 Z1984 40),(R Z6542 u30 30),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u124 Z3084 124),(R (R Z7682 u46 46) u111 111),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z250 u14 14),Z4605,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1271 121),(R (R Z5665 u48 48) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u124 Z2276 124),(R Z6803 u111 111),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3327⟩,⟨⟨Z531,(R Z4997 u15 15),Z531,Z531⟩,⟨(R u124 Z1436 124),(R Z5842 u48 48),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2663 u116 116),Z7071,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3596⟩,⟨⟨(R u78 Z694 78),(R (R (R Z5228 u23 23) u48 48) u87 87),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R Z1760 u106 106),(R Z6254 u30 30),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u40 Z2865 40),(R Z7422 u64 64),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4346,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),Z5463,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z6594 u116 116),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7736 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z332 u87 87),Z4706,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1322,(R Z5716 u106 106),Z1322,Z1322⟩,⟨(R u78 Z2378 78),(R Z6861 u116 116),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3380⟩,⟨⟨(R u4 Z561 4),(R (R Z5020 u15 15) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1499,Z5986,Z1499,Z1499⟩,⟨(R u53 Z2731 53),(R Z7124 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3649⟩,⟨⟨Z742,(R (R (R Z5261 u23 23) u48 48) u87 87),Z742,Z742⟩,⟨Z1803,Z6322,Z1803,Z1803⟩,⟨(R u57 Z2927 57),(R Z7466 u116 116),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4477,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u86 Z1107 86),(R Z5493 u48 48),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z2158 u46 46),(R Z6682 u116 116),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3205,(R (R Z7796 u64 64) u116 116),Z3205,Z3205⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4935 u15 15) u23 23) u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1364,(R Z5755 u106 106),Z1364,Z1364⟩,⟨Z2496,Z6934,Z2496,Z2496⟩,Z3427⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5046 u15 15),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1595,(R Z6086 u46 46),Z1595,Z1595⟩,⟨(R u117 Z2749 117),(R Z7198 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3727⟩,⟨⟨(R Z809 u96 96),(R (R Z5280 u23 23) u87 87),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u40 (R u4 Z1836 4) 40),Z6402,(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R u121 Z2944 121),(R (R Z7530 u30 30) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R (R Z4054 u15 15) u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4212 u23 23) u87 87),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z914,(R (R Z5309 u23 23) u87 87),Z914,Z914⟩,⟨(R u40 Z1937 40),(R Z6492 u64 64),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z3014 57),(R (R Z7651 u30 30) u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4560 u106 106),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R (R Z1205 u22 22) u23 23),(R Z5559 u48 48),(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩,⟨(R Z2236 u111 111),Z6752,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u124 Z3295 124)⟩,⟨⟨(R Z461 u14 14),(R (R Z4969 u15 15) u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1395 32),(R Z5817 u48 48),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2585,(R Z7030 u64 64),Z2585,Z2585⟩,Z3550⟩,⟨⟨(R u78 Z682 78),(R (R Z5213 u23 23) u87 87),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u65 Z1698 65),(R Z6194 u30 30),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2808 53),(R Z7376 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3789⟩⟩,⟨⟨⟨Z35,(R (R Z4250 u23 23) u87 87),Z35,Z35⟩,⟨(R u4 Z973 4),Z5423,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2022,(R (R Z6554 u30 30) u46 46),Z2022,Z2022⟩,⟨(R u124 Z3091 124),(R (R Z7695 u30 30) u116 116),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4624 u48 48),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u121 Z1279 121),Z5676,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2290 u106 106),Z6821,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3341⟩,⟨⟨Z540,(R (R Z5002 u15 15) u106 106),Z540,Z540⟩,⟨Z1464,(R Z5849 u48 48),Z1464,Z1464⟩,⟨Z2679,(R Z7081 u64 64),Z2679,Z2679⟩,Z3619⟩,⟨⟨(R u78 Z698 78),(R (R Z5234 u23 23) u87 87),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1764 u106 106),Z6274,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7432 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4366,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1018 u116 116),(R Z5472 u106 106),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z2083,(R Z6614 u46 46),Z2083,Z2083⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7744 u30 30) u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4732,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1330,(R Z5725 u48 48),Z1330,Z1330⟩,⟨(R u78 Z2389 78),(R (R Z6882 u64 64) u111 111),(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3386⟩,⟨⟨(R u68 Z574 68),(R Z5024 u15 15),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u86 Z1535 86),Z5998,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u53 Z2736 53),(R (R Z7133 u30 30) u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3690⟩,⟨⟨(R Z753 u111 111),(R (R Z5266 u23 23) u87 87),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1814,(R Z6342 u116 116),Z1814,Z1814⟩,⟨(R u121 Z2931 121),(R (R Z7484 u46 46) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4497,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1114 86),Z5505,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2189,(R (R Z6698 u46 46) u64 64),Z2189,Z2189⟩,⟨Z3209,(R Z7810 u116 116),Z3209,Z3209⟩⟩,⟨⟨Z387,(R Z4947 u15 15),Z387,Z387⟩,⟨Z1373,(R Z5767 u106 106),Z1373,Z1373⟩,⟨(R Z2503 u111 111),(R Z6942 u46 46),(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3446⟩,⟨⟨(R u78 Z628 78),(R Z5052 u15 15),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1602 u96 96),Z6118,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u53 Z2755 53),(R Z7234 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3735⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5285 u23 23) u48 48) u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),Z6414,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2952 57),Z7571,(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4092 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4219 u23 23) u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,(R Z5356 u48 48),Z941,Z941⟩,⟨(R Z1971 u104 104),Z6502,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7659 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4573 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1235,(R Z5568 u48 48),Z1235,Z1235⟩,⟨(R Z2240 u111 111),(R Z6776 u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u78 Z472 78),(R Z4975 u15 15),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 Z1406 32),(R Z5822 u48 48),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2611,(R (R Z7035 u64 64) u111 111),Z2611,Z2611⟩,Z3575⟩,⟨⟨(R u78 Z686 78),(R (R Z5218 u23 23) u87 87),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1712,Z6214,Z1712,Z1712⟩,⟨(R u117 Z2833 117),(R (R Z7396 u64 64) u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3797⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4273 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),(R Z5444 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z6562 u30 30) u116 116),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z7704 u64 64),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z4652 u48 48),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1302,Z5686,Z1302,Z1302⟩,⟨(R Z2320 u46 46),(R Z6836 u111 111),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3355⟩,⟨⟨Z545,(R Z5010 u15 15),Z545,Z545⟩,⟨(R Z1472 u30 30),Z5954,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2692 u60 60),(R Z7108 u30 30),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3635⟩,⟨⟨(R u78 Z702 78),(R (R Z5250 u23 23) u87 87),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1788,Z6294,Z1788,Z1788⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z7442 u116 116),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩,Z3841⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4381 u106 106),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5476,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u121 Z2121 121),(R Z6628 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7762 u30 30) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4925 u15 15) u23 23) u87 87),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1337,(R Z5734 u48 48),Z1337,Z1337⟩,⟨Z2412,(R Z6898 u111 111),Z2412,Z2412⟩,Z3413⟩,⟨⟨(R u68 Z586 68),(R (R Z5029 u15 15) u48 48),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u78 Z1545 78),(R Z6018 u111 111),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u117 Z2740 117),(R Z7155 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3707⟩,⟨⟨(R Z757 u111 111),(R (R (R (R Z5270 u23 23) u48 48) u87 87) u106 106),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1818,(R Z6361 u30 30),Z1818,Z1818⟩,⟨(R u121 Z2936 121),(R (R Z7488 u64 64) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4517,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1118 86),Z5528,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2198,(R (R Z6710 u64 64) u116 116),Z2198,Z2198⟩,⟨(R Z3234 u64 64),(R (R Z7827 u46 46) u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4954 u15 15),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1378,(R Z5782 u106 106),Z1378,Z1378⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6970 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3472⟩,⟨⟨(R u78 Z633 78),(R (R Z5194 u23 23) u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1612 32),Z6138,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2761 53),(R (R Z7256 u30 30) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3741⟩,⟨⟨Z859,(R (R Z5291 u23 23) u87 87),Z859,Z859⟩,⟨(R u53 Z1879 53),(R Z6434 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2956 57),(R Z7586 u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4106 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4228 u23 23) u48 48) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z952,(R Z5374 u106 106),Z952,Z952⟩,⟨Z1975,(R Z6534 u30 30),Z1975,Z1975⟩,⟨(R u121 Z3038 121),(R Z7669 u46 46),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4592,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1250 57),Z5583,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2266 u60 60),Z6781,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3318⟩,⟨⟨(R Z514 u15 15),(R (R Z4992 u15 15) u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u124 Z1424 124),Z5837,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2658,(R Z7052 u64 64),Z2658,Z2658⟩,Z3589⟩,⟨⟨(R u78 Z690 78),(R (R Z5224 u23 23) u87 87),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1735,Z6234,Z1735,Z1735⟩,⟨(R u117 Z2844 117),(R Z7408 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4297,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),Z5450,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u40 Z2036 40),(R (R Z6568 u30 30) u64 64),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u124 (R Z3104 u116 116) 124),(R (R Z7728 u46 46) u116 116),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨Z322,(R Z4672 u48 48),Z322,Z322⟩,⟨Z1316,(R Z5691 u48 48),Z1316,Z1316⟩,⟨(R Z2345 u111 111),(R (R Z6844 u30 30) u46 46),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3373⟩,⟨⟨(R u4 Z554 4),(R (R Z5015 u15 15) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1495,Z5970,Z1495,Z1495⟩,⟨(R u53 Z2725 53),(R Z7115 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3642⟩,⟨⟨Z734,(R (R Z5257 u23 23) u87 87),Z734,Z734⟩,⟨Z1796,(R Z6309 u30 30),Z1796,Z1796⟩,⟨(R u57 Z2918 57),(R (R Z7452 u30 30) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4417,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),Z5487,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2128 121),(R Z6646 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3196,(R Z7775 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),(R (R (R Z4929 u15 15) u23 23) u87 87),(R u40 (R u4 Z353 4) 40),(R u40 (R u4 Z353 4) 40)⟩,⟨Z1341,Z5739,Z1341,Z1341⟩,⟨(R (R Z2425 u15 15) u48 48),Z6910,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3420⟩,⟨⟨(R u68 Z592 68),(R (R Z5038 u15 15) u48 48),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1557 32),Z6042,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u117 Z2744 117),Z7176,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3715⟩,⟨⟨(R u78 Z786 78),(R (R (R Z5276 u23 23) u87 87) u106 106),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u4 Z1828 4),Z6382,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 Z2940 121),(R Z7510 u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z3934 u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4537,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1122 86),(R Z5542 u106 106),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2210,Z6733,Z2210,Z2210⟩,⟨Z3246,(R (R (R Z7849 u46 46) u111 111) u116 116),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z422 65),(R Z4958 u15 15),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,Z5792,Z1387,Z1387⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6991 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3491⟩,⟨⟨Z638,(R (R (R Z5201 u23 23) u48 48) u87 87),Z638,Z638⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z6158 u111 111),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7295,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3756⟩,⟨⟨Z888,(R (R (R Z5296 u23 23) u48 48) u87 87),Z888,Z888⟩,⟨(R u117 Z1905 117),(R Z6453 u30 30),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2977 121),(R Z7633 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R (R Z4190 u23 23) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26460 ok26460)
