import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s39537 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244337) (lf 999907979665391648) (lf 155653)) (node (lf 105014032031887) (lf 1035930177802911802) (lf 105014032031887) (lf 105014032031887)) (node (lf 127007486189767) (lf 7896134304032744914996) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076843046387410583718) (lf 127558584074344) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1646761) (lf 3490145) (lf 12617973852) (lf 1646761)) (node (lf 2751782949) (lf 837756396002181150) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323533) (lf 8412697184591615311930) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958063) (lf 140750240186380) (lf 1958063) (lf 1958063))) (node (node (lf 11879456909) (lf 86870478733342) (lf 1153035867104346182) (lf 11879456909)) (node (lf 8781505959783715618958) (lf 9371972897029367824414) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564352197) (lf 140752723214348) (lf 14564352197) (lf 14564352197)) (node (lf 2072821) (lf 999917874062229518) (lf 2072821) (lf 2072821))) (node (node (lf 12416393365) (lf 927837189810274350) (lf 12416393365) (lf 12416393365)) (node (lf 103916399648939) (lf 1144052852273938476) (lf 103916399648939) (lf 103916399648939)) (node (lf 1126021967331868826) (lf 124807321747488) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17249067261) (lf 1153030366324899862) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1335431) (lf 3440955) (lf 972878685588357156) (lf 1335431)) (node (lf 270361) (lf 1135019265209892940) (lf 270361) (lf 270361)) (node (lf 5436416069) (lf 927843783054671926) (lf 5436416069) (lf 5436416069)) (node (lf 893027) (lf 140752723673156) (lf 893027) (lf 893027))) (node (node (lf 13624270987) (lf 3309929) (lf 972886383511928902) (lf 13624270987)) (node (lf 8560118009301034123428) (lf 9297942726354516951070) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12322920480632667160590) (lf 9298122895628379537484) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17248919729) (lf 7305586271203111387150) (lf 17248919729) (lf 17248919729))) (node (node (lf 14161191059) (lf 1035914784774340638) (lf 140751984623704) (lf 14161191059)) (node (lf 3959873587) (lf 927840484519739436) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 1044959917650018318) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783975) (lf 104465953882132) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627475) (lf 837768490630152199) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866527) (lf 7527109347266800336942) (lf 140200551866527) (lf 140200551866527)) (node (lf 122609976598687) (lf 1022431475628900388) (lf 122609976598687) (lf 122609976598687)) (node (lf 3293449) (lf 104465953931290) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1351813) (lf 3211591) (lf 140749837746214) (lf 1351813)) (node (lf 29140078338083) (lf 981902375437156438) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663051) (lf 1035941170838618166) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 140752723837016) (lf 1958115) (lf 1958115))) (node (node (lf 81604190059559036492267526) (lf 3424633) (lf 140750643232836) (lf 81604190059559036492267526)) (node (lf 24741897609229) (lf 1134993975837900830) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781587041621250719886) (lf 9298140915524447191126) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974947) (lf 999889286759481358) (lf 974947) (lf 974947))) (node (node (lf 1253525) (lf 102263641554988) (lf 1253525) (lf 1253525)) (node (lf 103915996995749) (lf 927843783054671916) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609976631495) (lf 140754333892628) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089211) (lf 855771900197208086) (lf 2089211) (lf 2089211))) (node (node (lf 12684845205) (lf 1144013270459334708) (lf 12684845205) (lf 12684845205)) (node (lf 13624713411) (lf 8412679163596036030510) (lf 13624713411) (lf 13624713411)) (node (lf 1585317652275527712) (lf 1044959919260631078) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3293461) (lf 1153012774809681952) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598041) (lf 3424599) (lf 140750240481328) (lf 598041)) (node (lf 56628540153895) (lf 1035953267681312868) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 7600977394952135344186) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941733) (lf 846764700271378444) (lf 1941733) (lf 1941733))) (node (node (lf 1187857) (lf 3408255) (lf 114361960726608) (lf 1187857)) (node (lf 97318524510351) (lf 9371864810638310735902) (lf 97318524510351) (lf 97318524510351)) (node (lf 941365585509941392) (lf 1022399588180606988) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023603) (lf 104466222268430) (lf 2023603) (lf 2023603))) (node (node (lf 7895918115861830975622) (lf 138547525812268) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437512780695877238806) (lf 1135020364117164076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564384969) (lf 140754333909014) (lf 14564384969) (lf 14564384969)) (node (lf 1720444884832141422) (lf 1044936278686892054) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 17044242358287) (lf 138547525812278) (lf 17044242358287) (lf 17044242358287)) (node (lf 13758963909) (lf 1035926877187260468) (lf 13758963909) (lf 13758963909)) (node (lf 8707908163813707907236) (lf 15235268792) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227941) (lf 936852087324147744) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3391797) (lf 1153035864554209312) (lf 155659)) (node (lf 122606218043535) (lf 1135009369605242938) (lf 122606218043535) (lf 122606218043535)) (node (lf 127008023044291) (lf 8412679166894570913844) (lf 127008023044291) (lf 127008023044291)) (node (lf 7047274569) (lf 124808529952848) (lf 7047274569) (lf 7047274569))) (node (node (lf 1812045835) (lf 3391845) (lf 107764891713604) (lf 1812045835)) (node (lf 7046766629) (lf 981871586225520670) (lf 7046766629) (lf 7046766629)) (node (lf 8707800064226900869260) (lf 8486529196882861523002) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718415) (lf 1153040261258608652) (lf 17114718415) (lf 17114718415))) (node (node (lf 14027202705) (lf 918821194462494750) (lf 140750776664134) (lf 14027202705)) (node (lf 3288719401) (lf 95661135872044) (lf 3288719401) (lf 3288719401)) (node (lf 14564237461) (lf 1022408384407977998) (lf 14564237461) (lf 14564237461)) (node (lf 2007221) (lf 1044957168870948878) (lf 2007221) (lf 2007221))) (node (node (lf 14564139161) (lf 1026916381612605486) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029098) (lf 8043591159733843034158) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241869901) (lf 1022435873407041568) (lf 6241869901) (lf 6241869901)) (node (lf 3227907) (lf 999917874599100438) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3350935) (lf 140750106165284) (lf 1597579)) (node (lf 88521290481808) (lf 963883578881130574) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047094345) (lf 1035930175722176566) (lf 7047094345) (lf 7047094345)) (node (lf 909411) (lf 124809469542470) (lf 909411) (lf 909411))) (node (node (lf 1155085) (lf 3457387) (lf 114361558073424) (lf 1155085)) (node (lf 3959791659) (lf 7600869293167915466782) (lf 3959791659) (lf 3959791659)) (node (lf 122609573945543) (lf 9371927886321861476428) (lf 122609573945543) (lf 122609573945543)) (node (lf 15638077617) (lf 1153003977508569102) (lf 15638077617) (lf 15638077617))) (node (node (lf 12013756563) (lf 1134993976576671774) (lf 140753058463836) (lf 12013756563)) (node (lf 12148170915) (lf 1135006070465789996) (lf 12148170915) (lf 12148170915)) (node (lf 103367511405016791359471638) (lf 1022405086275698708) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852597337) (lf 140750106034196) (lf 7852597337) (lf 7852597337))) (node (node (lf 14698373275) (lf 927840488210939956) (lf 14698373275) (lf 14698373275)) (node (lf 139650796044446) (lf 8412553062806469427246) (lf 139650796044446) (lf 139650796044446)) (node (lf 1004422578034032798) (lf 1044959919126413348) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244301) (lf 140750106083354) (lf 3244301) (lf 3244301)))) (node (node (node (lf 188423) (lf 3440973) (lf 1153030367398641702) (lf 188423)) (node (lf 55528894308389) (lf 1035945571099918422) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107521035) (lf 1035945568885194806) (lf 6107521035) (lf 6107521035)) (node (lf 1859787) (lf 127558584352872) (lf 1859787) (lf 1859787))) (node (node (lf 81605370723245044522893318) (lf 3539321) (lf 114361826508880) (lf 81605370723245044522893318)) (node (lf 11068532859376786292748) (lf 7896044219945569435678) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1712209) (lf 9372081014206750490710) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 747675609643401230) (lf 811091) (lf 811091))) (node (node (lf 30238650343447) (lf 113258757996588) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973625493) (lf 1035930175722176556) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068439) (lf 1022408384944848918) (lf 135804653068439) (lf 135804653068439)) (node (lf 68727329366109) (lf 999887088273063958) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12684894349) (lf 102263641554998) (lf 12684894349) (lf 12684894349)) (node (lf 8338874188302428700867) (lf 8412697177994545545262) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 1022431476434206768) (lf 1892579) (lf 1892579)) (node (lf 3227927) (lf 999895885037305888) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253511) (lf 3359067) (lf 999913478297354288) (lf 1253511)) (node (lf 88858040197222780681601030) (lf 1144039658604183652) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132727140365) (lf 8486421110491804434490) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906676941) (lf 7674584201973245181964) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957263) (lf 3539327) (lf 140751985426520) (lf 5435957263)) (node (lf 131404458762415) (lf 8486430102297896402974) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839151123) (lf 1022408384273760268) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 936853185627815950) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 139647037456428) (lf 1253401) (lf 1253401)) (node (lf 101716906541208) (lf 1035945568885194796) (lf 101716906541208) (lf 101716906541208)) (node (lf 51133398278171) (lf 1022425977399590938) (lf 51133398278171) (lf 51133398278171)) (node (lf 141304358953199) (lf 140750106050582) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88521357615255) (lf 918836587625283642) (lf 88521357615255) (lf 88521357615255)) (node (lf 8412634141899923931268) (lf 7600896326860307644468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616103) (lf 12348842076) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227943) (lf 140750106132512) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548883) (lf 3359031) (lf 140748226527264) (lf 548883)) (node (lf 8191075032088930599054) (lf 1144016568994218042) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486466154191170060422) (lf 8486484157588052852788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282128667113555558440) (lf 17181728958) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2885902347) (lf 3539301) (lf 12752191580) (lf 2885902347)) (node (lf 12416524455) (lf 1144001175226777630) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 9371981919621785370682) (lf 1695823) (lf 1695823)) (node (lf 16040927441) (lf 828743704826249230) (lf 16040927441) (lf 16040927441))) (node (node (lf 5570207763) (lf 963857190736281630) (lf 999917878491414608) (lf 5570207763)) (node (lf 11215841098488869093392) (lf 963865983540641836) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 118761350267028) (lf 124807321600014) (lf 118761350267028) (lf 118761350267028)) (node (lf 974935) (lf 1153003977911222292) (lf 974935) (lf 974935))) (node (node (lf 10404224882845061103626) (lf 1135002772669693998) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9224227823600260169882) (lf 918829986595913774) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1567320846287716428) (lf 140752723378208) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3416479) (lf 140752387751958) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 140748494962724) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 1026933973664432206) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 963882476215304246) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 124809469624400) (lf 811051) (lf 811051))) (node (node (lf 9887797121270329483268) (lf 3359091) (lf 1044953873154637912) (lf 9887797121270329483268)) (node (lf 3959775267) (lf 9371756724247253647390) (lf 3959775267) (lf 3959775267)) (node (lf 122609439695047) (lf 9372081008709192351820) (lf 122609439695047) (lf 122609439695047)) (node (lf 1071986469257216176) (lf 6493974567954688507918) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1243006692703223812) (lf 95666571690028) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 837768498751226002) (lf 113254932594732) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441748167) (lf 124806918995988) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693418338862825560) (lf 1153040261795479572) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 120407194820747) (lf 981883683873701940) (lf 120407194820747) (lf 120407194820747)) (node (lf 21475229728) (lf 7896125293534955274286) (lf 21475229728) (lf 21475229728)) (node (lf 6241853521) (lf 101166210834470) (lf 6241853521) (lf 6241853521)) (node (lf 3211535) (lf 140747823874074) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1237127) (lf 3440975) (lf 140748629180454) (lf 1237127)) (node (lf 125906229436579) (lf 1026940570734198874) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758980235) (lf 1035947767908483126) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023323630321834) (lf 5903597691702104670220) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 113810124955787) (lf 3391869) (lf 122060287737944) (lf 113810124955787)) (node (lf 61026184060967) (lf 9297996769550045495326) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436448841) (lf 9298194960918998990938) (lf 5436448841) (lf 5436448841)) (node (lf 2023669) (lf 1153018271159943182) (lf 2023669) (lf 2023669))) (node (node (lf 47832446984211) (lf 119855693643820) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424759956) (lf 963882476215304236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 1022424877619511318) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436586065690716) (lf 999890386807996438) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 103364831690900) (lf 113258757996598) (lf 103364831690900) (lf 103364831690900)) (node (lf 11953832472922519257092) (lf 9298194936729743179822) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731139018789) (lf 1044959919931719728) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162395) (lf 882806692772347936) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253509) (lf 3490139) (lf 122057602596912) (lf 1253509)) (node (lf 96218610196643) (lf 1144040758115811430) (lf 96218610196643) (lf 96218610196643)) (node (lf 100344827939109294114947140) (lf 8486430117691059191866) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927759) (lf 103366442188812) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288604689) (lf 138547525812229) (lf 140753059168360) (lf 3288604689)) (node (lf 105015105904783) (lf 8412679154799943008286) (lf 105015105904783) (lf 105015105904783)) (node (lf 1794259) (lf 124807321583628) (lf 1794259) (lf 1794259)) (node (lf 2007157) (lf 140750240202766) (lf 2007157) (lf 2007157))) (node (node (lf 2214797333) (lf 95661135872007) (lf 2214797333) (lf 2214797333)) (node (lf 1414197357163462698) (lf 1035947767908483116) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 12765696388745191309338) (lf 1044959918455324698) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 141304358756543) (lf 1044939577221775382) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88521357582479) (lf 963872583764852794) (lf 88521357582479) (lf 88521357582479)) (node (lf 47834057990211) (lf 8486340042399976734772) (lf 47834057990211) (lf 47834057990211)) (node (lf 108203214782563847118798886) (lf 15235530936) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375405) (lf 104464342810656) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1153018272636338212) (lf 1335429)) (node (lf 8191210140077751713934) (lf 981896878013235276) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4899528773) (lf 9371972909123995729972) (lf 4899528773) (lf 4899528773)) (node (lf 15638241481) (lf 1022435875822960708) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476770955) (lf 3457383) (lf 107764488306756) (lf 11476770955)) (node (lf 15637749925) (lf 7527055295275178770462) (lf 15637749925) (lf 15637749925)) (node (lf 12322920481182758551622) (lf 9298086866831360507980) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17248919785) (lf 1153002877996924942) (lf 17248919785) (lf 17248919785))) (node (node (lf 5570256915) (lf 1026907585385365534) (lf 1044957173300133968) (lf 5570256915)) (node (lf 1466419) (lf 1144009971319816236) (lf 1466419) (lf 1466419)) (node (lf 134154915709076) (lf 1022431474152505358) (lf 134154915709076) (lf 134154915709076)) (node (lf 8523800631) (lf 7674566191972782178324) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579283) (lf 98964972421172) (lf 10671579283) (lf 10671579283)) (node (lf 16980091061) (lf 1026916379263418414) (lf 16980091061) (lf 16980091061)) (node (lf 140202699612367) (lf 124806919127076) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178761) (lf 999887088541499418) (lf 3178761) (lf 3178761)))) (node (node (node (lf 303109) (lf 3227973) (lf 891813892429758502) (lf 303109)) (node (lf 12013854883) (lf 1135020364855738446) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 1144026463994478646) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 122060287008856) (lf 1941731) (lf 1941731))) (node (node (lf 1171471) (lf 3539315) (lf 17181376604) (lf 1171471)) (node (lf 11745452171) (lf 963857187447685150) (lf 11745452171) (lf 11745452171)) (node (lf 131405532684431) (lf 9298140911126400680014) (lf 131405532684431) (lf 131405532684431)) (node (lf 974965) (lf 720654011879129102) (lf 974965) (lf 974965))) (node (node (lf 12147925139) (lf 98965106622508) (lf 12147925139) (lf 12147925139)) (node (lf 11363716796102272647188) (lf 126450682740780) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610110881943) (lf 124804502618132) (lf 122610110881943) (lf 122610110881943)) (node (lf 1040507) (lf 855768601662275606) (lf 1040507) (lf 1040507))) (node (node (lf 10805797013) (lf 1035926879402246196) (lf 10805797013) (lf 10805797013)) (node (lf 4765294659) (lf 7896134300734210031662) (lf 4765294659) (lf 4765294659)) (node (lf 193520221225040) (lf 1022425978204897318) (lf 193520221225040) (lf 193520221225040)) (node (lf 3178773) (lf 738678305993293856) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335877) (lf 3211601) (lf 122058140155952) (lf 335877)) (node (lf 1026919682161262724) (lf 1135026961925505114) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14698504387) (lf 1144039658134208566) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 6051198665889813790732) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600770206283894702214) (lf 3506557) (lf 17181687996) (lf 7600770206283894702214)) (node (lf 11142328842871013425166) (lf 8043699237328807100446) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 114912858316945) (lf 9372081021903331885156) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007219) (lf 101164599967758) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546404981246148614) (lf 125353386082348) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1396180759362289702) (lf 1135019264605519916) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 5973401673) (lf 124804636835862) (lf 5973401673) (lf 5973401673)) (node (lf 1153060609606975676) (lf 104465953898518) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1302559) (lf 119855827861558) (lf 1302559) (lf 1302559)) (node (lf 13490495683) (lf 927840484519755828) (lf 13490495683) (lf 13490495683)) (node (lf 130307766132933) (lf 140754334122032) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359007) (lf 122058140024864) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1384593) (lf 3375457) (lf 12752224440) (lf 1384593)) (node (lf 1035920284480454790) (lf 1144052852273938439) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082829) (lf 8412679170193105797178) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 972878683977744396) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715087) (lf 783713205641134110) (lf 1153040265016705092) (lf 10805715087)) (node (lf 7010555477762724118670) (lf 9298140884738121613342) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134467) (lf 1022435872064864268) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 1153030365788028942) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780631) (lf 837765192095219719) (lf 10805780631) (lf 10805780631)) (node (lf 11585104749883086422042) (lf 1135032458745249836) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245066907) (lf 1022408385615937568) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445881521099734106302) (lf 1153029266813255702) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122606352326799) (lf 981886982408585274) (lf 122606352326799) (lf 122606352326799)) (node (lf 98531217785703672605851654) (lf 8043699249423435006004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 124807858847814) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408175) (lf 7674728328156437577760) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 548869) (lf 3260721) (lf 1153030366995988512) (lf 548869)) (node (lf 122606218076303) (lf 1035930175722176519) (lf 122606218076303) (lf 122606218076303)) (node (lf 127008023060679) (lf 8043708256622689763380) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 17181925564) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7379454317793767374980) (lf 3514795) (lf 14899708088) (lf 7379454317793767374980)) (node (lf 3288670247) (lf 918821190502809630) (lf 3288670247) (lf 3288670247)) (node (lf 130305886822541) (lf 8486484160886587736122) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 7674728317161321299980) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940557) (lf 837756401035460638) (lf 999917877820325958) (lf 14026940557)) (node (lf 8781505959233624260750) (lf 9298194927933650157598) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564352149) (lf 1022398488803180558) (lf 14564352149) (lf 14564352149)) (node (lf 16980549813) (lf 1153040261392826382) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563877013) (lf 963865986829303854) (lf 14563877013) (lf 14563877013)) (node (lf 103916399583387) (lf 810743594062610478) (lf 103916399583387) (lf 103916399583387)) (node (lf 1126021967331803290) (lf 1022424878290599968) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17249059068) (lf 936831192039817238) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1597575) (lf 3473723) (lf 101166076362788) (lf 1597575)) (node (lf 270353) (lf 1135019265344110668) (lf 270353) (lf 270353)) (node (lf 5973286981) (lf 963872580610506806) (lf 5973286981) (lf 5973286981)) (node (lf 1007725) (lf 1022431477910601798) (lf 1007725) (lf 1007725))) (node (node (lf 11476885643) (lf 3359083) (lf 108863999934534) (lf 11476885643)) (node (lf 1400875) (lf 810734797969588254) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 9371909871923351961676) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906513073) (lf 7674521152677973508110) (lf 15906513073) (lf 15906513073))) (node (node (lf 10403111059) (lf 1134993975837704197) (lf 140752388292696) (lf 10403111059)) (node (lf 3959840803) (lf 963869282075574316) (lf 3959840803) (lf 3959840803)) (node (lf 65426780905495) (lf 140752723230734) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783959) (lf 101165002620948) (lf 17114783959) (lf 17114783959))) (node (node (lf 14698111123) (lf 837768495797583924) (lf 14698111123) (lf 14698111123)) (node (lf 140200551768223) (lf 7600896323561772761134) (lf 140200551768223) (lf 140200551768223)) (node (lf 140202699579551) (lf 1022435873675477028) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326217) (lf 101165405274138) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1613957) (lf 3227975) (lf 140750106181670) (lf 1613957)) (node (lf 55528357404707) (lf 981902375571374166) (lf 55528357404707) (lf 55528357404707)) (node (lf 5302231115) (lf 1135020364117164086) (lf 5302231115) (lf 5302231115)) (node (lf 2056431) (lf 15235530844) (lf 2056431) (lf 2056431))) (node (node (lf 81605370651179753903570950) (lf 3449251) (lf 122059079778374) (lf 81605370651179753903570950)) (node (lf 26941055082509) (lf 1144001175226859550) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297806) (lf 9298185951520720978006) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974931) (lf 828753600431046670) (lf 974931) (lf 974931))) (node (node (lf 12147957909) (lf 112159112134700) (lf 12147957909) (lf 12147957909)) (node (lf 103915996995733) (lf 963872580610506796) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609976631447) (lf 1022401787874983958) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056411) (lf 7305631311597431685142) (lf 2056411) (lf 2056411))) (node (node (lf 12684845197) (lf 102258474139653) (lf 12684845197) (lf 12684845197)) (node (lf 13624729795) (lf 8486466139891008454702) (lf 13624729795) (lf 13624729795)) (node (lf 827491) (lf 124806919225392) (lf 827491) (lf 827491)) (node (lf 3326229) (lf 828759099197227040) (lf 3326229) (lf 3326229)))) (node (node (node (lf 79791760605869320014184452) (lf 3473751) (lf 1153029268558086192) (lf 79791760605869320014184452)) (node (lf 30239724199971) (lf 1135032459349426276) (lf 30239724199971) (lf 30239724199971)) (node (lf 51132458688525) (lf 7896125300132025040954) (lf 51132458688525) (lf 51132458688525)) (node (lf 2072813) (lf 7674566187574735667212) (lf 2072813) (lf 2072813))) (node (node (lf 1140973581) (lf 3441023) (lf 140751448555600) (lf 1140973581)) (node (lf 105015240155303) (lf 7896134291938117009438) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 1022401787203895308) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 936852086116188174) (lf 2056419) (lf 2056419))) (node (node (lf 963853893275631750) (lf 139646432804869) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716906541208) (lf 1144027563506122796) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384921) (lf 1022405086678351898) (lf 14564384921) (lf 14564384921)) (node (lf 210015244730486) (lf 140749837615126) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 1288047087694594070) (lf 139646903238710) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 125907840344261) (lf 1135006070465806388) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003056068993060733092) (lf 12752191611) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260709) (lf 972880884343177248) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286731) (lf 3424565) (lf 999917875270189088) (lf 286731)) (node (lf 122608365592727) (lf 1135009369000722439) (lf 122608365592727) (lf 122608365592727)) (node (lf 127008023109831) (lf 9298122882434240004148) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274537) (lf 124809066823768) (lf 7047274537) (lf 7047274537))) (node (node (lf 2885787659) (lf 3424613) (lf 108864403341382) (lf 2885787659)) (node (lf 7046832169) (lf 1026907583170314270) (lf 7046832169) (lf 7046832169)) (node (lf 1062963875027697804) (lf 9298185936127558189114) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114718383) (lf 140746884349964) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 927828393583034398) (lf 1044957172629045318) (lf 1204243)) (node (lf 3288719377) (lf 837765192095219756) (lf 3288719377) (lf 3288719377)) (node (lf 16443449493) (lf 1022413881966198798) (lf 16443449493) (lf 16443449493)) (node (lf 2023543) (lf 140752387686414) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 1035923580733145134) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 9297969756748374245422) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369947) (lf 124805307924512) (lf 8389369947) (lf 8389369947)) (node (lf 3260675) (lf 1153040261929697302) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3375425) (lf 140750240383012) (lf 1335443)) (node (lf 1335331) (lf 963883579015348302) (lf 1335331) (lf 1335331)) (node (lf 7047159881) (lf 1135009369000722486) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 1044959921408114758) (lf 909387) (lf 909387))) (node (node (lf 9887652990688889487364) (lf 3539307) (lf 122059750834256) (lf 9887652990688889487364)) (node (lf 3020251147) (lf 7896017198347805163550) (lf 3020251147) (lf 3020251147)) (node (lf 114912858267791) (lf 9298185946023162839116) (lf 114912858267791) (lf 114912858267791)) (node (lf 17248690353) (lf 828747003361181710) (lf 17248690353) (lf 17248690353))) (node (node (lf 14161240211) (lf 1144001175697211422) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 1144013269854748716) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419557713690646) (lf 1022407285298987028) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1693418338862825560) (lf 104463537504276) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 102815008776339) (lf 927840488345157684) (lf 102815008776339) (lf 102815008776339)) (node (lf 139650795946142) (lf 8486340039101441851438) (lf 139650795946142) (lf 139650795946142)) (node (lf 1144036915530088606) (lf 140752723410980) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3260685) (lf 972881983452151834) (lf 3260685) (lf 3260685)))) (node (node (node (lf 319495) (lf 3457357) (lf 999913477626265638) (lf 319495)) (node (lf 55528894341157) (lf 1135024762768031830) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893214411) (lf 1135024762163740726) (lf 13893214411) (lf 13893214411)) (node (lf 1859755) (lf 17181728990) (lf 1859755) (lf 1859755))) (node (node (lf 113810124972175) (lf 3187075) (lf 122059750867024) (lf 113810124972175)) (node (lf 1433647) (lf 8043618172535514284062) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 8486529214475047567450) (lf 5436465229) (lf 5436465229)) (node (lf 811059) (lf 999890386271125518) (lf 811059) (lf 811059))) (node (node (lf 47830836387863) (lf 117656670355500) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702591025317) (lf 1135009369000722476) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 1022413882503069718) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050675347548) (lf 1153009475603660822) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12684796045) (lf 112159112134710) (lf 12684796045) (lf 12684796045)) (node (lf 1613893) (lf 9298140893534214635566) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 1022435874480783408) (lf 1859779) (lf 1859779)) (node (lf 3277079) (lf 1153018272367902752) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384583) (lf 3391835) (lf 1153035865627951152) (lf 1384583)) (node (lf 88859811084653856798556166) (lf 1144039658134208519) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59929625468997) (lf 9298077849736501100602) (lf 59929625468997) (lf 59929625468997)) (node (lf 16980484301) (lf 738667310877016076) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214731789) (lf 8925839367) (lf 14899724380) (lf 2214731789)) (node (lf 131403519221903) (lf 9298086841542593069086) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586627) (lf 1022413881831981068) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 104463134851086) (lf 1859763) (lf 1859763))) (node (node (lf 1677910037) (lf 810743599364210734) (lf 1677910037) (lf 1677910037)) (node (lf 12416516248) (lf 1135024762163740716) (lf 12416516248) (lf 12416516248)) (node (lf 51133398212635) (lf 1022431474957811738) (lf 51133398212635) (lf 51133398212635)) (node (lf 141304358953183) (lf 936853186164686870) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 88521357615247) (lf 927843786745823290) (lf 88521357615247) (lf 88521357615247)) (node (lf 1630279) (lf 7896044232040197341236) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 15235219548) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260711) (lf 891817190561988640) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 140752387833888) (lf 77978150488493595035746308)) (node (lf 8191210140627843104918) (lf 927853682484691020) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486466157489772093574) (lf 9298140896832749518900) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638257893) (lf 17181925566) (lf 15638257893) (lf 15638257893))) (node (node (lf 5033385995) (lf 3359079) (lf 14899724472) (lf 5033385995)) (node (lf 15637749927) (lf 6641611579735509680158) (lf 15637749927) (lf 15637749927)) (node (lf 44535523106831) (lf 9372080998813587701818) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040927409) (lf 855765302590472206) (lf 16040927409) (lf 16040927409))) (node (node (lf 1812127763) (lf 981871589111578654) (lf 1153040265822011472) (lf 1812127763)) (node (lf 11879702697) (lf 981880382318559276) (lf 11879702697) (lf 11879702697)) (node (lf 134154915823764) (lf 1022424877082640398) (lf 134154915823764) (lf 134154915823764)) (node (lf 974903) (lf 828750302298767380) (lf 974903) (lf 974903))) (node (node (lf 10404368998033136959498) (lf 1144009971790233646) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12685107381) (lf 927837185984872494) (lf 12685107381) (lf 12685107381)) (node (lf 122610245099727) (lf 140754333990944) (lf 122610245099727) (lf 122610245099727)) (node (lf 3514795) (lf 828750302701420570) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3547567) (lf 828759099599880230) (lf 1089541)) (node (lf 11476967587) (lf 1026933973798649934) (lf 11476967587) (lf 11476967587)) (node (lf 15638012103) (lf 981896874993221686) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 1044959922079203408) (lf 614443) (lf 614443))) (node (node (lf 13758472331) (lf 3391859) (lf 140751985377368) (lf 13758472331)) (node (lf 3959775243) (lf 837756396002263070) (lf 3959775243) (lf 3959775243)) (node (lf 113813078204559) (lf 9298122896727891165262) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153052362329948336) (lf 828750301896114190) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 10182836929063844724740) (lf 98959536521221) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482805) (lf 117653515976748) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 1022424877485293588) (lf 119311441748119) (lf 119311441748119)) (node (lf 206716105719896) (lf 140747421220884) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 120409073901723) (lf 1026919680013271092) (lf 120409073901723) (lf 120409073901723)) (node (lf 21475229728) (lf 8043699246124900122670) (lf 21475229728) (lf 21475229728)) (node (lf 6241853473) (lf 124807187578918) (lf 6241853473) (lf 6241853473)) (node (lf 3244303) (lf 140752387784730) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1368199) (lf 3457359) (lf 103366442483760) (lf 1368199)) (node (lf 810740302977712260) (lf 1026940570868416602) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13893198019) (lf 1135026961187029046) (lf 13893198019) (lf 13893198019)) (node (lf 1941613) (lf 6493893502061884063756) (lf 1941613) (lf 1941613))) (node (node (lf 113811198697611) (lf 3416479) (lf 140751985410136) (lf 113811198697611)) (node (lf 11142049619144025096206) (lf 9371783745845017919518) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 5436448785) (lf 9372081016405773746266) (lf 5436448785) (lf 5436448785)) (node (lf 2056437) (lf 103366442205198) (lf 2056437) (lf 2056437))) (node (node (lf 47832447049751) (lf 119852807585799) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002839869819446395028) (lf 981896874993221676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 1022425977131155478) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020088513050675347548) (lf 1153012774138593302) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 103364831690892) (lf 117656670355510) (lf 103364831690892) (lf 103364831690892)) (node (lf 97926681079912863791333380) (lf 9372080992216517935150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280644) (lf 140749300326448) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195163) (lf 891813892027105312) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1384581) (lf 3539291) (lf 140749300269104) (lf 1384581)) (node (lf 127005338427555) (lf 1144040758250029158) (lf 127005338427555) (lf 127005338427555)) (node (lf 100344827939109294114947084) (lf 9298086856935755857978) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927727) (lf 104465953816588) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436088337) (lf 86870344433694) (lf 891820484533469252) (lf 5436088337)) (node (lf 105015105872015) (lf 9298122870339612098590) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728707) (lf 1022424876948422668) (lf 1728707) (lf 1728707)) (node (lf 1024117) (lf 7674728318260832927758) (lf 1024117) (lf 1024117))) (node (node (lf 5972893717) (lf 95666571755566) (lf 5972893717) (lf 5972893717)) (node (lf 1414197357163462682) (lf 1135026961187029036) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 104576584816600607743361050) (lf 140752723329050) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204310388959) (lf 140750240268310) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 105014166282391) (lf 963872580610506759) (lf 105014166282391) (lf 105014166282391)) (node (lf 56630151012419) (lf 9297996781644673400884) (lf 56630151012419) (lf 56630151012419)) (node (lf 108203214782563297027211302) (lf 127558584041576) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391789) (lf 122058542678048) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 104465954013220) (lf 1597573)) (node (lf 1318945) (lf 1026932874152804428) (lf 1318945) (lf 1318945)) (node (lf 5436416071) (lf 9371981916323250487348) (lf 5436416071) (lf 5436416071)) (node (lf 15638241449) (lf 124807723843652) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624254603) (lf 3506535) (lf 122058945527876) (lf 13624254603)) (node (lf 12416589993) (lf 7895990176750040891422) (lf 12416589993) (lf 12416589993)) (node (lf 12322785372643846045710) (lf 9371873843126332932172) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 15906709713) (lf 5903633721598635327502) (lf 15906709713) (lf 15906709713))) (node (node (lf 10134659219) (lf 1026907583170199559) (lf 140752388227152) (lf 10134659219)) (node (lf 3691421747) (lf 98959670804524) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1022435872199081998) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 1153009475469443092) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671579275) (lf 98959670804487) (lf 10671579275) (lf 10671579275)) (node (lf 138551150198964) (lf 1035923578652377134) (lf 138551150198964) (lf 138551150198964)) (node (lf 122610245034143) (lf 124807187562532) (lf 122610245034143) (lf 122610245034143)) (node (lf 3211529) (lf 1153009475872096282) (lf 3211529) (lf 3211529)))) (node (node (node (lf 565253) (lf 3260741) (lf 972878685722574886) (lf 565253)) (node (lf 12013887651) (lf 1144027563976278094) (lf 12013887651) (lf 12013887651)) (node (lf 14564335817) (lf 963883575726948406) (lf 14564335817) (lf 14564335817)) (node (lf 2056429) (lf 124809469689944) (lf 2056429) (lf 2056429))) (node (node (lf 43432789811215) (lf 3252619) (lf 17181687992) (lf 43432789811215)) (node (lf 12550758563) (lf 981871586225602590) (lf 12550758563) (lf 12550758563)) (node (lf 131406606491791) (lf 9298185947122674466894) (lf 131406606491791) (lf 131406606491791)) (node (lf 958563) (lf 999887087736193038) (lf 958563) (lf 958563))) (node (node (lf 1220755) (lf 8925921324) (lf 1220755) (lf 1220755)) (node (lf 1387172460461588500) (lf 138546787041324) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 135804250415303) (lf 124809469132820) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007707) (lf 999883789738131478) (lf 1007707) (lf 1007707))) (node (node (lf 10805797005) (lf 1135006071070359604) (lf 10805797005) (lf 10805797005)) (node (lf 5570601027) (lf 8043708253324154880046) (lf 5570601027) (lf 5570601027)) (node (lf 193520221224992) (lf 1022431475763118118) (lf 193520221224992) (lf 193520221224992)) (node (lf 3195157) (lf 999889287967440928) (lf 3195157) (lf 3195157)))) (node (node (node (lf 204817) (lf 3244369) (lf 1044936280431722544) (lf 204817)) (node (lf 1026919682362613892) (lf 1144034161046044762) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14698504331) (lf 1135033558256894006) (lf 14698504331) (lf 14698504331)) (node (lf 8389501005) (lf 1153003977374351372) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600842263877932630150) (lf 3539325) (lf 140753059151976) (lf 7600842263877932630150)) (node (lf 11142328842320922066958) (lf 8412634118803669221406) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14027448465) (lf 9372081023002843512934) (lf 14027448465) (lf 14027448465)) (node (lf 2056439) (lf 122058139877390) (lf 2056439) (lf 2056439))) (node (node (lf 118208171548823) (lf 126452763508780) (lf 118208171548823) (lf 118208171548823)) (node (lf 1396180759362289686) (lf 1144026463994478636) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 729175) (lf 124809469149206) (lf 729175) (lf 729175)) (node (lf 1139548161054703804) (lf 936849887629803542) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 18144022454295) (lf 125353251864630) (lf 18144022454295) (lf 18144022454295)) (node (lf 13758931139) (lf 963869282075590708) (lf 13758931139) (lf 13758931139)) (node (lf 128108474179749) (lf 12617973859) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408159) (lf 1044936279357980704) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1646737) (lf 3408225) (lf 108864269123654) (lf 1646737)) (node (lf 1035923583082487942) (lf 1144052852877934716) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 112713566560397) (lf 8486466146488078221370) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958119) (lf 101164465750028) (lf 1958119) (lf 1958119))) (node (node (lf 11879456911) (lf 810734803271188510) (lf 140750642446404) (lf 11879456911)) (node (lf 8781505959783715651750) (lf 9371927861033094037534) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 124803965747212) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 936826793993306126) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416393367) (lf 837765197262700590) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559987) (lf 1144039658134208556) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610245001371) (lf 1022413883174158368) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445881521099733975230) (lf 7674737329858134196246) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122608365609119) (lf 1026922978548154426) (lf 122608365609119) (lf 122608365609119)) (node (lf 98531217821732469624815622) (lf 8412634130898297126964) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 124808529936464) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440943) (lf 882793494069411872) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 90119) (lf 3309873) (lf 936836689597956128) (lf 90119)) (node (lf 122608365592731) (lf 1035930177937129530) (lf 122608365592731) (lf 122608365592731)) (node (lf 118211393151171) (lf 9298086853637220974644) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908841) (lf 124807724646468) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3539297) (lf 127555966795880) (lf 1138699)) (node (lf 7046766631) (lf 927828389891768350) (lf 7046766631) (lf 7046766631)) (node (lf 1062963875027697860) (lf 9298140900131284402234) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040911055) (lf 1153029266142167052) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879587985) (lf 837756396002066439) (lf 1153040265150922822) (lf 11879587985)) (node (lf 1450033) (lf 9372080983420424912926) (lf 1450033) (lf 1450033)) (node (lf 14161584277) (lf 1022399588314824718) (lf 14161584277) (lf 14161584277)) (node (lf 2007269) (lf 122055320895502) (lf 2007269) (lf 2007269))) (node (node (lf 12416458905) (lf 981880385338818606) (lf 12416458905) (lf 12416458905)) (node (lf 105015911276715) (lf 6862999539014284247086) (lf 105015911276715) (lf 105015911276715)) (node (lf 1126020317460381850) (lf 1022425977802244128) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162371) (lf 999913476552523798) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3506491) (lf 122058140057636) (lf 1204363)) (node (lf 10805829785) (lf 1144026464464650316) (lf 10805829785) (lf 10805829785)) (node (lf 7047028805) (lf 981886979388424246) (lf 7047028805) (lf 7047028805)) (node (lf 893003) (lf 1022435875957178438) (lf 893003) (lf 893003))) (node (node (lf 13624369291) (lf 3391851) (lf 122059079745606) (lf 13624369291)) (node (lf 3154485291) (lf 6862999530218191224862) (lf 3154485291) (lf 3154485291)) (node (lf 122609573945547) (lf 8412697194487219961932) (lf 122609573945547) (lf 122609573945547)) (node (lf 17248886993) (lf 675618015605342222) (lf 17248886993) (lf 17248886993))) (node (node (lf 12013723795) (lf 1134993976442454046) (lf 127558247841884) (lf 12013723795)) (node (lf 3959840787) (lf 981883680853491756) (lf 3959840787) (lf 3959840787)) (node (lf 12618104419557713788998) (lf 140754333843470) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577781975) (lf 122058139926548) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627467) (lf 918833288956182580) (lf 12550627467) (lf 12550627467)) (node (lf 105015844126878) (lf 7896044228741662457902) (lf 105015844126878) (lf 105015844126878)) (node (lf 140202699514015) (lf 124805576359972) (lf 140202699514015) (lf 140202699514015)) (node (lf 3178765) (lf 122058139975706) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3260743) (lf 122058542727206) (lf 1105927)) (node (lf 55528894275619) (lf 1026938371710943318) (lf 55528894275619) (lf 55528894275619)) (node (lf 6107537483) (lf 981902372551442486) (lf 6107537483) (lf 6107537483)) (node (lf 1958091) (lf 127558583386204) (lf 1958091) (lf 1958091))) (node (node (lf 81605370723237347941498886) (lf 3473785) (lf 140750777450566) (lf 81605370723237347941498886)) (node (lf 59926403915789) (lf 7527109338470707314718) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125265038) (lf 9371972927815693402198) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974899) (lf 7305658328797149446158) (lf 974899) (lf 974899))) (node (node (lf 1482901) (lf 112159246352428) (lf 1482901) (lf 1482901)) (node (lf 103916265447589) (lf 981886979388424236) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068487) (lf 1022405086409916438) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056379) (lf 7674566193072293806102) (lf 2056379) (lf 2056379))) (node (node (lf 10805747853) (lf 102263507337270) (lf 10805747853) (lf 10805747853)) (node (lf 14161600707) (lf 9298122879135705120814) (lf 14161600707) (lf 14161600707)) (node (lf 843875) (lf 124807187660848) (lf 843875) (lf 843875)) (node (lf 3162391) (lf 7674638256163890004000) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1106053) (lf 3490135) (lf 999907980739133488) (lf 1106053)) (node (lf 56628540137507) (lf 1135032459483644004) (lf 56628540137507) (lf 56628540137507)) (node (lf 51132727140421) (lf 8043699252721969889338) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941709) (lf 720652912367501324) (lf 1941709) (lf 1941709))) (node (node (lf 2214731791) (lf 3473791) (lf 118760007237720) (lf 2214731791)) (node (lf 97318524477583) (lf 8043708244528061857822) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 1022405085738827788) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 122058408312846) (lf 2056403) (lf 2056403))) (node (node (lf 963857191877664902) (lf 139646903238700) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12416614568) (lf 981902372551442476) (lf 12416614568) (lf 12416614568)) (node (lf 119311374549144) (lf 124807187480602) (lf 119311374549144) (lf 119311374549144)) (node (lf 210015244730478) (lf 104466222333974) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 1288047087694594062) (lf 139647037456438) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 15369576645) (lf 1144013269854765108) (lf 15369576645) (lf 15369576645)) (node (lf 9003074083391570215076) (lf 124807858815046) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309861) (lf 103364831182880) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3473717) (lf 1153040262600785952) (lf 548875)) (node (lf 122608365592719) (lf 1135009369739460666) (lf 122608365592719) (lf 122608365592719)) (node (lf 7896134315035445444742) (lf 9371909858729212428340) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047258185) (lf 15235530942) (lf 7047258185) (lf 7047258185))) (node (node (lf 5033271307) (lf 3457381) (lf 114361961480272) (lf 5033271307)) (node (lf 11342766245) (lf 1035914782559272990) (lf 11342766245) (lf 11342766245)) (node (lf 1062962225558880396) (lf 9371972912422530613306) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040714415) (lf 140752387670028) (lf 16040714415) (lf 16040714415))) (node (node (lf 1543675923) (lf 927828393717252126) (lf 140752388145222) (lf 1543675923)) (node (lf 3288703017) (lf 918829986595848236) (lf 3288703017) (lf 3288703017)) (node (lf 16443285653) (lf 124806918946830) (lf 16443285653) (lf 16443285653)) (node (lf 1040503) (lf 828744804740546580) (lf 1040503) (lf 1040503))) (node (node (lf 50031738740763) (lf 1035923580867362862) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150619963546) (lf 9371756733043346669614) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605901) (lf 124809469231136) (lf 68725718605901) (lf 68725718605901)) (node (lf 3293443) (lf 122055857766422) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3408193) (lf 7674728330355460833316) (lf 1597587)) (node (lf 2617548835) (lf 981897977390645326) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 1144016568389681206) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 1022435876628267088) (lf 909355) (lf 909355))) (node (node (lf 9887797105876965343236) (lf 3285391) (lf 140751448506448) (lf 9887797105876965343236)) (node (lf 3154468899) (lf 8043591150937750011934) (lf 3154468899) (lf 3154468899)) (node (lf 122609573945487) (lf 9371972922318135263308) (lf 122609573945487) (lf 122609573945487)) (node (lf 1153052362330144976) (lf 855768601125404686) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 7748434236364146507923) (lf 1144001175831429150) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 102258474139692) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419007622332438) (lf 1022408384810631188) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 206716105818216) (lf 140750240251924) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 120407194820755) (lf 963869285364187188) (lf 120407194820755) (lf 120407194820755)) (node (lf 2621488) (lf 9297996778346138517550) (lf 2621488) (lf 2621488)) (node (lf 1144036915530023070) (lf 1022413883576811558) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326221) (lf 122058542628890) (lf 3326221) (lf 3326221)))) (node (node (node (lf 581639) (lf 3359055) (lf 999917875672842278) (lf 581639)) (node (lf 88253503491431971867082756) (lf 1135024762902249558) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758980291) (lf 1144031961552699446) (lf 13758980291) (lf 13758980291)) (node (lf 2056363) (lf 17181925598) (lf 2056363) (lf 2056363))) (node (node (lf 113811198713999) (lf 3219847) (lf 140751448539216) (lf 113811198713999)) (node (lf 26941189349391) (lf 8412553054010376405022) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436465225) (lf 9298185953719744233562) (lf 5436465225) (lf 5436465225)) (node (lf 679987) (lf 1153012773601722382) (lf 679987) (lf 679987))) (node (node (lf 47832447000599) (lf 117656804573228) (lf 47832447000599) (lf 47832447000599)) (node (lf 6936804533563976614036) (lf 1144016568389681196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191327264458147414166) (lf 124806919012374) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436586065756268) (lf 999889287296352278) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 846764701211852940) (lf 112159246352438) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 55530505150531) (lf 9298185929530488422446) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859747) (lf 124806381666352) (lf 1859747) (lf 1859747)) (node (lf 3293463) (lf 103366442352672) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646727) (lf 3440987) (lf 999917876343930928) (lf 1646727)) (node (lf 88859811120682653817520134) (lf 1144039658738401380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458639373) (lf 9371864826031473524794) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 7674638245168773726220) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 117656670355463) (lf 17181425756) (lf 3288473613)) (node (lf 105015105904807) (lf 9371873817837565493278) (lf 105015105904807) (lf 105015105904807)) (node (lf 6107586579) (lf 124806918930444) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 122058542530574) (lf 1728691) (lf 1728691))) (node (node (lf 2214797335) (lf 810743599498428462) (lf 2214797335) (lf 2214797335)) (node (lf 101716906541208) (lf 1144031961552699436) (lf 101716906541208) (lf 101716906541208)) (node (lf 12765696388745191374922) (lf 124804905271322) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 141304358953151) (lf 104463671722006) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 105014166282395) (lf 927843786880041018) (lf 105014166282395) (lf 105014166282395)) (node (lf 47834058006599) (lf 8043618184630142189620) (lf 47834058006599) (lf 47834058006599)) (node (lf 65427854647335) (lf 12349038684) (lf 65427854647335) (lf 65427854647335)) (node (lf 3309863) (lf 936853186835775520) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 828753601907441700) (lf 1138821)) (node (lf 8191210140627843104910) (lf 963882479503720524) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8486466157489704943750) (lf 9371927873127721943092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257865) (lf 1022425980218163268) (lf 15638257865) (lf 15638257865))) (node (node (lf 9597722763) (lf 3408231) (lf 17181425848) (lf 9597722763)) (node (lf 11879653541) (lf 783713200205316126) (lf 11879653541) (lf 11879653541)) (node (lf 43435743043599) (lf 7896134317226884448332) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248936145) (lf 7674512145478718750734) (lf 17248936145) (lf 17248936145))) (node (node (lf 3422740499) (lf 981871589245796382) (lf 122059750080592) (lf 3422740499)) (node (lf 11879702673) (lf 1026916379263352876) (lf 11879702673) (lf 11879702673)) (node (lf 1098997070428668052) (lf 1022425976594284558) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8523800679) (lf 855771900062990356) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404369013426501148690) (lf 1144009971924451374) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 139100906021045) (lf 963865983540707374) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699612375) (lf 1022408385884373028) (lf 140202699612375) (lf 140202699612375)) (node (lf 3547567) (lf 855771900465643546) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106501) (lf 3178821) (lf 1153018272770555942) (lf 106501)) (node (lf 12013838499) (lf 1035941173053407310) (lf 12013838499) (lf 12013838499)) (node (lf 14027399365) (lf 1026932871938015286) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 140752723771472) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13758505101) (lf 3424627) (lf 14899675228) (lf 13758505101)) (node (lf 11745452195) (lf 918821190502891550) (lf 11745452195) (lf 11745452195)) (node (lf 122609439694991) (lf 9371909873022863589454) (lf 122609439694991) (lf 122609439694991)) (node (lf 1153052362061512880) (lf 855771899660337166) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1243022085866012676) (lf 98964972404780) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1387172460461703204) (lf 119852807667756) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610110881991) (lf 1022425976996937748) (lf 122610110881991) (lf 122610110881991)) (node (lf 206715971502168) (lf 140752387735572) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 120409073868947) (lf 1026919680147488820) (lf 120409073868947) (lf 120409073868947)) (node (lf 21475229728) (lf 9298077843139431333934) (lf 21475229728) (lf 21475229728)) (node (lf 6241787937) (lf 124807321796646) (lf 6241787937) (lf 6241787937)) (node (lf 3260687) (lf 828752502127362080) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1630343) (lf 3490127) (lf 104465954111536) (lf 1630343)) (node (lf 1026913085091496068) (lf 1035947769988956250) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698537163) (lf 1144034160575987766) (lf 14698537163) (lf 14698537163)) (node (lf 8389501029) (lf 7674485122781442850828) (lf 8389501029) (lf 8389501029))) (node (node (lf 113811198828687) (lf 3441021) (lf 14899707996) (lf 113811198828687)) (node (lf 11142328842871013457958) (lf 7600977379558972555294) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 12396576851988690042896) (lf 9298194966416557129828) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007267) (lf 104465953832974) (lf 2007267) (lf 2007267))) (node (node (lf 84022336846697872777953286) (lf 119855827861548) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857884217955877012) (lf 1026932871938015276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 1022431474689376278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224653501) (lf 1153018271696814102) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103364428988556) (lf 117656804573238) (lf 103364428988556) (lf 103364428988556)) (node (lf 11953940559313576148996) (lf 837768490630168628) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076773038304280612) (lf 140752723509296) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244315) (lf 936849888300892192) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1646725) (lf 3244381) (lf 140752387964976) (lf 1646725)) (node (lf 783718705347707014) (lf 1144052852273938437) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100344827939107644646129676) (lf 9371873833230728282170) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735119) (lf 882806691430170636) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436219409) (lf 86864371630087) (lf 936856480807256132) (lf 5436219409)) (node (lf 131403384938639) (lf 9371909846634584522782) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728659) (lf 1022425976460066828) (lf 1728659) (lf 1728659)) (node (lf 958565) (lf 882783598464761870) (lf 958565) (lf 958565))) (node (node (lf 5972959257) (lf 837765192095219717) (lf 5972959257) (lf 5972959257)) (node (lf 1414197357163397146) (lf 1144034160575987756) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 12765696388194831515674) (lf 140754333941786) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 140204310257855) (lf 7674728322658879438870) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 122606352326807) (lf 963872583899070522) (lf 122606352326807) (lf 122606352326807)) (node (lf 56630687948871) (lf 9371783757939645825076) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 17181728952) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457325) (lf 1044939577892864032) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 891813892295540772) (lf 1138823)) (node (lf 2214846489) (lf 1026932874287022156) (lf 2214846489) (lf 2214846489)) (node (lf 5973286983) (lf 9372080995515052818484) (lf 5973286983) (lf 5973286983)) (node (lf 1049465172316979368) (lf 124809469526084) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10403045515) (lf 3539303) (lf 140750643200068) (lf 10403045515)) (node (lf 15637815465) (lf 8043564129339985739806) (lf 15637815465) (lf 15637815465)) (node (lf 100949364581849158054887438) (lf 8043744298613848326220) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906709681) (lf 828744804337893390) (lf 15906709681) (lf 15906709681))) (node (node (lf 10403094675) (lf 1026907585519583262) (lf 1153049061915164752) (lf 10403094675)) (node (lf 3959857203) (lf 837768490630152236) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587159) (lf 124804099964942) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986798647) (lf 1153011674492731412) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550660251) (lf 98965106638900) (lf 12550660251) (lf 12550660251)) (node (lf 105015911243935) (lf 1135002771930923054) (lf 105015911243935) (lf 105015911243935)) (node (lf 140202699612319) (lf 124807321780260) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227913) (lf 1153018271965249562) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1155205) (lf 3342661) (lf 122058140074022) (lf 1155205)) (node (lf 8338730055520019054755) (lf 1144027563506122759) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077641) (lf 981897974504865846) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 1044959922616074328) (lf 1941707) (lf 1941707))) (node (node (lf 43432789794827) (lf 3375481) (lf 118760008024152) (lf 43432789794827)) (node (lf 12550758539) (lf 1026907583170396190) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297862) (lf 9298194954321929224270) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958547) (lf 1153009475066789902) (lf 958547) (lf 958547))) (node (node (lf 12147925139) (lf 9060139052) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447603) (lf 139646432886828) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441649815) (lf 1044959918052671508) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007675) (lf 1153006177068728342) (lf 1007675) (lf 1007675))) (node (node (lf 12684894363) (lf 1135006071204577332) (lf 12684894363) (lf 12684894363)) (node (lf 5033746499) (lf 9298086850338686091310) (lf 5033746499) (lf 5033746499)) (node (lf 193520221159456) (lf 124805710577702) (lf 193520221159456) (lf 193520221159456)) (node (lf 3227925) (lf 828753601639006240) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335889) (lf 3359063) (lf 140749837828144) (lf 335889)) (node (lf 1368103) (lf 1144034161180262490) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 1144040757645852726) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389500973) (lf 6493974566855176880140) (lf 8389500973) (lf 8389500973))) (node (node (lf 7600842271574581174406) (lf 3359103) (lf 140750777466950) (lf 7600842271574581174406)) (node (lf 97318524510375) (lf 8486421095098641645598) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432137) (lf 1022395190134030348) (lf 14027432137) (lf 14027432137)) (node (lf 2023651) (lf 1044936278150021134) (lf 2023651) (lf 2023651))) (node (node (lf 118208171532435) (lf 126452897726508) (lf 118208171532435) (lf 118208171532435)) (node (lf 11437512780695877238806) (lf 981897974504865836) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 729161) (lf 1044959918186889238) (lf 729161) (lf 729161)) (node (lf 2089087) (lf 101165136838678) (lf 2089087) (lf 2089087))) (node (node (lf 18144022454287) (lf 126452897726518) (lf 18144022454287) (lf 18144022454287)) (node (lf 125907840311491) (lf 981883680853508148) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229124) (lf 15235252408) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490079) (lf 140749837697056) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1384601) (lf 3440993) (lf 114361827262544) (lf 1384601)) (node (lf 1035923583015338118) (lf 810734797835304990) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323589) (lf 9298122885732774887482) (lf 130306155323589) (lf 130306155323589)) (node (lf 2089199) (lf 140749837533196) (lf 2089199) (lf 2089199))) (node (node (lf 14026940559) (lf 810734803405406238) (lf 140752388128836) (lf 14026940559)) (node (lf 8781442908838841073806) (lf 8486529181489698734110) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569923) (lf 124809469067276) (lf 14698569923) (lf 14698569923)) (node (lf 7852564533) (lf 999913476015652878) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563877015) (lf 918829990421299246) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559979) (lf 1135033558256893996) (lf 105016045559979) (lf 105016045559979)) (node (lf 120410684874907) (lf 124806919094304) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445881521099197104318) (lf 891795195766030358) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 105014032031895) (lf 1026922978682372154) (lf 105014032031895) (lf 105014032031895)) (node (lf 98531217821735768226848774) (lf 9298077846437966217268) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394278) (lf 15235252316) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457327) (lf 7969885240535582031904) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155655) (lf 3375413) (lf 999913477223612448) (lf 155655)) (node (lf 105014031999119) (lf 1135009369000722437) (lf 105014031999119) (lf 105014031999119)) (node (lf 127007486173379) (lf 9371873829932193398836) (lf 127007486173379) (lf 127007486173379)) (node (lf 7047274597) (lf 124807858864198) (lf 7047274597) (lf 7047274597))) (node (node (lf 1006739467) (lf 3375461) (lf 17181409464) (lf 1006739467)) (node (lf 3288670245) (lf 963857187447603230) (lf 3288670245) (lf 3288670245)) (node (lf 936861435992506508) (lf 9371927876426256826426) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040911023) (lf 1153035863212032012) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027071633) (lf 837756401169678366) (lf 122059078991942) (lf 14027071633)) (node (lf 3288719405) (lf 810743593928343596) (lf 3288719405) (lf 3288719405)) (node (lf 16443449541) (lf 1022405085873045518) (lf 16443449541) (lf 16443449541)) (node (lf 16443547829) (lf 140747018567694) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563942553) (lf 1026916381478387758) (lf 14563942553) (lf 14563942553)) (node (lf 105015911211163) (lf 7896017207143898185774) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956382669815962) (lf 1022431475360464928) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 1153035863883120662) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3522875) (lf 140749837729828) (lf 1335435)) (node (lf 10805829777) (lf 1144026464598868044) (lf 10805829777) (lf 10805829777)) (node (lf 5973352521) (lf 1026922976333217846) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 124807858061382) (lf 892971) (lf 892971))) (node (node (lf 7453250302387237781643) (lf 3441003) (lf 140750777417798) (lf 7453250302387237781643)) (node (lf 3020251171) (lf 7527082316872943042590) (lf 3020251171) (lf 3020251171)) (node (lf 114912858300559) (lf 9298140910026889052236) (lf 114912858300559) (lf 114912858300559)) (node (lf 17248886961) (lf 999881590177972238) (lf 17248886961) (lf 17248886961))) (node (node (lf 14161207443) (lf 1134993975837704199) (lf 17181687900) (lf 14161207443)) (node (lf 12550840499) (lf 1026919677798285356) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419557713788950) (lf 1022399588717477908) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 139654554501334) (lf 140749837598740) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 14698111115) (lf 918833289090400308) (lf 14698111115) (lf 14698111115)) (node (lf 139650796044462) (lf 8043618181331607306286) (lf 139650796044462) (lf 139650796044462)) (node (lf 1144036915530088654) (lf 124809469263908) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3195149) (lf 140749837647898) (lf 3195149) (lf 3195149)))) (node (node (node (lf 122887) (lf 3342663) (lf 140750240399398) (lf 122887)) (node (lf 29140078370853) (lf 1026938371845161046) (lf 29140078370853) (lf 29140078370853)) (node (lf 6107553867) (lf 1026938369496236086) (lf 6107553867) (lf 6107553867)) (node (lf 1958059) (lf 17181728860) (lf 1958059) (lf 1958059))) (node (node (lf 81605370723245044590043142) (lf 3506553) (lf 972891881338503248) (lf 81605370723245044590043142)) (node (lf 11068532859376786292772) (lf 7600896314765679738910) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8781650092016033906830) (lf 9298194958719975735382) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1007667) (lf 7674593210272011567118) (lf 1007667) (lf 1007667))) (node (node (lf 1237015) (lf 113258623778860) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 1026922976333217836) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976533143) (lf 1022407285433204758) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 720658409925640214) (lf 2072701) (lf 2072701))) (node (node (lf 12684894357) (lf 102258474139655) (lf 12684894357) (lf 12684894357)) (node (lf 14161633475) (lf 9371909855430677545006) (lf 14161633475) (lf 14161633475)) (node (lf 1876195) (lf 124807321878576) (lf 1876195) (lf 1876195)) (node (lf 3211543) (lf 792721501521838112) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1187975) (lf 3539287) (lf 1153030368069730352) (lf 1187975)) (node (lf 56628540203047) (lf 1144039658134208517) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388872717) (lf 8412634134196832010298) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 1153009474932572172) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473615) (lf 3506559) (lf 122060287754328) (lf 3288473615)) (node (lf 105015240155279) (lf 8412643126002923978782) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839151171) (lf 1022407284762116108) (lf 5839151171) (lf 5839151171)) (node (lf 2056371) (lf 140750105985038) (lf 2056371) (lf 2056371))) (node (node (lf 963857191810515078) (lf 139646432804871) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12416614552) (lf 1026938369496236076) (lf 12416614552) (lf 12416614552)) (node (lf 1794139) (lf 1022424877887946778) (lf 1794139) (lf 1794139)) (node (lf 1720444884832141422) (lf 122058408378390) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1288047087694561294) (lf 918836587491065914) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 15369609413) (lf 7527109350565335220276) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 124808529903696) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 122058408460320) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286739) (lf 3522869) (lf 122056528855072) (lf 286739)) (node (lf 7010483411371519295630) (lf 1144016568389681159) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8486430125394151096454) (lf 8412697181293080428596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258153) (lf 127558584090728) (lf 7047258153) (lf 7047258153))) (node (node (lf 1812062219) (lf 3506533) (lf 118760007991384) (lf 1812062219)) (node (lf 11879653543) (lf 1134993975837818910) (lf 11879653543) (lf 11879653543)) (node (lf 1062963875027648652) (lf 9298194943326812946490) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17248936169) (lf 5903624714399380570126) (lf 17248936169) (lf 17248936169))) (node (node (lf 1812111379) (lf 963857190602063902) (lf 1153049061244076102) (lf 1812111379)) (node (lf 3288702993) (lf 927837185984806956) (lf 3288702993) (lf 3288702993)) (node (lf 134154915823812) (lf 124807187382286) (lf 134154915823812) (lf 134154915823812)) (node (lf 974951) (lf 855766402504769556) (lf 974951) (lf 974951))) (node (node (lf 50031738707979) (lf 1135002772535476270) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224218816401005428890) (lf 837765192095285294) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389369933) (lf 1044959918857977888) (lf 8389369933) (lf 8389369933)) (node (lf 3326211) (lf 140747555438614) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597603) (lf 3440961) (lf 122056797290532) (lf 1597603)) (node (lf 2886000675) (lf 981897977524863054) (lf 2886000675) (lf 2886000675)) (node (lf 14027399367) (lf 927853678659469366) (lf 14027399367) (lf 14027399367)) (node (lf 811083) (lf 124808529150032) (lf 811083) (lf 811083))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 122060287705176) (lf 81000834017446539126980612)) (node (lf 3959808043) (lf 9297969747952281223198) (lf 3959808043) (lf 3959808043)) (node (lf 131405666967695) (lf 9298194953222417596492) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153052362330144944) (lf 1153006176531857422) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1220629) (lf 95666437472300) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 112155286749228) (lf 12550824083) (lf 12550824083)) (node (lf 122610110882003) (lf 1022413882368851988) (lf 122610110882003) (lf 122610110882003)) (node (lf 206716105818200) (lf 1153035863748902932) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 102815008776331) (lf 981883683739484212) (lf 102815008776331) (lf 102815008776331)) (node (lf 2621472) (lf 9371783754641110941742) (lf 2621472) (lf 2621472)) (node (lf 1144036915261587614) (lf 124806919143462) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3162383) (lf 140750240301082) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1171591) (lf 3408207) (lf 122056931508262) (lf 1171591)) (node (lf 88255274378863047984037892) (lf 1144031962157006934) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698520779) (lf 1026940568519524406) (lf 14698520779) (lf 14698520779)) (node (lf 1663147) (lf 140753059471464) (lf 1663147) (lf 1663147))) (node (node (lf 96217938911371) (lf 3375485) (lf 118759873019992) (lf 96217938911371)) (node (lf 26941189316623) (lf 8486340030305348829214) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465169) (lf 9371972930014716657754) (lf 5436465169) (lf 5436465169)) (node (lf 111830139851395718072385586) (lf 999895883829346318) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 30238650327059) (lf 119852807585797) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759972) (lf 927853678659469356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 124807187447830) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436586065756252) (lf 828753600967917590) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 87971266199692) (lf 113258623778870) (lf 87971266199692) (lf 87971266199692)) (node (lf 55530505183301) (lf 9371972905825460846638) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 124809469362224) (lf 1876069) (lf 1876069)) (node (lf 3326231) (lf 104465953980448) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1187973) (lf 3473755) (lf 1153040263674527792) (lf 1187973)) (node (lf 88859811120685952352403462) (lf 1135033558995271782) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59929625468941) (lf 7896134307331279798330) (lf 59929625468941) (lf 59929625468941)) (node (lf 8523735143) (lf 1153018271025725452) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957261) (lf 126452897726469) (lf 17181687998) (lf 5435957261)) (node (lf 96218744414351) (lf 8043744273325080887326) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761491) (lf 124807187365900) (lf 1761491) (lf 1761491)) (node (lf 9224480056518695862450) (lf 1044939576684904462) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972893719) (lf 95666437537838) (lf 5972893719) (lf 5972893719)) (node (lf 1531963) (lf 1026940568519524396) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191374874) (lf 124809469181978) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 141304358887647) (lf 122058542596118) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122606352326811) (lf 963872580610506757) (lf 122606352326811) (lf 122606352326811)) (node (lf 56630151028807) (lf 8412553066105004310580) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118798918) (lf 14899675235) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326247) (lf 972881983854805024) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 828759099465662500) (lf 1204357)) (node (lf 8191210140627843072142) (lf 981896877879017548) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1646665) (lf 9298185932829023305780) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 1022431477776384068) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403029131) (lf 3424615) (lf 936856486981271620) (lf 10403029131)) (node (lf 12416524453) (lf 6862972508620426952734) (lf 12416524453) (lf 12416524453)) (node (lf 61028197523471) (lf 8043708269816829296716) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040730801) (lf 666610816350584846) (lf 16040730801) (lf 16040730801))) (node (node (lf 5570224147) (lf 1026907583170199557) (lf 140751447752784) (lf 5570224147)) (node (lf 97318457376912) (lf 1135002771930857516) (lf 97318457376912) (lf 97318457376912)) (node (lf 134154513055892) (lf 936826794463068174) (lf 134154513055892) (lf 134154513055892)) (node (lf 8523800663) (lf 7305631310497920057364) (lf 8523800663) (lf 8523800663))) (node (node (lf 10404369013426501148682) (lf 98959670804485) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16980091067) (lf 981880382318624814) (lf 16980091067) (lf 16980091067)) (node (lf 122610245099679) (lf 1022413883442593828) (lf 122610245099679) (lf 122610245099679)) (node (lf 3383707) (lf 720660608948895770) (lf 3383707) (lf 3383707)))) (node (node (node (lf 172037) (lf 3195205) (lf 104465954029606) (lf 172037)) (node (lf 11476983971) (lf 1135020364721520718) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 1135019264605519926) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 124809066020952) (lf 1958125) (lf 1958125))) (node (node (lf 918813498284261508) (lf 3506547) (lf 127555697705052) (lf 918813498284261508)) (node (lf 12550791339) (lf 927828389891850270) (lf 12550791339) (lf 12550791339)) (node (lf 122609439662223) (lf 8412697195586731589710) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153051262549885104) (lf 7674566188674247294990) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 1243022086067363844) (lf 98959536521223) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1387172460461703188) (lf 125351036895276) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 135804653084887) (lf 1022431474555158548) (lf 135804653084887) (lf 135804653084887)) (node (lf 1024123) (lf 828747003898052630) (lf 1024123) (lf 1024123))) (node (node (lf 8043618172539877081226) (lf 1035926879268028468) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 9371864819434403758126) (lf 1597507) (lf 1597507)) (node (lf 5973352481) (lf 1022424878693253158) (lf 5973352481) (lf 5973352481)) (node (lf 3293455) (lf 7305649331493499338784) (lf 3293455) (lf 3293455)))) (node (node (node (lf 139271) (lf 3178833) (lf 101166881669168) (lf 139271)) (node (lf 8412526037914533249156) (lf 1035947770123173978) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893197963) (lf 1135032458745249846) (lf 13893197963) (lf 13893197963)) (node (lf 7315693645) (lf 1152999579327774732) (lf 7315693645) (lf 7315693645))) (node (node (lf 6420178585566483398790) (lf 3473789) (lf 17181409372) (lf 6420178585566483398790)) (node (lf 11142328842871013457934) (lf 7896125284738862252062) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14027448525) (lf 9371981942711529554020) (lf 14027448525) (lf 14027448525)) (node (lf 2007251) (lf 972878684111962126) (lf 2007251) (lf 2007251))) (node (node (lf 84023517438318590189256710) (lf 125353251864620) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424645268) (lf 1035940071326973996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 1022435872735952918) (lf 1777753) (lf 1777753)) (node (lf 1153060609606975724) (lf 103366442270742) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 103364831641740) (lf 119855693643830) (lf 103364831641740) (lf 103364831641740)) (node (lf 11953940561512800755716) (lf 918833285130797108) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 107598678076771388835266596) (lf 140749300523056) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277083) (lf 101165807927328) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1253521) (lf 3318163) (lf 1153049059767681072) (lf 1253521)) (node (lf 8486285992611741450374) (lf 1144052852743716988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082885) (lf 8043744288718243676218) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735087) (lf 936849886958714892) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731956877) (lf 86870478651422) (lf 1153035866970128452) (lf 9731956877)) (node (lf 131404458745999) (lf 8412697169198452523038) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698602707) (lf 1022431474018287628) (lf 14698602707) (lf 14698602707)) (node (lf 958517) (lf 7674737325460087685134) (lf 958517) (lf 958517))) (node (node (lf 10268893333) (lf 837765197128482862) (lf 10268893333) (lf 10268893333)) (node (lf 11585104749883086422042) (lf 1035953265466703916) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245066955) (lf 1022407286104293408) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099734106334) (lf 882787996511272982) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 105014166282383) (lf 981886982274367546) (lf 105014166282383) (lf 105014166282383)) (node (lf 98530627489893313900199942) (lf 7896125296833490157620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 124807724630084) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522861) (lf 140750240350240) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 936849888569327652) (lf 1204359)) (node (lf 270367) (lf 1035940073541779532) (lf 270367) (lf 270367)) (node (lf 7047028807) (lf 918836583665713206) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 1044959921273897028) (lf 909421) (lf 909421))) (node (node (lf 11476787339) (lf 3211625) (lf 936857586492899398) (lf 11476787339)) (node (lf 15637881001) (lf 8412499010814847860766) (lf 15637881001) (lf 15637881001)) (node (lf 12322920481182758551566) (lf 8412679180088710447180) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17248919761) (lf 855766402102116366) (lf 17248919761) (lf 17248919761))) (node (node (lf 12013707411) (lf 1035914784640122910) (lf 122060286951512) (lf 12013707411)) (node (lf 3557187603) (lf 918833285130780716) (lf 3557187603) (lf 3557187603)) (node (lf 48934106488855) (lf 124809469083662) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 1153018271562596372) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698143899) (lf 837768490630152197) (lf 14698143899) (lf 14698143899)) (node (lf 140200551866543) (lf 1144009971319881774) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699579599) (lf 1022425978070679588) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260681) (lf 103366442303514) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1220741) (lf 3162439) (lf 1044936279760633894) (lf 1220741)) (node (lf 1351717) (lf 1144027564110495822) (lf 1351717) (lf 1351717)) (node (lf 15638143177) (lf 1026933971449659446) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 140751984681048) (lf 1941675) (lf 1941675))) (node (node (lf 43433863667727) (lf 3408249) (lf 17181425852) (lf 43433863667727)) (node (lf 837765199679471754) (lf 1035914782559354910) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8191291231262545068174) (lf 8412697199984778100822) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 958515) (lf 738668410388643854) (lf 958515) (lf 958515))) (node (node (lf 12147957909) (lf 102263507337260) (lf 12147957909) (lf 12147957909)) (node (lf 101716973740197) (lf 918836583665713196) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 140752723279892) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072827) (lf 828750302432985110) (lf 2072827) (lf 2072827))) (node (node (lf 10403094669) (lf 1144013270325116980) (lf 10403094669) (lf 10403094669)) (node (lf 13356277955) (lf 8043744282121173909550) (lf 13356277955) (lf 13356277955)) (node (lf 193519952724000) (lf 124809469280294) (lf 193519952724000) (lf 193519952724000)) (node (lf 3277077) (lf 7305658338692754096160) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598033) (lf 3408215) (lf 140750106263600) (lf 598033)) (node (lf 30239724216359) (lf 1035953267547095140) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 1144052852273938486) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 828750301761896460) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842271574514024582) (lf 3383707) (lf 972891881472720976) (lf 7600842271574514024582)) (node (lf 105015240155307) (lf 9298077834343338311710) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432081) (lf 1022398488668962828) (lf 14027432081) (lf 14027432081)) (node (lf 2023635) (lf 140749837549582) (lf 2023635) (lf 2023635))) (node (node (lf 711652314142883974) (lf 138547391594540) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1396180759362191382) (lf 1026933971449659436) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 729113) (lf 140752723296278) (lf 729113) (lf 729113)) (node (lf 1720444884832141422) (lf 122058139942934) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 18144022421519) (lf 138547391594550) (lf 18144022421519) (lf 18144022421519)) (node (lf 15369543875) (lf 1026919677798301748) (lf 15369543875) (lf 15369543875)) (node (lf 9003074085041039229092) (lf 12752191587) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522847) (lf 104466222415904) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1646745) (lf 3473761) (lf 118759873773656) (lf 1646745)) (node (lf 1384489) (lf 86865042833438) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 9371909862027747311674) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958095) (lf 140750105968652) (lf 1958095) (lf 1958095))) (node (node (lf 10805715085) (lf 86870344515614) (lf 999913479773749318) (lf 10805715085)) (node (lf 8781505959783715651726) (lf 9298185920734395400222) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569875) (lf 1044959917515800588) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 1153035863346249742) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780629) (lf 927837189676056622) (lf 10805780629) (lf 10805780629)) (node (lf 105016045559963) (lf 1144040757645852716) (lf 105016045559963) (lf 105016045559963)) (node (lf 1126021967331868874) (lf 124807187529760) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9408965512754617893054) (lf 999907978994302998) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122606218076311) (lf 1035930175722176517) (lf 122606218076311) (lf 122606218076311)) (node (lf 118211393167559) (lf 9371864822732938641460) (lf 118211393167559) (lf 118211393167559)) (node (lf 8781695141208057757862) (lf 15235530940) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178801) (lf 891800693324169248) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p39537 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23343e34a5194a6294404146d38dca1b4c289479f8f3e04c445687bea543013c18147e191761f8294fca6914da020a94ec0fd01054a6e89e83aca5330624041529785520dd289bc73f226d4a561ba88270ae9146627b83c50819144628886d70a3149f63a185830b02191493e5293878a0efc2875291865e0cb48ff52158e821a2c90a4827904e20cc439528f8e821c843418778a51b1cf48ce528b8b7a461e8c38868a4df1c7c93751db8e86476a944c73f23b54a1e0828228a4a7494c3bc486191862182942c4f10afd4a0e4198826a3bf205c44cc8af1131237631a91df10451d8646e881d06e31ce43b086c506e11d8e39c8762a503462c467527f8e7a0dc293ec6df0efd477639e91dca3331cf40c6914106e618cc8cc527b89ca15b293cc73d031a15c293bc8790b7949d6469887aa3cb17148f2527381f60362938c6490dd21612937c15306c149b61fa85eea4d722048fd526987b600c2933c29b06d9499626b84c0a4c70c1c1d852618872020a92fc74522620e3c899832d065e480a418c397106149761f3925b89ae1212418c74510611f4646587d0a3a7474c03151318e8a193c15d82bd2261496621f8082a4af139429352558cca1ab2929c6e1071122a64548634a4a319f43bb524f8d020bea926c7230eed48063a286ed065a0cbc9008586a4971d142c086ed07211e463c888d0a3e31cec222865b23e11e5e3cb88cf0e99492615b8650a48f1d1415b839f0d161dfc3708390a48b112c921c0d5098549061f38484a47f1b643768512a47b155c289523b91be21a28fdc73b0ae215bc31591fa8ecb1ce43b247598e021d623adc3970e8a1c04331875aa47319d43b252378cfa1df291ac7370cba0c1c3a89233876248c646888d3105921368c3884ca45f054c7b7519d8e321d8a440c73711ba23843cb8791119e21ac8ce47938f262202916c4ef0a9d48ae0918166a4531c042895227838a122a822c2672089489627984f50061488e3a283a10efd47de14e83168aa71d140d991f68a9b154c36f854ca44319dc8cb521f88ae114c018474b8e721d2c90ed1eb24371ce438a866f0ec117ce2e285f2a4331724342840b0e4a180a90bc7810ef148561cf8778a4270a4c14685dea42317242e6827691471e5c4518634914b18d416a88a511a61fe2907c635119e237c45148718f2621c2906c65b0b1a482e39c92070e964826467879710d223748b95207888e19d439c86b90d7a1d7c8c2856ca40b234c435520388b6480622c8030a3ff11442268030a30b461443543c7814a0f1c0958030a3fb47a447151fb8d861d7a8fcc5cb0b9a00c28fbc4f70b2e161a8fac7170ebd212e457884aa3e713bc2a851f191c21e4443588dd0f2e233c2c6874b0d7a15b28f7c5c70dfe199c2ef51ed81aa0adc1ce82fea3d7475446e51e99186225a8f3c2af05a90d9e1b38634a3cb0fd42f951e3831a3e628f0c899115e218a8efc8af1151477619083708ebf1ce43af51db8e021d5a8ecc18906d9475e43491d591be233a3fec8af0ff9474e456879e86af0efc207434d8086026c23d80b6832f0d3436c8356832b13dc2c04121832e00240ca411f8242047c377405980ba016404480aaa3a30c9c1c451cf8dc21bb42a551cd8a5e14dc37751cb807e060404151af8bea10cc8d751c98b9217dc32851c7846209528e2c2990c39470e3848350a38301541e1844b081946fe25284e0896312c41e1840ca37b0bb41c38237057d46e68dc91bb0826104425483bf090946ee216842f090946e6258912ca35f014c8d751b780a60a4404151b5874a1a2c1d451b38af619428d8c44f0ca146be13c802f082146b62a285410ddd46ae02a8433010546a63a283a8a34f17243a087210ddd468602991a0a3470a348d151a5830a08a28d1c053046209e28d0c2790032020a41fc8cb107d467e39b881d104a1e5c3c988cf10e246762b785710d7a18943a9519b817e07928ccc6cd0ae5465e39c87190ecd465621e8082a32718843a99191919e1e5c40e88b106e218c436746218c42189c3678371231f22d44618820a31b1a3426341b1835a06c4018518b91be20721bcc73906421c641bc91610ec146268b785b8a30f237c43c51858f2223828c1c4cb088611ca897d12f0b0d460626585bca2af170c37e865922ad45fe39f875a8bbb171c2ee517d8f9222ec3d9517b847e0c141635179860a0b228bbc4f122eb1d0c2278584a2e71ce433a84470ebe1b0c2b648318cd644da3cac795106145c60c68378a2df44ec43c516d82a6078a8b5c7510c4e0dc28b4c74309ee164c22a857ea2cf1d0c27b859308aa161a8b2c5c707ce17928b1c6fb0cba1d328aec73922c5207e39c915d0f2e233c8a7881f0f2223848b1c7630eca1ae430f874ca29f0dcc35f914ea2c323848afc8d3103d457639c881d11ba0dcc3628762a2b70c741b851598b86455e12585d6a2ab087c1d75153899616e28a8c21b0b7d453e1ba86270e99453639c886910d61e5c3c888cf11c21d2c30f875ea2971ce433b82a50ec2452631a88e106cf234c452436586ce01f41b251478de6196c3a651458ab61c448a1c6f70e5d450639d818d06e944fe1838677075a1d8489ec82b2277237c46e51398cba1d4289bc7010eb544d63c988e6a2671614376838ea2631614897c4fd09fe00c2896c3c3082944ae22183f50931) (ReplayFast.packedGroup 6 0x1ce489f51398e3649b2899c74124a544ae02a91b891bf1d1489948d38e7a45c2466c6712255232e3a292d091871cf48ad48c180924aca45dc5c5258122e63a092ca916f014c95d48b185364a92457c73d252d22b639d927a91571cdc89c48a98e82485a449c7392339222621d91be86eb1cf41ba45d38b86174a2f7c5c50bdd093e01c824e849b00e412643d380760f4a1e8c03b07a10f5601d83d4815f00d405740ab806a02aa056c035015902c601a80b082b301240ac41578092055a0aac04902a904ce01b81328183011c06040c5808e0312061c0470185032602380c8818f011c063426b809609aa136c04b04d909a6025826884df012c1374137806e04da1ebc03b07ad04d601b8134826300dc09843f9809a0fe21fdc04d07f50fde02683f687fb01341fe47f391a61fca441c8d311111e8e46f87a290bb237c449484591be2172408c8df10211f6646f87d88f1722b43c5483b915a20ea3f5c8ad0fd51f8e45687e28f5722b43d54803915a200a3dac8ad0f69210e45688448f1322ec3c44839917620e23f4c8bb0fd11f2645d87c88f7b22ec3de48339176210a40dc8331035203e419880e8fef20cc3fb47df90661f7a432c88310c91f7644187dc914322bc454488b91862302405c8c3101520f6461888a905320a441e48479052211a43bc8771141201643b88048fdb21dc3f647e590ee1f923c3c8cd0f0d20de46688368fa723343e9478591961e12367c8b90d9d229e45b86ce8f4722c43674635915618d23d0c8a70c69018e3d180628f371e8403147998f36018a3c7c79900c5004e3c780128f171e2c009478d8f1a004a3c4c78900251e1e3c38012a63b06341b986cd0e720dd431986c50c5a1d7c435c8e111a621ac2ba52398e7248e21b9c73d06e50dde39e83768ea71cdc3a947518e6e1d428a3c737228d15c639d85708aeb1cec2ba456d8e7615b22b7c73b0add15ce39d85728bab170c2ea45d78b86175a984c04f26114ac602892b0a59b1d049665273809e49ca84ec5c921393c6626b8f18a4eb199493a451980aa146291bc741246d49463a09250a49b1d0492647598e7e1d62909c5c724250d5e02a8356a3db1a348f6522b80a248aa98dc67523e906563a18194a3a31d148e844b180aa12c28e3c28d238d46f605191bca35f0a4c8d7427580a609d213bc05304ed09e6029827884fb014c13e441180aa104220ac0550829103e02a840e881b0154206441380aa104a896c05522591dee3a0877a8ef31d043bc477d8e821df23bbc7410eed1dfe3a0877e84f7014c13d4255808209522c1c7430b0516063a1858087231d141c845878e86161a2bfc7430afd16163a18584a50b1d0c942423d8b9a08f21e4c5cb0791036e02780da81bf013c06f46038b92180a0b0c05102c1058e028816282cf01440b3416580a2059206ec04f01b9035e02780d681b3013c06c40b7807a02da0afc05102bd177e2e385de8bc7171c2f146018b9218022ffc5c90bfd17f62e485fc8bf717242fd42538082094a12dc04104b5095e020825684b3010412c43e980860fa21c4c74507110e2e3a2838a871b1d141c6438f8e8a0e3a8b1c73722c517862e385e08bcb171c2f247578e7e1d5a985c04f26154c1639b93049fd701047f552718e8649c2908c05324214c6610f8ff6a5af156c39547858f0a004a16dd2d705b54c5e06b809f262b028432853138822172c1e286eea6231bbc096901ca61f192c15e82bb0dde4c3627c84fb006144d67f490cd0b6e434a80ec64b0c92029c8fc501583ae074404b80b690ab4b84125901d0bd640523b3c7390cea127c3b3913510a94c2e07e84a72613028406c5307809e014c17e53058e761cf464253038cb2092c163530180aa153297fc4430996127a97ecef1059e411a957c02908ae4aba97dc4ef0a294be622b80d1014d3c6633f8f178896130a747cf191d1e124c78b4feb80d6008412b4f979fd63ad42498fec9e8f3e5c7a381e11d7149d633f84d70d651e5e39b87968be31714339871d0be1234693a88d08be3099c2f852f78cee1d8639b8760a5eb1be432a874d8e6e1d32979c605060a1aba978c80d0feb22bc3fa52ef902a235289ed13d075d4bb63e88190a5d7099c81b51d5855e47723a7c7370e9d456e157915a90a719ec35747618e9a47543b0481d915e214a3cbc79710394ba646d92e78f2a0eb290ec737243a1d32298c5310ddd4b8612592e0a5cb0c7419a52e3864e0e4c1aa52e18cb2170c37e831b0baa4b7e19a888d911a22bc40652dd8552477296dc31b06b14b6632386b2a5af1ff4411518fa31e1b3a96ac24b1b354b4e1408dc0a5a30b841738390a56b018c95a80b0a59f01bc0398316a59b19f43bc509d8cf617f2813d0270ba24272965c5a324a14b268c5882aa58f13c428b486990d2237c43c85b8912f225c4618850a58b087c80952c3915e2232960c66f0bdd1e7645d879d00c54afe1f584c0a57b222c46188d4a5770b8c13b47c591961f12952c185254922ce46988b30d9d4ae62c5920a8f3f1e7c03147bb919a1eea95bc06301564ad63d3879aa56704340ab52b182fa057a957c411098d4ab618e832117c54aae1ad88e3102b230c40a48b5918622d4367480991a620223d7c8cb0f5d478638d852523c217ba954c8590f4f23343d352a7830e4a960828082a547041c0414a538f4e)) (q (ReplayFast.packedGroup 6 0x112c33284d70b92171ca5b84d70cca19fc358829b294a0ffaa4fc677055e1d821ffc67f09ae199435883ff0b921b7422584c12376527a1ffd4b907fe0a6c22584c30ee217342e382550f061bac36a836507520dac1ca94bb83020d521ffc6dd0b92112c25b80fb05ce0ffc06b9253012a1222a5cc29b0896529426054b7853e187421c8484a35346a410687710ca20bc41d554b580f201dc1b654b3a94e48b2a58c70f0de61cb446288bf11321e442f7861f0e99529e0bd836a91771c5490d91fd11751b6e22594b10986171c02a94a106ca0dac383807702f60604a5384050db61b84376854e8db752cc36d86df0ca2027c178919d074e080415d812d006152ce2a786e50ca20bc498783a6a963171c22587710f061cfc37f8651294e16848d68385075152be03f836aa4a710b492943ff8536015422594a107fe020c0bd922ca95b1c5490d93692957222c47154a98ca20b7c18b54a7a4a61212a52c2e701f60c5aa51c6550cba2d9aa50c043007a1222a4fc5cb0dd210442d084c3040e153aa4ec17902c9526e07c80dca9331eec3e354978d0a1942a4ac6770ebd524e0f08eb4a923202c19b47f38fe620b2a47c2b728a5523614491d2a9170e7c15b92150dc20e42a44c6f30e9d521e1c5838d0dc2191c3bc54858f561efaa41c2b7072152063868762a8ff054c38f9474a8fb0c6ca2b52a9831a507a057d2a9015d51ee32d8750a8f3048c0b054778d8618ac2b6547586360d6a16bc2a505ad51ce0c6914ea8e3054c1ad546f8796155ca18546d8c8e0e42a35c7090ddd518643988712506239ca3054698d0a1c9420585faa8cf092c37e85d4a8cb18cc1bb546391c2457c46954618eca1d8c31686c506ed517e33b8764a8bb1c3c45a545b8c4e1d4aa2cc0eb0161515e1258334a8ab1a2c1cf877ea7af0e4c19393d728a1514e1c991d0a8a30e4ca1b544f864e4c3c8e8544d828a470aa25c44524f149be133926ea893487c32854478ea647ac3b15445a61e0e3aa09c77b0efa1b84a0953c58d0a4f12a21c7070bb918be317856ca8831beca1fc65d0ea550f633a9196a877099c16a54398e4a17f28efd1df06b150de193838aa86b22043b154338c6615c2936c67924d950c638481450a2950be15e838ca85b222c39742d7817e19e416b542b8f46233aa14c79d0f65509e1339046a84b02fc33c92fea847054c38f9256a8430c841b9541fa33e0dcaa0ec17d02c9506e40786cea833112c2d45417852209eaa0ac6050bbd504e3238388a82301ec1f4540f837a3f62a06c1a90751502e03d8228a8131c240a28512a80f1c1421683e8a80b144c28894038e0a0fa2a00c6330ae94ffe18383aca7fb13bc2a553fb89de144a9fcc18506d54fde28f9106a7eb1e4c46353f3864e0d429f8c4cb22293e267c481df1e014fbe0bc815ea7db18943a953eb8352497a9f4c1a922e94f9e3468650a7cb222c41053e38ec645bc2dd53e18a264f7e28b8187086e15929eec4cb08e14f6e19386eea7b31d3c46885baa7af0e3c9eac2b707554f4e1f38510a7a321c44738762a79f1c34379914ca6e705049b953cd8caa1be43a9533d8ab64cf49a353cb813e037a9e4c2bb278f0af491253c5881612f29e1c44f25094f062c49126a77f1c843418776a77b19743a6514da29a15b4312862b0ea647ac3af53bb85460dda9dcc55b0b754ede3c8913b276b1d4c9d9c61f0ebd4ec689d856d0c561d7a9d7c3eb0a494eb6438856ea757155c395487790ee18429d4c4f10a1d4e9e8f5874ca74b1a1c2fd53a3846a094a9d0c3bf08194e7e2789353255e0f9c21f85650306145a9cec58f2676132c991d32311b149a60a2832924d2145a9cdc74d27334a041b9539791b21e4c9605395817e3b7a453c865114d4e4e1e5939189de143a9c7d0092006124c75e538d852609d29c5c8d90ea54e260c08362a70f48142b6538587a220a40315383872e0ea29c0c6f50ba5217642e88bca6ff1814395537d843e4dee80690030a3e3d2a1f1c66907c617729bcc2b706054dde43888a6a69b199c9a65375813a035a9b9c11b02bd4dc63c888bea6df0a5c1b5536d82f6057a9b5c1890ac94da637a86070e594d9e445886ca6cb0e4c1c7536385fe0c0415a8278a6c31494430886ca6bf0adc1c4535da66215c29adc31d06e54d6604e80dea55f19a49575357906e0f429aac45525094d4e27883e70a1d4d463e2878ea69f1c142ee534d8dfe1772920c66924814d2e04e80d8a693113c2bf53478b12111445653458b16449a9a1c68b24994d062c49316a67f1a2c3be533da30e16ea99dc58f2673196c3a952b38cd24aca882c55b22094cde3359288a66b475c3a748cd89962332999c6f30cb6163498f9331a3ae1d4a997c0fd01b94cb640e886ea6571a2492653298ab6448a993c87b240a15ba992c5350ac94c8e3c985b8a643087c75e531f89ca163498bc4450ad94b4637f86670ead4b2e91d88792583087c2dd52bb888e15b295ac4450ae14ace38292af87ce17723a5c65b0b1e1d2a952c2af06ed4a5e3448776a52b21444308524a4f703ec06e526d854a228225fc645097d40ee81d85eb2141494e1df8410a42f181c39547858f0a1e3a8f0c035256946e639e9294a3271cdc8c9516b8e6e45aa8cec04f262d45c600e92aea2b717148f0512f8e8644ba310c6230c41453e39b914ea27f) (q (ReplayFast.packedGroup 6 0x3be46928d230bf117d60bc817d1d7a17d478154eb828a013477c8431085a01fc384851509de13d40b145f982c600b409385f9082117de14882788beb012c766804d1df2349469185b71dfe3c2c21784a929d6151c2588413005a00bc2fa85f702c601f403b827509c2199435782dd2b6957061188252a9871394a6155bf865a0aec1c455bd8c064e342fd55bb8bca0a642ee55b98202042424455b789be03fc24555b58d461a5c32855b380a2013c10c55b1836648040d995af072148063769200ab5f193c15d82bd225d56b62728574ab57224ca16d42d11c54f1622584d7278956a63c09564ab4f0a5c12d55a5840a16b2ad1c5c90e4a51aaad0c7b50fad51ae277946aab3f22f439746b78e2e139435b53a7a74e1d7aacdc24b28354536272959a8d6f162c8a646b58d6e18dc35a51398b8a44e2acec6ed0af244c41c8559b8b1656663a991d72575565e34485a524455656388858b0ab61d4cac9d3710e55564618d871f0f45563e2f7872b07d6155c2a5558d881651a4abe85550c064ac4149802b04e9562e2ca877eab1310bc209558782a63d22ac2c17b02c9560e9b8872eab03155c2a752018b0e116c900557f89ee152aabec40b0e4a152aabdc7910e99497e2bc925eaaf3110c24c45538aa606cc3278390aaef47ac91c55758796174aab9c8e311161caaab8d13b243555be94188e90ebd45963829164aa8b19641259544aadb0a5418b485d8e5621742f7556b8ebe18b493f55698e4a17eaab3c6130cf61ab2ab2c67d2499558ea55875ea837533c18d941aaac30a6412d555f86361e8aaaec43907d1556e1fa931b11ca207424c55598b164aec43888d90ea1555e1fa915aaaab4b74aa9d2c907595546154927eaa9f1814959554d846209d2aa5c29f06d54f1e3769529278e0e3aaa4c44f08b20fa2aa3c3db079155162ea88830e594abe1f392af0a22145c21f954389de1592441c883117d55060c3953f820e08a209cc32b02720d42a9ec4f1281154ee37d874caa7306cc8bb5537835245da894c5eb225154d60c58376aa670f9c28b5531835254be27b9174a89f1d14a27552d83c25372a4bc411081a4704a4b552b82c6049e09381250ddd123e31b86450911121e247863d090d54a619682bb071d549e20c83b902621f0c1e85259853e4962a92c5eb04d5548e0bd829106d11fbe42387eeaa4303ac01a8049021a1e7a930c18501f2498292cc0210032062492c469b8d361a4432845d9887219942ec551f8cc218723e7c7070bc9131642387ce897f12fc262551d8d061dfaa8dc79b100b201418847ad87a220a43d65519810252baa8bc0770ac95456040807d0ac9003e0aa800f04d1544e3e18130aa2313c40cf8580aa1f448c2d89126aa1b10cc2094f178d123c5aa85c6d10dbe144aa84c68b07461df2a83c6370c8a122a3e1c8290f8554160c38564aa0705cca765501a31653fe41583aea9fb06241b554fb82464ac2381c70322fd53e623c84810ca1141e28085070ddd17662ec83e8a35303dc8d454f78f7a1ecaa7ac1290ddd53ce0868130a9e314f42b254efa90a04c2a76c10f026153ae2548547081953a646094e78f8e53963dd81308f831f943e054dd810e5372a71c1332932055aa70c07709c1537606194dd0f61537e089819302ae1f243ea54dd8f4e02b2a6dc7d10f49536604a80f701b10dc689d918b06e1535e39e86c11142208c47283708d831b0436594d58ebe534e8b0927ea9a31c240a2835106aa0a5c12a54cf86360cd2a5cc58b286952a608291a4a943077c0b694b702261ecc3e48156a4c3010c9304011a3a6018c3e5884702b200441fb51a9812a02da1ffd4a907fd1b6e1d380d50751188e27b854e87ff19fc26b844b2352130c33283ff0ca20bc425e94b90d620a7c21986230c3a1b6ca59809f2942104401782bea9671db41d354a18cfe135c33291a929721ac414f94b28db7015422594a1070a0d9436d87070eda4c3c98946238cfe135c22591a9098619941ff8651097a52e43588433053e181402a83eb0816184c24586230909533643288c6a9871c44a6754a38e12489428a4623813e0bc407b80d7239602a415186650796528c3c18701226e144c1be84e307325334a6486230e222f1ca618b6c8c471bd42e1872d118a22fc96185d30c4619644598b2b063a2d32a66d4d1179e2deca668cc4a9a31c34a688bc1227e2d9aa68c70d2902238c43094cf8ab61492a64c6f50e1a1cb446288bd258644ec9d985d2a9470bc415187810742528ca6454c38cb2530aa64d4cb29921bd46618bcd16f25336183855b20d9532639688c929921e545e693ff16f1532e38987111895532646288bf2586457c2e986591696477459d54c78f4622f2a51d4a30de61cd445f915f0f224bd49de8b3723ba2d1aa61c3072985464e1909192a9870b243f9c7f30759528e37994c30ab6528c63c874d298b4af42e954c38de6156ca51874d11aa233c445918b0e5a5306362927ea97319fc26b844b2352130c14d94a4a9531cfc3a08782a353135c33f866523521ac414d877107fe112c1b5807729521cfc3c151a989ae112c33f91a90982015414f877107fe1994a5087830e7e1c04328848b22fe02641be94bd297152fe0898154a97b06041a3836ca973144c91282b5074d52de04780c2a35308343b883ff0cca112c33f91a887ff) (ReplayFast.packedGroup 6 0xfe2b0ec16f2c39583e07d960eae1705c409854dd81c65372930c29f24c154961429524addf10fca8f53698e1e4da20acc29902b11c0e25696ee827b0e64381402b827a00aab28c0f72ca158d621c963489671154259561f8e46587a9bbc20326ed44e63389138aacf1984ab3554d852a09529a9c70526a523060b588c091731c8c45c48b7851e22da454c67d11510a36146954c8beb011c2fa4dc181ee3702a8ec7212a395c263359136a74310b49d04357885a0d5a8e3c041238d5c1e34680d5060555beab791dcae0b1c84ade51498b8a452490d570383be3b6ab6ac32b2da95c0637b92e4adff554c46156fda506236c3a756fb844e089404156f9a31649fa1f1c61907c55bde2278582adeb15c48c2875eade7187c31394d4a5330a6c94c56f18d0e17fab44c3e9005202da44fc8b310260d622f1c7050bc5180641b889e8a1b10bc254841282b310e4b4440118a0a143437740038e4a1802000c04d0a3e004400180010f960562b77c209265d5bb6024816f0f39510e129944304a95bae14285d1045a093a17ac2b905ea4c52b74c0fd095a5b9e101934aadcb18f426156e38d1a1302b70c6470c9e131ab6fc2f10ca15b760ee960cadb703f406d5195853a4652b6cc0a501461942b6bc7052d3d5b561948030ada700bc12a56d182121382b67c4ad01fa1382b66c67f08965b2e3328650a80f542c2898511280e15420dac1b500615b2632d84450b1a11c2951c17925455b1e39192cca7b71d149ed56c58d160e8c3bc56c3a5ea4dc49b456c186520cac90f56bf834a06848fc56bd8cca112c78c96bb85c25ae607d919cad6f110c23856b58b96172437486dd0a96545e217840e860301eca8b42f98602191c17c55c38cce570ab59c5830b0a13dc2d756abad560792b58c0f926955abe27b85950afd5ab6449916d2d571f7447356a98de64e9a881cf012222124c88156a78cf617eab52c58503de15fab51c3f50c0e456aa73c10d29cd53ce0b594f2ad431e9cb39569f8cc2177ab4ec07d00f208a23f1c7e304995396a728840a9eb1034b1b8410825704aca7a569b88d25a660439698a2cb19a48b2569981c602b2b4bc3b908320f42b4ac01f002e060c21d8082ad2710c40415691811e58ca413c089006a03cc0b681db00921e3c3cc87c50fa21e9c0aa815703260644aff80ad09ca4b744139340ad1f11a4a9655db8412576ab46c42f09561032b45c4b703f25362a78c4ad01fa03623d6c4670f5a59e2a51c17d29e100ae012801f002e00aca5156898bb61872b43c1892c955a160c49683887e1592b3fc1872cfd5a06086816b0a3653a2b3fc0f92cfb07e4114567b88fe1382b3cc0ef08ce02b2b3bc1e902bd59d607784692ce7022405656718e46167cb11566f853e020ab36c4f10b0959ae0c3966981f208a2b01c1870451539e0b594e72c05599e31e84c6accb07a4a3c5663830e5922b30c08701c6030ab2fc187020e59760ec8228acb7198435756598ee21e0ab2bc17d0ac959560c491b6aca710c42065651a9b20e746e0564f89e21602495c92d1256020ab26c6890ef9592e14f836cac9310ec2b25647802e007c041434b802a0074041433f86960cfc377562b83fe58aab22c46d0159590e21d9641820e1382b1fc3c107d158f621d84a90a6a1032b1dc04d07724e12b1cc29f0c3958de34285fc813705c4a7640998132026c328562b8a7258aab1ac5db07d1570614695c0ac67124c061563183c20b3c060562f83c252da3cfc0370f3d0fe61dc85eb07f158b61009374ac5705f4a3c562989de1552057c42101d2119c04380af09a9589e25384af0ca1589620c83b907ee0f4441b8840ac471a243bf56218de61d32b0fc59f28a90dc61548370a657167c99544b98e324a6c3af44b38b3615fa175c4b309721942170c2e105d61942b0ec51f02ad586e0818479013602dab0cc17d0a720582136c04b083e17ac3cd87ed04d9523601c816f009210aca46540b830e502ca825617853e0a5c2ef5377896e4d2a001c84323a6000c1fb4115822604549bb8572ac2b1384b09c6650919584621684b7274146560849194ac1f0b9413b802701b5583604780c0ac1702748fc54a181ca5282b04c051024647e40cd815eac0f087c552560581ca3462b01c10d02a957ee530921b14d94b4eafd92d31b5158063df8130abff03ac04480aaabfb07e418154bb86ca52ec1b555fb85120a146ca55f98922573aafad5f50f3157de07580f319ed57d63dd8136abe70d24ae64dc1812a036a6d6cdad1ba20a0c6e04dad85160a146d655d78862575a71dcd8d1c6216dc71d55f180fe02041b655ef81c6474aae6c5c70b9a5732af6d18b100d57ae2e88d82abd305b40ab55e790761f2aaf2c04d0092354aaf1c6dd0dd217242e585510a9e12a420755e1887e1872aefc0cb098538b671685b70b6a38da716ce2f0b6638b2aeec5c70b9a0a6412b55db895a5362aecc4e50add575e2e485cb0a6a1042aead15f24fd574e21a83e8ab8f00fcae355d180c620a41eb55cf82061382ae6c29704ad572e37e85d1066957267148e3b0a3e356aae3c11d012e47e2ae2c78124a1570e37f917eaa47069c0d18030a9d74b241d845f5809217d47544ef98c6e18fc17f45f58bea012c76695231dbd17e611c83308beb013477c85f50a8e3c2a2fac5f529d61c240258ecd009a)))) (q (q (ReplayFast.packedGroup 6 0x1bfc2ef587b8e461654ae25879836661c2c3bc7230ddd6096c1291b53031160e22a8582b0eb198c3c08756b0e708fc19a45838b36160ac38c597032961be33a982cb0db1c3489f54d78cbe535ac35c3410ddd5ece11497b2b0d319f43bf543b854a0c1ca1d586789ee16542c3586583520e3cc31c64f0b0961860d49166b0bf010401f8354a9af19d422194d6ae2f1974b8b585d8d16562ac2dd23127fd61661839554b0af462cb86585586b65606bea81472b01562e391958aae6705dcb99585386b661460a3854eb09f102c39286852b7961363379148b0970e44370877e85af0c1c16b58498b8a19cc13388a4b08f198c8bf58458c2651a2c21c0d505f161060c694610add60fe33f84d70d6160d639c9834b07b5bccb8b58178e7a457cc0b583b81aa3c623f9d71b060e1fcac1cc31924fd60de05981ce8c63208431858358c521b3c45a92830c63238cab546298c6218a2c19c4df236d60c610b8213013a036ab7ed6fd118560be3409248b05b19749d3578f8b8a111cbc756bdad7a49d2c15c7410d164922c14c1a928a1609e22796aeb04b1c8c2ca877ab0473c0c0ef8f8aa52f166494b58218b461deac0fc39327d5607691883aeb03706a489858198b2a4932241c59d074206cc2415817af6e22cac0ac6130d61604e39185a3244560462ce980f833e5bdac06c66509ae5dc2922c67d0b4a135c922580b864e0e4c9af58099dd63db40ef8ff08913135c2258488a82b08fc37f9414b00f083c3b88210b00b2324c01c795075d5fd6bfa8b32b0030e8cbefc5a52c450e561ca97deafff5084bfed3e52fa95feeba683b4aff30c1cb7f57f78436073abfaca7f2fae2c22bf9d7d52abe22f29afc39f26bd557e389955eafe31cf41908713298e5f52bf7c6830bf55fb6a8088c2afd7132425f57d78e461a2cbeb57e98dfe199c2f257e78b461dfabf2c5a52a395f8e44597d4afaf168cbeb57e1808601042f257df873e5cd2beec3a12f855f6e391854aafb31a2cbebc3a30efd5f56389872eafa75c0c3b897d19f9e3b540ef8f58af9f113c24557cd83520adc9b257838cba4ef418382a52f06235abe5c12f066d5f262e28671088e2282a2ec5c528b95f1e33086b122f745ec2ef57c58f161efa3c2c3f30f095f0e0ce9450af830b0c81157bfad520eb430283050d61464639b83210e3e188631091910e995ef68c597b6a407480cbddc6490ddd480e1949202af735b5437757b78c621b2c93f57b588aa160abd9c03d007e073a9b2c32726c951c638f9470871b0e741c657b1864e5cdabd7d28127795eb622188a0af570c4440187caaf5319e445047eb80a60154301426984d21fac3e551938e26464abd3c7d303215e9692984bcaaff1c8cabf435f828e0d7abd1cb43169251a45a057a197462e94a348baaaf3f1154921579d847e22fc4049700af370abc1ba5799a5ba4f94b5457978e1e17babcac6570ba55e4e2e2867111415e4627b86eeaf1f19c4451578d82a62c12bc5c02f07ba5ce2bc4c5730c660dd2bc3c68d08aa1942bc2c66b027939d673b84651ce95e0e3fa82c8af03554cb86518f9bd2463abbfc72518fd5df60b694deaef71a0c39085fca373063422391b8aef353640e95777aa025082bbac2b504e608f2bb9c25d0bf95dc6225848aaedf00b40db576d825606dabb5c39d291d5da61399764aecf42a42338e7aa36319948d857658e4a4272bb1c0bf1db55d8603e8077062d5d7e08080b6aebb197c450575b85360c5a1e0c3c108b93b967b381df1dc95c0e7ec97031ebd5d660ed8f58aeaf111c1b3575580f201dc1b555afab5e48041c744838722191c327877f0dbe161a23dc47b09061942a41c39f29055d4e2e2871d04ce227aba8c81111795d3e14d836aae9b1e54464574b873a5cd2ba4c605047e177aba3c055081200c2ba2c6450b0d5d0e2648486ae830bec17c868d269537b66f68de90f45492e925864f0b0549ce17d927306055cfe9098278ae7b06741c6573b86d60d4ab9cc5e52b76094a2f9c8990be5490e3469242ae6f0adc1ce8390a70f47d4272938711c1205e157832104ce0b561ac82d50ffa205ab9ac2b723a1032e06584beae67046c0b057318e3244ec8c5875f0c5a477228cc519096216129cdd2f5119e462c89d86f90caa4e6c1ba86c50c5a1d7ab97c605060a1ad2b96c6550df21752901c6ed0656480c2c3572b91d21e544718815075e05b41ad53b38e1a1bcc416882b0f2244ec9d9874cae535c94a9185810b0613fcb93c45b00615c9627e84590afd5c8ea5d834eae4300c402a9704ae3f00bc1e29704ae3b092caf6d70d2bda5c02b8dc307054a4c0ab8cc2af25ea4a048ee45f184ce477c30385f0ae2f1d34467918b0e32477431693a6adf3233c31696f8ae2b06343b287630c5a18ac36191b8ae2710cc20657118cee02fcb55875ea6bb11142c6935c8fef1fdc46d570faa764a04461570d863a5542b54c7130e5904562768114a88b1d14a2251498e724522000c41d0001501e2779406ac771064b1d426d850a09b2ad5c70d2b55551637e9544a55f1c14957530f8e8a4c3a989c055262555be38c956ead1f1c34b5448278226209ab18c0e92d1d556e0479630aa5b038ca96552182da5482360c6752ab518a631486c0a73f1c149cf57058d065c12951c05125455a460749690ac6703a4b1943f9884a) (q (ReplayFast.packedGroup 6 0x457c96e88b50fc613bc0638e112057155ca044e1191c24814471888b2faa1af437a93410e0f2de43838b58916b1d743c187e30ace238c40a871306420dbc1b297ab07520e9c165835b2176168410281fb1f4e3f7411197c48fc723848af88b50fc662643ae878306de0e9cbd584f1028a1c24a9e8517086e15940c490948fc71d743c1836f116a0e9cbd583331c263844470915f11c62054389832131fa2f2c96e835b06b2425412f826704c613bc0a28cd11e5a1c94a79833f0f7e1f8c81548b591c2457cb2098992de2238c37a888b0eba0dbc45a878306ca5eac1d4819f2c9e07ecbea90b90b663f72b78c75d0f060dbc27896f122ea4e7c0cf83a931f55bc638984f1319e238c445881511ca2074063875d06420dbcc6f819f0b0616042c298e91956330c65d855b0cea132c360849906b21ccc66a83eb04ba1814b7858e98c8a193c31e875d0f06238c40a80c70e260c841ac825d2bfa074cb0d98e8abfb07ecafe58e983a263a4c7fd0b9215a16d47ee58df89e21e0c1d498fb2f561c14a9e814528160c0428b804320295906470915f11c60c84b2092dd31bd63f61b7875d0f0661fc1d490ef2f5663f4a9e564191c2457cb209899a5ba2dcab20c75d0f06238c44580c70e260dbc27b9641089e61fcc4c83a905521c1cc7d56418eba1e0c1b7987f075243bcb2098fbb1f62bfab20d16930fe13dcb2090e92f5663f60a28f2d0a3614e47b9810d29e605ac3dc87c502ae63ee10f90951fee63e6baa91a4ac831c1487685570b6216cc28790e31fee0f94b2058f783c2537ac7ac67f098163ce21d98f186021382c73c6bd2681637e37a888b102a1c4c9b483590e5a2df412e98e68e0f4acc383860531b22ca2c67c63331bd22d638983210e7a22d49465579899655e219cc80b1116633c19c58158cf66052957c58b0b1e2d4a383c707028a0f9c95785170a2206243768350916b170c471888b116a138ca0498ef8aae1cbaabac6b1090a1814aba53b7917e4edc45e53ab8e0a4acc1f386052756143aa24c67f289163b62c5944686c3012c02483609e3b1c24287851307c23c72c75c66509ba0f84358843f0a215196a328574af5b196cbd658e98e0a05140a0961706d1639e30298c6b1cb0fa428b58e3886e5522c70c18b22ed637e2209898b1bb1bd4190824b2e1a636ec568820b1b31bdcb5458d7888a452ac6ac3cb31a3155c28758cb911618c2b95c4370a2d5bd61bb862d0c665bd2b77c29f2ddd3c760a18082818f031c3ff98d32e6220ac8aa8a8f018e1c4c19094d50ffe634c58b973110560eb41828631102a0d6412e8f1d2e560a8c946916123b95cae34698d49e3b076406387ff31a65cc441583af04460c843898631102a0d641d6828306b65cac3ae878311162184a6a928d11c2457ca1081132f8a0d941a28347162e2dccc6595e90f9a1f1cb8a87bb29e63c72c65c25d0ab6530c39983eb0bd61814b788b7caf8b044c0ec90952176169c106851b1dbe57a48be960caf570d9484a572bb1a61ffc063836f073613c40a287092a7a5cc428b882b22aa0ebc547821b033e61fc0e78585069b0c041a65715845a634298ed31d22c25c52ab7c54f0e4a0d5a76bc68105f93a46be294f2926f0d5c28a48018c9e0bf23ffc7130de660f2063c399126e19fcc6986632f561bdc37a86f106421c4c318881529aa0d94b98835b06b220ac024825d22aa0eb41d7828302da03c418888010f7a53cc24883110ffe1ebc063830512662c9c5838a7d2a3603542ae82fd1d223b5c15a85092e7124de1cc98d32f561bdc19087130c622054a6a8b2112662c1c49b86752e621a04ab7875f06b220ac151972b04ba0eb41d78305050603c417e951b01721334c6558d581aa0bf2bd5d8d30e260c84c1a863111162054a6a97312faa5aa41ad83591056156c1428117075a0ebc8aa95e901e25eaac69d2dd250623a494658d18fda1f941359369049d633e397812f24795d76bae8822b19b102c2aa58cb8cea55bc3198766b07b0c84c1e58c98c7a191435758c78e4a1a1c2fe58c58cf617fac52c25d3149630e9d085fe8c2b1854392867b080617eac60c3eb093162fe5639469159d62f60cd80cf042962ee059819b03a562e60598451091505de0bb8162b16f5bcc9d355698d0e55a2c5ac67b0e4a184c2fd4125824a059ac59d27f25021d4ac47c67b311d62c632282fcb15f09741ac57738d061c84bb958ad90160cd2c55d7470c0562a620283c8a923010c01e848c908f524446a4013908e004ac4cc3210b0a062cc4c8762b14f099c41098a5902a0d62317c8d5119e22d491d862eb147049c0b345f38be6218aa2dd15f0f22516c93f58a1a9b25ba4245588f8cc2623ac4fc43d09c148060cf9200b13b0abcc46557f8b2a55fac4dd28124fd5cf61cb973caebb1cf415484432eb962668b08376a4031c94205957d29f615522a9c1b30b2e48042a958978b3a56c2162c2c1058a2282c4ac66b22fd535633b82af29a9624e06a868d2486193c17f5891ab161914b57588f8c261abac46c6790886228abd4c4472f51622e0c588aeb11319dcb4745dd8cc217721eec3dd07915c9eb9297270afd55ae89d918b2ad5621e0d3845b0b0d621633a875eb107181ca3352f78552197497b542b863a50aca9d560f851e583ac40c0f901b1609639196c5304961fe0cf9870b0fb) (ReplayFast.packedGroup 6 0x2002367c60504ba61fc60a9765183617a4274c4451141139e39485b70b6642dc35290a8822b45f4063811512ce332453a8a79183a37a466c87050cc21b3c27384e91bb60c843898e909bb7156c66446cf86ca0c8439e836f0e261b3c1cd8dda9bd345f4063811512ce3074c6e8b8092cf5ffc6f484e312ce5e72c83c55b2fa95e7638080c706421c4c6068cc516da5e6496e860510425e748f74de98e025ffc3318365018e0c8439e8713302e20b445f83af2faa156c6068cc50d9e16cc6f457ff8b86173cc85990712cf139c274896725ba208491ec55b2fc5259e06383210e26259c59589630ab63a46bea97ff117e22f48af88091022477419b92db06b602441178e90a2fb1a040638713247a45f437a98f7199233643308b812aaa4b74182882111161e0c357855b2f1b1814399517da47a1a0406398f7199245f40a28709018e0c8438985cf321e138c2728cd32a7a145c2ab84372faa552445e85851022067cbc6835ab21f170cc83c55b2fe148f634080c70e26045437886f5028a13bcc7b8cd90f062e04330955525ba0c1441086af1116181491e8732b1ef0e643f158a58796155c2719430b12f13948c85865a3de57042fe46cf8dee1b3c459880f117e6192c41d1ef101661cac32c3352e921cb2c23c6f32faa22fcc17d15f0f224774313874cb043051438485130aae5f52c0ad37125e95e7e1cc8758af1f1964c41578b872e6192bc3c73b2f1d5df63a2982eaed30e84c4b555b8cd25e2aa33c7432f0d46c63a191b0a733039caad52f38cc2605296fc723304112263328488a4d3166cbcf52618cb2519a8d5c04f24c1237e1cb81a9071e1b64c7b88de99b746ac041804f097d0ce636c9268822b031c08a83390d02336c8beccd90cc21e0c5c0955525e65e6266dc0c7022a0ce45c080c70e260c84bcc92dd0c0a181c410917d19b50f3e331928886731a0419c97990cc604f438098470c0a197c1b280c709de0c841b7955525ba0c14411882123161ac4425880b111620ac26497d5075e155c2d985130a1e424409781c107960ea419b987108e2111460a4339818e198c09e87010e7e146c165871306422cac1e78b7b06721cb445f88bd1192457c40488110f2a508419b835b22aa0ebc9cc809a8673259c4b18b2b0cc613bc380860530fa08fcae083392eca20bc5bf83af075a182430582230442546a1e7c0c712ce258c59582cb0e260c841b7865725be1cb446288bf117a2324961880910221e542ea85d3066e0d6c1d783ad04920f3c0b582232a354b7e59584ef0e2618143038b7f0b921c94bb286ef04ba5da4ba892da88e711142c48472848b1964a33824b25bd045608a80c7048a32c43ac92d10732641a122d337018e09143438b812aaa5e641828605231f19943574245818e4cdc66d8b812f32181430392b319b1045612280c7022a2d6c3898321231d04563c187250b921cfcbc2870109de1bbc08a84ef018e1c4c190836f2ed222fc8af9421031645d4c0b92dd0ad22dd2bb4c4ef2d525f5430285572ed2144cad2c13b0661472630992b2822b5e1438083650cd61cfc389832106de42441d4987f022a463ebcc92dd0c0a20848bed8a52ec904568488de90b92146c16580c70e2625945ba917d117e23248af879523ba0eb41518633060a5b3408a517d89de1c9434387eb2d525f5430285572eca17ecbb4851305da472409d91fe822b1cf41b7909120ae42d41d4820b041a07ecad281d91eba3b647eb8fa3022a023c07395e922fa0302122c0c7048a32c406384ef0e021c4c1909910848b09143c1851b2f0a643cbbe80c70e26463abbed77d25ba20848c5888b10565f54c89c5b3075d5df62e280c70e260c8439e8b7b26d222fc45e88c922be22cc408879523ba50841ad83af22aa0acc2b4977c848b031c3898321048a32c438084ef3223198c09e8bff16b6641cbcc92dd0c0a2084c3e979d847e0ce2122c2450f05220e32c860728ce220c9b44245818e5e141b2871306de42441d4987f321e09148c7d18f2a9e5e628c7cb2b09de4594bce93aa848b0d940638321048a5554bcc92dd061e0c3430386091042462c6678a6b1832463c405882b09da0cdc1d7956182e21e7a122cde9018e1c4c190873d1656258c4b38b7516f6181c9b490b7117e22f4ab0915f101222cc408902323ba0cdc27684eb06b609141598e90b21f031c60d8b7f31ba5e64aa78cd6b21b2f145e883f51779505640e94248e63202c4458335282a1cc2c53c321314e47521e0c0a10781642e0638cc516da637460653af8c0a4ebac84c43b09c1463e063871306421cf45bd918f25b9641e0638bff195a5c745ad57ef8e425fbac82c4d70979640e0a98f72a75f1c849d797eeb20348144564529809a012429457e18cce5f82c7ec073008200fc038836b032d178630985e0a31b03548c658fb89965adac7bc63d22fd63a643d85b8b1bf4a048ea58cf811e63da8e7c7410e461bbc2aa91cf02fa049c0af58cdaf0a094ac4cc3eb0aae5f6abe2c71306c15bc610f900ca9c70434a715399a9322302946c2af24fd22d69cc874e8fff1c94c6647e38e02611a383c63d226d031e9468707018e611c38087078ffe238c470915f25ba22d43f192051116031cb78855b268e5f5437a8706ade323848af92dd16d559061df83e8a8cb457c90294649c23631c1d348b591c2))) (q (ReplayFast.packedGroup 6 0x7847d881bb03723a2c7999699325f5214a79592d81f2469485c592b93fe2b3c63d992b1f1e054c614592b93fe2b3c10f949d202152e62ad9120a717220493594b90eca21c435c861f2715649e3528486b2331c14ba4591587c214428acc3cb07ce4564644566f887a59bac38c6f70e595fae33a9386af4f11548c64e3b8e2e64625d5c5b907d65faa4ffd7a718e261c44ff8c7b1c7632443889919175538ee71d98c18cc61e049445871b0a6320abd3cbab13fe31ec26597a719064d1c2c4923b10f2156c2dc57a79c7627fc63d95110b3a324438b931b11c6222c278819f0b0a18f409e8bf124d3156c8a14babaf4e44ec6348e3b13fe31ec380987519221c5c98d875f292a31c4c8a8bab09ae49a2bd3c9ff18f6156c71d87012f4e61d464857a79c7631a445e89ff18f61c5c8a1978517e138ee64797a718d238ec46791469c775e9c6348e3b192227fc63d923b22764d1c98d8c8318e2614e27884b2af4f323cbd38e3b192227fc63d941b19061adc90386f9325a31c2bd3c58f0b1631a4641941b833e45da934d269190538ee6478c290de627fc63d855b1c765f5445f87910ea61bcc4ff8c7b0ab65f5445f92051c76189432d8c69302222b46414e3b8b1e162c6349811190527fea0d8c8f1c7627fc6484e3b8b4656a24ffd41b191e38ec4ff851b03b21c343af88e31016222cc3f8c8309de1c04bd38c692f0a2d245f886f727561cbc64485570496144c097833aaf4f1c343af88e1240a111c473879311ca20742c484cb25fe4d048a98571093213ac276855d011e0fecbd38840a837506c64889ff0e1a649aa0dd41b18d238ec2d187230de630a4c088c830b1613bcc8e871311aa233c40a888b24765f5495d85570d9a614aa0dce3b13fe110c265941b1922168c37991471852235c46a8713103a222c397855709de6304bed541b9c764834c3f8c82a45b1c142ef4e3ba836323c2778c2918e216845008a05325632443a087232ce21c4c379922d22ce61c4641992f11ae2354425881511161cbc2ab854f1c76051c0ae82070992135c1ad8c6906320c6c32d847317e202a480e946ab25f451c9e68c69325b49746444e3b985231c4c958c910e46168438996710e82506c64784ef0a9e051c0f982071c763c64634914711aa20541ad8319063651ac5f8525d8cc2112c92e592b98521c64a0d8c8f13fe649e3af88e10f2261fcc938c82b253162c9e659278b166472a0dcc2918e216844ff95a919221c643af88e31852198c39c870131ee2d245f883652e9237bca0d8c88b1ab11c4c6a85b8b24b08ec1985467856a519ac91c1c9091564860c38083086210ec25f591f8f221d42c38c58b30e2320ac8ec8ab169127fe30f89ff175619dc33c8c9118e2168c39196712b8a30a464787130de648b48b38c830b161d4c46a88cf102a222c91d97d50aae13bc2a78147040e0d6c78c86cd268231a2916c6f3040207f478c8c69228e235444597d50aae48b24ffc9ff323a067c641591d93fe062cbeb8c910cea31c406a85a11e3231a43158c29230b16242b89185112527febeb8c910cea31c42d080d51e3231a406a97d7192230a438c91671906146c2c4876311c248149a086bd0d9a13b44ff591b8e024b042ab98f70a265f2c5f849ffa90223a43ca88e70f26238c44588150e1a31ec50189ff03b2168461495ab2d520d641ad855f0aba0a140a3815704221f2c10d91d30b7a03d41d959158cde19d4638867717561c343ae991518d264669e89346b22f63dc5f859158a36159c336844b0cca135cc8892530909644625e84c101aa16aac85d90b1841643e35886b50cc61e0a16ec28f046e0b7413a590ba8d2308a007c7c90fd2003ac6ec08701815ae607d96b90cfe0372c41c4370086013c07d9298ae931bdc405888b299e5d24c6c541b8cb21bdc389824b299e506c406880f09c64b0c46485d731aa5f52c0dd8830f06606ac56c32f0721606ec41981b06ca30745ff858f2171620e08a875b17e9606e08a8bf5106204545fa9537182a0d9460e87832fff162c85c57ed833a5cda4b3c66512cd5f8e10f84c90b7d496e225925aaf8b4f0c2e3939f239a4d4abd7d81b11bd5e763c587d703210e3615b819d07195e6633297370dd64a44bbe53f38e120d529f3d44122fb092cc5688d4a2f70e4c0a290b78e124fca854c4d70cfe4952748c2b727cd37a627292ba9bb75cb495e93cc94eb108c21396c892c702a48bc48778cc2623c309917a86c3144427983e8822b29d43798115018e0c8438984e7305e611c409882d117e0d841ad8359075e0eb4b54816d01e20a0c215896316321e6cb8c98a710ed29e6086879e94eb04546ed86f714ea63dc53c4ddb86de04541d380c7064229d4c7b8365212229e46ed971d25ba5e64bfc88210c0a620c5e74ddb818e2c648ea97ed104216ccbf14a79818e2e34c2c8b2a94eb031c5e998591701259e3c186ae822b045437982cb018e0c84389984709ce60bc409882d117e0d6c1ac83ad2d520a0c21597c5075e05b407889632a351ca62ab86cf89de5022273d7af25b9045634080c706421cf4389917d06ca045435d86f70dea307460c866325a22cac154955525ba0c144118821104a462c40a888b10e220ac1ac83af22aa097455884e70e661814358934d25660f945ff865f0d9e30349a38c1509e2067c2c085852d9e) (q (ReplayFast.packedGroup 6 0x65b614c8254b2d70cb415d8390b2d31beca0a5967a462458acb2c63f226d3b867708fdf03be3d92cb1c70906aa0d4414b93f8b2c33da40ef8ee6b2bf3b4c0ef8f56b0930a941839848b2bb0f7c28b51e58ce24792735c24b1cd5656e2238570b2b30a3491658b7812e00c29e8d3d10ae15e463a19790adf31b3436186bd2de662dcb7c874cabbf1c24020803f06a5136626c95deb2af06749b2573b8e1201cc020803f00e25ceacaad281251954d618c9534b2a722f41f58845298565461f594c2ad4719c4b51590588966412ca7c70f0e26316aca6c21f1571495633e9254aa6b0abca9a57eb831a5faaba2d7450efd652e9189154b2931c4c190835b03b60ebaca3c8af25024bd2964d2dd25924552952c18d088e466c3ed920522be15d436692a4b28b1c441fa867110b9498e9de923124c5650e7f89941a0221dc480752d78e224b5aadec67b2b7917be33985eeb257170cc95589d8e7a6272c9fc233057d64f610f85beab1f1c3cac756d18d5a5b44357593ba0c6174480c56b183d65ac2c9cc0dd1d7564de30283eb2fdd64ce64280c718a52176303885cb26319fc25e53b1a4764ec2c95c65924d964760c593d6b0c706a4c319364a3ef42a4c069275020247dac8bd1eb0ec9638e90d888ea9831d943b1862d298163562ce97d8b07b0abcbd457eb8ade1b34954579b8f262092ba1c07b0be701fc114452d8be614b2ac6d1eb25e948d610f9234a9d71c64c1e5415b0b64ef29f1d79b27b34a04b1053b38d0246c299ec4550b0d4bb610f93d8a57f1a14ac651598d3a1942730c4050aa9324697687b8991f1994bbe4c83a7660eba63dc66516a931c6bb0928698d3505443f4bf1915e0c1ca754b4981f2035a567c4472fd5058603f8160940b087c9f14a018d1212f24ffc21f2301224622a85990afd223e99e8c8309e2223c3788891191e1bec37c8bf11912051428b8b4907ce1974634858f22b21d42448c88f267a320c2788a010b0a27fc2ab889118d25e14c8d8bf107ce1bf464449ff8de24cf464184f12a7a144c5f881c10dfa570c6444891a67a320c2788a010b0a062c448888f0d721af44ff8acf043e281463891690b3231ec648876311c6239c43087930fba14942df81e5099202e4614c67f257d28164ff8acf043e132c2df8e61079d280699e8c830c7a64c48ed4891911e1ae4378933d190613c49a49285140631a42898517140a638a447c88f0e2630a2447c9ff159e087c99e8c8309e2223c63488910e0a1c046448c8f2e86195c2c7857f08aa31c426599329123223c63489ff159e087c4488c8f0cb6163c99d9159140206e40e08fe494034cf464184f10b0a635422a8a00a2b323643c989ff159e087c99e8c8309e2144c2ab85ba91232244644993125a1281699e8c8325a227fc567821f0aae281422a9158940b155c99e8c830cce04f45f889ff159e087c278857f2286648c4638c910f2616642df8a01899631c2448d917111e31a45a4865f13fe2b3c10f933d190613c412588910a1e145c2ab8a010bae28140e085850c7a11548ed915998e2132c2df8e6190f244ec91c992a940b13c489b863d0b0a06e40df8fe508da3982501d64f250a07043834891911e2d241258c690cbe0f2c2eb8891101e533c6144a01a58623148a1488f93fe2b3c10f933d19064f0c8bb844f14060f9c6449743326e2804647866b2e125e140e18bf11692122c32c84c922b216fc3c9888e94030f9c6448a05267a320c8bb8a0107c20f2c0d181a723f24f0c2788743323a2fc4a9e814506724734c9c93bd169164e632a88d72586175c11f936b06a564761f3991d191164de1f38c89267a320c8bb84f10aae54f42898bf103825c24647991d8caa4bd446b92c322b22d22ba1c9ff159e087c99e8c830e121c045f88c8f0caa648cb108c9111aa1654445926918f5280e99e8c83089e45dc4ff8acf043e13c45018b493236323c9de88d511b2236c405888b0f261e54ba187050e1232245f895450496450c306860f076a0cd419d855f061e0c7c3cf57438a1e145c2ab81bf2e8616fac8dc7010cd65c2428b81cb09196346c6885b8b1ab23643c988d7109613c42c2844131a94cf6c8e8c69267a3244386991b191e47c43b1591ba67a3244c8e8c690b1227fc567821f290264d447188e12772202c9028c7b268213bc35e86cd32354cc632d85890d861ae49989340b26b21ec43c920522764d043618762a67b6474634933d326e21ec3c89934b26f27fc567821f323a31a42c4933d326e4d1c63d872326821b3436184e3258216f42ab84cb18e2167c3c0854f191e051c8a388d5102a0d6c614593790e22364c9ad1470f02323a99ed91d18d216244ff8acf043e64d4638932b267a31eac9ac9ff159e087cc8e8c690b12132c2de88850f2a4552c99c6f90ea623442de576dadb25db2c8ed91d0b16323c99b993193fe2b3c10f992332571e046485923a27a5202c8ed923325627fc567821f0f02323cc0e991cb24727fc567821f192264c42258c290752224cc918ff0b26332444ff8acf043e159c63885ad2472111c33a900f11c2239c9c387910f2631ecc8e92c109de323c2ab87012e1264b60e38512b247238447387910f2664742de8c8f099219acc919708b257449c4ff8acf043e404422f992b09de64b47c7853902f25024114807906c642e2c96d92d1e0e) (ReplayFast.packedGroup 6 0x67f4d0386dd0c821ba432585c70b92172c036806b00a2013c02a8a6d14e60fa432a86f929fa15449328a4f147e0fd48a68db91c522974cff85af22ee08141815a03852e53f2cfed9fd3405681e2e485cd0bed680ea5786410c72681cd0186af33ea5d3ad03c189295e190431c9a03340b5d3c3575a038c721b548bf8782b3f767ecb9b5a018dd21b5428759ff93ca29cc1338994b3fb1ba436a8517068f0d1c1b24dab9c9e38842e88daab3f706ac0d791f8b39b192c37599ccb3f308141c759f783ee4692cfac6e90daa060428954af8b920a7c2e394af0c3967b621b99ecb3e310fccf859f38c8218e435786b31bea66be14f99aeb3e30a74cbb59d38b8e1724ce98b7ab3df171c5368a69337e333c32486e90b1232b423f991ab3db19242e386390b96122c1f459eb8dd6171c2e6839929a167a632085c70b96020414d896707d1679e2e385c9053e10e430e59e599ca35ec1618d76ad871c3cb6159dd9bba00fc0e599bf33be67745c059e38d4e37d26e2c43f32ed366e147921099df366c6e282c319dd67866e68da5058633eacefcdc31b320b0c67659dd96ea162c6f559db88fe0fa2cecc6e90daa145acebce270b6a388aceac5c90b9614f420859d38c0e2dface8c48b02024a62ce7d2e925e96736b5f838eabd757ac6bb59cb838a06e480e59c98b12334a654c58b0b1e32a2c1ec6490c7260f2cdfc5cd0b9666face3c0f70105671631c86d5039245fa6eacdab1baa0b0c68059c383e608a2ce0c293242166fea919270b37b070409d81cb203966ee2e385cd2a9966e66d285d11c3566de37486d5336b10dc28959b382e203ac3ce91d30f521efc05599b180125c2ab05c1232c1566be21e9976b0bf30643038c1aa89f18fc32386aea53b1c24c2f944e9f8f0414bad4fb988764a72732cfb91f8e0b0c73259ab8cba5882cd0d011224216dc88b56e58c6e5b92ccfc5b5330b16cc889566789de48a29f8c8470ea54f3e4668897227145ce27293ce940718dcb33474ba22a3c1424991068e2b446c88684931e150196032998514210196034806d0aca155c38a8a0d00ca5e144d186f7333d019638a8a0d00ca01b44f4874b0b1227e4942870109e245a4501863d13da145c09e92392c7e268c4e4974911c51d2e4f4806500a2155c3a589f927e221ec43c9173240a44ec4f693412436138c3ff888ea7e3015402785b922a6132425f89ec8e9727a4032806700da4a1422a89ed09c24fc238ac06500aa014438a89f9330a2844cce84f70aaa1c9444786f327861d2c4f4598580ca66a2c5ac72309ee5d12905c45533091c56cd089e90b16019402a804f0aae1c544f684bf0896132426385b90d121a1443c99ab14211c56cd089e90b16019402a8557088e66a45088675270e482c90389f50caa27f4c5a888f24361c54471888b26ff4dfc95959a980d201b4c748564a2e7111c02a805110f621e4902913b257622b48b984e313ea28443918554b343019402a804f0aae668425f89ed3347132cc5559a18aae1324c5558e98e4613bcba258ab8b1666b4c744065b34227b433f99a113da668c50699a913f249944f48053003e0074032802123e2451c467923b263e27d42cf85373156638c50859ada40a1e449a086bd267166a6cd089ed00d201b4cd459abaae2223acd4c5930ac9669e1148f47843e3d1acd1d9a113da01a4036855724ca27a438098751422159438685930b4227e448385891409499633f8055009e112c93259a1b34201a4027806d0aae1594cd192d1141a1bcc9ce89e925661814cd3872b117e22f4463920522761e4c91c8a110b2a168c4fc8907088e162c2b88f0703ba16eacd3c70d0e1e2844802888eb347668c37986f7141a63dc4d159a380d201b42b299a10aae668c506939d13d24acc30299a7142255ce38695732471669e30290050b2a168c44789f9120e1c3c2c5872b334b4fd496059a3b3461e0450859a3b342171c034806d0aca1c1439f91cd0cce008403585570e1a48e4471888b0e5618148f791370682094acd0c9fd0aae668450686f933462354467888b227648e45089005111e485e3879216b3474bd44fe59a1b34228443c09005092201ac036861d266e198c33e96d0b34327f42ab86f5333f56ac4e4599d80d201b42b250058d061c843f54fff83be3ffc24990049d4b124c752599b8cfe18f425286acae8b014402a8554a963181ca5844838366120c37086ed2e896666170919cb32f11bc23188a0b32b147c7c8599382de537ab49c0552d25225613391e5112a457c8ea54918c9e18fca4859918b2a0652cc7c1fd29f5480627b9200b31b23848af970c85b31cecaac86c92f510b4e16c862d05a5662e33b8760a29319bc154865f2291662691d86c925754ce62c69338b30f111c25059858d12131acc1c80b0c6161f6309987cb30310bc20858678d7e1d328f2c71b23c95ee638487430c92116cbdc57bb8e865eec2c352038e121d0c27b85950e46480cc33597f88aa1664942434d869a073acbec71d314d65ee2e4872508161a143ff86ef0c06049c2fc597988ae0344263583d81661232bdec73d0e9a235c46797bd3079483e2e18655241e4bd23cbc79706ed65de2e485c70c3965d615487618ec265d435f94d2b2eb1d7c35c8760b2e7195c37c858d0ea565c643888e710e665be94194c08787180c2fe83c32e25))))) (q (q (q (ReplayFast.packedGroup 6 0x42c08d813119bd58ce08381e119e2670c6704dbb820e57e264bcc9701c6039c6dd8e050d5233aaafcc6e90daa08a40dc95a1830e144a64bc5c70b9610e41f4845f192e0764a6e8dbb1c0a4b563528d009bbb53cc0898cdf2c3a4b5264bcc97010e023c6dd8e0519c606f4cd78ddc992f325c2e385cb08720fa422f85c9018a1ec43d380ad1b76041c114807d0c394b562848cf89b7733dc0e48dfa992f171c2e5843907d20b2cce08c971b760b3c6e4829d1b5f192431c848b01fe0c5a64bcc97059667046d78dc3820e469264bc107059e1aa48d28dc287fb171c2e58d87086a38141f48ce508be00d404380e3015a53743d487a503b21ebc06282cb07fa67046bc82cf0d5235ea1fec7bd1066363c64b8d890a1234a4a798d451afa681c6c7841f07d652bc1fe851b2b09325e20f86e90daa155c2898d7d2be635dc14496ed26e6351242ccc9710b2362a64bc859192e1f1271bce370a3e356264bc0b90992325c6d1521184f24b4a6b2c0b91b45325e0e48dfc90b302e426487c510b2325c6d181bb0392359270fc6e90b8e172c36a99b507d1368e32485c70c72172c24583e900da66dc699c13b3009325e6b18c97099219242e386390b96122c1f484370b62362264bc1c31afd216632483eb0c8202e426484c100861ba431c85cd0b96062c04785850b6221642c7858b192e28bc24598b90062042c6d181c91c3e34ccb194da396ba171c65b86eb0b9a5344601825925a921662d886e90c92062c2c283eb0c8202e426484c10b8e18e42e686d510b232dc65c99eb22fe2d746018259049635dc6d181c933d921662d886e90c92062c2c2841b01d2162426a808f031619241f586410172132426080e910ae21643d787a72d2202b40ec818d1c3e48446788cfd1a02507e3b885aca423192c37581c9338a0e3c6394e1f83b2507c6c48d8d1c3b14e42d44e1b8caa1be490e4e158ef2169a702c5c70b9610d4ced4db79c62124c7144d8382f259926b3c051024648426a8c6e90daa144a699d5a10325344e21899d48f8b1f14d004cf38dba1ba4477c05100aa15423e2ce050a3638742e495d70a723854af28d5119e6013c0298d131b6e34cc6c1816d33fa039470d8e1f083e17ac14288ef12421e3cd0287c51ace388608981569c3733cc6fbc06b00da65da699ccf300a636dc035806d1c3a386caeb8e1533de34cc32486e90c72172436a81b9038e16148bf8e190bd665dc70f4cf3b3de34cc6798d83038e37da70bd2af16b133cecf78d33007e04ec8fc80851c0a387429c8d511c36146c0b699fd1c42359c08994df02ae1f1c3d38e1719e603ac2c480ac9c2f381470e85391aa205b428d99fd33de34cc01f813b23f238846b3811302ae1f2c3da983d0ac2575c70a80951a265a44a5095f91c2d3886cf78e211a653816cf78d331c0a49c4710c1c11bed386652b858b14dd381670e8e190b5638843b88e04b40b38741028e049c33387470c81fb1c0938666c18e1b33de34cc2da85b31c2e3864cffc1832c9167f6cf78d3303b6077c6b393831a25660608d91f8a707013c9c158b78b92172ccc052118b9a172c01e98b685cb0a3c1729210b3f7022407680aaac5b0b9cb1659f58f76026acf7c12f33b1674e08799d2b3d30a6c9fc59e383e208a2cefc105338705e4ce159cb8372046cce559dd8c9218e424291a8b3a705c409959cb80a24072cdec19b23f162ce37e86fb16f1606e07280f11a15601601f99caaf0300fccde541fa83e076c0ee8d04983719043258a71809e014c181496794e2259c6fa4a718b8e29c462c8c1b18be5e0430292f511ae4b0cb96823f13ca259c37586d5167a1a9c9308be533ba0d4a60dd78114e22cf460d86050b9231742e38c590e1e5514c0257818b9229c462e85c718b2181cbc0580587322f92bc0c9671be55afe2e485cd051e09e2950d6bf00a61904325839d25425afe37599faa83f35140f08d06a70700fc2e685cb013a04740184cd7831a162ca0f4a7192ce37d45388782979f0aa4c594a7198360e644b385c7303629c45bd86fd179e181466b86a51bd6379cb5485b53009335e31c86d50ead2f3e4b399d31be529c62e389670b9a09646cc8a7130362f3c6f08c1b1b66335cb5f830527060e74bc08c8cad7f259c320863933be1ac4cf78dea99af171c5368a690b9a09644b386410dd2192c37585cb19ae5afccef82fd012a0e5c0e581c300620ea4103812cad7f259ccf14bcf979e092c58c4cd78b92173414982789837259c6ee4b7f9a9235742f58d5294e30b2c53883a712ce3782538d9f514e266eccf482670b92171c66b86eb0c960e3c4b3839318362dfc6d9c24b1b3129c62e485cd059609f45388db506fe36ca538c2cb0b9267fc1338a712d7d67d6cf489671b861724133830716fd67a62e485cd059609f44b38dae902f1c743398816b3a3363469d8cfd2a42356a4b3c96733a201fc04099eb06c567461b299fd12ce171c2e5978507d1388ed068e22a95f682c6c24967b3fa52bccf48a7b12ce1ba436a851303021e0c32086393409259e02185c70b9610dc1f486410c9218e44b399d10d6167a6a5786410c7267a43c186acb3d3171c2e599fd33d210dc1f49a09008652bc4b3c64109be4a644b359e9b3fa52bccf499f506d538f620f841d1c79683e3749408b41b38cc2f58dbab41735e42f58d8eb413) (q (ReplayFast.packedGroup 6 0x34440fd8d1e82e71f1421c85c70b960fa405880430c9218e407c8173116e33b40c3848b131208a2676c7c5016205cc6a548b7887214246a641738d4a17ca058c5f3018a1f1468380b133ce35f2058c1730d5610d47028db70dd21b54cf288b70162144a45bce0519ca35ec0768db733ca363c2e48da31b0a107c02685c70b9610d41f4845f01fa35dc14480430a124e0c6c48d631afa02240c091e1015a46dc0b787a91af252bc6a287e9045a09ac16587031b1905ce0b985091b1222dc6c341739b1e361c2148d291b7633940778ced1b0205cc6be98831b1136066db8d7705ca35e40258d8f051200e43cc87bb1b0253b46b14d8181f658b46c04dbb9a5236ec0b4816b02e635146c484370aca14e46c64dbb9b0e36ec07a8d7b1b8e0b9c6c04dc7809e172c2e68043012a00c407b86e90dd6370406b8dc7033204b26e3c6410c921724104815d2f4936ee6c78db71aee0a246c384291b76013c2e585cd00860254018810b0f3e34a26ddc6e90daa01340248d851a8a10b4cea85129b6f36dccdd8cec9b6f013c02186e90b8e172c21a80fd07d235f414b95cd0106062478e45f3818a17cc6c840b18a12171c2e583e908be33940218db70f7e1eac05880ed1af6620c6be4db79a52013ca798d452c16073a6d9c29f239536be1f48d8b8c9218e4adb49898b9a172c0278095131117ce3e285f31b16041c0c396630452348c36e86e90b9207e40f885551b4712ac1ab4d8b886e142470f80430c9218e46c5848a931326240184d8b81fe190432486e90dd617342e595051a46013c04a8031131203640dd812d33aa14e425e49898dd21bac0f881eb025917ce3e285f31a9626248d58d229313172c2e3843907d21ba436a851302fe041c02185c90c3a135c0358357131237c26a5c4391a9917ce3e28d4b1a46392c0fc80f90be6353632486e90b8e18e42e586d507d2489c2894d4b8f8a10d402186410c721abc691804f116237d242cc5c9009e014c68a8d211a3a34242f58e1883d31b74374822903f207c42aa40c58f8a03140f4885893131b7432086e9045235940fa81fb22ea154470a41e98f8a02e40f48d9b0dd21b5428985c909220d5c6db86e90c72171c2e5843707d2192424581bb0dd616146a6812d01fe061c02185cd317200c40358053131208a40c385a30ac92626320864b0b8e17242d695fd0c3a36bcc8741e98f8a352c37486d50a2607a40838e051b1601ac2e385cd04aa1ba436a8513030e01ac1b58107030e08a44c481fb1be1262637586d506a6041c4c44c1b82d6538a4c4cc1b00a601ac18b89891b8e0b3c6da49898b8e24c44c48db312d9362e37486d50a26061c05c80430dba1bac37193111acb066411441e9886a041c0c38e051aca07a41144d6580a2061c05c8043203a54140ae82289a9b07d470e4d4b8f8a381405c804333961f1428485c70b9610d41f4845f1c0a1724248835701721b7432486e90daa15446a587a92d3233d467c8ce119f6147c67e81b90b0a338c2d3808f03c2664cc3a858b149a34ca6a5c7c50a12172424883571a96572437486dd0aa202e42e385cd1a6605140358a4704ae26b44a6824b1b4d352e3e487bd0a1217241ab86e90dba15440bf84351c0a02e40218649037216142d481fb1a66051403581d906da352c6718cf51bba33826a5ce0b1bca038c01a817f020e02e4320864b083a3594b768d4d2be646dc6a38d49045a362c354829f05fa352c04182c3059e24c26c5cd490fd23574a9282cf2e9e352a6b2c17f020e171c2e6827f0106014c6b292d3028a095a6b2c27f32ed21662e4849106ae36142498d871b1a171c2e5843507d2117c7028ce52d321ea43de86e90daa21646948513039e53ccb158d4490b3381467280e3006a10d402185c70b9a14240a28d89083a21646a296ed04fe095c6bb99770512363a42cc13b028202e40289609203903163e285c9018a21646c283571aca12a46c64d658b920d5c05c86410c92361c26195d71b1222de2d88d8a90b31f142e385cb10b210d470283e908be22dc67a94dd03b2041c6b28d5302f208a26b2d6990f521ef4a9694f31ad206e469a48b7886a381408380b9008622dc64bc0550dba1ba437586e30daa407409d851333aa4c4245bc0552bf206660cc99bc90b31f1405c8d9b01720ff46b281c91bf10ff632086490dd2172436a83570986575c28940c581721f1442c83fd192e031445b8d9b838a368a45bcc97018a0fac70486490c8202e426085c90b9a33b445b8e231bce172451a8043336e22c2676c6410c721ac253cc1f326d9031637485c70b961b5421a810707d2117c06294dd03b229e4b01851294f303142e385cb086a0fa422f94dd03b2041c064c17f04510316702804719fe107c0648ceb01ce0a2c0628a7902f207a4a9f4a799c0a33840dc8cdf0f6f05ac53c40c581ce10d4702804319c6031467081e12c5e1ecc3de87c91bb90316671808f01ce041c951817919da46dc14b8ce919ce0b3c11680c52a4a1fb43db40c99c0a33fc21a80431b76338c04796330192016c06187b30f7a1f246ee8ce100a222c467640c99c0a041c02180c90596366c67485eb19e2670c671963301721b7437486eb0dc6172436a8cfd03f62484943817f262136ee7028dbb03de33f2064ce050172010c6719633011e03243d987bd0f9237746708051203a) (ReplayFast.packedGroup 6 0x10dc7028d0733aa359cceb8d1f009a026c3df82590b6a340a12cc7c502e61fa40588e051a0e359c68f809b0f7e1eec3d8843733aa675c026817d00a205c401b80431c5e106c12c91d31a3a09fcce34d078f8a381405887e902e200dc4c481731a0e1efc68a8e2f1b9a35640248e432bae675c20d91d305163914cf38dea9a2b1f147028d070f7e02c40b985b51aaa38c402495d733ae340e6f380b10fd205c401b87c533ce38cc6818d629a0f1fa40588d070b6a53cc6aa4d078fd253cc6ac47bb8f8a05cc3f480b10f76026c2848e1f08be341ca798d151c0a347c6b38d550b6a356268fc0b11ad616d46b64d1582e6338c670962b19f9341e3d387bb1a0d340e4c485c90b9a09fc13c8dac99bf262405880f301e237223f4c7c502e61fa428495d71a751fa63e281730a1202c469c8d351a6e1f140b985090fd234f4cd78d308fd31f140b985091c0a337c01a80b1009a262469780f11c3e117c145841f1a62681c3f48d2d01fa340cb4c82cf0f521e943ce87af043a63723f4c41f13121f140b985091a5e0a2c7028cdf016201340788e1f08be086c02181890fd2340c0278fb9052e34ac16191e1039e05b4b058d268fd31f140b98509086e062402191b71a5a17ac66f89891a5e387c22f86410c96172405c9699059e0bf43d4898d0fd2020ca928297045a34aa682c1730f8a172468a8da31a0a35a268acd151a13575c68f4d058b92368cb748e2893131f140b986390a12387c324898909161aa4058821b00861724682804f1b460b94cdd92d31a7e5ba4b058e491c52107cce84d059a12341469f4d5181d6026ca4296729a7f1f140b9850913125fdc0584d098c721f140b985091c3e19244c4848b0d56392a682cd3f0f8a05cc21b86390a12387c324898909161aa408480b10086575cb158d5119ba348468a8d05083e54841428d0d2caa34226a8cd3f0f8a05cc31c85091c3e19244c4848b0d52117c05880e51aa25a643d487bd29e61aac6af4d51abca33fc67a8ce1083e1edc1428d4dad7e33a269fc6390f8a05cc2848e1f0c92262424586ab1a7d26263e281730a1202c470289891a9934de2da8d36931335440e187c51c0a05cc05889891aae16d468e8d6d1c86026caeb87b933ae1ebc12c4d5781621f147028989018a05c46a881c30b9a171caa681731b4234646b580471c6238d4aeb86a733ae38cc144841f19d9262605881711aa2070c08087c51c0a05cc21b850900861ba4375804f012a0b948fc810b025a05f4cea80831312675c13f829d1aae1e7c20d841f1c65354608085cd0b8e55343e28e0502e610dc0218d511aca620c94c805500a6011402880b1018a675c6fd80b10b6a106c6d28d591b7a0a043db4d65816235942da8dea9acb1f147028dfa9ac7107c8e94d57844602c26a8c0b10f8a05cc2848e051a9b34dc2da8d389a97171c2e68dad2a9a4b4a6a2c5c70b9a09546cb4d1b81f658b2688d6a10f31341ecd880ac99db043c3cf4c9785160a1c6d495f31be50a86028998084b30774b48417381621f140b98e051c5905ce0b985cb0f8a171c21c83e90162192431c848b0d5209646e585b31b9909660b987c5087218e42e385cb07d2192424586e90daa144c09d8141008609643e2804302e610e42e385cb07d21ba436a851302825024aee86390c92122c68382a101621aa4694845f0b92578c6769253192e1a947204d07850e0a0c6cc98331b29325e64b82c30b66369264bd5e523c210742d98e268543344405841738f8a010c37486d5054238142898141027605cc12cc5cb0b9a0144018960902be058c80e80d104125ad20b9c2a10dd250242e385cd192e096405885c90f8a10d4af192531a0e33b4af28e051a221f147028173016203942e385cb086a0fa422f85c90b9a5a643d4879d04fe484264bc2a10dd21b54289813b028202c43e28e05086a1724af192531a0e344464b80b101d600d42e487c5086a578c92995e50b8e172c1f4845f1c0a010c2e6804f01fa00c4041808504fe346a694c0f101d633aa68dcced0f321e9c0568d1199f216cc67d4d079c7a38942158e2a99db05d40b68d56992f346c2d98d1c931301340258db890b311148a445f39c6e389a150ce2d016105ce01c803519cd0316079960481631f142f980b102e60314150898902fe03e411499f703f23832150cc970b9a013c07c8859131205fc2e39a0f04b2010c2e485cb19da020c09d82a1006208a4067827c99db325c31c8641086a1ac264bc85913121aac6a6804f01f205fc02185cd0b96020418b813b0062033c11449899aa2216607c818710b208a245bcd5d083e354a42cc187009e010c07c8437010609fc2848e1f0c9218e42e481f103f226242458da32bca1aac7148d5b1c9234ec67e8dcf083e03b43db43fd83ee07e43bf40c582e602c406287c5116e34446838ced0086216402a842d07fa35947028c969a231ba436a95a090b33444035885933d60d8c6864d1199da08a402186dd0dd21bac37186d51aca34a40e48d11262134a670f80430dd21bac0ea80b323f204b4688c1f51a3d341e67680430c921ba42e685cb24e25a94a918069045133b62e385cb00f636ba45bc0430c721b546cd81c7037249c40e2843522fe34cc64b885882e702c42f987c502e622dc3528d9a916f1f1406280b102e6354421c85cb0b8e0fa40c38d8b0452))) (q (ReplayFast.packedGroup 6 0x19842f2490fa92246c247fc2e5121623fc53b490b89e200fc02187010a2d23fe17288ff099628ec481c071007e010c03a851122d2159247fd14711b21e4c2c7803f008616e447dc5570a21217632d991e85cb00fc021851105ca2174c00898900e201d42ab85652c3e167c48188ff308e5714492485d80e200fc021807510b90b96038803f008601d417288f389de337a45bc55b0e221cba172c2e5115300fc021851685cb22a41728ce9131201c401f804300ea1bc4384870519c6244c48588fb1232162c32a95990d9a4f9c47948a985ca33a44c4803f0086144403880750aae1594beb985d073e23fcc23890285cb00fc0218701258e1c044c48071007e010c03a82e512265f5c1d185650a2a1b7c45442e58e020b944c4803f008633ac48c88b70b861bd4481890f19e313bc28b490f921e156c27297f111fd33ae038803f008601d46714ce9931201c401f804300ea2494671d7d719bf15942884ccb89ca5562644c03f00864b1a5e7c65b26b92dfe0f08f48916b0c84379945b116a204c41699489313076445b807100de00fc01e804300e601d4288836b131208a42b284ef0a2e1c041cd81d6931300fc02187092bbe237e3768516916f1a2c038806f007e0054021807300ea0adc1cf8511116e4854a2a85650b3e14d406c927305fe1a9c2fd91a0916f00fc02188a38da21b7c28b485d8da21b7c39185650a2921067ca94931e811fc610f8f968fdb0adc46f47e984ae1f2a3f3c2812e291f1632a865d12ad1eee37995948e07166406c450b8cba2f3a281c6f510b910b62e188a30fe24c0a1ebd3710e690b9637f97e08543014c027864f0c8a0c0a144c42d2c8109660d5832f2e6d095e01a80472bdd07a6281850b0ddd042e2cf957c80b7015c02d805f038a072c6bf405b81620f2c37486d50a1e016c08580ef00ae361c0c380e31a32038411481f71c11042e07080b10796192421d96150216016c07680e31a1612b46e7410b80b6038c070810b03d2017468441e9b3d234340c3843b03d25412085c05b01da015c6bd86ab1b21031605883cb3401016e02d8cf501620f2c37486d50a1e575c67e405b80b6017e05883cb33b1016e670805b0a36147c67e8cf900be337407499ff19ed016e02d8cf719fa03a466e805f80ae33940bf80e12cf9016e02b8ce501620ee4670805b00be031466e80e719d61aa467f81b919c6044cb1981570f96210c1fd85eb1a99031602b8ce501620ee467080e12706338c08980c50216124405883cb0c921ba431c86d5091a590c28740c582fe597202bc05f01c202c407580e504ae015cafb8cdd0d520b9467f8ce900ba33d41dc85eb018a338412c8ce30226076c14483fb098a57a2144c05d19ea02c41e586490a3e33f467c84ad0876585212cd6e919f9031602b80eb04ae039466e95f719e20b9c3818cfc80af015c06280b10796677202bc0e500ae095c3558d228217016c02f825880bb12ac1eb405780ae1b5405883cb009e571c374851680af013c01e809523f2095c17286a90b9a171caa6805701c21bac02e828901b60b2c17388cb0f8a0f5c08582a11b39042e08580b10c921ba42e48d431a8e35246a98b7f045a0ee4a92888f0b0a1eec3f343d78b92172ca8b42a18f8a025401e82a12bb634ec05885d1009e00f404a91f90216016c02f80e1016e117ca8983d701611f1612b86a90d56393a144c05d009e00f404a91f90216095c35485cd0b8e553424884ad09560a223ddc0b10076171c2e4822d0ba21e1c0c78cca85131bac36a86dd0dd25eec12b82e500ae0384058803b0c96171c2e48dbf1b4e35bc6ad8e291c9208b414483b90ba217ac1fc8afd1996210410387870722063c644428983b2035c1738e0c80bb01740ec81db29b212b46b7405d84ae0254027803d23f20b94070805d01b6124425684ab051236fa12cc25902ad0a2637486eb028e04b4085825701c20a24af495c92d2a0a6c6f8428984ae1f2c4218e2901620fe43548e4884d70ee41fb405d84ae0254027803d23f21ba43758147025a0b9c02e810b04ae013caf4851b316e381c6f0961d053606047dc8e0a80bb095c17382cb009e0b943e687ed1b6a17342e3954d007a01740708d9d1bc208b414d86a9030209ac0418e0f085e17ac703426984d2055212cc7cb10860fda12bcd293036013c01e809523f205ce05883cb0dd21b5409d851681631f14058898902e634a47028cde82e702c43e281730a12096431c8e1f0c92122c3f481711312117c2e385cd0f7622dc13f8d011aa20a2468187a90f7a04dca7983331a0e095c35292d3340e37ca144c27f05160a246a24d018c721f140b985091c3e1924245898919d60a2c68047bb84b21fa43e281730a12387c22f80b10f76354467e95d719e91eee05887c502e6142412c87bb0f8e18e470f864909161fa422f85c91a0a345408694f303be1efcaf487ab0a365a649298cf49a2b1f140b984371a2a38a4cea8d5a9a2b575c6a9962b1ad122de05887c502e6142412c87bb0c72387c324848b0fd205c401b845f009a0fac3cc841f1a02354468187a90f7a53cc68386a51ae23924b1588b69a0f392c6af962b1ae5340e05887c502e6142470f845f0fd218e4324848b1a0235444c485c70b9a5a64a2c8d030d4a65b46ea4d039ae23484b748e489a0334043528cfe84b302c43f487c502e6) (q (ReplayFast.packedGroup 6 0x1cd436287110492108c19b801b0d4a0ebc0198005007a16dc73b400581d666cc002800701565214b85401ba5ea236c3ca803d006639f49df83af2a4266cc7b1804d11da151c8534017802a4bd446a888b26d201644b5898b1296256a00ac041008602bc2f180af0cfa01640388019003601cc03a8947002a25ac13b8a5f0e1e005c2088565148a156c81d90b0802f01644c3981313f6629c4ed401580b201c40378017002a035c1148919043e3f3c3b8815f2e05251e02c898700de00544a3932b117225f24a3c07100ea15944a38a4492fb036c5189395123102be02c80af0bc3244c4c340af80e201d40578565007e010c28840af8df6181433e80af3026244c4fd89db11864f94c6c40af80b201c4037803d002a010c06b822912fa178448c821f1fa23f7472f92631d661a9405f80af1fa925f60398075122618724abc8ff12ae244c531495780e601c41b6895692d71c8402c801900e609d484e495791fe01644c7894b12bd254618e98db1185252e02c8041060e092c9679016928f156c859494388c201644c986050c0e5dec4c5493b8dfa515a216c659085924be18e94d488c31184c36892e88c324ec230892f12be63f401f8043126a1c34a4a88e31116450c2ab855b1436252a49dc46112be24bc1cc89350e1a5254470915f11860e5c49f492f925e63f42308059131e0e64497c05908c2263c3f1805908c2263c1cb8059125e01644bb896b0ec36634a40446192261d84230870d00b224bc4b5916311aa222c01f80430a221e262ab914288c311844ab92f5119e44ec910893a88c31d844a184611352458c467913b2442276a230c2a50cee1e2439c92f5241e235c46792c322764884bc1846122ae26623b0c059122623ec3b0892f130e25dc37c971712dd1d863c4891311f6196c33b894712ae27ec1528760928f1e2447d865b0df2251ca4f893e928f1be42e187090cb64bdc4e28c890e32635c4fb49438df21bec4d4478992fa250c01e80430912251c48987890f8a4ae44a8497d935e1c2401f804125c6197401e804312fa279c2448c89139525f632e82a93316016401e804312fa12243b0867512fd272e4f592b913ed26be02c8913135e25ac4d98677322e4bd24d7c91300b21bec4d78987277a092c46a880b299e25ba4d7d163119e44ec910865d00b226bcc44897c935f458c467913b007a010c2449239139d26a648989b28bc3198402080430bc126964678989a31644eca60496782c6085a492d13b100d243ecb89340920701243db48a98df24cea3c4c03d0086113cb0942e5918a1cba02cc8a900b2243c172807100de00fc02180751396031c4f388fb134a23fc51087890b16144450b856530fe06a4bd9478986361bd49f3894280b323fc02c87890c0a243c303892500e200fc02180750a22240c2b2946914a924964878789115201bc03a84e1124a0b94038804100e6259c4c4895f146e092c2658369203d2626172914711ae235446792c3101644ec91c894722ae273c18d95ca92cf26a44dd891fa472242e8f591468f130164172870d121e1e2448f9239145a251c4858a370b1e259c6ed8709049626a248fc059121e0b94481895113ae031c4fb88fb25c226ba47dc3272e751e2637a803f0086238c44588fa80b3111448786570b860b9439c82cb006616244c4891f13e2155c2ad855d0abe28a433a84cb2472239447088e71096207445092050f26460cb5b8499093e022c9a08571230203ac1e6804d2dba13b43d987b10f121e743d382a700b128a601f8043146e28a450dc70125f527c648f82e5131216244e988ff146d274e8a9916f2471247e4c4858905ca243c37a870d00e200fc0218075143628ec3b1993513a6239447188e1073a4b0c405888b240a4d042718a4b0c0a181c4f885150aae15942dd9469043e247a4f8c70113e251f44ef4a3b9476274e50d82e5121e2624386876311ca238c47092c3111648148af9341268e138c3668a4b0c0a181c4e98a4094971bd401f804324c21cac2ab851513e31c2438089ba93a70b94a3489f1018e274a520d551111d28ee172870d0ec60adc2c482e5088a243c37a870d007e010c47188e1111648149a0857109c6062c1c886d931de145250dc98911fe257a4c4c90f05ca195c38686f531d9243e489890e92cf1c3401f80430de6451c46a88cf111648ec39592d70aae145427184f109de4d04520490f9152286c48788ff14c5243e8a388cf22760b9444989da91530b943ae88ff0f0623fc020916500e2010c03988a9121e298c1b59026921f0b9445486f30e1a1814020916512ce262448787c5144a28c2487c041008636ac32a82e50d02243c5168a258cea4e9a4c4c6f305ca1c344c4865531d926261728a310f8a4ae24b3c03d00861222454c2e50d0201048b288ff007a010c24489670f8a1bcc386803f115223ee47d872a91531bcc01e8043091222fc45e879122761d4c2c588a929221b548d892391459259e386803f0086298c4af8a370dea48e447288e32586222c930872b25ae26ec2ab8a4b0e124bea492c709115123fe038803f008601d4380898885cb0b9434088a90e121c044df8a77124a259c51288ff0b1a296a4b3c967121e162c52d49898a2223ceaa18516915301c401f804300ea23cc454492585ca244c53486f512ca278c18d93e69227010402187050bcb) (ReplayFast.packedGroup 6 0x3d124c5c4cb12ee117c034806703be264c4c5846d04523fe24c9c067003a02da4c5c06900ce08a47314977809e01444cc48a98e622374033801d004601b4519898b11ca239c9618793115228e44a38a1307d202dc519802100d625dc27887010a2e051412a89491356092c8ab846d08ca39a24bbc90d00d2019c4c989a9045225da4d4ca33004201ac27887010a2e051412a894908ce39ac4d54993809e01447c18efb03be16f24bbc04f00a23fec77a81df1eed251e46e844f0cd65accbe781c32e1122a64c588e10f2222a450984f122ee062c9f489ed328e2522398c731128e25dc4d5898b11c21e448b189489317224c4e849358b5e24d24bbc73111ba251c4c58993247223843c8916312ee25124cccf8312fe3bea4c9c977134d262e4a38731009e01442c784cb1f063bec4bf88fd0df6261eabb933a92ff01a403380551315251e4a3897f120e031c480497f8e6225fc32d858f128e01a40338055009e01444c384cb1f063bec4c5c2291ffd261e4f689a50ea125fe4a388dd12ee27a406389cc928f23744c3898b142625fc484806900ce251a4c5c3270e62171c46e805500a2163c32d898b121a264c2d78a2b220e3e3438b851f1409264e38497910e16263e379944693171cc42c788dd11fe25fe2d784f730c51cc62e388dd009e1cc4384896b147224a44bf8327130e288c26584432f9a264405f8efd0ece16bc3859790930f237422781a92d6525fe398896b125228e4034806700aa013c114821f07523e5a4b7c51f21fd1cc646e805500a225bc51c89ab12fe1cc42ad8a2b09ee154437089d12f16031c4f6473193a21bdc333870d0e6125fe37b86670e1a155c4e8873191260c6c39888e292df1c3491c88e3111625bc49488fd0f1223f437b923911c6222c38688dd0e5e0154028855b122213dc2a886e112025e2c063890692df48e4471888b102a1c3446e806900aa0144035896f137a1bdc4bf84f70f12154439289e106d229bcc6c831b0e5e0d642f5909f0b62428a4bfc06900aa013c03685af149a15942ad910292df2374034806712de16bc4a3c8ff128e24d6114893492df199c37f923911c6222c386802100d625dc4b786f704a6177c4bec6050e5925be27b923911ce1e4c02a805112de155c2a886e1133a5e2c06389a292ef113c920496f934e132cc9e496b8cce04f24b2c1750e5d257e27b805500a24ea4368855092b706fcbe7491380aa013c87a8ef5092643ca46ec5ad11ba244a4abcf7f09263e124a5c06900ce08a246ec06900ce2374114894b121a28bc51c821f0b16403a4a5c8ff126a250c4a3c04f00a216d477e81df1f09250e48a858b125123760348067045223745178915043e24d246ec01f003a013c02888dd121a087c75d900f16fe16247cc8a13106206da49fc397226d2376027805111fe162449a85b51dfa3e140ef88dd121124d602a804f200e3aec249900091bb5e1433584470cea1ce4010806b226e0e5c1299165126a23f447b8907123a5c3415486290cb2237249ac055009e4c740329103043e24662d89006922716b40348067003e00744968a5d147e23fc2c4858b144e29ecb848397045206dc508821f23c523fe02a804f0e9523ee21c83e70c3923b69a3932d119906d600282bb036923ae17096b8897b42a493a829d09ae19fc22584bd2d7a10cccbb4853a15249d414e84d70cca112cc06848502020f2c058977d062d210e25d84b50ca10d4e38483528fcb14e4a0e47cfa96a08a23e2cac50b1e2b423cdc0f92349178e36186cd28c61d8a2f0c61710a5174e98580dd01b2138404f86812d95173e002966e8a6700d4688446183b6055a1fbc7b51086030c00683f686ab0ee420c83d486a312ac06c43238e8a0c9cad1430b87ea530a126c0d50d1a0e749bc415d800a1a34392840b0c064634cbc8273243e4c340ae8554827305f429985648267222c40a871331b20d64302977281af00143739291249102bea80970c80eb0c6c49d407388460f42038c70906560d52037c179024659da02cc16f02ad010e15c80d3014d0106412928310e2236c2b9803f8c4a1d4201eceb31f7a0b3c7e14033a476462c8cc401b838e070410740199faa3acc2498fd2802f00140a2870906a204e43768338802b47549409146800b016400285e1002a1be402c800512de01cc00c8275002e25dc4a1982f117e5aa2002c005002e006c49f4005800a006c4758032800b005400280410086194c3e787c48067005437982af00360014199803f007a00cc020962127c6235446788db25d2222c8c5879506160c2493f86c506460c941d7872d0e5e10ac0ba91d30f361e643df87e50f4e04cc12695ff1cb1006e18380150cba4ba4b10401791f6001200ac0050e1200fc02092e311fe28244ef801500b2263c157955323b9005647f8059131e0c1c4af40079daa0b3c81b400591fe00144dd86f3000e005c46a888b0029005e00288ff13764ef449a4015ad522662003c0050c0a001c4d98461137e016400c80730c0e26dc13a977a800b118402c807100de01cc03a836d000a264c00a8605000e4a7c4a58964802b118400a891314d1005647f846114ee1bec97a88d511165aa44f140078082010c2f1400580e601c41b689570df601cc03a80150b9e195497a88d711aa236c961880b11161e5400b86050c3a1cb4930972d0ba6)))) (q (q (ReplayFast.packedGroup 6 0x12662cc93c283331c6c1fa8671088e139494a8498800b00140cc4cf5800a3ee2675c005254133a600299be99c700149014cdf800a5ee266dc0052df53226002969298f700149f54a77800a5e62534c0053241298e00297ae94bf001466d4a5b800a512252ac0052b61292e00295ae836300140d84a45800a5c9a2a9c0050aa52906002976894770014c0f4a37800a5d1a518c0052e5128b6002972094530014b604a21800a5b5250dc0052531285e0029522942b00148ca4a13800a5672504c005279127ee00293c693ef001492f49f1800a51124f5c00526190ce6002833893cf001498749e3800a40521e3c005078d22c600288b093bf001489849db800a487a4ebc00523fd274e0029224939f00148fc49cd800a44ba4e5c005236d00c600280308107001404149c597620c1c5a849b784ce26da4dfce7f058640a2052c0a508b926ee00299cd125923ae33688bc91971d04c3b42fb856e1d14939830305f6027405086a111961bac47549b7a3ca47f498d46e58dd21b7c37286d731451f3e0c287ce93670c9c94e49af8e6e483a4d4c6f53289266638297c4931f1c4c1ad497f8df64f9a0dac0a3036905762d0815c92ef1d14748459381f267da1e1c645078513662c9920088af112c26c435181fa0d42135c41904d5010e22b804292df166cbd3495f81ca5b72241c3a10905256e27c98a8928f1664905493f81c6637249ac66118f524b638493da869f1c241a749138b2a62d247fc6652ae9237637b97f29153080cc50462f8e7618ba2f8c71d0be121d639292be8fdf1cdcbd642458dfa09123dbc6fb2df91cc639d97a88cdb1bdcaaf46278de6464a000c16f0001178e21e9324893f00ecb1d42c1800a10fc14e92a684df1e448af831d2a76189c93f4019809e015400c84bf04de16ac22a98f485031c0489b81c10a2509be140804f00aa006410e849122d20b04137891512121624386849f1252146c034801f003a013c028806b226e0e5c09e88f7036e241c1b688fd015e3b647ae94a11f45127e8f8921b0ebe2484336837884df0b0400c91690502013c02a821d093e2864137858f14b244dc09e8397136225544fc84cf843e02ba137c06900ce007c00e804f00a2133c52c893f04dd133e386865b131d127e16080190502013c02a821d093e133c49f806900ce013c02882290f0616467c78f0703be4042267c5890b1624fc511449f809e015410e849f099e11142c8870d13921d8c47188e111d2222c9028795268219fc35e97be8b230634a309278899f27a40c6984128c250cc2f1449f8b124c744f443798e4a1faa1b4c3972b850b0693280188503006433f892d009e015400c821d00d2014403584c10882193c2258455144e29742c4828114f6451c467923b24f215c4508818b26ca0da476c81e11eb90a0689b892d00d2019c00f801d009e01441cb826f836e669a10ec6370c7a130200cc21d147e24b446e801914f60a04513844f04de4904536426f843a24b451f801914f60a041378a268503132c2c7897684df087400c8a7b11ba113cb598969031606a4ca38a108033087400c8947144d006610e892d0032570c10f98f7072e25a44e080af1421006610e8a3f08be198c49688dd00d2019c02a8023009e01ac03683e909e21c0428b9137045252f410f8018843b1cc446e802300da22a410e87ef12120fa426584f104de0a0447f85af12be155c4e94281923a2424036802307d2019c00e802100d6163c23689290e02095405b88f70a2e39a4125814511f909be10e8731123a1fbc484806d00460fa445484cb0b8619d439c8067003a0084035891304aa02dc47b9239205a3a0c160999711c90876454873111ba0154029802100d60de426784cd04de113cb59849f0b22087443a84931f7e09547db828111ba113cb598055008a013c3db8e8f0cca256a43ac18b2d5648e210ec8a906f22374398826f089e5acc24f8591099a133c2da821d03be1994be78053009e3b24022802100d6095475f80390502474c3df81bf29e63a5a2c8c96f0b6a164224fc1bb093d164602a804f00a23a6c2498f4284df22a41bc826f0e622374011806d143a0fa443a89350b2216ba4b7c055009e01447528f7c926b015402780511efe124c753487584de22a41bc806d0e62008c1f48a1d11ba01a403388750b6a164449a487580d2019c027897f0452087c75c459180aa014c4af85570dea55cc3028607318a287a1bcc06d0e62008c3f783e9115225dc13788dd00a20de42c88f7486f301b439880230fde0fa41bc826f1152237402a81df2472239c3c985bf0aae257c2d7896f142916462b3805500a23e1c7bd83b908321e0c1e88747107221d42c847ef8e6222a446e844f2d6606a40c589470fde299440f89fc8fdf1fbc4c5ca0d109f031c4f047efab1a48e224fc6652f9d0de639888dd0046013c0368efd0b5e13dc1bc8ef307d245d433297cf009e070c771437991ba013c77e85af09ee014475180551dee09bc1e5837922ea121c0df8e9508d704340b5952686f322a4137867511ba48e4472881d093e18cc22096b3139a062c1bc81a913d109be45486750e621ce402a80530046013c036845f0996110c1f4897713164bfc77e8ef71d8e345c779884f103a16bc23583b908320d9c472851b045e50f4a2f921b07f61fbc137498b899601444c5894b043e) (q (ReplayFast.packedGroup 6 0xe545b78a41151614acbe68b26872b00cc5a388b510ca0adc1cf889116ce168c54583950a5a14ae5bc821f316614aa1cac39f072a234e1b29090916b162c2c48b7910622d52448c4e5166e1cec0198b47073e22441ca8365164e226e2ad8ddf11b9224638f84e500662d1c5bc980b164e0c6cc598d2c90cb1cec0198b47056e0e7ca2a951d166e1c8c5bb8b670b8a156c27288dd0a5b514c593403391a600cc4488b150a5a2dbc2c5858916f22d54432978515160d941d190928a5b224458a8b3711a63414278964f116a2a2c2bf8b672456087c296863d02a63d245bc81bd226d224659b88d306de0b2c44d8b6f1a0a13c41d288912a3a62445af8b77112a2d9a44dc0330b1616246a68b788067226c0198d0516dd00ce0198b6709ca34f45bc8627166d00ce01981e29137078c545821f11362dbc0c68d4700662d9a6a3c4e5264e4ee244dc89b12b222d458a82af1a7a2de4379874f0f6e233c593918b19c6062c1ba4d3d8f02078a44dc21f03c62d9c9dc887b0f22522444d48d391a634f4545821f03c61dc47f898f9212134f62d1859d0b4a2d9c5b78b5f0e22156c6f4886d10c2222c18594c316ee0facbc697ee91a7234c54585a30b3a2d9c5b7871109ca162c2c48b7916aa5e14593831d0dee49a4c0b88be91a7078c296889b8f022de2432c21f0b1206345aa9785164e2066a80935a8a5b087c379852b9abe0b6e41683ae83c735a40f1872326562d7c2ca8b6f0b462a2c16d8b15242a2d1c0c68b37064214ac43d852d13fe4aa469e452d8b160f3c5bc452ba2be1e448a7935b1a8e2de20f1cd6916ce078c5b7859d15160b6c58a8b370a562ddc39092151ad62d1a295cb67166e35a40f18b6f0b3a2a2c0a9859916be1c7c1fa852d0c0a44e444d88650ab614aa296cb671ad2078c5b7859916be0fd459b859d1516054c38f855b0a56218c430881d10fa23345aa97e324a9078e2728d690a5a2ddc0f18a8b0b4a2d7c33888ed07ea156c5aa819922b61324302925483c70b6c58a8b37043e078c0c5818d29162d1a296c2db162a2cdc39096c5242a2a2c5a3821f031a078a16dcd6905b616945af85a316ce2cdc6a88b471ade225440c8b7685b72cdc54588d316be02fc6b88b770a5a2dbc16d8d51168d35c6165928f1aa20e92469ca8b166e35a42cc932b16de35145b3489da93a3dca296cb3704ce1c743398d690b2a16645b38b5f02a647941fa852d113a1b3440d926e85b7099c33982af06420b6c4694d6f9ad216945af85a316ce2cdc6b7889516ed35be59b8d690b462d9c38f859d16de1c84341977b0c0618141f5855b298653343994819a51e2cdc1658d6904ba1c4c6a88b47074a0c842d1859d06b22d9c5b788191036156c272886511924ebc3994d51966e0b2c6a88d6f07424a3c84a8b77282e509a6b7cb5f05962a2c05f8d6f1dbe4d6406f80dd1f4e009403b80f902be3f740ed8f629adf2a2cbaa80dd234a4c826a8cb371ad216649958b6f1aa22d9a6b6c58b09e22dba6afd15f0f22357c3a74d699ad22d1c59b93bf16ee559491b8b671ad62a2c1d1997d162935ae1908153131e0f3c4098b790de660ba6b4cb372aca48dc5b383a11516054c7c895852175359e0638b369a8f5e7c5934d059a0a351cc3f8b669a0b35545bd8b791aca113c5aa858f1ace2d1cc3c8d0516cd359e69b8b369a8f351c31e8d65833e59b26a3cd4716f635562ce95109a8f359489b4d059a8e2a2c6aa88e10f221d4438b861f0c4a196c682938716aa2d1ca9c8b6e9a8f1c5c10f876311c2239c8af87910f26351c5bc93b91abf163c2c58b5516de45dca9b818b229e2d1a6a3c7170ec6239c3c9821f27721c5c3b188e3102a357c6a38b369acb356c6b24d478e2e351c6b2c399164d357e10f8b372d5a062cb84913716aa18f42c4966d16dd356e38b876311c6222c9344d57863a49fa6aac893166d337e22c8cde9aa7163c69b48d18b7a23443a840338f022de42c586f30e9e233c8c5803315165f5c58a91d5166d34f669e8b549aa30b2c6a28a8b07421694bf2909316ee505c8224d458ab61c7c6a2942316f22114379959e916b61ec5bc85950e4651545a38b372fae2a2c45a858f27862d526a3c15328e935166a48b55088a16246a29279168e0e5c6a34d4d96aa35263c093369a8f1e043ac4d45843e21bc91d881d10f250949dc8b5f16ce167cad44d438dde143c69fc3cb016134a6a9b8b548adf34a4a0441e382a613940f187db240a4d1c2b78b550b1634f699b8b789a77450c9f2935a9a730cbc0d5838a9a6f1c6419097312de6233c3a84d35888a4612693d1c71a4e468a698c299053e0d4a697c4db062a033410ec21d0d6534b6317874e976f2edc5ff996916b534ae10a8219044a058a694c39313f5349e30985dc9a47156c3974d21ae56144a68fc3e90e0a144a68ec0f926ed346689e889289b313648b34269822607840c940c1a75a3432007cd0d0ec61d944389476801704bc28940098506003c3d980c10012002c1344d1783f64a1a68ac295069d344629a85a69a1b239ca4043738d9a0dca685c099016d342636f940889d31cec2744d07889a0f22681c65b1a0534163af88e122be1e443a786bf22d526ee1c989ba8baf19542eb93cc90032004b714d03806a00ec222858d08e93406384987499f3195497a85d7a57a00e401d86f90bad) (ReplayFast.packedGroup 6 0x36e60788db89de70e6c0e84ee9a06a17ac8334ee38a12072c243400981ce0022764ca230b122962757c58916e538765da858b17650b9e173927a896b12d4ccc4db59c3a36d475781df1e793b1ec9d90769b6b07740ed8ea895b336d456f858b15b10d061a093a2812f025c05b4ec588a2029a2c3d3090b0d3afe6908e9e9d17180cb828239234d14b629691c29ad7275c6b58e8a9b1356fc69c8d888a5b14b40cb4ebb8e221c4c3878c489d731dc44204eb783ea4a1a6ddc0491b753ac619483529d1f5dd41d24e77ae4a39da5b3c1891d1d0a3e1478b669d3f13c4b9293c331c938564e98e9e9af738546bd4ead8862104a39ac43707d11cce39986b90e693a9605080de9d471c14cae4ea1800e415274fc70532ba00c274dc58b0d913a4e74997ee9d2f591c1a581b69d2b2ff42c58bf89d2714d4a8e4e9184725692747d5f10ac93a2e01889d307913a262da90d49d0f2ef45e28bd103322f2a676c17119d90136026804b008e3b12731c6672e71388e7118e629d0b077c7744e83885238f26ddc04d1b7535ee6bd8f129b23168c2ca81b684f709fc13d8d909c4703c47114e639c4603d40768e629cef00a4bb74e69897e10c47344e6d88624c9246fc6d911bd36d62c4858f15f103de07b80951b6a5362735c239006139a63448e5f898612fc229841095d32bac57496c315cd3976a8e868b26c539660ed8fac9c2b05c470a4e55850e3ed2006c03b0f3a1ea42369645001a4e12729c025036d394601c85d1084a5742725ced11f3a07847aa4e419de23fdc0ef8f729c7b00dcafa4e37a9ee257a71ac4210f5935ee0b8816b1e7d21064208d7a96ef087c5bb4e318b6241ba716d1b52dbe0e92712ce25223a107c8804e258852106c8874e239c4603ac0798e6c9c4739740778fc49c13382475880e31cb9387e70f8e2301de03a47284e239cc6038c75b4e1f81d603cc0728e549c3b3e6c75e81e11e95386677f81df1f0d38560b68f0c9c1f1bb4959825506a5383687685b521c536ae6d58e929a7f051469f944c9c17543c89399852011382607580e51ca5381e2d990729c0b53f41a94dfba0e637d62da906a9be34abc3a84de5903621ca6f0c29f27f137760c4954a9bb701a41b54dd58b1623426e7d2f50df253126e6cd0b0132019c5104dcb9ec63e9c0f08ede945b1d0434196d91459372615c931505f9371e0a281d69a7f0a5c9f9402b8e1200ac69f81269b5b014c6d64dbf83ba59826ddc0471d4136e607380ed1ca136de79885b31e650f169d0840d078a145a6dad7d901b5240e21589029b5f021c0554dad944200c411893f29b57077c7874da983be3dc26d3d36f27e5358e0268d6282c7048c0b14da583fa48aa6d1c17901f2678a6d0c66524b53676b4085649b372304a4c94f29b3310c4a514d9780764e120bbc11b02ed365682b8287204536466c8828b050640fa6c8d033050a416a6c6d4f9016d1f0e3e183549b170a3c13a4d89a85e00c26c3c55b28453606392855087af1bcc1eb96209af73ce47ca81df1d59210642081dd03b63a7a004c2cf00112dde7cc8b771d7502aec9780aa88cf35ec2338e8b08ca3a12233c46708d243ea6bdd0f71d0e11b488b4d799d12119c87c4d779da2124c83349bf937e417a6b9c4cb0b7221f443d888b240a639c39748698ab621a46f44d718b12512a6b7c6052fdd35b61e598fa9ad70f6c01846c98cba0a9439b84470cf21b24450886f11ae4aec35e943e8d931b2435d95989ad319c4aab4d6789ca4d846f44d5f85521974c33927e9aa3063491d918b280245026a6c55b11b9351e9a881549a8b061408385ce81af1bac06b4d3d8e1261aa696c5892d3133d60278cf49a5308cc1294d058bb65b4cb1a4b7f820610d4b3d4b7b8a8e083a5bcc7372855149e1d7816d02ea149a5bbc1dd16fd2dbe3469910804b009c0124b67847209e25afc31d06422f925aad1db0c7a59b23f6c31d0fd92d1e5eb832117cd297e0658a5e966f42d423490aa804b009419845bb90f216ea593c0530526020a538d46917b1223649d888d22ad18de31f863714e12c5612e8a8b8e320d62520c98513b265f452b4a3b97da0c6c61249bb985a0c6c5fa47ed86362cb23a4c2f126161942295c4450b1215c21cac6250d7a1d242b640338fda0e545bc852b16de13c44dd8b4700662dec0d495370b0a2d5422a865b16be55dc3a847ed872a2de44dd87ed168d22d64738793230114ae4dd8b470a561d6c5bc452b80662dec686887113762d1c45a926b031628ec59383270a564d9251dc9bb168e22d40198b7b001e238437d8d5e937700cc6b38b7a92b31beca7548918c0a61c2432c18d27151fb62c78d6d0b162d549f48b6e8f83116422d80308a5b0ca412a424f849e1f04a794395966e00cc5bd875b018e2d1a0f1c18b2c9d00ce0f1878100662d1c4328395164e0c9ca29852b87260aeca684395872a14ac545439590ca1fb45b78b790a5a00cc5a3819d2fba2c9cc59874f119e48ec1ca85a30b4a2d9c6f48b5e872b00cc5a3996b072a2c54a8e8b7706ca2cdc13e92ea90cb1fb45b78395162a00cc5a381e312b21db41d08b37151614ac6a28b2716ce13bc4dd47ed80662d1c4ac8a41151614ac51d8b268a5b00cc5a388b516de14b45bc858f1a5114b60198b4712b222d45318b6e872b00cc5a3839516de1fb40198b4712b2))) (q (ReplayFast.packedGroup 6 0x4a9e379872aa29f05eca95451d8de61472020d6f90082453c8eb9298a547208c94651bba376104a28ec3210a3a611a950d18b2f6e62728c8c68704e6180a28ed191305e1474409898ea53f5d7496e44898912494c671529d8e0a1772099c31b02654a661b997888cd319a494c51df8e3e099c8ef91e499d7138c005833694ef33ac1ce8c8f054229da94acceb04b20e74bbe996b25294a661f387052e7124964928892a52b116c22c82a1006129560d995b314a91e161f787848dd71b7437552918c0a49e611f969ea4df22fc3c8926ba5ea1d3432e803296f31bec5bc41b183624cf292fc5c30dea5fc292dc02f0cc20944328916508b949561ac825d2ef6181439952498de6564ca445227856e0c5a912d211090948860c18e6c862b47b412680530629487e15d832d0479350e3768d42a42318f432286aca41f666cc7a520ba1ea541272cce591fe5350e50483909427284c2c2436186c248a2375c6d50dd61ba46a1508585164212904c55b1685186630d86190105395e044808f1cad0e16a948385057a04b40184fada6161a8c34b96ba9edf18f432286b09d8b0ae4762408dab820232776ceed1f5a07847b751c1a7424704b094f4d9e9a41c280fc665203d438e26b867f2cb6574a803d0e30b6243b279dc35100525a3272cd0071cb23cea803c1db1edd131eb1f84c69477401c51d52038df60c743cb4fc9a2423e3c28f91089e9b41b42d98fc89d833b047a681df1f7534a6ae08d292e0d3abe9578eaf1c2d480636f850e898f0a2426347078e0e59b286fc66b2f9d3fc686f8ff10b6216cc7f6408d9a520bf2045c08d011622828ffc435085e0f227ffc65d1ffd47f63288099327d437e7f890df0b6a3fba872c27305f9438663580c7186d3fc687290e10b6e3fc28fcc70d2ac61cb28f5c6f50e59478e5bf8510a22b5574ae986b09233246488a518d89ca0302867c31d302d3f867f090cea1ab463486a51798fc645e28f0d4c724d1402680499a0a303460489351c78cde1974cba51b7856a4eca8dad15f0f22357a8d5d1a304660be415f50cfa19e3f942db90c8a22b445480751a189be1374041519580fe5382863c69523293f867f085b30b6a431a88ad1150b6e447a8ccc4f11eee1602888d0e90b663fda804d99f201a16c48044919a222246480551118b6616d488851958d3e464e0818d0aa30b1aac838486b888e21acc425181a02616cc8915179a30246127f1c65922f223fa7f0cfe30b623f828c6cfe70b6643428c2c78321ad46063c190d30b663fa28b7cc73099631aa8b5c0fd32113e4e34a8f92893b132c24e5161a2765202728c63d0c8a1aca6cfcad1018e2b0224fc0b11ca2127c6cf4f838e461c243448f82a0af19fc26b905724e9454e62a8115190d44f6173932f0d6544e6a7c86b2a2631c94ade512f89161a543284cf7816211b42328cf6a2534ffcba697d4a23b1c3418e98cb2285443e8b094808ba703f42e94f938d3e19426c6c1031b193c3e14492f306ad38767878e1c9e6f1994c5c83389d573cdc75581df1f25440621f843b0d61185e33d86170bf5131e33f84c6a1f364cc669427185f21a04139827126c543de21d96cea1eb10fc21d86b4a1e743ecb129108a16302c421284191c55428e13782daa13f223c5ea870f2285425e649811518bd416e30b9468a0af5aec2605045809e015425f4381865e0e0452d503f843e403a81dc67d302540de884912920a140b610f8d18862b0c4c18a8082a04f0ca419582bf14b500fe2c5803e91a3196c2c784cb11a1408ebcd85be99af162c66b86bf25d90e563a883950e9d40762c5901c807f5be4007997111c215b43c8803ea03f541c358448f8cca60fa05ac66509be02d424786b2a03b481c904874ea02f4ec443c501591c2003a803c321063a2f727ffc65500653616b128d849ff74c241704ff9830e4a1a1a5c68b056e0a3c18142e98ac2158c1a542df85be0ba43284fd5a01e3e340ef8f049fa74c8c3a84fd19de23dcc0f08fae87f70ee420c83fa9f8b20fc1fd48c191820fdc3e54461822611827e1c33318353f063d396789f7f3cd46ce8f908a071c3c2814ee59dca3f9a75bc1791d6d376e0358dda9b9f1cecbe44b5f8caa373a4ddcb5f137521962c588649a5f1a04697446182da11824ccc74313310bce10082f29d4713cc7514fb98cc661f2682c2991a090f7622683dc99c719fcc82495b9226338a241c59d0905114e229895a9f6f1684cbd43398dda0ce2299c0eb0a653d4e37d93f09d9b3f047a981df1d993e0e25f8f83098601545144d619a82306c6b04f7b9ef6449a7cdc7232fcd3e662d087232fbe081cb144f95841e14e410a4f83897e14c4324864109853dfe2d084be9efb525c11b94f484d3023c1344f7ba02616d488d4f778b5616bc7bac4552cd93dc638295329cab39547e14f61969a045459e4e759cea11a423690969e8b06a42d547c18f8259b2735c0552c6e101c735452d8a5a096a704c0fd26e903d607480f51da11dee704877a9b4f369c8e14e098efa1b84a364db99b7238227a1c17102da3c4279cd9611fd13cc61a495a69e3b10dc789c2892c7e130276ecedd03be3d82733ce67202211a480442f385e64d62787c58f0b122f2a786c33d0735386670c90089dff08dc13a4efb889e5062774cee920ed3bde7f485b521ad3bd6cff8509090d) (q (ReplayFast.packedGroup 6 0x1bae002892c8133001404c46e9800a589a170c00505c104ae002812a867f001419f46e3800a56d236ec00528d5049e00281268a0f001428346d5800a467208fc005023d1a1e00291ac8ca300148e6464b800a1942324c0050ddd190655b831b1551179638482510bc918e633097488be71a24a8e984b24a6193c50045d187be09522e6d7331081172e69b98e2835f56fc0d745c98e1e182c39645c78df61be45fd44c782a648ac7a4449fa4f6001407d8ffa893b3e24805427d9b1609f2246d20f097d0ff689691ba8363166c0d84339b01a470217dca1324950b7687186b482e73c64263412988861272062c2dd1fe902c63868c5c815b1a1c87240618b1235ca02fc68105f50176195833880b71b8473540578dfe398a006c1291ca5001636a86390c9202c41e5800500ae017c00681c7037207148bf9271091a286202bc0050c721b5402d8005018a061c05883cb0c92192c2e685cb00ae041c21d805f027606e40e280312c2a4be4a9f405780ae031400286dd0c8218e435686b11ff2017c69983fd0f05016e9c5917e80af001400680b100be071402b846d25aa33da02bc0b10796192431c80c5000a017c0e2848d038e1b548bf8ce91b8a0a64cf8800d19de385a006c00500be071c6fe400581620f2c2e385c90b9a0014035805300aa37dc00694af1b1e298412a95ea801b00146fb805500a6011403580b1079618e42e68057001a117c6a59443093d003600680050b8e015c3748067009e014403680b1079619243718a1d0b1211b4375805f028a66747f5805b19ee338466e961519ce077c8b485a10ba22bda02dc9930009003600285f3001a146ccce4057800a37dc034806b06d637ca006cdf700aa42c4028805b00a60114058803b1ab236f47138e4502da0a141dc85eb1f8a1e3a002c0b107960014c1e8173139d00160028d7f01621eb4030800519ca11b4062805f00ae67fc28d916b2f02124402e8d84800b018402b8ce90f5a003402f80c5016218e436a800508da02b467e917f21ee5e02002c7ad00c2015c02f813b19d2031431c86d5143e45fc0e98005270637fcb0c8ad91a1e077c6a74a1f80be67fc28d80b122d65e0424884ad00ba58947144061818a1eb4006805f00ae67fc28d843b19d218e436a95cf039612448bf8061015b171c2e4858f0b12287c6684061816258946fc95d71bfd015e3d6800d00be051406281830c0a190431c86b124ce33cc6be400d8f5a031405885cd0b96017c67d99ff1bce363c02b813b006202146f58cff08da02b43d4883900c2393c72486ab2bae14e46e890b12bca325c0064061816201840b683d11aba0ee46898e2a9bd7072c7004de7818a33eccf886a533e533ee06287ad0b8e172467d8d8f087e58e46be4cfb99f616d47194cfb8b8e172421f963919e716d46f347ad80be1eb467d936f19e533ee3558e4699e7031402f8cf31c8a33ecaf98dea99f702c41e599b9270d1eb605880c500be33cc72284250b9a172c717813b0062021472195d71c4e0ee43d68cfb26df072c6fe4cf38b8e172421f96391bd5287e3038ccc8be733cc6fb805500a601442e48e451b7a389c2f9936e943b171c2e48a1f0c0e28729cac94b0b461e0a374cdf700aa014436e86e90b8e1724ba2999d2b92291c52486071c913b26084843b14352866764858b0b1e28629c5c1c700bd4e1e2e399e1006545ae21d80b107961924b0a916b00ce5e0224fc0570442127a9c2c06d00ce13829bcc54702c94dd614c834e90031a344004d278e12014c6938a21069d4dbe2f58a48a6db10acb764eb1851a3ac413a53658cfa4cb29b0c4f127be4c3a9aed56726594d660be8d992c9213028acc67d22b14d4672898f4a2b35aec35946938d2645626cfcd9f1609176633086650bb2574c35a51b3b27e3ac415f4ff58c7e08dc13e4fdb93a6144a7e6c74323653cfe33e91389d4b16b4a9785ae9d333c440ef8e98908719444218ea49d67156c55c4eab8cc25ce274ec7130e1a2b0a0eeceab03ba3acc0f08f3e83bb07740ed8e9c9dbb3b747ed4eefb2be3f326d4ceef1b523fd299ed0d721a616c4866532d8d6a547c3595007a00e43a2870d0e119614c9e35986b50cf61872992d40508721442988c7012622599a2ebc9170bae248a991c5a92d8e16b2990c67d0cfe16b2957ca811522031c53f4d898da24aba23dc05f08f506be6c481af0061322627796291912153a98ac70d2ac61cba6b1c2851ac531763898c5c871367e41c4451587ce1c1428a52fda5fa418213ec27d04e94b6631f92d8a25f19fcb7286b284fb178413e50d18dae4fea228c6650e8a114415e912e98bb1c3c62e47bb8f76434227dc4fb065e04b2730c03113d6398236bc6d10dae153a988c05f239914c629d853085d7036c15f82eaa5571c649559196926f13bc49b97daa61f13c4289530da1a2147c7b3530389962f9a23dc47b0a214bee4459144a5ef1bf4acd52ed874e43ba94ac1b32529432e386831d2ad653fa45ac8b5263516ee9d885ba8f77432c2db8fe68c4b4b5c3dd88bf0c4a6402975d93725ad4ba630283eb2fde223a971c23f2dad4b864bf8bc0882b3ab420a52d389ca18ba967c6f72fa94b1e379959289d3171433984e8a5271bcca0a4415a526105295fc673287549b632e926ca57b031c59750e5856a43920b1c21702c60852957c6df0a29) (ReplayFast.packedGroup 6 0x85e78f810f01361ee43d787d120e6381c837821f006e37646fa843b20ea431c768808f12be0644165836f074a4182025c45f076e01ca01bc03720de43447038fca806f43447e58dfb006e3b440258cf50312425401b8ed1041a41d201bc0371f3a085c1029074842f00dc7ce82171eaa07fc83a4217806e3e7486880b9028e3f1410b403784c6051401b4263806e012c9c4905c808f0d0c324403787fa3c7c08790d11f96023c07281d907a61ecc3ea80c3032200dccfa87c6806f10a4157867921a2043c7e58171006e023c072804703b211841fc83212dfe674c3df825f23ce57543fc425f8a36124412f826323a61e2c20b83ed076e10348334429a0ba43447e5895f085205140c0804b06c510a63d983d38f7a43441e98fca87fb3d54871906087f305b4a5f40f59da2124425494b701ea41aa1e9c09b1e3d012e8688fcb1bf6417414f8533085243447e58297203200e403c808100fa272c81a804b04fe209c8318ec707f2573c22f8481231e41cc2f086811b823b4407286012a2e0ff41db83d30b6620dc83787990a7a05b47aa4601a0ee419c77483b90c2218041e943f9a0ba14cc41390d11f9607642488297053e418c2149019007201e4040807d139640d4025907704fe49d404b90b123523e7476894b70f6620cc3ce83f902da05d48338f551b3241ba413cb7f0cfe3e4a214d0770852109420f906b20c6419c5bf83bf05b914ce82e90d11f960a5c80c803900f2020403e89cb206a012c14f90771cde41848729075041608141068f551f3a3b4429984290856109420f906b20de418c83385351f9914ce075827f00f202043c788270a661ebc835845f1b7e124427050e59f9605b47aa90e3841641d2868d06103f641d2863c4ad0ba53fee8618f55022604347fd8f9ca18741840f9969d294e4172593c43d164d42c607580e51cde46a476850578e1214c2813c08104fe10341db8d96a0171244b174ffb83723c7a7fad4ef2d353f3625493a09f8b08148304fad82da05c47aa93731e3d3e4e6ec810308fe10d45fdcbfb0cc25a22529c05914a634b27c4cedb2156124c8524e299c5242ba4abc9571d4d3df62db90ae9e9301fc9434f47843638642db98229e7f0f842434ec38e3263b216ac267060e0a9416a4ea59e8e60241c38e9682030404ab64e6b83521f02538ca7117c132260af8c889cc716d470c4e5f831636d2729c1272561393e7de8ec303be3d3a723c965075d35469f298708fef1cdc93642c78cba4ef43fb82c69a534b1ccd54d0180a24c02675c12702cd328e277870111953286b8d92f11275327e21595608e633a94b7b4373a31606341b98d508d770abcbde86bb0d7e1cc49514c9d87ce4e42618c613213a5704b4f4bf796b22cbc28e8b3e97631d6c5d898f717ee031c5eb4bf78d921c5c3808631a23a155c18e863110161bdc675983497631b2438b876311c663dc445914517cd2d4669495c1052a610a4e2d75513c512e637d84b9075a187cabd882c926b262413788cf11c24572364c6c9126a328ca4088e10f2263dc65099ab16a124d649a8c631c8e340436449358d923274c058bb13182393c65046c997ee394c6508e5f1946398c49a8ad7033a2d448b188db0f2a1b244e283ac8d931b24a45493597ee30c48aa882f105a1e4497a9163193e24d4c8c4e63994236346314e5f9ca632845fb8b5122c6233c89d88931861394e5fb98c11946394c3ad8c629ca71d845a84e4f8de6498c5a84e49826620ba64ec21f2fba2b5a64ac2af23ba462c415928311b6611cc8994888d9339247238c630906327465086f32fba06745fb8b513356197446a88db1016222c3ca858b1c9e169464a86c92ab22ec436186cd29061cb449d83350db2181493c8c9e9c9f491c9ff8bb09c93393c7248c629c9f0e84b9e839732c939263c08e479942363661886f309ce2d4206fd3cb1b1a037a722c67b0c266192721c58b266a15b2719d851131d211e37d884722c538be08a8be49c5b05fc0bc90d088fb0c845c14411afca59c4208447788fa11dc32543f781d2124c1fb4e2b82de0434a744e298a3e42926e2c65b1b89389e96c82fc9c2f18149534e018cfe130a6ffc67f1cbd37f61fa8d669bf31c24b914df785be1aca6f9d7612a9a5d3c1a74deb8c3a1ab26f3d4151505374632d86551949373635d914a9b93197432d8b529b8b4a844674dbd872642da6c7c71328e93636050864a9b174af459f4d8597262e54c278b9a9aff0274b6d4d7da61a430a6b9d32f05ee1d226aec0fd269535660a3898e800b00147e64d4f800a456234dc0050d351a4e00286929a97001479f4843800a210a298c0050a610bae00282ea88a300142284d3d800a453a69bc00524b534ce0028fac9a270014a334d0f800a46da685c005276533fe002905699fb00148c94cfb800a3e4a67bc00523f933ce00290c6870300141c04cef800a409a16fc00505bd33a60028d8c99cf001489c4ce5800a3df225ac00509693386002952a945b00145164cdd800a373264bc0051a79323e0028e2c98bb00146e44749800a1d225fdc0051a1525de002897694b7001464745d3800a174a465c005119507a600281e8943f0014b5d4a1d800a5db2509c005239d28060028a5a939f0014bbe4993800a5b62496c00530551eb600291b085eb001417a4011800a0042377c0052d99)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x222c3ca85c1075a0ebc0788309145a223c3db96c311961c146134a2da8d2042c30285570e651ede5ea888b1016271c36c83190a660cdc447909f28ba157427695608b83235444588d711321bcc277974505961c2436e85331452223c339958f0c0a181c61386612566192c60f82a30cb613a2255c58b0f6e0abc27787230a3612443a09489119e462c93f83190d8a1b74465870517be12ac5f08a71021618142ab9248846f16942f98237058e162c3db82af0de6522446b88d5119e2364430888b2476462c3c9927f06321b141698bdb145a170426b86652ee202a4bc18b328b83051438488d51116235c16586c90cb613a462487210b824274146969f06a60a246448510945b338c364865b09d2312439096a70b83181430991eb188d0b4e2ad94c3115a16e41f58441099264c2163c58b1846522499988d5183e2184ca88ce2846f17cc11b8d55184a311462886f31d760abc2ad82d30c0e313c38282c716690b4e6948b34846f0b2c0d68c450de608dc302861325ae605462742378b4a0b2c0d685f3184a1c8484e825d046e170432996e52c422cd405c88d7060e1ff416945c18be60b2c0d68c25046e1c8484e828d0d1248b43588c4f060a673a251c88b116d08de1658721213a0a342d281ad188a156c9df869f09ae48b46e88c332e1e58842c78bdd11b21c243c984a2835b1694a8e93bf0e421d0422a97b5040206b470089470d4a1a7c67d8407213a08dc51644aba5ea235c44c86550ce6181c2748b5f2c4a5e5a251c7210b4a1d0426486a50d3e170484e97ef0436101c25184ab19f608dc77f807d19c208440958a2c858f0c1c6949291058d35f6c6f874e88fb0c7423e4d778e1228843244d1d8b164b4a67ac4b318a517ce3449813074216940ce8cf5042608540bb81cf2352135c2f98da099eb565c37083a1033a0e2c36f86d10d12604c0e393e099135454a7e4c699b0606f46be4b558cfa1eb249fd1452ea251fa452cc6913fd17362e681d0908706341b988cf28e6162c8cf48338382520a2b5c56b06e9209e41188e529811f0e0c5881e8daf153436b84ef2ade4e423d7cfed1d0a3daa336c0f9020a136c33f807900f64cb4205821c8c035c24ae183e88beb01ec03f8081191114f637b83368687087c7ef43418eb663041d498c1068216b43f1853d0a6a0e6429c84910a360d0a021c09900850d0e1b2908b21220d0c7908509039642242fa8e728a7b1c049fd93730fc61c049fd81c70cc60d04c6085ad09221d6c28d813d07520d9429e84ad1f423d6476a94a11f9d17d623696248bc307440ea858581fe08a21a1cf591f42366c0ed86112cd63f3a1a0c4ef0e021cfc8b391772c9e16142ca845b0bc20d0c9888cf11a4258fc1a0832f065a38521a0cb5509de161422c873f08b6459c8bb964f0b2a17841a192290e0e4c4451083650ac614e41d485f5039259ac943969d06821804308cfa11eb2078476a460187524abc739901b058641522fac3a906ca1cfc0e78cf3212242342da8fce8687593c2ca83430a6e1c1c0e383972a7a0d941d48fcf212216cc847453d87523fc21a1cb550e0e13bc2c2873f08b61c048b391772c9e16542f086450c9e159c324811f0f820cb41a193730eaa146c39f81c70a7917869c280188a7b0d942fc83a924e6210c7e78fa11eb23b540b698ce8a673edc90c946906524e32258c73f0cc62802093d3ef293a1c8c093446f9ca614fca0e44638e1a18c2230d9550e9910a63c091da87fb02cc76243ed8e0a00c41ef8eaa85bb15a433642638da2480212fc1d91295085e6ed8ede81eb1f0c09840c99e0e16cc78140c38cfe573a01bc217006e030c7e5825f218603d472580f90191097e0618fcb04be39bc0e4905e84bf3c7c0618fcb218603d410b8f9d20ea392c07c80371bb2580c839822920de540c03f87bf218e1eacb3a906a842f41d4839821701863f2c8618f55006e5a740de81b903763c7c737816b02621efc3d5825f1da2021c0718ff52d3202acb22906b08be26fc831953f1b864654682852d07be0b7212fc0c31f9600dc839966b2dd241bc2d8906a842f030c7fd8fca81eb030c7e590c31eaa085c837816f1ff6097c78f907507da147c833907301ea3e740dd8d1d1cde0ff413140f581863f2c8618f55042e41bc0b78ffb04be3c7c09887b90fa21ebc1f6851f20ce146c83a803701ea16a42b3819304d20214c408ed081eb12dc07a43ed84be3c7c0618fcb042e41bc8618e2b1ea9097e0618fcb006e05fc1f6825e87fb030c7e5810721863d5428d851f20ce10bc2548fcd096258521f6d0731c62085e83980c31f96061c01b953f20ba030c7e58037042e41ac83a846907da14d41fe8ed11aee53721fec0c31f9600dcb3543ed81863f2c82e8037060246921e9d28f1d59098e8358ff51da1097ea9f906a842f39bc07f91a4818737ec703906f0876098c73780eb006a085c7ce80371f5a087c6ec8dd71ba641cc83a962b218e3d542fa8ed1010e0f4c78f810d29e6366ca7380ab0f721efc3d787ab018624fcb4c867904be0a94231846f11490f4e10b8f9d0382417a131c2171f3a070c82f42179c0e41bc10b90731bea67fc83990751c0e41bc10b850920c6098c768808f006e3eb410f851b0a7214d47aa90670226055ca6f83b908321f1c2c4935684c737ec703906f006e376421d90c720e9) (ReplayFast.packedGroup 6 0xeb49189146840f1bcc2ad97d5117e1e44cd5914706bd06b62d285f3036231ac5a581ad2ce2588cbf28c7d0dbe223c259865f260a32142228207309203545d641ad835a16949aa41ad8be60e8c5d68c6b169606b43b6865f036200543a09305190a1114c24888f04de12c463e8c6b268e4b9c439426f97e639241d641ad8cbe06c42d285f30e261a243bb93bf2a121b7c4478bad0ce60b5436384b3309211146424015835a5f94b38826f0be60c140d880150a062d2c5b58b7d0ab609c4cbe8b1684e31694bf2967101aa610c72e82710bee54548474503802a16940d6964d2fca59c413785f3060a1a243a083070a0631f45d6855b01aa0bfcc218e5d312609c415c91ab0bee54546799021058639e2281c5a52c461c2cb3881b106424b744108825102a21c41ac825d30862f142818bb4802b06c400a85330de6139a299c015060e06b42f98305036214ccbf2888f0b4a588c36896710d122e9406a82ff1df20be472e96e124260faca588c78802b06b4b38826f0be606c41af801509d22d0a1afcbf70d9100560d883210b4a06b4b11870b2ce20c1400a86f30a3a60bc588881301aa62bc17c41ad84de17cc0d685c106be2fdc0d884e98de613a48a3435f8b8206b41d185f30b4a06c4248860916862c2c59f87130de6451c39188d5102a222cbea96a90aae181427797a30a9e099c1af46098b8206b41d181b10c121b2400a8b108c1306b42d281b10e4617be19086f3308e60bc2ab881309de38ca2e0c1ad074617cc0d8865d060e0c3418785c10bde4f6496e45ef836212445d0897912ea1c4c37999ab11ae235446788db1096222c91d87952faa5aa472383af085618142db8d5500c65e845d3882926d25b249a084eb07a917060d681b10a671bcccd584e9a47a23520d6c3a304de17cc2d281b1035a0c1c5d68bb506424b74154865f0e2620844129283102a222c4388359131e051c2748bc50a074d1c9aa8bca89d309742f98bad0e7a16943918d5509de48645e5854f17a211142ab85c50c6a17a439941ad874609bc2f981b116962c5c5ac832123aa1c4c410882532fa20544388b7d06b206b412e8b7324324d1c5b544b18e121b7427785328913008c014802d005e0afc258426f8f021694ae286d10cc61d5a11bc7211d1506c62d281b12a121e042d281b130021b7c06a97d7046e312c9228c3719ea081e2ad93470b1221b491d886110f22eaca6141b1846e1694344874104de06c422584d70cca3c6467182c70f0217cc62d84892ce21c8c103848b173a19cc1f58cf722ca13bc62b854f0aae140a244cb9d18b619cc67183eb0cca112c2448c4b19ee156c281916518ad0b1e78c868921521df493a829d294906c6c6081b1058e169411b8c37278213a2163c237186e1db411b85a5058d13a69aa8c52858f4d54629858921d506c613785a5046e1a243a092232b8a30ac5ce994f18b630dc39e82af0b8a19cc0d88c570dea181c32b82c717c61c2427485c10f42111462984f10b0654d432445c1a3d2222c2f792d70e560fac625855727f913a611b882309d265fc62942c79aa2230a0d8cb9d186e30ac38285c1058e19240d88be311861bdc4a88821047e222c448969e836319845ce8c2b055e27841948b3b19de197c014928d0362208c2748c52858f30ac15784ef058d170638282af06324ab436e8649058f312c2788c53088a1624456886f09d2197c59d426f8d121c8413786610c2665642fe426f8b4a4efc3c0823704de30dc3908c570dea06b462982c70c2a416c205946909de58a42a586a502fa297a163c23718964d1c251886c84df16949df8781046e4f146258ce307d63c64bf282012392315c8bb8c532986211437a88bd116d08de2d28741046e11f413786f30c120b1c39085c11722112c26b86651e32338c10080d1080e10043db88d525ea49045cc47b787d62e544b988611116530c96b8b970c0a33944e645c188fa08dc13782c7172a4ccc0d68b96858f08dc137847d0b822e445ca9333058e13c45cb45c18b4a11f42e04609846e09bc2d2847d172a588cbf286df058e170667192531b410b1e5c8933309662e5a137c6f3074603542d2950930021c8438586df248a09bc384847d0be61a241638c231b1a2ccc2e0865f0552235c46a87f511161824815872a8c132ccc62486050c0e182462342c78e12156c16386f301aa1c242e088d5119e2364430888b24761e4c96b84b30f6e162c16947b78c0a170446b87f5166a31446e482a90c0e313c304d69f2f8e468c35582f8858f223c5968d29058e18143038c25184e25bc92985dc84df11f42f9826f30020e8c92286d10dbe1c2c5a885c10c12235461192fb17a918262e088d51116182446a888b10161edc5ed8bd709664ccc5ee47b7ae0261c412591450c0a5a7c6234609963649a459945c18de64ef48a38b2e84df11f42f98237171e2e545c1826f095722fc8a2447d8be608dcbeb8b8f0b4a5f5c37987230e8213bc6aa8b970b16522446b88d5119e236c44c880b111648ec8c58795253211f436e83190a162c2223ec9710e4611f45c1927f2e0218b41d683af145a0cdc0788287173633b4304958e846f17cc11b84ab0b821edc6aa8bdd2ff22cd23dbc7230e821b7418c997f0de6118432e8b348b83355461244ab8b1612aca4485a50de613bc39182cb0e6e1a243a088d511b6)) (q (ReplayFast.packedGroup 6 0x289c52e86f32666163468b9339149e233c2d0923b1256397c2b8445d809e015433f821d208a0f3c034805500a201b453d859f0b4a345c2b28a4d26fa24a2137c011009e015413790450cfe4994c7a821d088211541e7845d29021c34470920514b201a402780511432345c45693d1149a062c2d08db512511176932804f00aa63d422a83cf29021bcc470879112162864a1f894484df00441e78011070609ba1f4c0110707015402782171bb60d2e8568493214d09be51c948111c21e44cd589488047013c10b805500a244247c791171f62404424994a0802300443a3878304de008c03480670b3a08a42ca877100da15947f8402384de004401183830b461dc46ed90050de642341f4819d069612744c0941512910d2e8028053009e520c1a582f887d30fa422bcebb13aa27444ee89d907ea156c2c58d6687d31bcc846849d13da28bcc4b8a2a87071dc46ed8383121a1274846438380d2019c114801f003a013c0288841036e0fa41c1834287d3007400f806900ce08a40278051108206dca29836180d601a41b68331809e0144be9402380221d1c137877100d2019c02780510b3e169493282291432008cc04891080471d1c50c806900ce08a4011805792124ccc48a4023809e0144c04401989de23ba008c26f00221e0c00c806900ce01b43b88023045224a410f80570b3e1594526855b1fdd015e02a804f1f2e28e2011d00514de01a402a806b00da168c2d297c30aca293451c836d0ab60fd485040198f0640143b88a6f0032296400d85a30b4a293451c855b09ca0664265867107ea5a8c511915b2a9e299200dc06900ce013c028806b00da08a44948e9710810066034806700aa013c2ce8947045224a43f88a38802309bc3c0866300aa0084028806b00da14cc38087e3072e004425f866909de00640978ee30396143c6c0848b079618747b78305003626e422b86071369006e37b83ad105e20ac405913b066e52044dd40198a66008439f801f06624c42008c78100321f8c1cb806b00d214cc1b6802104a6198c39f801f009e0144036836100ae48b47dc86050d1e004400d833121224c442b2908f0b624232008c067003a02dc01181fb040a073c2848505002216842cb88ef08ba1c2c32582a307d226e44e089a7134624e442c89b087d361c445e913b290212cc51f4011803e0084393833100210d863f1839700321c04299873f00d201540298023009e014403683e906c2006c281867b0c060de42b282628a07008c03683e900aa014c02785030a1e4e449d484e30b4e0e9c05898f510021104182854b137227044d389a3229224e22a5c6f7075a20b441590cf22765204508450380d2007c010806d0aca0cc43284361804601b41f4870100d223cc1b044bfa4ca0064a0d85a6896761c445f88bd22be44ec6ab92391421127602a804f2116124c76a4457938253244da426f88ae09bc0278055097e01442598a390a0624344a58b77093a27b40d48a2f0b163f5224ec051009e015425f890d16ee01a400f801d00da0dbc0db8913145627440a984c71f0a16dc2b2849c8a07013c02a84bf096609bc51c845731d228ac2a589ed0a0613942c5862713a1152e00f804f0742067469545039aaa28ba259c04f00aa115c034806b3352440c1b590ab009e01542d8874a88af1e0c137c04f00aa12fc02984570f0228fc259868f0d4e09bc281854b20963bf41678995260e0adc508811513c9152e034804f00d6132c2498a272f0a0db476d4503809e015425f8a3f00d201ac87f84cb144e5e141b690a48967013c02a84bf147e198c029802100d6631453984b30c0e29b437f85df0a0643fc26598cd144d140e029804f0bd63b2c249904a89670154027910b1e12124c88c445788ae140c25945338042008c036839912d6051430088df29a1140e02a804f0e961f8c1cb80c70a0512ce25987e307322672281c055009e0144032854d2206255c4fa851f0b6243fa259c33300d20154027806b06c63e22258c21b075d115e380804f00aa12fc33198f722fe26ac1cb870d0c6227b2137c055009e09bc83244118b5a48642d543ff809e01444208db52cb22dda1afc1a92c9d0d6e22386bf0d9a390a175d28508aa4f0c27886d726e60b1ea8593fb0a22152c149c705051103360dc950a819751a421f921905261c9434287eb09de1ffc0be8083058e12fc06580cd10e90b1e27787ff02fa51a439286850fd610fc90c829309b6020a137cecf092641a211dcba5174e4ccc5d040d18c265dea00ac5a50d121d0400a8457248a3c6433286ef19c6034416387810be60bac11d835b04de0e6c841435b802a49142d28f1901a21d04344845719c6199416385f305d600bcbad951906b6123a163c0150b4a0b1a1adc41124b20ffa137d93f069e46cc0e5980c840f156c27292cf1bde23aa00ad8c1040e1c8c0d881ad0b4a17bc103932b2fae06b400a81b104de102ca3486a51f323dfa137d555162e205c5be4207840e06c40d683210be60054aaa835f04de0eb458b882d22be4a32103c1b1035a169400a868930020e8ca8480d50e161c84259821b06420ecc417882d102a457c1ad8359028e097410c830303164eea0d6c1b10be606b42588207002a09ba259c0d502c601fc03e8dff0d564d8a103c20718c512c60d686f30be60054beb826f174209c6a0a8b3e84df) (q (ReplayFast.packedGroup 6 0x15e035806906da014c37980bd00ae40f205eca410b1635f201ec06900aa014c02782f902c656cc634821d1499007e00880010032006c022806b00d205241b687810d5640143b885a5003e115c4f0401f809e014c17c8ea1003b26444bd851d1305006e2d18d00803301a405e40118f02000435286ab00d2019c029801f003a013c036822900225924cd489130ee2167c6c882f9003613841ff92b300790046034806700d605241b6878100021aac02a8053009e01b400c814f128e13849e1877105f200440d6821d9306275464a89f4835b156c847414f80d2019c1149005003e00740db83ff1252248448388fd122a24444a186f329121c3c18e8d1c82931e0400086a502921c2400084c900d2019c010806b00da54f40a28019029e0054270836b1c1e144a0a7c06900ce007c00e8229036e0ffc49488f71222250c32e855b1fa505263c086ab200a01a4029801f003a013cb2499a900ca36449ca87710b460ffc48082f9124265f447c40bdac92168ccd440bb86d65132022c00100ce0154027806d128e6044270403d920223e448397191239001e001806900d60114003401180d2019c114900500a601ac3c0826f12520dac10f8fbc800f0044802800100d20154029804f00a201ac355878106c600f453789e1137a09bc4c8831b20663d3c81c86f71b625d4c00384e30a421dc43b69745149900f6035806906c61e04008836f0002019c036803d09c206b41148331017900f6008803d043602ec1b080bd91f223f4cb488f68177013c028819d300d00f600084d700d601a41b187810d56004480284c92a6e00f449e89d90cba375201ec053009e02f437d831b0292257449880bb04ce00f49ca903c829319749de88d70ffa375452b92bf130902f64d889ab12da3a6c49c40bb929a257449891df129101161b5917a80230e7c00840198e460062001c00300aa013c02289472656087400084c909ae00541e7804f042e01445118a4d14b2286449493471f1e48ec0ef9276808b0874802804f042e01a4033805500a6011402898c1147223c453782a1125202ec05e822913c2087c7668f4b200609941308149029e1e12150d00514de015402988b9149a0fd4824826f0746437210ed005009e085c00084c900ce0154029805100da087499589130e4613bc27088ef1172155c15090511f1e44242dc887d10f6222c9028791279a0d2c1c18a350bda17ac9534383892a4aec2b886bd0d86078449085eb0e550d2e034806700d601b452b8a510bda1bcc9d542a18e8e013c10b806900ce0144035806d0b16250c51780bf130a4854aa08e971b69087610e9005000201a40368a490aca1bcc1509265145619f41a5858b148654dc9a991770f5a54f44fa8a4703160a8c4d6831d0caa1e5a1a5c45f009e085c02a8053008a014403590511f1e442481b912107e60fbc35488fb02de00dc87d80e70506365a150c21d0002019c03684e10d9200542c783831221087600080690a360a84b24821c8543146c00080692c92162c000806900aa01441a58f811f1616cccca8f4b05424014000806900ce01b4270845d302254fa1a5c58b0e8e401402782170002019c036834b0a42148c28f91231c7e0fa4270867d08ba54dc9a9953d0f5a0a8c24583f5092a125c4d78a60891727b451989ab0caa2de222eca5707ea28ba1f4c59924ca28621a5c05522090a862d2953e843b01540288fc88007087452e82a114f6162c00084c900d20d2c1f48a4f09de000c22e85572812592c85c445d949e1bcc2c580030c0a0154c5585b9144e21f443d83e711164814879872b0d864aea1f4c001043a29741508a7b0b16015488480511f1e132428d851f224e62ac2d39265144d0d2e2c5806900da0d2c527856529710d2e035806d000618743488378800701540298003206e29ca150c21d14ba0a84010806b2f3e4b444b48253138229b412590308543162499b8a26843b087400082a109ae289c1a5806900d6019c036859b1256163c1c1c04f000201a4028953f0b210d2e9aa82a18002019c03684e128361cc40d4806900d6019c036892b009e014411483a91c810046150863712590006000801100d201ac011c36b21290006008800100460fa41e78a3884df29bc4c8826713c108761e78a7a80af223c4e4826712f5008e137800100ae28fc008804f042e01a4033805300d601b4011892b017e11744ca821b0d02389c4b48305246666aa011c0550022013c137800100ae28fc38a81fb040a087428d859714ba162c011421d802201a403685652011015e000801100ae3554489806b00da40149b2821d069628aa10ec913200a01a402a804f00da1c542ce92870aca1174488892107ea441202bc06b002201b480293650002015c45c8383043911760278055271e085c0288e1903be124c7c0421d80d24a1c008804f00a228bc486858b0b21015e008800100ae0fa451786f3043a0d2e48689d100d20144035815306d63d8a10ec3a113a2625c4f64057809e085c034805500d628ac1b5834a800309bc008806900aa013c028806d091a411433f926531ea181410e844108aa117424590050b3e169468b85650002015c7a3937a800301a403685650922013c10b805500a21b245218a4912221bcccd6821f2de2386445f8f4b200603a4b5485c90001122e932806900ce013c028806b00da) (ReplayFast.packedGroup 6 0x3424a8a94fd22f500861c983270e82008401e87230db90086000867d064e1c2433287410d5e1acc21e84df0042559439189e7119627c4343864b19ce11dc27c8993078e17940208d27069e180c8e2404180020a7c9fc8db303ad0086000867d24ea199435786b3087a1d040109237259a4a3ca4391332b7e1b7ca868993008a58e41ee81b5006206ac9914021800219f433286af0d6610f426f83270e120e8401091a7008201146d985152c710116000832723860d3c14c813f2341010664499ff2385008600086df24a227dc010403d80020c9c9af867d0cca00f4a94838f04fa5d846f9864f2e9e03441a78295062e4684adc81590d5900f601e87090cca19f43a0838713261bbc325844d00821c841e1812b028a36b2020c7410cfa19941c3864b089a264c193935f00021994bb0974f23860d3c08e829500620c5c8d0825100f637aa01ed2372fba60a4010c6650e8216a477d8cff14b60e4c3a086ef05760314854843324ea199401087212255008619387090e824c4c0688df2803f38347fb40198cfa192a003d0170b71000e8919995221900060018021000e01ac299825300d20d8c380800100aa014c33183cf226e00643528397111e5a7c4e489a3128221544fe4003800e14cc38080030e1a031c318899c80370d047bb4011868216aa004d1890ebd001e004801b137a000c003875d000201a402a804f00a201ac1b189e10f06007c10b80111f4e3d8c85386f7018e24a4089808f141a06441ce87d513221f2433b961d2629008e25c831b0e321bec337921b1c3660b495588e310162054a67833725b60a1c116824e8037000400380030eba1e0c008806b00d200241b6803d004623f44838901212a421c25c83ab06fa0c1400d403d818e24d44ce4023800e0024011803d00061d743c1800100ce01b42c580410b0645dc2704041809e085c035806906da014c4fc89d92f5612e4820839d059e261201ec58b0b1e26c48bb89a6804701ac034800906da000c3ae878300aa014c011870d0de64edc82090a70e5a18142f598c51371008e00186fb0e9e00768b088ce802301a4027805103b254fc6da400980220024000801d0d2e191432180030eba000402a8053009e1a6c33d86810d2a0e9c86e904721e24bf42f5898c803b0044001800100aa014c01193070d52631400e803d0082278201ed8d312c200fc6a989551a16251200ec00913920024506803d0006000402a80531282007435488e1318a172a011c00900061d741d3801f80d201ac3c1802280230024001898b0012000c008801f1392010649e91c713b9007e15180090006224c470915f003a47744a040118012191c001805500a60de430185ff0e161814008801f018e250200fc003003a23843b1401da2be1e4496e803d1155004649e89d50ab634a2004c00307261d74034806b0f060022003c0030eba000401080070022007c299801d09ae00f40d4819d064e0e4c2d690d929a21a94959403d941a01942c5953d13f1007e0088007003e268c0d489b10b1616244de8831134d007e0088007003e00f4020806524ca27a4331858913f244dc38081c1261d01063ad801e807b007c00880030eba01a4035836d007a06a40ce83970b5a420a01ec0030cc601944f6923911c6222c8a289f509de0a0200fc0070022007493280030eba00040348021009e01440358253003e06a40ce953f0b5a19a401e896114ca24a41258ec0807b1bec93588cf2276162c91c8a2e803f00440018a0d13da250433a865d2d1d007650c81a9141a163c4f4401b8d024c1a008c18b003a004494188e900360f3c001921b004201ac129875d0002006435289b912ba47bcb8e95fa803b000400d979f0d3e04f200dc003109e1f0c0014011a6b622bc49c400986d6421a003c011033a067c004818b0006006c00389f9103e2962003c007141a220444989c8800f0104686918d10e229342d080068037002400882050cc601a4035813d06da4242008c0110012062c001875d00d2019c029806b00da006c74b89150822248490d88e1110248144948571072e1c0422298951211006e0c580030352241c88788af11ed0046034806703b208a40ec80030eba013c028801103520ea4c04401183b20024034806700d601b474b806b00ce07640288069009e01b4752874500061d7400085ad094a33ec2c8400980120044028804f1fa9004612f800980d2019c00490eb03da08a2004c00900061d74008891503520ea487540118012062c034806700d601b42b38e9700220dfc87540118006030436194350fc624a2004c18b00060154028819f033a002403289f90a9a46344fa4009833e062c0088008800f656c0034011a50623a400180010022486c52b8019224d004694188e9104a21c48fd400980060004029804f00a2004400d801d003e413c7c68f05201e05b40049184803f0074000979f25a23fac02a8053009e01448278f8d1e0a441c807902f02da039401c822d001209b483886a922490076001871906425bd200dc041109d00464578954800f010451c4003800e000c000801114e6006602a80530d4a6312008c007000600043c1869f0d4a008403587010a6625a412989c10bbe220c5364007800e000c80280010d561e040a48011008a006400d801f007a0e8c00e900513c206c422b401d803a015c506997d14dd)))) (q (q (ReplayFast.packedGroup 6 0x9b419482510e4632241a94023b2fe35548a388db0f2a008c8aa8ac680473554cbf847d228e23643c9858f0916155c01189ff1591122e379939c88fb451c46c87930de6163c2ad939d25822b1a11dc0a322ed04f609e8ba50ab608ec5d7847d170a1bdc245447d827a2e9411d8baf0ab663dc5d686f3091508ee11d8d5508fa0e9409e8ba50476156c8748781217a54f41cd44898de6560c9de447d952e087c09e940b1912115e7ec8fcf0ee23f7211dc13d174a2e9c11d8b85228a22fc9028791268e2e841ca8bad0cd64a243c0813d174a08ec5c29145117a44ec3888763175d0e562c58394847704f45d28ba731ee2eb4379823b00a218149598ba9325210ce25188d4827b04f45d7843331822eb209ec433175a146c331847d174604f42ab84ef0e0244dcb33850f08ae2ea4c7b81cb170a2c2c244980d11065574bd0445788662eb423e8ba309de1c34c22888f2436239447192c31016222c22b413d88662eb423e8ba30cc61c342468ba9308a223c90d88e31116450c09e8b84891b1bd4245d5ab171d11f691c88e31116202c47292c308662eb438684ef08af1c04c7b8b8516161bdc8a198710aae1814914850f025e0f2c19d9157047e47bc5d4443389de10cc5d3847d3252236c3ca88d90f26233c91d88d51116235c40e858b08ae2ebc33e86f309164da44478a2d17464aec36185bd0e5a132426586051742199435883050769122e4bc897526d2223c5168ba3088e4aec36185710e5e1cb44b2855d0b6e181430797ef07d6126c4af80e5285110ce22b8baf0916236c3ca83af043e10ca245d147304e2e8223ec457175e2ea424588d5111623643c9848d174211f42ab865b119e48ec40a88d71096162c37984ef0e0a12545d198fb25760f2c361897d2539125646583190e46167c2a78147131e2e3a23ec58b08ae2ebc37999a317465f54960847d152d123624588d511161bcc27791c9111e1c3c9d5448b8b161bcca1f8b0a88af115c5d3858b0de6122c5d48b0b0cba50fc95c88cf174644ecc2298e289171c34379851b0caa64a495c88d5119e222c89d921b12fa5e8222bc70d0de613dc22b88e311c2222c3c8914717424eac97a8ba888bb01743284457a4722e8c26c98e28867355454b441182f24a1a205d1952a7d1026a548dc3321d01060208fd8880741f484785b71fbd0ffe6cd898e855b024415782ad2f390fce8c389fe87df05e4a9f43c7872609821d3c6f3074d092638483270116655a0bac6f50e1a0c74865911d2e3a24bcab583c702ea20ac45e8249075a61c4078860d2a350fb610f90a287d34b641bf944e87bb60548a243c7863a660c97243bba5ae52ac90d43a7b05e20b48aa40cb8816032a175c6470c7e03f436a4055af3a15c2028c58b0de61892022d34726ce4512005c00b0dee379c32d858f228e235440a888b259e156c02a40238b2a0baa005c00b008a22fcc6c91450c0a008c56b40458f22458c54140238016011456c84f11532008cc63956904e6100c20481ad02920b0429a813b2809008e0228ad922d2002c2788add2d86008c56d8ae10e0a16545098357253901160058a990636522446a880b111663648a2860515ae0144c63825d008900060008d76870b00041f64383800239aa0d7c001035d0e060008ec886ff00046a2437980023f6a1b0c0011cc10d2e0008384869300046a143318002186217dc00105f50be60008380858b000479b42c180021f02150c0011ad50a1e000856e836b00040da40d78002035a00bc001002d0576000815c85030004160427d8002173a137c0011b6509b60008cde84cb000466d4261800231ea12fc00114d1093e0008a62845f0004500422d8002292a10ec0011489085e0008552835b000451841ab800228a20b1c0011441053e0008a1a8293000450b412b80022852062c0011411030600089fa817b00044fb4099800227aa02ec00100b9022e00089e681070004458406d8002277a035c00113b501a600089d680cf00044e940658002472a018c0010061015e00080828017451c46a888b259e156c467858f06660d9418d87130dee015c0328af10016138c6f64065a28e235444592cf0ab6163c18d897f150d015e8a388d511166364302858f063613bc02b806528d2019c4bf93691519019e8a388d51116636430294690cb61bdc57e80670e4648745804067a28e235444598d90c0a51a457e92cf0aae233c89d88150b1e01142f491971602167c2a781471b1d01962c7831b0cb6015c7a9914711aa202c37b83350bae222cc6c88d710961cdc0328ae90886460cc7d95cb12362bf42e2945d0ce25e4c022811107760b14045822f0fce1e32032d14711aa222cc6c86050b1e011412e976480af13bc005c705228e235444592cf0aae163c32d831b00163d4a02ac31b1ea6014e6cd8d8e80a31bdc56e9369066a4b8c56d40458dee0c6c28d87130e9e23544058815066e366c1ae40218002008402287710ed61bac5049452809f00041c989b2808b0c9c3a0803d0dba19f401e92230cca51543a0917b2eaa1b5478c95190dd60c9c38480452e3e10343018617051a0e4ca5d40458cca1bacbaa91a5282e01140008327141213d432589d7047a0d141a481d6808b000433297550daa3c64a8c8413282e3224193809909e2282427a8d6b1a6e08f4798847a80833df4855403d8e46) (q (ReplayFast.packedGroup 6 0x158486b90d90a6a43140dc81c51f5239fc044846d0abe16462c896448903142486c80e51cfe434c28d806309024cf421284350ae63da40b78e03022601643e387a70ba2431c86b8ee71a5a633a2e8c06303f642fa2e7c1b900c512060318419084b06e47d4441983b2018c0bf85731ed20f460f096691dcd0b860dd8fa881cb0714031d0d91fd2107c86981830a12430486b85b5219a018c212841921b6178c8624063883e434c0c184811fd2435c2da90cd020610ec02b827f0a12430401d90d901ca15cc7b4816d00921e7403187b310520b8422f969707a243141db963c85c3107c8698fe921ae16d4866843b21b2039424085731ed246a40df95cf1dce402c7d440e581e603948668ee7095a0b82240cfe921ae12042d990d2890343640c1850921823fa486b85b5219a39fc23681d32dd23b9cb4c87a910725a5c73690c488f314240a290c1084a436cb43908681b703ac06d8e7e85c3380c07880eb01ca417c73f8ee72352370423c848105c1172e0e28e7e8b8332248434573a1b215cc0fa87e50ae64cf40fa83ee8ae73fa42b990bf04161f922c8c7a910725a5a20fc41f1fd115ce869841f8b66435a1fdc1130092076c0798d4686c705bc28f90c121b6107c01a80490b82417c1b18355106a20a441f83fb04d6179c2f5860b0922410c2e5806286c7012486d90c10a3e05bc2e0905f0772107c01a8591107e421c307878f01d63fa42b983628b97583c0718ee68b83107c01a80ed05161e643c78837107e0d542c8c60707f515ce0b790c1295207640dc90d71f5211b408983d12bce055a1b1c5730a3e3ca484394a905360d8c0ec8fc28ae70614843403982d205ac02b90871e520a5c01c40db81ca3b9c8d480e51dce0254078905f01e643340708e0308f2120417080db0adf12b486c455f9c0603bc07190cd1dce154e0fc90c682375b5cae94039a0520a44821829f21b602040418037007209fc0dc81c51f5239fc4df80ed33f61ea43f096eb2182046c7b4850926da434a08dc11b14f242fa2a8c53f0db9152e0bf80568a6700bc2e840c388fe10d408180c317f50b1e27782c6898b5874262851f07f513fe277854f0aaa15842074123aafe048c2fa840e877b0074cd54371a6be199406b43258dd60ea2004c58f00121ae49ce4243a7da22b2049c4ff0061004e32c86f5055219bc303921b309a0dc445d88e1077a221c8af93810baa22bc93f826b0486024c19280128a470aa4a6b41af9a7206ba290d87126e2451a28ac19d14ed1416088810f0ae5140e3c5960089f312fc67544f58796455a274c70130ea006a25fd41d26e6542a10cc219042603e406d44b38f8e57a2029c0530a79128e18d8ca08917112c4bb43d58ab61c7c0a9821f0b7e21f440a888b131e008e35f872e801b008c3c0800c8047122c24e80232fae163c32d845f0de6451c46b88d5119e212c40a888b24760f542cf8595158e2b2c27784430996668c8c196b72b3215c42ab855f01120f2c36684ed032250c43ea8aa50f7a53b47a943d5afae1bcc39187470e822accbea800b0aae2a9427786dd0a9e0c646ac402380460f5424e8ac90b3a128a24ed94b228d0f56011914711b61e541ea849d0947008c8a388d511161bcc61196a90c0a235c425858f0cb60e8c00a951d18de223c26596b726d20f2c94e8c7887ab008c63b8445228e23643c988cf2476235444588d7109627cc4f7858f0cb64cc498b857109c613ac27684a30b5231bc0ec84cb3346460cb5b85bd0aae15742af80890796088c0c894310faa2fac41c879d30e2183c1ea44a38046451c46d8795002a12721a0c4f7310e0002011c34100464ccc2c78acb0ab64e5c8a34341802a1bcc2ad91470766235444597d51841003600695090b3a0f3c1a0449b8996233442685b8801b126c00683cf0946146cb4e940b0ab64fe485944a395a230ac0a9851b0ab6087c806941d1e95126e3a3802306810ece379855b27390d062458341266600321a0c00d190a13a4612400d801a0ecc3ac848a801b126c9a198252fae0ecc245839906820034651449b876631f4011979f18ee0d942c490b88767126cbeb982526561bcc32d874708be163c8a388d711aa233c425888b24760ecc559800b15962b1cbea8aa526826294c7d43b3a28e236c3ca88d90f262354445858f0de627fc10f8c210b7a5aa4264972f0765126e3798c23228e235446d888b0f2a5aa4302849b093b4554564449ba28e235444588d71096163c32d950907465b142d2928f0da231bc44798fb26d20f2c2ee8c78892f5ccca0e816702ca1b942898511005a01fca01448b804632142c4848b002a2b4424b8c7d0ab64b2c9a34497802a1d0427787232656167c24687090dba06ac1958a130652101401880d3057233ec700448d86ca42d2245c023190a122c63e97d715a21c8c2778c7308be45bc2c4844513fe21fc43e887b103a205444592050ada15c435e86cd18565f544c78557028e07842a883eb0935122e22f916f18e611f62c488688047117c6aa997f004611f42ca98c115a231f48b787110ab6122c2468bf2892b225c466448d843e450c9fa85be891765fc8b78c7d1aaa2b4427887410e120514a9e8d2108de0c0461585653212054c0c48f5a88fb4a1431e84292c9e3554568821f08fa0d94a07908288fb051427887091a4254f494281ad1d3e) (ReplayFast.packedGroup 6 0x3ffa134d50b0a26144414985fa84af162c1ad92a8846f0e6c017422b8c065c4c2fe41db81ba19fc36a416d8e3261ba0b5c7430681055e3418236829719d461040db86fa036a04dc741013504ae37382f8824f0cac1624073897601ca025c3a10095043637b94ce81f71bd490b40439326010a07ac741024d03ce0c38e2c81df1134aa340e98c9a0baa073c1db07f1039633184288197032cabe40e38e1e348a070c6d308f5036e1c3834a8137167c7c1407381f612d2031c6e719b9012ea0981ef290d01260b683fa807312bc3a482eb0dd100d614b834523b100be024802f01b63fa2017c04901c200e486985731ed200d486c851f218a012c77393772d1600ba025c03921a615cc7b480350a3e431402480e901ce433482f842f0106421a01ac0490ae63da401a804b1dce038c0f082e11cfd012e024804b2d6206ec73f80ef0ade4332025c03503b200e486c802f29b212b499e402f805e075201ac573006a3da2024c039267a00e4869841f01ca01cc862842f0072434c2b98f69005e3ca40b58049020e138422f804b0a3615649d090c1204e026a025c073218a10bc072810709c2117c0258ee70ae63da40178f29021a05ac6cd813103c21efc7d487ab2d32018a039c0e5009600e486985731ed200bc794810d02d6012420e851f0f3e03cc0838073218215cc7b4802f1e5204340b5952701ea117c307989f21b503ce0178f290ae63da479c8d9a81cb012c2b9803921a63da407290c50a3e1244773802f1e5203cc4608f39020e04340b580490f3e01cc86094e504d503ce01c90d3083a4314072c4a921b1012e02590d880e710d4072404b8072012c86280732679039613f809ba10e061402b40738072434c2b98f690a3e380cb7484ad1f5201cc0fc94d9218e39fc21a843d06c501ce0178f290ae63da404d8fe8809700e40178f290ae63da402580731fd244d4b748fa90137076c6cd40739c0607e4039842f218d01ce01c933c809712dc01c90d30ae63da40178f29021a05ac28d9611218204c43df87ab1076012c86691352d1607e4c408e7f010a59e2025c0fd085e5a3402584e080c706ec73f40398072436201dce37013500e6039806300724334072967f1dce03cc0ec803b0b8103ce0178f290ae63da47fc9603006e03fc1868daf1cfd03967f4802f1e5215cc7b4821f1b36146c2e0407380c600e486685731ed200bc794810d02d601243cf84170836431429a95051ded018e01c90cd01e63fa401c90cd01c203a4b0181f91dcd00ee2b98f69005e3ca4086816b0a3614d40ab90c50f96106c1fb4039807200bc01d81d0807300e401dc5c10a3615cc7b4802f1e52597c6cd40398b82146c0178f290ae63da46cd85731e725ba486c4035805e366c794402f80c61094031802f219a041c0bf965d0ae63da4089803b007200d48604039805e433403985731ed21424869961d21b23f34862403580c6071473f8089006a435c01d85731ed2044c01790cd020e05fc02480e50f52436409590d30876015c2af803904fe11e43ce412b805e433403181c51cfe435c236810700e605fc2b98f69009205bcb0e8423218a10bc25480570abe409a072c46d005e433403980630ae63da4b22969901da3b9c82f80e521a64364b0e81f91e764312072c02f219a0e04843403b805e433403187c70f4e00ec869843b0a12430486b81c51cfe02240a5964480771f1c2b98f6901ca3b9c09590c1106e044c01790cd007610f421790db218a13143038354807715cc7b4816f01ca3b9c09590c1084600ec3e58063005e4334083817f0092015c115827f23a508ae03185cb0297157c86c412b805e43340318e03086a154c86c40e580c6039407185ca81cb023c2b98f6902de1f2c3da87c70226018c01790cd020e05fc024960d0596039482f812b21b65234814829500ae10d421790c1218a00ec1dc84c51ac61e1c2f39043045609da072c5731ed205bc3da8063005e4334083817f2732410c59390db08560a2c12b85ca805f01cc2e78fa901ca03840318105006e03e477380ff1cfe00d40a590d3084e09a4248807b09264314206802f0ae63da40f08079076e58349cc82cb04ea410a1dbc06301ca03fc73f80730b9e3ea40708105006e03e477380350296434c21382690922124c86293a12182395c7e087b084d315cc7b481e1022658bc3d987c92dda58741458283218a436c8d790428297173c7d4806301ca03e407f8e571cfe3b9c26480730ae63da428490c108ce54b424884931c6a43141db965281cb436486b814b1dce03a42e78fa9011e0f442b98f690a1243041e980e51cfe5914a6d826887a7018c0a58ee70b9e3ea42b98f690ace0f4cb1885ca87a7018c1e8814b1dce01cc24884930b52169c86281fb07a5052e1e885731ed2173c7d48113099201cc03190d721b207e40e285091cfe43042438467011203bc21096790d921e943d387d10296064c2b3875915b1052e03181c51cfe00d40bf85731ed201240a58799217e09fc68b859300ae00dc21f908487a3132499e407380c606e486c85731ed23ea408985d10902430428d806302fe01cc86281c51cfe022420c81d907a1106686b90d30ae63da402c87c7267a1e9c217855f2c8901ce7d485730ba2120486083b91ed2044c869851b00c6071486b8e7f083211b402c95e700e5174624090c100c6))) (q (ReplayFast.packedGroup 6 0xe1e569811515850cee5488b012e3a1d6c569431f8e1a088c10f86f72902238c405888b228661c42ae860505160e1c8f7823f066a5c0419d831f2ac20da448243878e1a5204471888b2286155c8a288e52586087c38087e308c60e5c5668a8115924e4c8ab437d8e1a0aea0bac1750eb6320417198c1190d0b8e5a28a3b184a249449d417582ea5c740ba836f05c65fe45e4970d1042222c8a28cbf2fae1d846674175806663045ba8953129e05d21b5d1272236119487e43518d0237da171caf705c6303a05ecd33265e02f4a78434f9cea5d9c84c42fd94fa118c54042f9b18e55a41398a3685ef066c06783fc85c73204267803285774a6c3b142998e3637f2137c32109ca0634a3287db22d9095683e849320f5059e07c96b10b0d015e21e810700ad00aea0e8167097e00ac11642318de61cf4310422dae6652749158ef283b7420c3b89078839b003409e416b8e465c940b541b5aef217320d7c393037205ea0c9ce291ebd06067d097591f9d05ee193996282873e9476d81e11ebd025604a82f705e233a2023c709008d03a60448192818320541ae40bd8d020be2021c68d008502be01f8c5701d200fc62b86630e1a1c04c7b913717be0e5c3188c26807f00fc05780c1188e19f439185a32fae1dfc05e8b98815f00fc55e817b189e050c61380c1188e1bcc10f803324d602bc4678bdf2316622c4ad417b8286309c4218abc82872af40a18c4f02e7087c0adc58b303a52220a1cabd2a6e127461a4101b29651ea060c0c118ae040401fc03f18b104060a18101189d050e0608c5700663ffc2c59333199622ac61a8c3f119e199400a923b157a5fac91a8c2709162e62080c0c118ae00cc33e84f11aaa65fc55e8c3f043e234461a91752a6e1eb40c58c2705460dd407ed2813355030606080e9b1823162060c55b31ee1f8c5ef8397223a309a01fc03f184e03040748c4f03523dd2074c58b001e23843c888ab0065030661f80c1189e3ffc95c40c1987e00fc613875d03521bcc4c38c3528361cc201fc03f186a1bcc060403f81d2506c01f8c4e81d31d7455e8865189e03a43e1873081d32af44328c4f22d2311c38b876311c2457c3c88d5f006503064d2933a817b1bcc0d88c3f0742309c15786791ffe49ac35d846111ae313c36587ef0b3a603c61a40bbaff64512052c68f0d32192a04ec34f053e37e204cc071064e026435a809d014a050c9f9851122f2008468240a5864e01c404c86b50176020403c80a51a6102ee19380ba813b051404e40a580ae09bc9ba409d864e470c03880990d6a34c4a7e4099828a0c9c04c935f064e470c1db809c81330c9c9f98099071e0adc08081cc81330c9c8e183b701325cd404ed76106d50266384809927f60c9c04e4099864e026404ec3b7064e53f48e14099870e0c9c0388e0b07123d12038c0a5013a01f419399570132513c21e80a5020e0fa4cb18071069d029600c83b922f10276083953f234a0fda045c745261603f44e781da80fb00641fc40718532152a025c1451e69006600c832700961db4a1b80710372658a038c01900961db48e882bd0c9e56fca1b876b0d3e1a94193935f0e421b7c010807d0772027407480712dc2494ca184071a32a022c018811d00e20dac8e1408ba3fe138403c808b1bf102762f98d391afe46544b3404bafba051400c832723865d549f9935f00961c8436f807d2eb602743ba850d23a256fc32782bd289e05641e481a10061027600c832723865464baa935f0096382403e87210cfa00841dc84e122e20c9c8e193f3052e06846c481730a660944018404b80960c9c33e80210e8a0e3c31f8099289e33f421e90872eaa09bc0e6404b864e012ccb1813f2a7d0066193802107721c243a28649013a030406284f3017a494405280190dc617640ad81b90a21029625280a482b71d1438483270c920314010809d018202f48439755028a278a06dc0330c0e2da205ec7090c9213cc67d80a51a7e0514a2684db27f2278a04ec0bd09fa494411681b50d3e15f400c407d864e1c241a2807d028a0f42038c11d00e20a5c8e14099864e04241db9226811714cca21407d864e1c2403e807707f2027432782bd05760adc04580990e4a05ec0ad81af070e37e4913944f02b20fdc0c0818501b6114c1e496db0a8a08420d7c15b064e1c240458725057a0aec04c82b70c9e01dc0d78255216e0d3c0bf837d046109560ad87250c9e01dc03e8709030a52ecbad8231a89e056422983c90a8a60c20bdc3270e1202740458725057a0aec04c82b70c9e0fe403b807d02f650dc1fb94bb2eb6513c0ac81a100620f242a290d882f74f5404ed957013a0eac8e8409d864e0e3c1fc807d07721d14ba58df9046204fc34091c3030a05ec04e82fd0dc6586c0eb409dadd202741a8854c8463474417182312346623c12a43f98fc61e0a1fbc13f216d0f4e0a291c303120f461938da687730c9c1c0c14507010ede14d8d148703470cd0193f286fb0424ab6437198363dca1b1d411012d0d560a2866507ce4acc7b885e50d4a62e4033434b86ca42e21a2c4ef1195006e00d964e8683235447193b485f30ae462e82f505fd0bae0ce81d285c3199421b843f24490b1665499c9196100663a08018800b068c0d4992500090a4eae0822a84ef19f41b842758ab666948a2426b8de601448a686052566) (q (ReplayFast.packedGroup 6 0x35ca008d8f701ca093c123801100a61d7408a8bd88023004412780e531ee1d742918053022a2c6a008c2c101ca0044a0d8bb0858361fc008424f849e63dc07282fd002261fc3ae83b70526091c17184f10e0219d498d88e5103a4bfc05c844309961b04447867b11d21e5447387930e1a067c39f80530ab62c742df821b06220b0409d92290a2e34841c381ce86230eb489f8305015a04f217ed41b00210b8e0298be88527014c5f540e58022067c3838399049e039414981150577014c5fa429380a62f92032c1b926c1006e0298c008023039415d98f70022006c123873103160a4c10f8b2105c6520447387dd23362c1c227806485770a4c171948111c2457c386821f0022006c12387310316113c12798f7115e2fa4b8882ba85c70a4c10f80110036091c398818b089e093cc7b8b2b17ea2fc40328b8c857704f4032cd0f035a05242bc80648037014c07298f7048e093c149821f09e2006c3f1818b038248a42ab82bb16562fd45ff8c07115e132c81142bb843e52048b088e110f2457c2df82bb115e2c842658b1e85774c0c5f4429381ca1f8c1cc8293048e1f8c1cc82bb049e48e4470915f00a629f45528523115e2a9c0c5873085772bb419d8aa88527014c558426f82fa3382123d97f30a6006c9aa8579031645a4c2998f7049e1c043f181c10a2e144c2ab805304de13241498247181a2ac41ea8be485272c7459582fd043e262443c85be84df63dc3809853049e09bc59582fd0517087cc91426fb1ee1f8c0e190df037a068c0d3818b30a6093c1238bff15622fd410f8bf1115e399c5c688250eaa1a0468987dd070a079405c8f1c848f5204470915f115e581cc9142458f061c8cc344009899619d4004415d8b2a05aa0a5c21f04dd044610f837c80b7016c2fd40f18b3a1c0a058c4e50e221714453830a811b4594aad829280a76304008c6f701621c34008831d219624bcab59835100e20ac45e8337075a61c408880f105165c2c3df88030ec20c42008c0110eb602c437b87ed165a224cad588e30aae4824380880b2f964fea008c75b0162023400886f7029605740298c251842309c2238675247247e4472860510964acc9a68c1f0796162432f93dc80a7076437b831b2b56224c2ad88e310162054029415d829602c438686f702ba0c6cad588930576238c187830d10162054445853d131e240cc38415d86660d940468011184a309c92e8c1f0b12011485a85a11845052e058986d027a1c34046801106660b8caa288830c0a223c0a5849102ba0914c859145008a23141db92c309ea36820a5c0b1048a02c4386814b0eca239447192c311161c048ab9143228a0f2c2ab939118450916492807482370f2c71a98d08163046c0468369048e091400886f70666451405891ef25664a7411f83cb06ee31b419a8c87169a31fc222865f0b12203442598fb08ea11c463a84c90b420d9459b437786ee3d82058c6050c2602c43964377823647bc11f95ec848f046c1b488bf048a091c8af970d1ec1091e45f880906ee0f2c90288c51096046c333808d00221bdc6438a0f169a14f419a823f048e47bc21c928907ce1a9c636861b088a197c2c4826508e2141423a84d309a202a4ab08e6486ef046c37b98732fd1098e9ff813c848b0ccc3ad89ba82371d6c08d82451ec20234199817506ee0454057870b1276223440783cb11921e241314377991a170c44183772efe223a122c3331375046e3ad8701011a0ccc0ba873f02360c64362831d0c922d3464684ef1106551463f888f0c0a451433d99530bf5046e3ad8701011a0ccc0ba873f02362d3464685c31942220c122888d06ee04f44478605079631fc340956928724e446788e910a610dde39d86f70e2213948f0411b822a1d6c057971d1ec102361278011033e614cc3f86f7283613c4b368645011a046c6378c750ab656ac610411b8e02118c18e811b0e021bdc51e8b63196a0aa48a28389117e134c268915f10120ddcb808337021e091c097879f0a2634840b4856482372ec464d408d8022067cb3684590c8a13c4a0d870130a661fc0468463071e1b245ad914527ca5c32046c64508821c0437b8333076e0ee4265870d0cea0aec3b3931523f20c1405c8557241218147b7850f30da10d4270811b027a01e404643b9876e132c63f8389063630b21dbcbb118d90e3e08a831d099631341c4c7010dee1cfc2ad9145117e231c4048793066e16fc097821b0a2e073c2898d21070f0c045fd43638a26075c28884f306c50df62c4928b26810c7e7e787711fb1096ea9f8b7680236304008406587b6646a008c75b067600441c34035831a2062008c31f06760df400884cf103206345ba401186fa1f8c380831f06760ccc39f8c870022199c01a85ab264213a40e08a1d0dc24c4201ac7e300ca403c01a858922ca31b2032d2d10fc61f3c0e490b50b1231b41f39927256500d68078fd90b1257c4a5a829700ca00d49e98c6c80232d341998c8d0496220c44786630cf60e24008838f04b6569cb4e8fd8871f40943e78fba87131f8c38083330e7e06f40e08a1d0e4a542c2d58b671fb10df63f18701063e0cec278801b0316070498785170aae0f2c40c837d105e45521becb4d066620f4445915722863234385870f1c8a223a19dd923063f0cec18f837c8677087c19d431f843e0c7c19dc33b06d2) (ReplayFast.packedGroup 6 0xe1e0038c36870b001c5fe437d800e31aa1bbc007195d0da60038b5886cf001c58b4363800e2dca1a0c00716d50cee0038b60865f001c5474311800e2d2a187c00719990c360038afe85fb001c5e642fb800e32ea171c00719550b060038c168577001c6614293800e322a142c00719a909d607692b684af01b4cb582fb0722116422d824f865e00c2123c1d1030a178211bc1fb234902de68580b683bf0d940f98709072603d41d4419183261534364418f850a393a08dc0071b3d00fe223944111ae233ccc487f6801f526c76a4009831e002408d803f002a45a4b38859f14fe2cd410f994101e6003c114953f165e03e478b418f800e002408d8b3b0b1e162c5979827166900fe0038b31007e002408d8b3b031e2c2410f8191166a609c4688b2e8323001c01f800902361c8c10f867d1676095c59684ef0dd60e7c15b836511a22cbc8408fd70cca06f406b8390831f2cc4004811b017e063c2ca82cb03b2087cca1949b1dd6507c783418f966202fc16581d91e0a526c81f403f800e002433e811b0a362cec53f97f5302661fc5968b3506b60abc2c5989b2911003e0038b3b0012005453f821f335a0b6a004c0071676064459e818f165a00fc599800f166a45a4598923911c21e449e68033126a2c6c27b9409028a155c7b88009165d0646003818f165a2cec59e8191126a2c6c384803f1666003c59a84f70e86163c8b48b2f0e624d24a0481a708b9064601f8b33001e61fc59a418f807e2ccc0078b3509ee063c470879103224fa45974191800e451c59d418f807e2ccc0078b35167a486c59c84d924722cc2007c0071676162c59e800f119e4f34019803f166613bc0c78b3124ba2cbc8f8921b308a2ce2007c0071676162c89d800e831f001c59d858b2572481c9068fff165e1c341a0888b275500fe0038b3d167600fc59a80c78b1645ca01fcb3d0a3600fc003851b1676031c22a966d031606a440f8b2c807f001c59e8b3b0b1e2cbc9cf953722ee00fc596818b2735046e0c7811b1669063e0038b3316760644597818f04d62cc20c8c00726662cea0c7cb33000e005453f8b3b0b16156c13a8cd716360084596411b800e2ccc2ad8b3b02362cbc2c783b3228e2cc446c80150f264b0453f411b82361264598411b8236001c5aa82a316764e7c7ff800722ee062c2788b3b2a6e069c596920316361c2402e91a68237001c5998b3b07662cbc2ad8b3913524e7c01940c7800e13c45988b331676031c59e811b165e45dca9b8b55273e062c0d38b2d05463ffc01f92030ab62c6c4d4870900ba469c59c411b800e0ecc59d40c796662cc43ae80c70cea4c6c53f85af11ca4f0c40e8b2f092e22d497f81df1f19031e0cf80c70b062cc2063c007167619d498d88e511ce212c40e879309e2506c597858f130e196cc7d957925fe460c37883f102350236384814500ce145a029c007046d006e10f926280271c1404640118d922d3c5868b57165e26dc5ad4007b18263dc0098011000e014c0638b1a8027001c3ad805331ee2c72008c00731ee014c5954007b1ee001cc60801100a638ba008d8f7031d001ec7b8053000e1d6c009829300220b8c00d8191205a2f52008c00700261d6c0088bed048e2f5208dc0870235091e91c88e90f2a238c445870d133e26841d68d1927fe0c341878221049e01841238be6849f48e44709205088e1c342ae85b30b6e1e742b887670f66257a123c70d2b561cccaa782c080371d6c0088bed09de1c0439f85a11f6e223c90d88e50ffa2f541b292bf216a04f42c4983b17cd004e3ae80110026014c188401380a6209c3fa92c331a64c7431482a90eb61c0439f948111c62384445915f24fe60e436686bf121e004c5558bb1048e006c92e84d70cfe112cc068c0901523f8a123c70d079e198c380875d0e72004424884470cea169c1b3865918120f8c1f392b32b76181435282650e56155c48c40138552457c93f86bf0e1a1ce42778649168e266c4cb872527562f84057866f00261964bab41918eb62a92003c053000d063e3ad82ba81cf30e4072c5c301c9008e1549140800f063c003855b0e22039c28d870103224d1c2c4886d10e648ec445928310f24ee410d82470fc60e5cc3a8b2b17ea0aa4011927e848f1c041cc896b028a07444f1830106c5064638098f730ea2ffa0c7d785000e35243ad8e2f17e905d62ad97d5299a361a0aac55b0e22218c46292eb0a49039e0aa801101ce0ccc0ba40e7879e00443c080e682ab199c944878100a60044073d8f71829001e12782fd0a360cec5d88369290223848af80530022001c5928bed05524724959927f1822181435f83ba800f093c17e851b06762ec41b4948111d21e54471888b10c223848af9205000e039c8e4925d111e0c2c17140e78e2e156c272852924ae530c029875d0e7e045498e852701ce15d40c7811302aa1f1c0c8927f05460aa415886ef12662c841f887868323156c38b86bf26fd039e319856a800f13942ad8717140a2b3c12385bb000e530c92b82230836135442d88570f921f442b695d90892044c07380c703210cee71d875d0eb6014c0088bed062304545ee42fd92d6093ec7b80530e2e1d6c12782c18d7e1bd40198bef0552534c3b1424f8ab61c5ca1687628263043c6488130848f217c430920511c622b431591f481cb1c7c97b40398072))))) (q (q (q (ReplayFast.packedGroup 6 0x5054aac88d515261b3440a98af00bd00f63b5804f06ca1bec28d803f0e260cfc5449415007a2a7412e805e867f162c848403f8df62adc55d80090b16197401f93bd2ab22a5446a86c30d9a017c445987112fe570430296d7015d033603e85a9019a01f42d482150ed61d041c8838b08c21084278855b0ae65f548a287330de21bd41e78605061a5a7c19f8c9703b515ce23084d9917e11d68af8413a5ba0cba1c5c3910716156c388840389122a021c5c38b00f90f26309857287170e441c585a90a3a0ecc55a87ad054614743798009277a233c8c598e106e901f610a877f000e006c03e839189022ae456486f309ce2a1a03ec55b00fa439a1c5c471156e2b8c28e8ac6823f08e427885132a7a047c1c185f886fb0cac1948163077e0a8217fd177034e017210ac7790e46085215ecff92415085610a82bd2d3a4fe484a42bda22243b210acc892129069627291b8819b06a412b409d8ed6424a03ecc892125006e39184d90036322485d876d2125006e03e876d042a006c2ad8475216501f6370807d06fa03341c5407d813a1364b2681a5123201f410cc36520f106961c981a186ca424a04ec21509b21b8410c8391013a1a2c15b935f267e06f448c86ab1aba0bfa04ec4d9042a08641c881a1034a15e404e82bd037a41e204ec7210e461b7c37083652a320e4ca2984132b7e504c31f86470c9e00c41e4807d0d6258e42ed809c857b136400d87210e46425415e839300fa100a2bcc21509b25d8491b92870d5624621c8c4d900361c8439186e128a20e2c15e837d8dbe1b44c9642bd86ca0104ac4819284331c8cac29092842b136439186df0dc21b441d08015033a5f743bd948307160e441b287690c7e0af410c837d042a07c4b6d8040842b0674c96821489b31dac3ba87230dbe4254644940906c911d61b29755234a02661c9809886fb54541809657062e4402060c48125262a6a01ec31b22c6211c46a8d9b0181006e01e87230036124c390840d0e161b841dd831b06fa005423a8671033a0d04a4182d508f50df6391801b07761204391801b09261b448aa882f0682202c03a86390575006e391803d0de60df400d8b23282a2e1a00dc72306fa006c37987210da20c6c26c93bd282a235c46a8bc325865e3c31c8bc089b31c8c1be84d900361bcc390870b16d22c44543826709060d64977849489b3006c391803d0de61b448aa882f105a1e443a693bd24d6194cba48b2280371c843918c490b8a1cdc1be800900362e5432e99ab157219cc15288d7002a120c4508c3b088e311200dc7230de60df4004801b17290df639186e126be520c1c983650de606a40ce81bd245612541be8c45329a162c7eb44958e9e4ef42c58b6486fb1bcc46a88db10161e548aa8aab15de159c2c58d9b1eb90b4e2ad85250d7a1cba138c49523c900ae60f857918ce09c4636837d295a223c32a86f905a612bc7618c650e861364c2986c9158a0ea401599028af30df459f865d0af21c241388c6d0de61c649de921d305a235c447862d0fea12bc43b457997ce0df459f916311aa15de405888b021a636411f85758c0a5b5a169c27118da318433a837d232e0b4c47045738cf6198438285dd245a0a34bb298c28487162c960887b240a1e44121427184e21b242ad837d0e221bcc39788bf05a71e44cd58b3e84e30b4c632837d04e22b142c58b3f329622aa169c271158a165410f95652c9e05741b2940f03b509c61388d5518c909c61be82710d920b4c630856f8b16139495d886d10c20144a61830b25d10b4e13885a505a509c61be97d7027a1bcc13842d3983e0df437986c909ca162cc8388bf117a231c90288450f260b4c95d8c608ad7454c2b58c150adb0e4c1b6456b96ea0f6e2b588d51016315418d893b199e2dd41ed866133562354c8c8c548ad7458c1ed456786360cda2afcf8d27ee447a12ac25500f605fc2b2455d9f663e440f08f0a86db12bc01742558a12071c0bf8565086254540a281c52cc6580c0bf836d210605fc1b681d903f20d3c7698e7104aa53722acc14500a5154e3328145289a005c373812701661a544c981d48a9b0ea452d83aa81271d0c04980008a970ae405342458aee09b2003c007048908b6003822c8057001c015400b800e002a298c00721c114a600390968a4f001c87c4523800e3aba286c0071c390b1600382c48a0b001c78644fd800e3bca27ac0071d2913a60038ad889ab001c74344d3800e5962267c0070f891316003990c897f001ca6544bb800e4c1225bc007124d12d60038922895f001c3c144a9800e3362252c00718b512760038c2a8933001c6294493800e312a248c0071795122e0038b8a8903001c579447b800e2f1223cc00718e511d60038cb288e3001c5754465800e3012231c007154111860038ac088bb001c63e4453800e2fca226c007141511260038a068887001c57c443f800e321221ec007198110be0038cd08853001c5824427800e2e72212c0071885108e0038c5e8843001c568441f800e2c0a20dc007197910660038bbc882f001c5e9440d800e331a1fdc00719910fe60038c9287ef001c65843f1800e2e021f1c00719710f6e0038cd28737001c1cd43d5800e2f8a1e8c00718390f3e0038aae8777001c60543b9800e304a1dbc00716510e660038c98872f001c5da438f800e2b7a1c4c007194d) (q (ReplayFast.packedGroup 6 0x31c056806d043e02d40d48f60816b593c7bb91672a5e2d8c4688b5a815b031c10f815b018e02b42b5948111c21e4497a803304d64acc30283e7043e23a43ca83b1060a238c445925d0b5a12bc05a833120261bcc96b80f3092909ae6e48df082e7236c474915c815b031c0b980ac818f1bcc19f8a8304462a1c0638a91015a1d0433e866504d6162c0288a850e9e181422584d711aa123c4308a1f1852530a19fc223150e031c54893330159088e1118fff0cb62a0c0638a910de602b42c5874f11aa222c004954f2d51088e0638a91067e00cc37980ad0b161d4446d879511aa222c39188f50e6e0d0c382804f14fa0d1454683190e1e1724a2e83af1ea61cb439784ed0446327a19fc0c715220cfc542859f09de032cb618a8c8687031c548872309de1bac1a18008867f031c54880ad0b161d4446a881510161c8c28d955909c61b0c004833f14fa1bac1a1c05915010cfe37c94751b36159a0f1c75111b61e5446a888b30e2450c1d78f530856183c1118cec82cf19f401e40c782ce2a0c32d833f03c62a24906858d150a1d4406388cf2ae22a320b3c167150a497419f40c7b08a031a19fc03325ea233c89d88930011059e3ae8167203a2a22063c1e31512031c54341e38eba059e548800902ce29f44ac8a810df61c64a9b8a830cb6163ca234167a55e054e0d493d6815b004c281806d80da002419f80ad02a6087c0b38513098e561c7f38ff320260494372839b0eda1c24bdd416782ba0cfc0a9821f015a01b41cd8fe682a70cfc004806d1502054c27b93491506163ca3d88cf2316078ca10415380da2a042b98008815b002403680ad150215cc056821b067e13dc9a48a830b1e6074a3d40ad867e01b41a183a502a613dc3919169310e059cb2781a300de39dc01886230aaa10c47fc80ad081d054e19f800900da527428981531ece06f4b27434380120cfc0369891293a48bc289433f801201b42ca8599067e0e6c029876f0ee203341a1821f293a3d940a98b4321462c8a19fc5990b2a15e419f867d01990cfe2bc87090a7a03d4004857d02a60cfc7b2876b0ad115f62ca806d0a2515e629e87710eea00bc2b4c245037a59b229ec7090b2a002403687410ad21dd4675853d150215ce28e8a868a7b1dc42ca821f0a7a3d2a2b4c5990b2a15a43b9876b263203322b4c7090b2a1d0467592cd0b321654004806d0ede033410f8f410a7b054c289c3a716850d0e017876f06860332036c3c700da29f410f997f16420f1c4689537163d01b637d81a90012144c8aa882f105a20543c8947f267601b433e87ad33221b22289c009035219f403687ad0015140e6aa80138012140c592801315121bec8aa882f105a222c3c896a92c4249ac30292b31b91004e2818009164a0c6c00a8b5d0cfa144c5898c95168a006c1d0903b042a477c5b883dd076600cc0098b528a2700545ae80092fae2d941d9851d16a614545a245038012140c5a286f3192a1474c178b1316ca20b4beb83af043e2a22281d7dd15124554010882d16a6148c42e44f5a9fa144a261c58f09e9100e2cf84c2870354f417f838087ff2b24c838ab282132c645878367203a2c4a040c01b0d5604242708081242a0c5a129d359041d009e0138252877737148a340598a3a01621cad16330ae233a19fc51b02a62272178c59f2ce21d04006802b09ae1bbc1788f1685bb0b3c75342bb80365152158cd57075e0ac4110850280b30164c234215807e3e6c0ec84832fba0d94379821525262c8c24a831b11aa202c40a828387fe159a10ac19d32d6120c10a86c90b1e424210ac515170e2efc58886690636162c970403f842a5f741b2803e842b00547cd845d007e32241b283210e7a355421e8283028a1c4c2c4950b2812144436484e309e60f9c15d85c30dea227c459825d117e08ac9b4840c807f3e6c6f18ddf0e26076416e83bb007e120c0ce996b002a10f41a08fa100fa08542b4866925ee0aea01fcf9b007e0b760ec97dd08ba05141908f211b36263c409915f25ba0d02141c70903b21d0464481452a163cac69e8402842b0ccc46941179f3612fc2498425302245142ad8499117a1394422852506160fac25287212d4e472430280af2a8a002203ec03d1f3601f42498387008a355424c407d86660d9401e8f9b00fa045c36485892121045e39d84e5113501f619997ab06660d9401e8f9b013a1dfc2ce83e3087a0e242ad84cb211a63cc847404f8e0a30c201ec03d0e82085403e876b019a562c238804f06ca118408b84e92121045e1e786f72b16110c39d8117025e41e42b381c11bbe424440382dd1f4108c6097866506360cbc29e880b105e4ffc23180d7106609da08bc4ef079e0c6c3898f71061a0cbcaa28883111a181420f83cb1d261442027c4610e26110c384804f0dba051436785570ac601841c78665024e017450e953f306d00f610a807d019a562c3b58741007a0cfc08b8ab715462aec37984470e12162c721874f09c6236432487932056162ccd185b9156a132409341178a360e543948aa500b31c4c3798321305e139c1188813105a263c1ac83af075a045c02c82230b660a0c3e68d7d1009100e6cd8f6c872b1c4cc238402867f0ccc1b2833e871748143c88394867f0ccc01fc39b20f100f603e82150ed60334027958b007a2ab45518aa90de61c4c53e865d277a) (ReplayFast.packedGroup 6 0x2445958b5b0a464cc47a98d9b28e902462b5881124760c640ec80cf183229ac5338cad0df6163495a8753262e3d4c46b88d50d8613b42758d9b0fea202c1ae833504ba0904927979d060a022404882c8819f15ac37686e10db21be41408bff32e6235444596a92faa1814c2f855705f24e94c9680cf16f662f2140c319058a25fa12fc6c9181a2db4662858d12fd088e1c6976b0a2a0674b9b839d32d608dc7ff86e106321a04bec85a30de61d3446a880b044600245ed893b015d09260ce839d32d609641c142378dc21b641ce8681056e3aac61886612e7e4a544e7812b07820c0a118c8e311d220543ca8a8b075a0974182924e840f0674103847b2f620e741b284af2129081e103834084470e8410a4207897e44fc1fd407380e6127a084c6f30e1a042458886b71626166c587891f144a2c349cf8ffe821316842cb810883bf31046248ccb18a106ce35684352da105ae2c785890a4d053e16e8f50819b06cc12b409b829e033421d809b2a0a05ac25786951f3505ae0a780cd0876541404d816b038e0d9428d81d906660cf47098f2d0aa20dc20b5d2df06d9053eaa080cd830e0334baa8228819b03346ee86b51912089c2b0814e819b026c0c384af2eaa19f40668228820f0c1c286409b9912041c04d81872eaa0d94a8c8237338608a438481d9028a05acb148723095e3efa083cde1030e1c94baa83652a3208a44e582492ef6384204dc09b040e3784a3440c5820e031204dc593030e026c3ae84af06da07240ef82070cda19fc11b822904be071c0de829f05360a5c14883e90d5e4be431d8a03044613ec90f853b06c1088e029850520ad081e2c983012a2a08dc12f409b8cfe081c04d8223095e0a04b7786b2840f061cb249169040d088e111809b8b2608c41b284d3013639a2118d32b002a502a111c67f095e1024c87921103f6490c7e34207820e135c11b8207095e0b148934207830e0054a9f416b86ae33c20b1c33b060e205a08cce232dd236e207dc0190851039683c8dc706c903367cd8c88818b041407c912e8103193cc58403989de032a00cc0390902118438f801908420c84066844309ca1cec2ad80c5083e1714040830d0dea1e8c45e80fa8103020400c842108c2033401c85a90902110c92e838f268e21cc9418412818b020401c84810ab60064230871f08420c84066844309ca16a492f830d24ba03441c7825d268e37941ac40698c26034414696d6807302042cf815b0e460064066867d0e82118401e8771074a014c277871308861c2436781450dba155c195832900c20e3c332812700ba01a450e8517007211fc2a5408188c202042ad84810e46155c277854f028e00642108321131e11d4409408181020c3437a84610032108426c97d48103033422180810902139407240818cc2118438980c50102006406684430cfa1d04391924d09de1b74509986906aa0e941c7806102b6010c202816281cb0064210832f05521184389801908420c84aea881310be22fc1ac85250e6609742f580d1083d03161e786f70032108418e80cd0886118496788bf117a202440880c50a360a0a062c3cf08c24b3c45e86f70e76120427282072b222d9c71c40818032108406684430e7612d425b86f10e121c141e7830d0b86118438988dd259e09a469d811909d622fc46482b322be20243ca82b08033033422180810902139400c85a90e76118419780c5079e0394186925d008a0e3a062c019003605141c986eb018a514c3b8817b0131020600c801b0cfa167c277815b0dd605ac1c784cb007a0d943b8839f215a118c0408037060e088a0b5c67d0446006c27786eb079e00642cf8461007a08c41cf8f7108c61fcc1864019819a110c39d846100320f3c1b2820709020aec231801b24a261a40b586d906f6088c3f9830727fe414c186882f0d425d220b5c0cd08861cec2308019079e0d9410384810576118c1a28705061a1fcc19740198e120514193839322f605ec1a2801919121eea066c16b06be05ac00d84f10dd60d949f4838f0cfa16642ca815b019a12040d4966d09961dc42ad90ad21660c04444416b82d64f0c2ca939f061a120433e87ad054610842ad86f508c209a6bfe91dc81270ad415c809282d705ac134848104d71654163964f0372070486a426984d265fc0ad426982d60e3c210867d09e254f413583cf083e1bdc18e9145118a22fc9618809066e04bc98782690a221c1430283cb2f2a0c320b5d97f02d60b4c180940b1912642433e80cd0ee263fa169d97f02b65c9494283011912594cc8493091f1105ae2ab84210b2a05ac0ca83cf031634ec389846084d71c6c1fa88cd10a2218444582d28447088c197415b956e0cfc238833115ca162c3a788d51116202c0ad96a90c0a13bc135834315521c24193839311960db21a1c47100164acc573807515090cc60ad8331155213bc135847127d2002c55b433189de09ac38483271196054a0adcae3067e09ac238815b00361c441988ae50b161394999874f0c5e2b540108640866311c4571826b09e21bac198415b88e22b8c19f8aed0d6e056c572433f8de611c2198caa9228a0f7445f8ae70f224e7c8a38ad484d709ac56342b18562159a135c47100b22ada0adc75d08e22b8c2d7871727861d8c4858ad481e70e2c80a40b58aae5f54004406d818e01b4816800880db))) (q (ReplayFast.packedGroup 6 0x66ac02c88cf231649fc18c86c5068a0064cd588cf2476235c3fa867d0cba00f402a8eb30cca385c08441af835e03f61b7839b02ba0064111818b01fa22ba0d7c36f074a0e6c3848019035e0d1418c80fd2aa106be33e87410032054c0d78aef0a3a2aea0d7c66500320aa432e858b1156235c46792c32476462c96e927f15721afc1ad88ad02b6110426b925d05be23fc0574153803213a445588cf23164b7455d8ab926662ad2073c6f3116d015633e803d15762ad4b389347072101060208019018e458c46a880b00aa2bf403a8abe80ab19843829749157d010606383330082014c00c916311aa222c38798710c0a1224b6188cf2316202c37d84af0ab60154045970d1599022eb6b8705047e0d1418c833480ab00641ca8ac880830064063916311aa222c38798710c0a1224b6180410ab62bc4959800b1d650106045815b0032031c8b188d511161c3cc3886050912155cb6188cf227648e402080550b2a54c4073405582b60dbc2d6932100aa198494e8291007a1dc40d94055a476006432e891b122e2bdcbc3858b2ab2111c15582a709da13ac02a40418032031c8b188d50e1e12242ab96c311b61e5437d833301f612bc15d8365282a010454f8a950d3e646207dc3652175022ec308019018e458c46a888b0e1e61c430288cf2276022c2cf921b095e42a4073c00b1585022e00c80c722c62354445870f30e2181424485572d86236c3ca88d710960ccc04584c909ae002c0578ab515765b241e5929c81170d94020c4b100810066045830d01ce118407d871904b2238c40588150032146c0a983cf06361bf4a3a8d9b066d054e07d8323295a107a00cc46101ce054c045830d01f61c6400c8481035e4f0c22184e504820f3c12e815b323a21aa12ec745095e12f20d7d5370b55054e1c7808b061a039c230801901f606bc0a9824181f61c6439c8241018d06be1c780e708c2006407d81af02a70f3c0a993d70886062c69a41af8d7a1184199836500320ac407d408b88c2039c04583cf003212bc9eb81af0131096644980fa81170cbc07d8719227e118c045825d25b62054471889281170adc33080fb0aee20bc47183ad24360c1420f8ed701164bca10bc6f70de6122a084c4d7091e258cbb840f381e65f7481d8483002a0a1c0848b07170e156c10b4109850e40ec24180150212085c2818b11071612aa10bd9ab0912233c361871124762efc5dc858b2575042633e903b0742156c10a8b9481e712bc14380f3173e1c4c1b6839306ca2e3458c90b922c6122446d85b3300503ce07984af033a0a1c0ec836f06da0e4c1b290b91f4e162c09087d70f6a320c4af90bb041a3b7a079c287042e12bc12c810914aa03cc5894259850e1bcc386819d32d619749de8a25119e44ec14d80cd04b245cc90d88931b090966be1825917110a6e143858b0b1e03345dd91f71765085ebe184af050e2c645c699ab11aa222c8a28bc7042e0d94bff83da850f0a6c193819d07260f4c143429b8536124424182c9082d0a6e245819d056611ec1648417002a0e84cb59145008a231445e839725862114a6183eb098a35bc14d42c9856611ec24584270dee156cad542b3a076109c20b81b709160d9437b82b1895e3464ad5829f8b6642e214dc48b06ce19a493082fc849f0cb41274297a34a039202cc3a700b109263a0824885231c1464e406b898601aa147d61f05e10a363448402850710ec170412b865a04aa063c0c7065d0a060ec8d9a84bf006c91140ef89e603ba12cc3332f55094e38e82d4849b1d046a742498cca352a120c5c325ed03ce2c580f2846f19746e6982c8463156c244422f83524662091c5950e4613fccc78122844759b42788709028a54f428b9361069900e62cf8038836f1c241c9832709de51340a28d3f09e905b600d921482d315fc0db41318e46545208dce991e35039e00c811a819f006c1d09868810b006c1d092cc80fb12a41f8824b07a1016ebb5839d2f561454bb5839d0492033c02d868103b212bc1b2909100fa01ae1c285890771016e1c6976b033a5cdc1ce996b0dc21a0415b82590e8a0dbc0ec822f23da0354126806b0d461a7435096e3051e016c200808525f20d9418a81cb1f4e3c9c0b48130819f0e3428a819d2e6e0e74cb586ed0dc21a0415b82590e8a039c11791ed01aa093403580cf0d461a7418996e3051e016c200840725f209940e582532809039e0488249071a5dac28a819d2e6e0e74cb5823706320adc11182310df2039c6018bdd02da2c92073c6f901ce4bd48be80088447088c118c0af0462224a111c2232b1a224a111c00904462f649068bd684474bd446a880b1275039e25c92f5060a23549278815162902461c6976b0a2a0674b9b839d32d608dc7ff82490122233c3a8926b0df6130a067c2b704b21d1411791ed01aa168435196e4812309241c6976b0a2a0674b9b839d32d608dc3708319056e09643a2923b01225f7c11791ed049a15ac067869d051e51a412f4091a4760e34bb58515033a5cdc1ce996b046e3ffc12483190122039c1118241076632da120d2f511aa222c37c88b684472fe41ee8ca481cf4c7c2e3874d0e223472067c7370ad6139498f8b5b17fe039c656409184920e34bb58515033a5cdc1ce996b046e0adc12c836f044602440048be505023162048c3190ad6097c4088fff03b2) (q (ReplayFast.packedGroup 6 0x167433e940b0a2216642788771007a45dcb36863d08b24c940d9403d837a00f4045c079005213c49e1997f1aaa593c942972501261f3c20581bd01165d0ca02408bad3a3fe4296808a8127593c0d197251aaa4f0c03c84f101264ac4a0282c702c1024e0148d5506be65fc03c839b0016075ca6c8ee480f300a433e80a5038201e4c0c836503b501e604980a5038206fc07284f1012602940e08d552e6601e401e857e80f33554005997f0cfa15ec3bf8ee52696346c6ae82f300f601e47b783c30c3902966aa997f012600a4b36964f0b2a029c3b880a4816f0dec1cd40a78016095c1cd81b4814b5ccc00587411b6a01ce31e80730251024e014817f037235540e3964f04c21654b99800b04521f3c0634029828a00a427887090a2d01363648493172a308c1dd8c3a805313c4136966d09e209b43a087090c92024c14496af06521bac199867d014e0134aae8693014a1a6ccb680290eee4b3494b8da5028a54f46ee8197037a070c08c859d00160c040788dbb016e39547318d94816f38646bd80b71c7a046a05bc4cd09a200ac61792c9169d013633e874109e209b4053864b0e12192404982892d5e0ca419997ef009a33ec3508d55028a0524a9e81a72e4a13e40058d2126c2322418095150ee235ec078968904f25d0407e87af04f636ec6d48e1f1d0501360d3867d30324b346d280a7028a54f427886eb259a19f43bb859d074a1d04384864906560ca401883d90016606494b809305125fbc199936119120c04a8a8d7b01e2138405b8279009a387c068811b1c4a38f2068c18f1db9029e3a084f10e121924049832b065219f431f80a300620f6405380d1252e5b42068c74109e21c24324832b0652028c01883d91aaa54f40ae9725001609bc644950506021dc407897d0814f1d0427887090c92024c14480a706560ca4051803107b21bac15f84f10e821c24324832b04da1bacc6a81692a7a1654a8a861c814f028c3a084f10e121924195832904da1bac33e86032e0a185cc6a82ed05de002c0b4958b028a047cb15936129fa5f42049c37d04762d52031c4f10e4219f43a080d10cc2184c03491c90e0a4a7432483df02a6018c000826d0126264c17a80a682a71c84027405183be1292003c05102a6001c0ad405180a2054c005822502b661a40af86df2812068204dc4af013642520b3c1c906d9001e005800725bd057e12a98690aca10dc451415b895e43ba0a9c1d900a23bb43cd909282534c2c728410baa1614448f983bf280d03f66d58f14818f03e41cd804080df01bcc5693ee8183028425396da812f016c079408b9ca2116422a844f04c212bc6aa808b030e502cc4885e10e4616540d18149012e58a427f8f0f11be3a3a04bc18702bd022e005845503ae0744a6c857b29f63b92038c70908dd015637986f708a5014672c8213001501067ab8f9f03c23b4a01ec771005d006626f82e880170144020803d0032031ccd588cf2276002c0ad9239018e00f4028804100aa006403899ab11aa202c5618af500ea1c940278b0080170064cd588d511163a74c38860528d2002c02ac01933564bec46a4051807a006403880c73356233c89d8ab111262a8a01ec055018e014403880190de600f40b3839f012d00f602a80c70cfa010407e803c80ab006406399ab11aa022c02a804101fa59c4005c0510e8a00640608ab9056e1bbc00540fd803266ac46a80510de60e7ca0a81331529015603880190de60154555828f012f5054549408b9116039c00c405180aa00640288ac90e2208c406340518032015404b8ad300a200340158153291223540388aa5008204cc559405180aa01c455280190116181407e810b15920f740288acd273e2b2a085c055012e2b4c0388aa5003213bc0a9982729122b2c46a88cf111648ec39998710aae1b0c38792bb111e042c0ad40fd8116181402a809715a601c455280190056196c29083d70d861c4438785571592223c277810b02b655641358aca8117015409e809715a601c455280190de603f446b88d511b62074405888b0f2a4514564808b159a170cb61888f317e5fbc33c83eb035e00ac3f78129059a0eb20d7c055012e2b4c00c8071154a03f446a880b0de6222c8a28ac901162b34b6198bf0caa233c91d890502a6609c56592bb088e1b0c36681e30ae1054e00c858b304e2b2a07ec05500324bd4a448acd2566133a04bc0710eba03f2038c0970032588446a888b02a60064379807100aa13bcc108ab282a7025c00c962111aa222c379805500e20ffa04bc0190cba031a038c3c7072615b401084e900e23f94b4e93f922f501c61c98071078e15b401084e9219200bc19387450e12086c7448fe10ee219441809451012e0a5c8bd4109864e1c241a24055818e0064154805502a6042456184e723ba1be49418b0111b622ac2c5858f15f62b8417f899882a700648da88e102a61ae43b14153803246d447093bd119e462ca60410980aa0dbc07ec4af00a5015600c80550de666ac27388cf23165c345514055803266ac46a888b00b21bcc02a870b0e463acc39740558e120154017867d0e820dbc07e8665070228740a282470aa503f600c99ab119e462c46b884b00b21c2432e8ab501fa13c400c858f0e120514cbf815b1ada145a07ec2a902a660e41a24055835e0dbc1cd870900320aa48da80fd117e) (ReplayFast.packedGroup 6 0xe8404b97dd0de60d9484894150a4501260ec804880db002c024c06d043e022a019c00f0cfa00cc38280490b1601c436498132fae0d140158b9106326554a444071871622fc0734049800a30ca019c005186602bc007867d00921b24c0997d7006600aa024d2f511b21e4c467923b11aa218432a8cf90b165764388855b009201c2019c00f036200cc6174049a77218343078fd30092495a019c6550d762e42008c011015a00cc467913b015a224c1de800880671bcc9de806c802302ec02d80f30cee067405680c111c21e4405e98790b061b2497a87172cda110411b875d00660f2400840bd818223843c880ad0de602f2060c0bb00b6517c07940bd815a4ef4291874e8177362c01580ad236a05cc470996e815b1d7429883870e320da489f839700b602b205bc099028a0102056d02d001500de01b84d320b1029e6e584d30285024e08b83d480f31c24128969e80e3156c92440358d3e5b92007c00b043e008c00780770125003e007800b265600d41b28079005e01c47ee949d037a372c85c85b1217612b48564079843e002a01ac023005e003ccbf8035004600bc007997f2656002c62288430726308a01ac6f30016156c1218393015a3092011c00f0e82002c10f997f093200d499584930ab6008c1c380710e12051426b86ef215249d492e91f7024e0ae415a829d32da38141bc407186ca42cc15e8fdc806b003ccbf84990016087c03883d5006a127400480790b3e124c02280bb070e0c1c2258a5b084d01e6005800f32fe126401a849d00120d9410f8fd9057631c4213830720b101c6005800f32fe126410f807100f21db405386eb004213bc1c380230925029e005821f0e8212740c680a7070e35c42c4802310e648ec24987df10f21b740f285bd035602e4264828c814f112c78c8665191d01e6005800f043e59c4249855b1fe6502c87340718e12002c24c821f0d121d042cf87710ed6124c2ad8023070e112c01084d70cca121424e8127143a141c0c68faa804713942c49317230e4ee2007c0b70016087c0538709000a003c1b78741093206342128079254a0e1c213867d0cca008c2d4872309de0d1450e940900ba049c2b085d307f9008e00280a70016087c05b8499001e06342128079070e199433e870906de1d0400482a9004646e40d2882509c6124c3ee94090e460d140f280710ac6287409380b904b502de002800f015b002c10f82db236a02b201ac21f0069029e005821f000a003c0538499006b00d41ea40a780160014007884307da2f72007c0050016003c10f8093815a022ec0e99aa810315bc611405f87364202007c49d084a006c005821f0cfa003c3bc816d0012109c18380bf006e0b9c6388ebc801f002c00d821f00be1264004800f05ae0f543fc80210dd648141c384e32681017e213839f00be523c1ea40798b120fcc295405f89320e7c02f83332b82002c10f867d00120d9403c83870cca09dc8b280d7015e520c12581bd1f6901e637b821f0b12132c32f89ff022221fc43e88850d9a212c4058795066a11cc16183b4801f002c05f82cb066601e400787cf296a037475a400f801e3f3a03cc00b017e0b2ca0f80792ec6526c7ec40798f9e52d4c9c4077800a12ba032c6f70dea0b02031c67d249a00549df92510dbe1b8436895150602542406781d7114634841cd8353062e0564299918f0bb25b42020c39302f500a67ae8ed903c23e8a012c0c12db6027c67d40059aaa0014014877527861db4390872300361b8436884f10cfa0104031816532fe1604942930f275218f4327811d036608740ac8145038208f4179802480c7010400286d102824c3a020c00b000a00a43ba872309e2502ca0e8301191265fc2c0934b2e0500a601480050e461b8436884f10cfa0514a9e8d210a2e04c49b58353044614cc0a4825104661eb439a4029843200a40028d5500161c8c368874109f265fc33e80410ed6018c03281c12a160c045b396e72fa10196005966d00e62102031c4f12816143c0de8092808313c493e81c11d7d00a6002801b005200f61b2839b210500a600286610036355439186d10e8213e4cbf876b0736009405e8073049900960058365018e019402040058e8213c401487050c9200140d4826106f6095a002c0290e8213c43828649010201dc6aa800b32fe00f4330867d00c6125c03c8005004a0d940c0940b310264b4020408189e209b419481452cda3a8c0a440798e823554031877109e200a438286490cc219f4002966d00e601dc092800b06ca077402081c726c1018e03b8d5532fe00a401e874109e21c14324867d0efe4944c439285035a049403183a504da08d411c841506ca5a7c35386a5010203dc06c80b71ce20c04840907d08d2064203bcd5532fe00a433e958b0b2a0654b928063024500f6c13939e805300a403c808b0b2a16742cc803d014e06a42bd80770cca22a41cd80c7801608b41b28eee80ef00a403c803d0116029c0d4859d001616642ca80c703ae278ca6c807728f23b843b88052818f00a403c803d0116029c0d4839a814f167400585990b2a19f48bb966d039e18f422d845929b2029488a851122020c04a8a9657237e3ae499340a5aebe073a01ec08b0b3a165403c80290cfa502c288803d0ef21f3c04981bd03b5024e8bb966d0c7a1164aa48f49222900f603c808b0b2a)))) (q (q (ReplayFast.packedGroup 6 0x14a03bc0cb0cfa117c0608145011a0b2c012803f09ca1c242ad80d707ce0f849d0925f05f62254142928f02ae01dcbf7850104ca1a947f8408d8196051422f80c10106009423d84e50ab6035c1f3925f05f9020e0a287090cfa1d041d182f7007e01742ad808d01ae4e8404194090c92322404e909481070f8433e87410dbe019c28082b52322423c23b80e12c723fc4041901e81af0514384845f0e82228c28b851109e63224b29826f21163d647909089029a0544a93408da2ca0f9c128808c81970c840608005087a156c1b19551055209a441086f511160c3caa787328183001406b800b2fae030424c849130b20d8a060c0cb01ae002cbeb85a309de1c8c060832101ba1c4c072882101b2205444582172756036a072d2dd06cd037606b800b019603041b782af23ba168c06c803c81b7263c032958081b320943c984ef0e461d0438481450dba5024678812700ba155c5bf84c9033645440e740c191725f5c2d1873d084e0304157844701ba208c06c8355001264ac05740d986de00f2065c0d700165f5c2d1801101b21624065842701820abc33c80db01bb03746ab83d481bb1c8c3a098390db9036e26584ef1046209440e87932af262642dc40cb8022035c00597d701b216242d1848d01ae002cbeb80d9002213bc39187410dba0ca406d83c922620a24a18855701960abc389806105f61bd413440db828a1c2406b800b2fae036400885a3126e155c06d80cb8196106206dc0d70016168c0a28709126e155cbeb80d900221c4c03081630835036639e8005093212441f18321055e19e406c83b901b610bc129836281b71c8c3a086dd0652001424c871307c6124400884ef079244c418782890b861bd432b9431311a155cacf40d9800a230ccbe8821026610ba06bc00503b2003c10f80d1031a5dda068d2c906c5033e2c78589087902fe05f848a81971c4c030401989de1c8c3a086dd2812049c00c805c818f199433e80d72905030e2ad871110be22fca61872b07d61814b5340c18362109205ec365073641fa05dc363061e124425183b8815b142403ac48700e9028e26e8f3e81174e8419c84dd090d01e60a2806386ca3f7414f90b2804b004400b8015074219f40028741322a14449d0802503f607cc112822703da09940fb807700c6020c0c9807880c7199403181d501861ac4aa5908280c7086c332839b0e12022c6f089cb2c2e1ac426480a300c61bccc0e926a8147028c056855b017641b2051c55b0e221bcc937872e811701e42ad90ae80f342d4031858b0de62d9463b84e7188901de3908616804b005428893a1074219f43a0802508fe11dc0eb81cf040a07f4100839b2302062c05182a3004a132433e8005237a0afca5986ab0d4a01e43018f4d00ee157c04580ad029e02ec28f85b3200102ee78082cf209902b62ad84d4811700147ff858b01164f641ba408b827a0c1c5a240779d76018c379926b11aa233c445918b0e5a0dd406d83070279018e22e840d092665f423d40259232134c8044017802219f41809515002e0954132831731d5005e00880170eda1dc4a8a830119120054332867d0e82018c38481451d620d54137831722020f1430195e10d620094108819b00ba141c7af8f25214a11ac84d40638eda1dc400a83a100c613f40bb8ef501ee601a031cc890742018c0df8ef480c7018c1cd81d680c7070c8414017aa2a0c0464483a10e820a0ca8285650306005c27e820524a2018c7bd80c31145005e1d080770336081400b81c300c501de0e78317016646cc1244071841605e46d1841100ee19fc0389379098101de045820b082216b40d496b300ee3942045c20b02f21614208867d0ee24fbc359802d0cca176403ac467002101c62698e508093041c2914033818a580a015c2730455008e2c78010803745540054011803600ac019801107ee0124005821f000a0e241b994fe803700cc1b4801107ee0124011801b070a002c10f83af105e202c445810d00ea636411f857505c5006e008803307ee006c08486c880930124384801b0d9200cc00883f70b460e1c067802b09de0c84389800507125f5c1cb928d32fa208c410918b06ee207440a882b0196055c1ac83ad07320fac16782d1330d0126019801107ee006c36485a3070e5f5c1cb80cf00560e14461997d0091006e019801107ee00141c4801b0016008c027cd8702ea219c35f881b28e1006e019801107ee00141c4873b00e200ac00d80152fba025c1cc838506d20a9433c855b0e22111c8a18307117a10b442282e30616013c1bb4071806600441fb8015006600441fb80050712139433e851b0732111c038855b01160ddcb51830b07ea066414c86711ad20b8c431885f099216d43028661103a481435887052dae4d3c25095ad052a10541f280b903160994c0396571ff9022e019801107ee146c04582e30123198430997ef27424d3a045c01100660fdc2ad8005071213942e186f52fe20e1a038c033073200cc00883f7070e00141c484e50ab601c41bb87212d8a01a492f82e280e300cc2ad801107ee00141c484e50cfa5a8c0cc8d6905c6132430286610d590126410813306ed00ce019801100e22ffc024802b01160244005915532ce2d6a045c03300222edc038c033009215b401540498066004408a8c38806700cc02480590055012600280490016) (q (ReplayFast.packedGroup 6 0x360078009005600140e680170026003432d947b11ae236c4258795075a01341d78309044200540d88c251842271c4e186f33346460c5e78a75011209d200ac02b002600340048005002e1c8c3a080150d9a0c6418d86dd00862fb200ac02b001e004c0068009000a005ca3d88d5111620542d184ef0e461bcc3899854801b004c0158009039a003424e8019002a1fec010829300d2223c95f8310804300ac009800f093a006400a886d10920024002843f088a11242268017039a12ec0ec85c30cae17c4447803908f219e4c7d92bb0a561e841e684ed05590066391874106320c6c36e8452802b2054015800f0026127438985a309de1c8c00481cd131e0d640a382670a9e223c2ab8060802700ac0078009000a004c21f845d01b6005423c4013800a00ac0048017039a003c0ec865b28f6235c46a884b111600649998d0313e61bcc0108c6f00265562010c015001d00660738c7680272f3c27684eb00bd003e004845f0056001400981450032005c00740199b7a0e4c02089c4801f004c0058009005607344528101001e002c0158005087e11e4027803508b9005e2c78589087d004e00983650016087c22b401386ca004c004845f000a31c400b90530092420200bc01318e20d9400b803706ca07240098c71002e0084b4e800908be001402480188043002422f80f527de0fbcce18705005a50441a74019839239ec0de8fa3011203b40e38f23001600a47ae8b49004e5f0405540178026002422f800520aa012484840138016087c004802b001a0e7c15b980b06ca41e47e781c7037a01bca4186112cd648fa004c0170032004c00783650016087c00480110cca19f48aa882f105620543ec802102da214c0178fdd212a42ec89e81bd014e0fbc038402186ca002c332867d0e82076c18f81bd0392031cc0680df0042051c6c781e7017e1192010c0a70c21006600b83650119005e009800f001600240088665005619f400287410e120514010843f009e117439186dd0032287402e969d306d004e00b80110012005433e80131f3600940ce996b0cd2024c032800500b6025c1b2867d042a02ec272855b0e76377c89488dd076d00960158005097610fc24e847908ba114c02a84e5063602c46a6888f0b86024414940178cfa004c7cd8011002a00240158021093a005c041813c802f00ac00480050022008421f801508f2111c188867d00263e6c22e84bb01ae0f9c149992b0dea2314c83401380220054004802b000a0e8c1d0813d097610fc24e84790e26111c00984ef1172005ca0483550622155c149992b0dea0b9200bc0130b460e8401e4013805600241d083a308ba009400b855b028a02f2004c01100da1bcc00480133356236c3ca88d51116016402840138cfa40ec04b825f074202140ce9783069265ac05480a30672114407782a1049e04ec09681f5039d002601f8015000a01dc009858b0716522445f88cf247600246f49145164100261d0867d042a002203bc02b000a01645a2405f855a0b6202cc03f0b160d9402f403f802a00ac0028709028a008401f801316821bcc2b78b4307164fec45f80b4807f008432e803f0de6588446a88db11161e54028c0050056013445b8c76807f197401080150056162c45588d511b6222c3ca804d0de622dc6379559007e138cc10404d80565f5c131403f810200ae015803f00b2003a01fc02b00b200fa021d47b23ae4c5a01fc03f008606c4015836f00a201dc22f9333009901de015803f0b1601dc3a881b10086014404e8145004a0024057940909c65564c2d8b92815f322484840518056014403bc65d00110146015803f0b16010c0d880050ea2235c46a86f3111601dc02880090552373c0718c3a80ef00ac01f858b0ea2235c42581b100861bcc3c8809d0e121d0439080c318765564271864900ce0044cd1946f31f5019e17b805c807f010c0158005007e311437984332c4100fe002803e808706c404e802b000a1d0439186dd11725f5c18c8043172e30f494683bb0de64a0c00888db06aa49aa021c02b0b161c8c3a0809d0dba0c64379850b001100fe32e8012805700ac00a802b0016003c10f8321259200fc033872309de167c021898f028e153c2ab83b7075e5d349674043843e010a033c00b01a2003a021c815105e0eba01fc00b001e4b24015836f000a032c01ac7090e8213bcb38932b0b3e0d1450983a506560ca420280310086034c01a402b807e003c060867d000a1d0403b872101b202bc2128499084e036c1d18011022e0bdc1ea805d0e121924279802b00cd02be01f842501b201dc390803f01821cf407096a727424a741f58005093202bc22394c301ba218a070c0d9000a01dc01f873d0c261264057844709ca1bd40aa80ddb256002203bc03f018201dc2ad849280ef030401f807681b3030401f849280ef124c212807701b2129206dc4cb08f9036627288ed135235a40088605256602ba03bc005093100fe060800500ee004401f843d07c6156c06c842f0b8a4f3c24d82710bd24a7c29140d9800a030401f843d0ab60c84030882125ba0d8a030c713102a222c92a403f80ee004403080c1068219f4964955500160c1c01f83a308f5018638993470ab621cc030928325ba0cea03bc07700160304068c0052592032e068814b068101de03b809d86ca0dbc046c39b03b6) (ReplayFast.packedGroup 6 0x2cbf6802680330064024801b828a010401c80988033003401b80290006014418d86fd299e3284403880b004e462c41792dd0032016c00d400783e207e40f581f7000d0016002820680a3001403e404f800a15aa026c005064901260028528808f00142934045800a0b12021c00516dd00fe0028114807b001436d4039800a12ba01bc005095100d60028c7e806300142d5402d800a3132014c0050845009e0028416804b00141fd4019800a0fe2006c00507e1000e00283d080030004054800d00260064012808b000a12bc05480a3004e4604132827f21de4434891841d03b207cc0f681f71f22000c7d98f0b02de1fa47104027800a12bc2b2818921750096002801900260034a888001095e004489380cf08d24ca4c79911a803300140068013095e001428d81d901f6051479a8d9b1f2213bca888e4d224e06dca048551002a019c0b58010802b00149764001800a00342578e8d000a059c002800d095e460400280010a3612bc0068e8d002a2d9c85d4015800a1c2419980150a36003425781451e6a05c409b87bf10763dec8c08b7f020610ecc8490fd078a117cb4b910c802b001400a4001800a003425780012026001400684af1d1a00140b34015801a12bc8094001802a001410d800d095e3dec8c0843b1d1a2dfcae780b31c9a3e446cc96570272341c29f800101f50056002800d095e005400c81bf1d19006600a8013033a0014006801303b212bc029833318363cd200ac005028e086c00684af06da0054002800d0026084410981d9095e3dec0e796511b8213f404a83331ac100560e58e8c801b0014012800d002607642578019002a009c2d380290ac2158c6ce8f330b6a3cbc016870919e22dfc0e782051e5900b6002801303b2367425783651e4d00a600280270b4e146c00a8019004a004c0ec84af1b3636da013c0050032003400984af0b2e067c278941b1aca116c22c8035014a4c9487a98f11ca100560028019001a004c2578f1b002a067c2cb84f12836359422c8035264a5a147ee4015800a00540124019801a004c00c8145000a12bc0138029068e3f72014c005095e0bac02940198032009e0e58016803300142578013003200a4013802c805303241068036804f0014013800d03a612bc29b814500a6001425781450e8a07a41b2837b212900660028027004a003400981d9095e00a41b7809906ca018c85c8fa71cfa00b408980190a3612ca016d9ff015900a600284af0ab1009e0028013095e06742ac4025800a003400984af004a009c0ff80291e963c440df8e5b1f1e021c0164027800a00940068013095e009c7a58f110072072c7c785b50b663e1c7c58b7f020667fc910852f3212341c09d98bb00620514a9480528073001401284af004e3c4479e800d1e96396c0448f8f005b03ac2d98f8b244214247c08f7908da1642013c005001a004c2578209041600b40138037a1d216cc8764027800a009c257800d1e3600142578013001a0824105802d1b26074c01b85a7019a156201bc5490a86011c0314027800a12bc009800d0412082c01680371e36072c0134037800a12bc009800d0412082c0168027039636da013c005095e01e40e84025800a004c25780270052009400284af002608240068ebd041600b40644025800a12bc0098027005200347a58025000a12bc0098027025e00340e7802983fe080c7544027800a004c2578027040a07fc7b94027800a02e4097800d002612bc0138029005a478c804403588b6113c05298c8805b00141078f9502fa169cb41964924223592014c12f001a073a013c005025e003400984af04163d2c0e78025800a3cf4087812f1e863e3c2da85b31f0e3e2c5bf8103321210ec7bc845f2a4e3e0468885350a31005600985a70a360a02006c005002607d40fd81d9095e00542d3851b001a3dcc6cd8f2c801b001400a85a7002607e40fa81ef03f6076400640198f4e1f4c6968120801b00140e2851b095e00347d78f7321da3a040478113003243a452999928033001404d4015800a004c0fd80cd095e014c009987f03de088a009c005095e004c00a8019078e0ea40128027005200ae0de802e805300142d7800b2d663f442a48244804f00143a196b100e65aca012c005002600641e383a9001612bc98c4019800a004c00a85af0e86002c2578019004a009c0398db50a72018a013c0132cda00960028013095e06a40294019800a009c0028013002a16bc27b84af0e62102c00b81c703925acc03a84591ca248447fc84391a3d005e002836c802b001400984af21de5034b278013802600142d684af21de001425785ad002e002c00a866500321914012855d004f06f41b6402587de677c3594021800a0eaa00cc0050a99005e00284af0b5a3934a4d9881013e1a040ad80a1002a19943254015800a12bc2d68e4d0022102c88d8017002a526c173812906a1005600284af002a001400584af0b0a06ec0bc855c802f001420580110b5a12bc33080170b0a03fc1b5807f2d11005e00284af2236004400ace8d08d2449a009c005095e16b4962800a801f00141d4400d800a12bc7784009845e00160028009001e003481d83a12f86004c00a83d50926011424c4015801e00341d097c3000a025c004845f0cfa08541b2909100d6148c2ad86f72251004e007800d07425f0c004858f11a5))) (q (ReplayFast.packedGroup 4 0x112c26b80030e2e001c3b188e310c2222c00984e50a4a0fac02191f6802742a430298710771003600480031c76001c6ad83b8800f00240018015000200340038099008e004c0a28019002238ec22e803f09250066332927509ae112c8fb801f0596035410282df1b263504692803b1ae90056000800d000e00242d080138132000c0238d0d21de404c00a8871007a0b2cc1d8f0b002214ac01d804a801b001c04c800b043e003c7fb4007800e0034009813f030a36f40079094802754fc94386b4800f000400481d9001a086c19990a9002200640a2800700263cb47d7810f026a00bc3dc81c90fa203a4740400783f6001a00cc589224e07ec876400d801200040068019003643bc01880251d6e151c6d19350804b086c009800b1fa259ac803401b8002006c1149287018a03e49a880310a8a1504026401b827e06146de800e80330034005969d0002086c02b837f07de04fc6de800f002643bc2568fd0801b00240008227044a0034b41801903f6401c13e9094803300240038000801b1684003c0b7000e011c78c93c100210026006800130a63dd40058009043e003c009c02b1fed0036c3f91690025000e01c80030092006c1b28019000249748b480452171000e00b80490036000c37b800d0032198401480250002156c49f812b2252) (q (ReplayFast.packedGroup 3 0xd401f802c8013000c0028007268a013a003d8530001001600b870d0002000c002861f0cb61d7c00888e32152135c4458605254e155c80481c93019001600186f3003a1d32001c0090002004c00185a1000e156c002400380060a2c005400980120034000800b000e087c00a8031003243a4806969d003619fc03d84db020a03e407f911326ba49d47898d790021006e0008229338605fc01781c9301a042a00cc0310016087c29a80192c060d947ee40198002136c697801900423fda00ccff92cd64d4200ad1230066404a006c00d0027001c07d400d800e003400085a1000b0014029400d8012146c000800d0022) (ReplayFast.packedGroup 2 0x390002000c00b80050016087c0038393001e3fdc0e4980d004643b2003c3651fba0724c068023069500160018005002e001c027858b00120e4c1a54009800200140018007009e004400685a1001100462c5948911aa222c379933325ae004430290a8801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39537 : (runProg 6 (evenMask 217) (s39537,get4 s39537 0) p39537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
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
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h28 h30 h31 h32 h47 h48 h60 h64 h78 h86 h91 h96 h106 h110 h112 h120 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39537 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R Z7471 u47 47),(R u1 Z5 1)⟩,⟨Z745,Z4402,Z745,Z745⟩,⟨Z1797,Z5364,Z1797,Z1797⟩,⟨Z2663,(R Z6562 u30 30),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z173 68),Z3762,(R (R (R Z7693 u28 28) u30 30) u110 110),(R u68 Z173 68)⟩,⟨(R u4 Z973 4),(R Z4907 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1966,Z5560,Z1966,Z1966⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z6855 u31 31) u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4064 u91 91),(R Z7822 u64 64),(R u68 Z372 68)⟩,⟨Z1180,Z5046,Z1180,Z1180⟩,⟨(R u106 Z2164 106),(R Z6026 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7028 u47 47),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4212,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1478,(R Z5192 u86 86),Z1478,Z1478⟩,⟨(R Z2344 u110 110),(R Z6314 u31 31),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u120 Z3292 120),(R Z7277 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3593,(R Z7517 u28 28),(R u65 Z26 65)⟩,⟨(R u48 (R u32 Z777 32) 48),Z4506,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u4 Z1831 4),(R Z5420 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2722 53),(R Z6626 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3799,(R Z7713 u28 28),(R u65 Z214 65)⟩,⟨Z1018,Z4935,Z1018,Z1018⟩,⟨(R Z2003 u47 47),Z5678,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u120 Z2900 120),Z6910,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4104,(R (R Z7845 u64 64) u110 110),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z5077 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,Z6094,Z2204,Z2204⟩,⟨(R u121 Z3036 121),(R (R Z7119 u28 28) u31 31),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4259,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1595,Z5223,Z1595,Z1595⟩,⟨Z2445,Z6378,Z2445,Z2445⟩,⟨Z3357,(R (R Z7344 u28 28) u31 31),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3644,(R (R Z7587 u28 28) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z869,Z4590,Z869,Z869⟩,⟨Z1871,(R Z5459 u91 91),Z1871,Z1871⟩,⟨(R u117 Z2742 117),(R Z6686 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z302,Z3860,(R (R Z7747 u30 30) u64 64),Z302⟩,⟨Z1082,(R Z4964 u91 91),Z1082,Z1082⟩,⟨Z2026,Z5794,Z2026,Z2026⟩,⟨(R u57 Z2920 57),(R Z6956 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4136 u86 86),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1319,(R Z5104 u86 86),Z1319,Z1319⟩,⟨Z2226,(R Z6168 u64 64),Z2226,Z2226⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7193 u31 31),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4312,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1692 65),Z5279,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u48 Z2480 48) u64 64),Z6442,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3418,(R Z7422 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3719,(R (R Z7659 u31 31) u64 64),(R u4 Z156 4)⟩,⟨Z926,Z4676,Z926,Z926⟩,⟨Z1931,Z5521,Z1931,Z1931⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6783 u30 30),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z334,Z3882,(R (R Z7783 u31 31) u110 110),Z334⟩,⟨Z1158,Z5001,Z1158,Z1158⟩,⟨(R Z2078 u112 112),Z5962,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2938 121),(R (R Z6992 u30 30) u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z541,(R Z4184 u86 86),Z541,Z541⟩,⟨(R Z1367 u31 31),(R Z5146 u86 86),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u106 Z2270 106),(R Z6232 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7246 u28 28),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z716,(R Z4364 u91 91),Z716,Z716⟩,⟨(R u106 Z1749 106),(R Z5322 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2609,(R (R Z6498 u28 28) u31 31),Z2609,Z2609⟩,⟨Z3491,(R Z7447 u30 30),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3564,(R Z7478 u64 64),(R u1 Z12 1)⟩,⟨Z749,Z4414,Z749,Z749⟩,⟨Z1805,Z5384,Z1805,Z1805⟩,⟨(R u60 Z2674 60),(R Z6578 u31 31),(R u60 Z2674 60),(R u60 Z2674 60)⟩⟩,⟨⟨(R u1 Z180 1),Z3776,(R (R Z7697 u28 28) u31 31),(R u1 Z180 1)⟩,⟨(R u4 Z986 4),(R Z4913 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1973,Z5572,Z1973,Z1973⟩,⟨(R u117 Z2846 117),(R Z6877 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4076,(R (R Z7829 u64 64) u110 110),(R u68 Z379 68)⟩,⟨(R u32 Z1187 32),(R (R Z5058 u86 86) u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u106 Z2177 106),Z6050,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7034 u47 47),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4232,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1495,Z5200,Z1495,Z1495⟩,⟨(R u48 Z2350 48),Z6330,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3321,(R Z7284 u47 47),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R (R Z7530 u30 30) u64 64),(R u65 Z30 65)⟩,⟨(R (R Z809 u96 96) u112 112),Z4518,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1837 4),(R Z5426 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2726 53),(R Z6642 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z228,Z3806,(R (R Z7719 u28 28) u110 110),Z228⟩,⟨(R u53 Z1032 53),Z4941,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2008,Z5686,Z2008,Z2008⟩,⟨(R u120 Z2904 120),(R Z6916 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4116,(R (R Z7851 u64 64) u110 110),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R Z5086 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2213,Z6110,Z2213,Z2213⟩,⟨(R u60 Z3066 60),(R (R Z7136 u30 30) u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u78 Z635 78),Z4270,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5229,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R Z2449 u112 112),Z6394,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3375,(R (R Z7361 u30 30) u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3674,(R Z7617 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z879,Z4604,Z879,Z879⟩,⟨(R u53 Z1891 53),(R Z5476 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2747 117),(R Z6702 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z307,Z3864,(R (R Z7755 u30 30) u110 110),Z307⟩,⟨(R Z1100 u30 30),Z4970,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2030,Z5816,Z2030,Z2030⟩,⟨(R u57 Z2926 57),(R Z6967 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z499,(R Z4148 u86 86),Z499,Z499⟩,⟨Z1328,(R Z5110 u86 86),Z1328,Z1328⟩,⟨Z2234,Z6182,Z2234,Z2234⟩,⟨Z3175,(R Z7199 u47 47),Z3175,Z3175⟩⟩,⟨⟨(R u78 Z692 78),(R Z4316 u91 91),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1706,Z5286,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6470,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3425,(R Z7431 u47 47),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3733,(R Z7675 u47 47),(R u68 Z161 68)⟩,⟨Z938,Z4690,Z938,Z938⟩,⟨Z1939,Z5527,Z1939,Z1939⟩,⟨(R u117 Z2785 117),Z6800,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3886,(R (R Z7790 u31 31) u64 64),(R u4 Z341 4)⟩,⟨Z1164,Z5007,Z1164,Z1164⟩,⟨(R u57 Z2099 57),Z5978,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2942 121),(R Z7003 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z546,(R Z4188 u86 86),Z546,Z546⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5160 u86 86),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2302,Z6266,Z2302,Z2302⟩,⟨Z3242,(R (R Z7256 u30 30) u64 64),Z3242,Z3242⟩⟩,⟨⟨Z732,Z4376,Z732,Z732⟩,⟨Z1761,Z5329,Z1761,Z1761⟩,⟨Z2620,(R (R Z6517 u28 28) u110 110),Z2620,Z2620⟩,⟨Z3501,(R (R Z7452 u30 30) u64 64),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,(R (R Z7485 u64 64) u110 110),(R u1 Z16 1)⟩,⟨Z753,Z4420,Z753,Z753⟩,⟨Z1815,Z5392,Z1815,Z1815⟩,⟨(R Z2689 u56 56),(R (R Z6598 u31 31) u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u1 Z192 1),Z3783,(R (R (R Z7701 u28 28) u31 31) u110 110),(R u1 Z192 1)⟩,⟨(R u68 Z1004 68),(R Z4920 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1977,Z5580,Z1977,Z1977⟩,⟨(R u120 Z2891 120),(R Z6890 u28 28),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u1 Z396 1),Z4088,(R Z7834 u47 47),(R u1 Z396 1)⟩,⟨(R Z1205 u56 56),(R Z5064 u86 86),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6066 u31 31),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z7052 u64 64),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R Z620 u14 14),Z4248,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1499,(R Z5210 u91 91),Z1499,Z1499⟩,⟨(R (R Z2373 u14 14) u42 42),(R Z6346 u64 64),(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨Z3331,(R (R Z7291 u47 47) u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R (R Z7563 u64 64) u110 110),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),Z4530,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),(R Z5445 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),(R Z6662 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3833,(R Z7725 u28 28),(R Z254 u14 14)⟩,⟨(R u53 Z1041 53),Z4951,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2014,Z5707,Z2014,Z2014⟩,⟨(R u120 Z2908 120),Z6934,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4124 u86 86),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1282 u91 91),(R (R Z5091 u86 86) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2217,(R Z6126 u28 28),Z2217,Z2217⟩,⟨(R u60 (R Z3076 u28 28) 60),(R Z7166 u64 64),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨Z640,Z4284,Z640,Z640⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5249,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨(R u48 Z2465 48),(R Z6407 u28 28),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3384,(R (R Z7394 u64 64) u110 110),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3683,(R (R Z7629 u64 64) u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨Z899,Z4626,Z899,Z899⟩,⟨(R u117 Z1907 117),(R Z5483 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2752 117),Z6716,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z322,Z3874,(R (R Z7760 u30 30) u47 47),Z322⟩,⟨Z1136,Z4977,Z1136,Z1136⟩,⟨(R u48 Z2041 48),Z5830,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 Z2930 121),(R Z6981 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z509,(R Z4158 u86 86),Z509,Z509⟩,⟨Z1337,(R Z5129 u86 86),Z1337,Z1337⟩,⟨Z2239,Z6202,Z2239,Z2239⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7224 u47 47),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4328 u91 91),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1734 u42 42),Z5305,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2576,Z6486,Z2576,Z2576⟩,⟨Z3441,(R Z7436 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3739,(R (R Z7682 u47 47) u110 110),(R u68 Z165 68)⟩,⟨Z944,Z4706,Z944,Z944⟩,⟨Z1945,Z5537,Z1945,Z1945⟩,⟨(R u53 Z2818 53),(R (R Z6829 u28 28) u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3966,(R (R Z7796 u31 31) u64 64),(R u4 Z351 4)⟩,⟨Z1169,Z5023,Z1169,Z1169⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5994 u31 31),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2946,(R (R Z7008 u31 31) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z557 4),(R Z4195 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5167 u86 86),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R Z2319 u47 47),Z6286,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3247,(R Z7263 u31 31),Z3247,Z3247⟩⟩,⟨⟨Z736,Z4386,Z736,Z736⟩,⟨Z1776,Z5335,Z1776,Z1776⟩,⟨Z2635,(R (R Z6522 u28 28) u47 47),Z2635,Z2635⟩,⟨Z3527,(R (R Z7457 u31 31) u110 110),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R Z7511 u64 64),(R u65 Z22 65)⟩,⟨Z757,Z4484,Z757,Z757⟩,⟨(R u4 Z1822 4),Z5407,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2704 120),Z6610,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u65 Z207 65),Z3789,(R (R Z7708 u28 28) u110 110),(R u65 Z207 65)⟩,⟨(R u68 Z1012 68),Z4925,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1998 u47 47),Z5661,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u120 Z2896 120),(R Z6900 u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u1 Z405 1),Z4098,(R Z7840 u47 47),(R u1 Z405 1)⟩,⟨Z1235,(R Z5072 u86 86),Z1235,Z1235⟩,⟨(R (R u106 Z2188 106) u110 110),Z6078,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 Z3012 57),Z7076,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4254 u91 91),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u78 Z1545 78),(R Z5216 u91 91),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2441,(R Z6358 u28 28),Z2441,Z2441⟩,⟨Z3351,(R Z7304 u47 47),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3635,(R Z7581 u28 28),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z851 65),Z4548,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1860 68),(R Z5453 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),(R Z6677 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z281,Z3841,(R (R (R Z7729 u28 28) u64 64) u110 110),Z281⟩,⟨(R u117 Z1065 117),(R Z4957 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2022,Z5730,Z2022,Z2022⟩,⟨(R u57 Z2914 57),(R Z6942 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4128 u86 86),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1312 u28 28),(R (R Z5097 u86 86) u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2222,(R Z6154 u110 110),Z2222,Z2222⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7179 u31 31),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4296,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u1 Z1663 1),Z5259,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),Z6422,(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨Z3412,(R Z7407 u110 110),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3690,(R (R Z7640 u28 28) u47 47),(R u4 Z150 4)⟩,⟨(R Z915 u86 86),Z4644,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u117 Z1914 117),(R Z5498 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2760 53),Z6734,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z329,Z3878,(R (R (R Z7767 u30 30) u47 47) u64 64),Z329⟩,⟨(R Z1154 u31 31),Z4994,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2060,Z5862,Z2060,Z2060⟩,⟨(R u121 Z2934 121),(R (R Z6988 u28 28) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z517,(R Z4168 u86 86),Z517,Z517⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5136 u86 86),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u48 Z2247 48),(R Z6218 u110 110),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3207 u110 110),(R (R Z7239 u28 28) u31 31),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z705,(R Z4340 u91 91),Z705,Z705⟩,⟨(R u106 Z1740 106),(R Z5316 u91 91),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2598,(R Z6492 u64 64),Z2598,Z2598⟩,⟨Z3460,(R (R Z7441 u28 28) u47 47),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3758,(R (R (R Z7688 u28 28) u30 30) u31 31),(R u68 Z169 68)⟩,⟨(R Z967 u91 91),Z4731,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1954,Z5553,Z1954,Z1954⟩,⟨(R u53 Z2822 53),(R Z6834 u28 28),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4056,(R Z7811 u64 64),(R u68 Z365 68)⟩,⟨Z1176,Z5034,Z1176,Z1176⟩,⟨(R u121 Z2123 121),Z6010,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),(R Z7021 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4199,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1473 u31 31),(R Z5181 u86 86),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2334,Z6298,Z2334,Z2334⟩,⟨Z3259,(R Z7271 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z740,Z4392,Z740,Z740⟩,⟨Z1788,Z5355,Z1788,Z1788⟩,⟨Z2659,(R Z6542 u30 30),Z2659,Z2659⟩,⟨Z3538,Z7462,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3548,(R Z7473 u64 64),(R u1 Z7 1)⟩,⟨Z746,Z4403,Z746,Z746⟩,⟨Z1799,Z5365,Z1799,Z1799⟩,⟨Z2665,(R (R Z6568 u30 30) u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z174 68),Z3763,(R (R (R Z7694 u28 28) u30 30) u47 47),(R u68 Z174 68)⟩,⟨(R u4 Z976 4),(R Z4909 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1969,Z5561,Z1969,Z1969⟩,⟨(R u117 Z2843 117),Z6857,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4066,(R Z7824 u47 47),(R u68 Z373 68)⟩,⟨Z1181,Z5049,Z1181,Z1181⟩,⟨(R u106 Z2166 106),Z6030,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2979 121),(R Z7030 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4220,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1481,(R Z5193 u91 91),Z1481,Z1481⟩,⟨(R Z2345 u110 110),Z6318,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7279 u110 110),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3594,(R (R Z7518 u28 28) u110 110),(R u65 Z27 65)⟩,⟨(R u48 (R u32 Z778 32) 48),Z4508,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u4 Z1833 4),(R Z5422 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2723 53),Z6630,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3801,(R (R Z7714 u28 28) u110 110),(R u65 Z218 65)⟩,⟨Z1023,(R Z4937 u91 91),Z1023,Z1023⟩,⟨Z2004,Z5679,Z2004,Z2004⟩,⟨(R u120 Z2901 120),Z6911,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4113,(R (R Z7847 u47 47) u64 64),(R u65 Z424 65)⟩,⟨(R u57 Z1253 57),(R Z5079 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2209,(R Z6098 u64 64),Z2209,Z2209⟩,⟨(R u121 Z3037 121),(R (R Z7124 u28 28) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4260,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1599,Z5224,Z1599,Z1599⟩,⟨Z2446,Z6382,Z2446,Z2446⟩,⟨Z3359,(R (R Z7349 u28 28) u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3645,(R (R Z7596 u30 30) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z871,Z4592,Z871,Z871⟩,⟨(R u53 Z1874 53),(R Z5462 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2743 117),(R (R Z6690 u47 47) u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z303,Z3861,(R (R Z7751 u30 30) u47 47),Z303⟩,⟨Z1088,(R Z4965 u91 91),Z1088,Z1088⟩,⟨Z2027,Z5805,Z2027,Z2027⟩,⟨(R u57 Z2921 57),(R Z6960 u28 28),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4142 u86 86),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1320,(R Z5106 u86 86),Z1320,Z1320⟩,⟨Z2228,Z6170,Z2228,Z2228⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7195,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4313 u91 91),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1698 65),Z5280,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6450 u28 28),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3420,(R Z7423 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3721,(R Z7666 u64 64),(R u4 Z158 4)⟩,⟨Z928,Z4686,Z928,Z928⟩,⟨Z1933,Z5523,Z1933,Z1933⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6787,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z335 4),Z3883,(R (R Z7786 u31 31) u64 64),(R u4 Z335 4)⟩,⟨Z1160,Z5003,Z1160,Z1160⟩,⟨Z2083,Z5966,Z2083,Z2083⟩,⟨(R u121 Z2939 121),(R Z6995 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4185 u86 86),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5147 u86 86),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u106 Z2272 106),Z6234,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R Z7247 u28 28) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R (R Z728 u31 31) u47 47),(R Z4366 u91 91),(R (R Z728 u31 31) u47 47),(R (R Z728 u31 31) u47 47)⟩,⟨Z1750,(R Z5325 u91 91),Z1750,Z1750⟩,⟨Z2610,(R (R Z6499 u28 28) u31 31),Z2610,Z2610⟩,⟨Z3493,(R Z7448 u30 30),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3566,(R Z7480 u47 47),(R u1 Z13 1)⟩,⟨Z750,Z4415,Z750,Z750⟩,⟨Z1808,Z5388,Z1808,Z1808⟩,⟨(R u60 Z2675 60),(R Z6582 u31 31),(R u60 Z2675 60),(R u60 Z2675 60)⟩⟩,⟨⟨(R u1 Z181 1),Z3778,(R (R Z7698 u28 28) u31 31),(R u1 Z181 1)⟩,⟨(R u4 Z989 4),(R Z4915 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1974 u110 110),Z5575,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2847 117),(R (R Z6880 u64 64) u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z387,Z4078,(R Z7830 u47 47),Z387⟩,⟨(R u32 Z1190 32),(R Z5059 u86 86),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u106 Z2178 106),Z6054,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2999,(R (R Z7035 u47 47) u64 64),Z2999,Z2999⟩⟩,⟨⟨Z599,Z4234,Z599,Z599⟩,⟨Z1496,Z5206,Z1496,Z1496⟩,⟨(R u48 Z2351 48),(R Z6334 u110 110),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3323,(R Z7286 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,(R (R Z7538 u31 31) u64 64),(R u65 Z31 65)⟩,⟨Z811,Z4520,Z811,Z811⟩,⟨(R u4 Z1838 4),(R Z5429 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),Z6646,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3809,(R (R Z7720 u28 28) u47 47),(R Z249 u14 14)⟩,⟨(R u53 Z1033 53),Z4943,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2010,Z5696,Z2010,Z2010⟩,⟨(R u120 Z2905 120),(R Z6921 u28 28),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4118,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R Z5087 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2214 u47 47),Z6114,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7141 u31 31) u110 110),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z637,Z4272,Z637,Z637⟩,⟨(R (R Z1604 u91 91) u96 96),Z5230,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R Z2450 u112 112),(R Z6398 u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3376,(R Z7365 u31 31),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3675,(R Z7620 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨Z882,Z4614,Z882,Z882⟩,⟨(R u117 Z1900 117),(R Z5479 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2748 117),(R (R Z6706 u47 47) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z316,Z3866,(R (R Z7756 u30 30) u47 47),Z316⟩,⟨Z1129,Z4971,Z1129,Z1129⟩,⟨(R u48 Z2032 48),Z5823,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2927 57),(R Z6968 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z500,(R Z4154 u86 86),Z500,Z500⟩,⟨Z1329,(R Z5113 u86 86),Z1329,Z1329⟩,⟨Z2236,Z6186,Z2236,Z2236⟩,⟨(R Z3179 u64 64),(R Z7201 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4322 u91 91),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1712,Z5290,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6474,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3427,(R Z7433 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3735,(R Z7677 u64 64),(R u68 Z162 68)⟩,⟨Z940,Z4691,Z940,Z940⟩,⟨Z1941,Z5530,Z1941,Z1941⟩,⟨(R u117 Z2787 117),(R Z6802 u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3903 u86 86),(R (R (R Z7791 u31 31) u47 47) u110 110),(R u4 Z345 4)⟩,⟨Z1165,Z5010,Z1165,Z1165⟩,⟨(R u57 Z2100 57),Z5982,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2943 121),(R (R Z7005 u31 31) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4190,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5163 u86 86),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2304,Z6270,Z2304,Z2304⟩,⟨Z3243,(R Z7259 u31 31),Z3243,Z3243⟩⟩,⟨⟨Z733,Z4378,Z733,Z733⟩,⟨Z1765,Z5331,Z1765,Z1765⟩,⟨Z2623,(R (R Z6518 u28 28) u110 110),Z2623,Z2623⟩,⟨Z3503,(R Z7454 u31 31),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R (R Z7487 u47 47) u64 64),(R u1 Z18 1)⟩,⟨Z754,Z4472,Z754,Z754⟩,⟨Z1816,Z5395,Z1816,Z1816⟩,⟨(R u120 Z2693 120),(R (R Z6600 u31 31) u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u1 Z193 1),Z3784,(R (R (R Z7702 u28 28) u31 31) u47 47),(R u1 Z193 1)⟩,⟨(R u68 Z1006 68),Z4921,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1984,Z5586,Z1984,Z1984⟩,⟨(R u120 Z2892 120),(R Z6892 u31 31),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4090,(R Z7836 u64 64),(R u1 Z398 1)⟩,⟨(R u120 Z1215 120),(R Z5065 u86 86),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R (R u106 Z2185 106) u110 110),Z6070,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z7071 u28 28),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R Z621 u14 14),Z4250,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u78 Z1532 78),(R Z5211 u91 91),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2438,(R Z6348 u64 64),Z2438,Z2438⟩,⟨Z3337,(R Z7296 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R Z7567 u28 28),Z35⟩,⟨(R u65 Z843 65),Z4532,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1854 68),(R Z5446 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),Z6666,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3835,(R (R Z7726 u28 28) u64 64),(R u78 Z263 78)⟩,⟨(R u53 Z1043 53),(R Z4952 u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2016,Z5723,Z2016,Z2016⟩,⟨(R u120 Z2909 120),(R Z6935 u28 28),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4125 u86 86),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1288,(R (R Z5093 u86 86) u91 91),Z1288,Z1288⟩,⟨Z2219,Z6138,Z2219,Z2219⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R Z7169 u64 64) u110 110),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨Z641,Z4290,Z641,Z641⟩,⟨(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z5250,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64)⟩,⟨(R u48 Z2467 48),(R Z6410 u30 30),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3385,(R (R Z7396 u47 47) u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3684,(R (R Z7633 u28 28) u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z911 u86 86),Z4628,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 Z1909 117),(R Z5486 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2753,Z6719,Z2753,Z2753⟩⟩,⟨⟨Z323,Z3875,(R (R Z7762 u30 30) u64 64),Z323⟩,⟨(R Z1150 u31 31),Z4978,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u48 Z2045 48),Z5837,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 Z2931 121),(R (R Z6982 u28 28) u30 30),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z512,(R Z4159 u86 86),Z512,Z512⟩,⟨Z1338,(R Z5130 u86 86),Z1338,Z1338⟩,⟨Z2240,Z6206,Z2240,Z2240⟩,⟨(R Z3183 u30 30),(R Z7226 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4334 u91 91),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1735,Z5312,Z1735,Z1735⟩,⟨Z2581,(R Z6489 u64 64),Z2581,Z2581⟩,⟨Z3443,(R Z7437 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3741,(R (R Z7684 u64 64) u110 110),(R u68 Z166 68)⟩,⟨Z956,Z4708,Z956,Z956⟩,⟨Z1948,Z5540,Z1948,Z1948⟩,⟨(R u53 Z2819 53),(R (R Z6830 u28 28) u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4050 u86 86),(R Z7799 u110 110),(R u4 Z352 4)⟩,⟨Z1172,Z5027,Z1172,Z1172⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5998,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u60 (R u57 Z2947 57) 60),Z7010,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4196 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5170 u86 86),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2320,(R Z6290 u64 64),Z2320,Z2320⟩,⟨Z3254,(R (R Z7264 u31 31) u64 64),Z3254,Z3254⟩⟩,⟨⟨Z737,Z4387,Z737,Z737⟩,⟨Z1777,Z5338,Z1777,Z1777⟩,⟨Z2639,(R Z6526 u28 28),Z2639,Z2639⟩,⟨Z3528,(R (R Z7458 u31 31) u47 47),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R (R Z7513 u28 28) u31 31),(R u65 Z23 65)⟩,⟨Z758,Z4490,Z758,Z758⟩,⟨(R u4 Z1825 4),Z5411,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2705 120),(R Z6614 u110 110),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u65 Z208 65),Z3791,(R (R Z7709 u28 28) u47 47),(R u65 Z208 65)⟩,⟨(R u68 Z1013 68),Z4928,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1999 u47 47),Z5662,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u120 Z2897 120),Z6902,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4099,(R (R Z7841 u47 47) u64 64),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R (R Z5073 u86 86) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z6082,Z2189,Z2189⟩,⟨(R u57 Z3013 57),(R Z7081 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4255 u91 91),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5217 u91 91),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2442,(R Z6362 u30 30),Z2442,Z2442⟩,⟨Z3352,(R Z7306 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3637,(R Z7583 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z854 65),Z4550,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1862 68),(R Z5455 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2739 117),(R Z6678 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z290,Z3854,(R (R (R Z7731 u28 28) u47 47) u64 64),Z290⟩,⟨(R u117 Z1067 117),(R Z4958 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2023,Z5741,Z2023,Z2023⟩,⟨(R u57 Z2916 57),(R Z6943 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z4130 u86 86) u91 91),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5100 u86 86) u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2223,(R Z6158 u47 47),Z2223,Z2223⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7185 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4306,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u1 Z1668 1),Z5260,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),Z6426,(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3413,(R Z7408 u47 47),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3691,(R Z7641 u28 28),(R u4 Z152 4)⟩,⟨(R Z916 u86 86),Z4646,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 Z1917 117),(R Z5501 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2761 53),(R Z6763 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z330,Z3879,(R (R Z7768 u30 30) u64 64),Z330⟩,⟨(R Z1155 u31 31),Z4996,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u120 Z2066 120),Z5868,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2935 121),(R (R Z6989 u28 28) u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z526,(R Z4170 u86 86),Z526,Z526⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5137 u86 86),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u60 (R u48 Z2248 48) 60),(R Z6222 u47 47),(R u60 (R u48 Z2248 48) 60),(R u60 (R u48 Z2248 48) 60)⟩,⟨(R Z3209 u110 110),(R Z7242 u28 28),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z706,(R Z4346 u91 91),Z706,Z706⟩,⟨(R u106 Z1743 106),(R Z5318 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2602,(R (R Z6493 u28 28) u30 30),Z2602,Z2602⟩,⟨Z3462,(R Z7442 u28 28),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3759,(R (R Z7690 u28 28) u30 30),(R u68 Z170 68)⟩,⟨(R Z968 u91 91),Z4732,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1957,Z5554,Z1957,Z1957⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z6835 u28 28) u110 110),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z366 68),Z4058,(R (R Z7814 u64 64) u110 110),(R u68 Z366 68)⟩,⟨Z1177,Z5035,Z1177,Z1177⟩,⟨(R u121 Z2125 121),(R Z6014 u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),(R Z7023 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4200,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1474,(R Z5182 u86 86),Z1474,Z1474⟩,⟨Z2336,Z6302,Z2336,Z2336⟩,⟨Z3260,Z7272,Z3260,Z3260⟩⟩,⟨⟨Z741,Z4398,Z741,Z741⟩,⟨Z1789,Z5357,Z1789,Z1789⟩,⟨Z2660,(R Z6546 u30 30),Z2660,Z2660⟩,⟨Z3539,(R Z7464 u110 110),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3550,(R Z7475 u110 110),(R u1 Z8 1)⟩,⟨Z747,Z4404,Z747,Z747⟩,⟨Z1802,Z5371,Z1802,Z1802⟩,⟨Z2666,(R Z6570 u31 31),Z2666,Z2666⟩⟩,⟨⟨Z175,Z3764,(R (R Z7695 u28 28) u30 30),Z175⟩,⟨(R u4 Z980 4),(R Z4910 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1971 u110 110),Z5564,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2844 117),(R Z6862 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4067,(R Z7826 u64 64),(R u68 Z377 68)⟩,⟨Z1182,Z5056,Z1182,Z1182⟩,⟨(R u106 Z2171 106),Z6034,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7031 u47 47) u110 110),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4224,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1484,Z5194,Z1484,Z1484⟩,⟨(R Z2346 u110 110),Z6322,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3317,(R Z7280 u47 47),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,(R (R Z7519 u28 28) u47 47),(R u65 Z28 65)⟩,⟨(R u78 Z785 78),Z4510,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u4 Z1834 4),(R Z5423 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2724 53),Z6634,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3803,(R (R Z7715 u28 28) u47 47),(R u65 Z219 65)⟩,⟨(R u53 Z1027 53),Z4938,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2005,Z5681,Z2005,Z2005⟩,⟨(R u120 Z2902 120),(R Z6913 u110 110),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4114,(R (R Z7849 u47 47) u110 110),(R u65 Z427 65)⟩,⟨(R u57 Z1254 57),(R Z5080 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2210 u47 47),(R Z6100 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3039 121),(R (R Z7125 u28 28) u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4266,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5226,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2447,(R Z6386 u110 110),Z2447,Z2447⟩,⟨Z3372,(R (R Z7350 u28 28) u47 47),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3647,(R (R Z7602 u31 31) u47 47),Z88⟩,⟨Z873,Z4598,Z873,Z873⟩,⟨(R u53 Z1879 53),(R Z5473 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2744 117),(R Z6694 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z304,Z3862,(R (R Z7753 u30 30) u64 64),Z304⟩,⟨Z1095,Z4967,Z1095,Z1095⟩,⟨Z2028,Z5806,Z2028,Z2028⟩,⟨(R u57 Z2922 57),Z6964,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4144 u86 86),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1325,(R Z5107 u86 86),Z1325,Z1325⟩,⟨Z2232,Z6174,Z2232,Z2232⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7196,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4314 u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1700 65),Z5283,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6454 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3422,Z7428,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3722,(R Z7670 u47 47),(R u68 Z159 68)⟩,⟨Z932,Z4688,Z932,Z932⟩,⟨Z1935,Z5524,Z1935,Z1935⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6789 u110 110),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z339 4),Z3884,(R (R Z7787 u31 31) u110 110),(R u4 Z339 4)⟩,⟨Z1161,Z5004,Z1161,Z1161⟩,⟨(R u57 Z2095 57),Z5970,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2940 121),(R (R Z6998 u30 30) u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4186 u86 86),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5157 u86 86),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6254 u30 30),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R Z7248 u30 30) u31 31),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R (R Z729 u31 31) u47 47),(R Z4368 u91 91),(R (R Z729 u31 31) u47 47),(R (R Z729 u31 31) u47 47)⟩,⟨(R u106 Z1752 106),(R Z5326 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2611,(R Z6506 u28 28),Z2611,Z2611⟩,⟨Z3495,(R (R Z7449 u30 30) u110 110),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3568,(R Z7482 u64 64),(R u1 Z14 1)⟩,⟨Z751,Z4416,Z751,Z751⟩,⟨Z1813,Z5389,Z1813,Z1813⟩,⟨(R u60 Z2680 60),(R (R Z6590 u31 31) u47 47),(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u1 Z182 1),Z3780,(R (R Z7699 u28 28) u31 31),(R u1 Z182 1)⟩,⟨(R u68 Z999 68),(R Z4916 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1975 u110 110),Z5576,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2848 117),(R (R Z6882 u47 47) u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4080,(R (R Z7831 u47 47) u64 64),(R u1 Z389 1)⟩,⟨(R u32 Z1193 32),(R Z5061 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u106 Z2182 106),(R Z6058 u28 28),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z7042 u28 28),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z615,Z4236,Z615,Z615⟩,⟨Z1497,Z5207,Z1497,Z1497⟩,⟨Z2356,(R Z6338 u47 47),Z2356,Z2356⟩,⟨Z3325,(R (R Z7287 u47 47) u110 110),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,Z7540,(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z4522,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),(R Z5430 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),Z6654,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3823,(R (R Z7722 u28 28) u64 64),(R Z250 u14 14)⟩,⟨(R u53 Z1036 53),Z4944,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2012,Z5697,Z2012,Z2012⟩,⟨(R u120 Z2906 120),(R Z6923 u31 31),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z436,Z4120,Z436,Z436⟩,⟨(R u121 Z1279 121),(R (R Z5088 u86 86) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2215 u47 47),Z6118,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z7144 u31 31) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨Z638,Z4280,Z638,Z638⟩,⟨(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),Z5233,(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨(R Z2451 u112 112),Z6402,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3380,(R (R Z7367 u31 31) u47 47),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3680,(R Z7624 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨Z885,Z4616,Z885,Z885⟩,⟨(R u117 Z1903 117),(R Z5480 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2750 117),(R (R Z6708 u47 47) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z317,Z3868,(R (R Z7758 u30 30) u64 64),Z317⟩,⟨Z1132,Z4973,Z1132,Z1132⟩,⟨(R u48 Z2035 48),Z5826,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z2928 57),(R Z6970 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z503,(R Z4156 u86 86),Z503,Z503⟩,⟨Z1335,(R Z5114 u86 86),Z1335,Z1335⟩,⟨Z2237,(R Z6190 u28 28),Z2237,Z2237⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7212 u47 47),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4324 u91 91),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1718,Z5301,Z1718,Z1718⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6478 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3428,(R (R Z7434 u28 28) u30 30),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3737,(R Z7679 u47 47),(R u68 Z163 68)⟩,⟨Z941,Z4692,Z941,Z941⟩,⟨Z1942,Z5531,Z1942,Z1942⟩,⟨Z2806,Z6823,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z346 4),Z3939,(R (R (R Z7793 u31 31) u64 64) u110 110),(R u4 Z346 4)⟩,⟨Z1166,Z5011,Z1166,Z1166⟩,⟨(R u57 Z2102 57),(R Z5986 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2944 121),(R (R Z7006 u31 31) u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4192,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5164 u86 86),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2316 u47 47),(R Z6278 u110 110),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3244,(R (R Z7261 u31 31) u110 110),Z3244,Z3244⟩⟩,⟨⟨Z734,Z4380,Z734,Z734⟩,⟨Z1770,Z5332,Z1770,Z1770⟩,⟨Z2633,(R (R Z6519 u28 28) u110 110),Z2633,Z2633⟩,⟨Z3505,(R Z7455 u31 31),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R Z7490 u28 28),(R u65 Z20 65)⟩,⟨Z755,Z4480,Z755,Z755⟩,⟨Z1817,Z5396,Z1817,Z1817⟩,⟨(R u120 Z2698 120),Z6602,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z202 65),Z3786,(R (R (R Z7704 u28 28) u31 31) u64 64),(R u65 Z202 65)⟩,⟨(R u68 Z1008 68),(R Z4922 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1990,Z5654,Z1990,Z1990⟩,⟨(R u120 Z2893 120),Z6895,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u1 Z401 1),Z4092,(R (R Z7837 u47 47) u110 110),(R u1 Z401 1)⟩,⟨(R u120 Z1218 120),(R Z5067 u86 86),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u106 Z2186 106),Z6074,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3010 57),(R Z7073 u31 31),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z622 u14 14),Z4252,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1533,(R Z5213 u91 91),Z1533,Z1533⟩,⟨Z2439,Z6350,Z2439,Z2439⟩,⟨Z3339,(R Z7298 u31 31),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3632,(R Z7577 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z845 65),Z4536,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1857 68),(R Z5448 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),(R Z6670 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3837,(R (R (R Z7727 u28 28) u47 47) u110 110),(R u78 Z269 78)⟩,⟨(R u117 Z1062 117),(R Z4954 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2018,Z5724,Z2018,Z2018⟩,⟨(R u120 Z2910 120),(R Z6937 u31 31),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4126 u86 86),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5094 u86 86) u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2220,Z6142,Z2220,Z2220⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R Z7171 u47 47) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨Z644,Z4292,Z644,Z644⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z5256,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨(R u48 Z2469 48),(R Z6414 u31 31),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3386,(R Z7400 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3686,(R (R Z7634 u28 28) u31 31),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z913 u86 86),Z4630,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1911 117),(R Z5487 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2758 53),Z6725,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z327,Z3876,(R (R (R Z7763 u30 30) u47 47) u110 110),Z327⟩,⟨(R Z1151 u31 31),Z4991,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2053 u56 56),Z5855,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2932 121),(R (R Z6983 u28 28) u31 31),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z514,(R Z4160 u86 86),Z514,Z514⟩,⟨Z1339,(R Z5132 u86 86),Z1339,Z1339⟩,⟨Z2241,Z6210,Z2241,Z2241⟩,⟨Z3199,(R Z7237 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4336 u91 91),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1736 u42 42),(R Z5313 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2582,(R Z6490 u64 64),Z2582,Z2582⟩,⟨Z3445,(R Z7438 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3745,(R (R Z7686 u47 47) u64 64),(R u68 Z167 68)⟩,⟨(R Z964 u91 91),Z4729,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1949,Z5541,Z1949,Z1949⟩,⟨(R u53 Z2820 53),(R Z6831 u28 28),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4051 u86 86),(R Z7804 u110 110),(R u4 Z353 4)⟩,⟨Z1174,Z5028,Z1174,Z1174⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6002,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7012 u110 110),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u4 Z564 4),Z4197,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z5171 u86 86),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R Z2321 u47 47),(R Z6292 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3256,Z7266,Z3256,Z3256⟩⟩,⟨⟨Z738,Z4388,Z738,Z738⟩,⟨Z1782,Z5339,Z1782,Z1782⟩,⟨Z2649,(R (R Z6530 u28 28) u64 64),Z2649,Z2649⟩,⟨Z3531,(R Z7459 u31 31),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R Z7515 u28 28),(R u65 Z24 65)⟩,⟨(R u48 Z765 48),Z4492,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u4 Z1827 4),Z5417,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2716 u124 124),(R Z6618 u47 47),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3792,(R (R Z7711 u28 28) u64 64),(R u65 Z212 65)⟩,⟨(R u68 Z1015 68),Z4929,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2000,Z5672,Z2000,Z2000⟩,⟨(R u120 Z2898 120),(R Z6906 u28 28),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4100,(R Z7842 u64 64),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R Z5074 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2193,(R Z6086 u110 110),Z2193,Z2193⟩,⟨(R u57 Z3014 57),(R Z7094 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4256 u91 91),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1593,(R Z5220 u91 91),Z1593,Z1593⟩,⟨Z2443,(R Z6366 u31 31),Z2443,Z2443⟩,⟨Z3353,(R Z7342 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3641,(R (R Z7585 u28 28) u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨Z859,Z4551,Z859,Z859⟩,⟨(R u68 Z1863 68),(R Z5456 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),Z6682,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z296,Z3858,(R (R Z7736 u30 30) u31 31),Z296⟩,⟨(R u117 Z1069 117),(R Z4960 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2024,Z5745,Z2024,Z2024⟩,⟨(R u57 Z2917 57),(R Z6945 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4132 u86 86) u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1315,(R (R Z5101 u86 86) u91 91),Z1315,Z1315⟩,⟨Z2224,Z6162,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7187 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4308,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u1 Z1672 1),Z5266,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),(R Z6434 u110 110),(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,⟨Z3415,(R Z7412 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3716,(R (R Z7642 u28 28) u64 64),(R u4 Z153 4)⟩,⟨Z917,Z4648,Z917,Z917⟩,⟨Z1919,(R Z5502 u91 91),Z1919,Z1919⟩,⟨(R u53 Z2762 53),Z6781,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z332,Z3880,(R (R Z7781 u31 31) u64 64),Z332⟩,⟨Z1156,Z4997,Z1156,Z1156⟩,⟨(R u120 Z2068 120),Z5954,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2936 121),(R Z6990 u28 28),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z532,(R Z4172 u86 86),Z532,Z532⟩,⟨(R Z1365 u28 28),(R Z5140 u86 86),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u60 (R u48 Z2259 48) 60),Z6226,(R u60 (R u48 Z2259 48) 60),(R u60 (R u48 Z2259 48) 60)⟩,⟨Z3211,(R (R Z7244 u28 28) u110 110),Z3211,Z3211⟩⟩,⟨⟨Z707,(R Z4352 u91 91),Z707,Z707⟩,⟨Z1744,(R Z5319 u91 91),Z1744,Z1744⟩,⟨Z2607,(R (R Z6494 u28 28) u30 30),Z2607,Z2607⟩,⟨Z3465,(R (R Z7443 u28 28) u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3760,(R (R Z7691 u28 28) u30 30),(R u68 Z171 68)⟩,⟨(R Z969 u91 91),(R Z4905 u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1962,Z5557,Z1962,Z1962⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z6838 u28 28) u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u68 Z367 68),Z4060,(R (R Z7816 u47 47) u64 64),(R u68 Z367 68)⟩,⟨Z1178,Z5042,Z1178,Z1178⟩,⟨(R u121 Z2126 121),(R Z6018 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2955 57),(R Z7024 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4206,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1475,(R Z5185 u86 86),Z1475,Z1475⟩,⟨Z2339,(R Z6306 u28 28),Z2339,Z2339⟩,⟨Z3261,(R Z7274 u110 110),Z3261,Z3261⟩⟩,⟨⟨Z743,Z4400,Z743,Z743⟩,⟨Z1790,Z5361,Z1790,Z1790⟩,⟨Z2661,(R (R Z6554 u30 30) u110 110),Z2661,Z2661⟩,⟨Z3540,Z7469,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3563,(R Z7476 u47 47),(R u1 Z9 1)⟩,⟨Z748,Z4413,Z748,Z748⟩,⟨Z1803,Z5372,Z1803,Z1803⟩,⟨(R u60 Z2668 60),(R Z6574 u31 31),(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R u1 Z176 1),Z3775,(R (R (R Z7696 u28 28) u30 30) u64 64),(R u1 Z176 1)⟩,⟨(R u4 Z982 4),(R Z4912 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1972 u110 110),Z5565,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2845 117),(R Z6873 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4068,(R (R Z7827 u47 47) u110 110),(R u68 Z378 68)⟩,⟨(R u32 Z1184 32),(R Z5057 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u106 Z2176 106),Z6042,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2981 121),(R (R Z7033 u64 64) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4230,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1487,Z5199,Z1487,Z1487⟩,⟨Z2347,Z6326,Z2347,Z2347⟩,⟨Z3319,(R Z7282 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R (R Z7521 u28 28) u64 64),(R u65 Z29 65)⟩,⟨(R u78 Z786 78),Z4512,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u4 Z1836 4),(R Z5425 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),(R Z6638 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z225,Z3805,(R (R Z7717 u28 28) u64 64),Z225⟩,⟨(R u53 Z1030 53),Z4940,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2007,Z5685,Z2007,Z2007⟩,⟨(R u120 Z2903 120),(R Z6914 u47 47),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4115,(R (R (R Z7850 u47 47) u64 64) u110 110),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),(R Z5082 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2212 u47 47),Z6102,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R Z7127 u28 28) u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u78 Z634 78),Z4268,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5227,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R Z2448 u112 112),(R Z6390 u47 47),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3373,(R (R Z7352 u28 28) u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3651,(R (R Z7604 u31 31) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z875,Z4600,Z875,Z875⟩,⟨(R u53 Z1885 53),(R Z5475 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2745 117),(R (R Z6698 u64 64) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z306,Z3863,(R Z7754 u30 30),Z306⟩,⟨(R Z1098 u30 30),Z4968,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2029,Z5809,Z2029,Z2029⟩,⟨(R u57 Z2925 57),Z6965,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z493,(R Z4146 u86 86),Z493,Z493⟩,⟨Z1326,(R Z5109 u86 86),Z1326,Z1326⟩,⟨Z2233,Z6178,Z2233,Z2233⟩,⟨Z3158,(R Z7198 u110 110),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z690 78),(R Z4315 u91 91),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1703 65),Z5284,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6458 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3424,(R Z7430 u110 110),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3724,(R Z7672 u64 64),(R u68 Z160 68)⟩,⟨Z935,Z4689,Z935,Z935⟩,⟨Z1937,Z5526,Z1937,Z1937⟩,⟨(R u117 Z2784 117),(R Z6792 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3885,(R (R Z7788 u31 31) u47 47),(R u4 Z340 4)⟩,⟨Z1163,Z5006,Z1163,Z1163⟩,⟨(R u57 Z2097 57),Z5974,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2941 121),(R (R Z7000 u30 30) u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4187 u86 86),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5159 u86 86),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2295,Z6262,Z2295,Z2295⟩,⟨(R (R Z3237 u31 31) u47 47),(R (R Z7254 u30 30) u47 47),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R (R Z730 u31 31) u47 47),Z4374,(R (R Z730 u31 31) u47 47),(R (R Z730 u31 31) u47 47)⟩,⟨(R u106 Z1755 106),Z5328,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2613,(R Z6510 u28 28),Z2613,Z2613⟩,⟨Z3500,(R (R Z7450 u30 30) u47 47),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3570,(R (R Z7483 u47 47) u110 110),(R u1 Z15 1)⟩,⟨Z752,Z4419,Z752,Z752⟩,⟨Z1814,Z5391,Z1814,Z1814⟩,⟨(R u60 Z2681 60),(R Z6594 u31 31),(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨(R u1 Z186 1),Z3782,(R (R Z7700 u28 28) u31 31),(R u1 Z186 1)⟩,⟨(R u68 Z1002 68),(R Z4919 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1976 u110 110),Z5579,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u120 Z2890 120),Z6886,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4086,(R Z7832 u64 64),(R u1 Z392 1)⟩,⟨(R u32 Z1196 32),(R Z5062 u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6062 u30 30),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z7044 u31 31),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z619,Z4246,Z619,Z619⟩,⟨Z1498,(R Z5208 u91 91),Z1498,Z1498⟩,⟨(R u48 Z2362 48),Z6342,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3327,(R (R Z7289 u64 64) u110 110),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3616,(R (R Z7561 u47 47) u110 110),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),Z4524,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1851 68),(R Z5443 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2731 53),(R Z6658 u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z251,Z3830,(R (R Z7724 u28 28) u47 47),Z251⟩,⟨(R u53 Z1038 53),Z4950,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2013,Z5700,Z2013,Z2013⟩,⟨(R u120 Z2907 120),(R Z6931 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z440,(R Z4122 u86 86),Z440,Z440⟩,⟨(R u121 Z1280 121),(R (R Z5090 u86 86) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2216,Z6122,Z2216,Z2216⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7162 u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨Z639,Z4282,Z639,Z639⟩,⟨(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),Z5234,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨(R Z2452 u112 112),(R Z6406 u28 28),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3382,(R (R Z7369 u31 31) u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3682,(R (R Z7627 u47 47) u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨Z887,Z4620,Z887,Z887⟩,⟨(R u117 Z1905 117),(R Z5482 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2751 117),(R Z6710 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z321,Z3873,(R (R Z7759 u30 30) u110 110),Z321⟩,⟨Z1135,Z4974,Z1135,Z1135⟩,⟨(R u48 Z2039 48),Z5827,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2929 57),(R Z6979 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z505,(R Z4157 u86 86),Z505,Z505⟩,⟨Z1336,(R Z5127 u86 86),Z1336,Z1336⟩,⟨Z2238,(R Z6194 u30 30),Z2238,Z2238⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7216 u28 28),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4326 u91 91),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1724,Z5302,Z1724,Z1724⟩,⟨Z2560,(R Z6482 u47 47),Z2560,Z2560⟩,⟨Z3430,(R (R Z7435 u28 28) u31 31),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3738,(R Z7681 u64 64),(R u68 Z164 68)⟩,⟨Z943,Z4704,Z943,Z943⟩,⟨Z1944,Z5533,Z1944,Z1944⟩,⟨(R u53 Z2817 53),(R Z6828 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3954,(R (R (R Z7795 u31 31) u47 47) u64 64),(R u4 Z347 4)⟩,⟨Z1167,Z5021,Z1167,Z1167⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5990 u30 30),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2945 121),(R Z7007 u31 31),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4194 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1447,(R Z5166 u86 86),Z1447,Z1447⟩,⟨(R Z2318 u47 47),(R Z6282 u47 47),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3245,(R (R Z7262 u31 31) u47 47),Z3245,Z3245⟩⟩,⟨⟨Z735,Z4385,Z735,Z735⟩,⟨Z1771,Z5334,Z1771,Z1771⟩,⟨Z2634,(R (R Z6521 u28 28) u47 47),Z2634,Z2634⟩,⟨Z3506,(R Z7456 u31 31),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R Z7501 u28 28),(R u65 Z21 65)⟩,⟨Z756,Z4482,Z756,Z756⟩,⟨Z1818,Z5406,Z1818,Z1818⟩,⟨(R u120 Z2699 120),Z6606,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z206 65),Z3787,(R Z7706 u28 28),(R u65 Z206 65)⟩,⟨(R u68 Z1010 68),Z4923,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1996,Z5655,Z1996,Z1996⟩,⟨(R u120 Z2895 120),(R Z6897 u110 110),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u1 Z402 1),Z4097,(R (R Z7839 u64 64) u110 110),(R u1 Z402 1)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5071 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6077,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 Z3011 57),Z7075,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4253 u91 91),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u78 Z1536 78),(R Z5214 u91 91),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2440,Z6354,Z2440,Z2440⟩,⟨Z3341,(R Z7303 u110 110),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3633,(R (R Z7579 u28 28) u31 31),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z849 65),Z4546,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1859 68),(R Z5452 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),(R Z6674 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z277 u86 86),Z3840,(R (R Z7728 u28 28) u110 110),(R Z277 u86 86)⟩,⟨(R u117 Z1064 117),(R Z4955 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2021,Z5726,Z2021,Z2021⟩,⟨(R u120 Z2911 120),Z6940,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4127 u86 86),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5096 u86 86) u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2221,Z6146,Z2221,Z2221⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7177 u28 28),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z651,Z4294,Z651,Z651⟩,⟨Z1659,Z5257,Z1659,Z1659⟩,⟨(R u48 Z2472 48),Z6418,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3388,Z7404,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3689,(R (R Z7639 u28 28) u110 110),(R u4 Z144 4)⟩,⟨Z914,Z4632,Z914,Z914⟩,⟨(R u117 Z1913 117),(R Z5497 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2759 53),(R Z6730 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z328,Z3877,(R (R (R Z7765 u30 30) u64 64) u110 110),Z328⟩,⟨(R Z1153 u31 31),Z4993,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u120 Z2059 120),Z5856,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2933 121),(R Z6987 u28 28),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z515,(R Z4166 u86 86),Z515,Z515⟩,⟨Z1340,(R Z5133 u86 86),Z1340,Z1340⟩,⟨Z2242,Z6214,Z2242,Z2242⟩,⟨(R Z3205 u110 110),(R (R Z7238 u28 28) u30 30),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4338 u91 91),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1738 u42 42),(R Z5315 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2585,(R Z6491 u64 64),Z2585,Z2585⟩,⟨Z3446,(R (R Z7440 u28 28) u110 110),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3756,(R Z7687 u64 64),(R u68 Z168 68)⟩,⟨Z966,Z4730,Z966,Z966⟩,⟨Z1951,Z5551,Z1951,Z1951⟩,⟨(R u53 Z2821 53),(R Z6833 u28 28),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4052 u86 86),(R Z7807 u64 64),(R u68 Z361 68)⟩,⟨Z1175,Z5030,Z1175,Z1175⟩,⟨(R u121 Z2121 121),Z6006,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u60 (R u57 Z2950 57) 60),Z7016,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u68 Z574 68),Z4198,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1472 u30 30),(R Z5178 u86 86),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2332,Z6294,Z2332,Z2332⟩,⟨Z3258,(R Z7268 u110 110),Z3258,Z3258⟩⟩,⟨⟨Z739,Z4390,Z739,Z739⟩,⟨Z1787,Z5354,Z1787,Z1787⟩,⟨Z2658,(R Z6538 u30 30),Z2658,Z2658⟩,⟨Z3534,(R (R Z7460 u31 31) u64 64),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R Z7516 u28 28),(R u65 Z25 65)⟩,⟨(R u48 (R u32 Z768 32) 48),Z4496,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u4 Z1828 4),(R Z5419 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2721 53),Z6622,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3794,(R Z7712 u28 28),(R u65 Z213 65)⟩,⟨(R u68 Z1016 68),Z4931,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2001 u47 47),Z5674,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u120 Z2899 120),(R Z6908 u31 31),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4102,(R (R Z7843 u47 47) u110 110),(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),(R Z5076 u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2198,(R Z6090 u47 47),Z2198,Z2198⟩,⟨(R u57 Z3015 57),(R Z7117 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4257,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1594,(R Z5221 u91 91),Z1594,Z1594⟩,⟨Z2444,Z6374,Z2444,Z2444⟩,⟨Z3355,(R (R Z7343 u28 28) u30 30),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3642,(R Z7586 u28 28),(R u68 (R u65 Z63 65) 68)⟩,⟨Z864,Z4552,Z864,Z864⟩,⟨(R u68 Z1864 68),(R Z5458 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),(R Z6685 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z301,Z3859,(R (R (R Z7740 u30 30) u31 31) u64 64),Z301⟩,⟨(R Z1070 u86 86),(R Z4961 u91 91),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2025,Z5790,Z2025,Z2025⟩,⟨(R u57 Z2918 57),(R Z6955 u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4134 u86 86),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1316,(R Z5103 u86 86),Z1316,Z1316⟩,⟨Z2225,(R Z6166 u64 64),Z2225,Z2225⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7191 u28 28),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4310,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1689 65),Z5277,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),(R Z6438 u47 47),(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,⟨Z3417,Z7416,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3718,(R (R Z7651 u30 30) u64 64),(R u4 Z154 4)⟩,⟨Z922,Z4674,Z922,Z922⟩,⟨Z1924,(R Z5508 u91 91),Z1924,Z1924⟩,⟨(R u53 Z2763 53),(R Z6782 u28 28),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z333,Z3881,(R Z7782 u31 31),Z333⟩,⟨Z1157,Z5000,Z1157,Z1157⟩,⟨(R u120 Z2072 120),Z5958,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2937 121),(R (R Z6991 u28 28) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4182 u86 86),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5142 u86 86),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u60 (R u48 Z2261 48) 60),(R Z6230 u64 64),(R u60 (R u48 Z2261 48) 60),(R u60 (R u48 Z2261 48) 60)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7245 u28 28) u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z710,(R Z4362 u91 91),Z710,Z710⟩,⟨(R u106 Z1746 106),(R Z5321 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2608,(R (R Z6497 u28 28) u31 31),Z2608,Z2608⟩,⟨Z3467,(R (R Z7444 u30 30) u31 31),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3761,(R (R Z7692 u28 28) u30 30),(R u68 Z172 68)⟩,⟨Z970,(R (R Z4906 u86 86) u91 91),Z970,Z970⟩,⟨Z1963,Z5558,Z1963,Z1963⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z6847 u30 30) u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4062 u91 91),(R Z7820 u47 47),(R u68 Z371 68)⟩,⟨Z1179,Z5045,Z1179,Z1179⟩,⟨(R u121 Z2128 121),Z6022,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2977 121),(R Z7026 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4210,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1476,(R Z5186 u86 86),Z1476,Z1476⟩,⟨(R Z2342 u110 110),(R Z6310 u30 30),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3263,(R Z7275 u47 47),Z3263,Z3263⟩⟩,⟨⟨Z744,Z4401,Z744,Z744⟩,⟨Z1796,Z5362,Z1796,Z1796⟩,⟨Z2662,(R (R Z6558 u30 30) u47 47),Z2662,Z2662⟩,⟨Z3545,(R Z7470 u110 110),Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39537 ok39537)
