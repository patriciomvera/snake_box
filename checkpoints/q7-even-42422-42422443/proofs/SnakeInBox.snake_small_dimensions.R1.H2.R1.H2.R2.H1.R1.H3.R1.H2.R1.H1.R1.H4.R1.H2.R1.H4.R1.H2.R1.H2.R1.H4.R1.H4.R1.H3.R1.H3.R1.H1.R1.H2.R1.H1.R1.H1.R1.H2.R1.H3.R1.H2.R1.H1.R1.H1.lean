import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s28710 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112159246352412) (lf 90117) (lf 90117)) (node (lf 15637749925) (lf 14362001462) (lf 15637749925) (lf 15637749925)) (node (lf 8781650092566125265038) (lf 1022424878559035428) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974899) (lf 747685503234785312) (lf 974899) (lf 974899))) (node (node (lf 1384601) (lf 117656670355500) (lf 1384601) (lf 1384601)) (node (lf 93091568025198314593337380) (lf 963872580610506796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881991) (lf 5903624713299868942348) (lf 122610110881991) (lf 122610110881991)) (node (lf 1139548161054703836) (lf 1044957170481561638) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1543675923) (lf 1035953267547095140) (lf 1543675923) (lf 1543675923)) (node (lf 139100906021045) (lf 1035945568885194806) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890961569) (lf 8560027918612425900046) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440943) (lf 118761215164496) (lf 3440943) (lf 3440943))) (node (node (lf 33537051025429) (lf 1008918473160097820) (lf 33537051025429) (lf 33537051025429)) (node (lf 14564270279) (lf 124809469067276) (lf 14564270279) (lf 14564270279)) (node (lf 811083) (lf 127553281785876) (lf 811083) (lf 811083)) (lf 3506533))) (node (node (node (lf 1335429) (lf 360453) (lf 1335429) (lf 1335429)) (node (lf 33538393350157) (lf 117661435084876) (lf 33538393350157) (lf 33538393350157)) (node (lf 123709085573321) (lf 15235153968) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859795) (lf 7969930276531855818784) (lf 1859795) (lf 1859795))) (node (node (lf 13624369291) (lf 837768495663366196) (lf 13624369291) (lf 13624369291)) (node (lf 9002839869819446395028) (lf 126451891093548) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 6936669403027247153164) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195139) (lf 14765391920) (lf 3195139) (lf 3195139))) (node (node (lf 83417800140907063963435012) (lf 12080021532) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12349472928) (lf 9371954898024021098554) (lf 12349472928) (lf 12349472928)) (node (lf 107598678076773038304280644) (lf 9529966606) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440955)) (node (node (lf 11208532131) (lf 1026943867054456860) (lf 11208532131) (lf 11208532131)) (node (lf 13893198019) (lf 1022420479438716948) (lf 13893198019) (lf 13893198019)) (node (lf 2056363) (lf 91269531746326) (lf 2056363) (lf 2056363)) (lf 3408241))) (node (node (node (lf 565253) (lf 13825531982) (lf 565253) (lf 565253)) (node (lf 97318524510375) (lf 14362280022) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728659) (lf 1044959920737026108) (lf 1728659) (lf 1728659)) (node (lf 2007221) (lf 990893084097576996) (lf 2007221) (lf 2007221))) (node (node (lf 9961593089371192508422) (lf 138547391594550) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11511308765289750265880) (lf 8486430111093989425198) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 23220338762) (lf 91268860657676) (lf 23220338762) (lf 23220338762)) (node (lf 3162383) (lf 122058407657532) (lf 3162383) (lf 3162383))) (node (node (lf 1253401) (lf 113254932512796) (lf 1253401) (lf 1253401)) (node (lf 15369576645) (lf 9371954909019137376334) (lf 15369576645) (lf 15369576645)) (node (lf 135805324288167) (lf 990876590349172756) (lf 135805324288167) (lf 135805324288167)) (lf 3260743)) (node (node (lf 1026919682161262724) (lf 13690830892) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 121510062301325) (lf 1022435872735952918) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484301) (lf 1044957169407819798) (lf 16980484301) (lf 16980484301)) (lf 3187075))) (node (node (node (lf 335889) (lf 16912449541) (lf 335889) (lf 335889)) (node (lf 1466419) (lf 17046683768) (lf 1466419) (lf 1466419)) (node (lf 16443285653) (lf 124809335472216) (lf 16443285653) (lf 16443285653)) (node (lf 66527500640313) (lf 990888686185218086) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3288473613) (lf 1008919575154917454) (lf 3288473613) (lf 3288473613)) (node (lf 1126003273486385306) (lf 918833288083767348) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 139653010940110) (lf 114358605185036) (lf 139653010940110) (lf 139653010940110)) (node (lf 3326231) (lf 7969930296323065118788) (lf 3326231) (lf 3326231))) (node (node (lf 12416393365) (lf 102258474139676) (lf 12416393365) (lf 12416393365)) (node (lf 8486466154191170060422) (lf 1135033558257041510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258185) (lf 7969822183543728963604) (lf 7047258185) (lf 7047258185)) (lf 3359067)) (node (node (lf 2751782949) (lf 126455514972206) (lf 2751782949) (lf 2751782949)) (node (lf 12322920480632667160590) (lf 16845586458) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114718415) (lf 8560136011600552755226) (lf 17114718415) (lf 17114718415)) (lf 8926461959)))) (node (node (node (node (lf 155655) (lf 125351036682245) (lf 155655) (lf 155655)) (node (lf 3154485291) (lf 983094) (lf 3154485291) (lf 3154485291)) (node (lf 5436465229) (lf 1044959919126413348) (lf 5436465229) (lf 5436465229)) (node (lf 13651122103079349665842) (lf 7969822190140798730272) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1138699) (lf 138547391594540) (lf 1138699) (lf 1138699)) (node (lf 101716973740197) (lf 1144016568389681196) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 7231790286609372577804) (lf 119311441649815) (lf 119311441649815)) (node (lf 9335178535360133824700) (lf 8560118009296671146032) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3422773267) (lf 125352379449351) (lf 3422773267) (lf 3422773267)) (node (lf 69823216705591) (lf 1144037459110920246) (lf 69823216705591) (lf 69823216705591)) (node (lf 1013431976714764448) (lf 8560036925811680657422) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244337) (lf 122060556402776) (lf 3244337) (lf 3244337))) (node (node (lf 33537319477261) (lf 1135019264605519900) (lf 33537319477261) (lf 33537319477261)) (node (lf 15638012101) (lf 1022420479036063758) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 990876590483390486) (lf 1958125) (lf 1958125)) (lf 3457383))) (node (node (node (lf 1335431) (lf 11678031918) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651596) (lf 13691191372) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1008921229322191048) (lf 1022425979412856888) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007157) (lf 118757993938976) (lf 2007157) (lf 2007157))) (node (node (lf 42333143965709) (lf 98964972961844) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772796951) (lf 1144052852273938476) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526963769417) (lf 84671790792716) (lf 66526963769417) (lf 66526963769417)) (node (lf 3383707) (lf 103366441533496) (lf 3383707) (lf 3383707))) (node (node (lf 12147925139) (lf 13825064988) (lf 12147925139) (lf 12147925139)) (node (lf 5570601027) (lf 9372080998813587701818) (lf 5570601027) (lf 5570601027)) (node (lf 128108474179749) (lf 114358739402766) (lf 128108474179749) (lf 128108474179749)) (lf 3309887)) (node (node (lf 12013854883) (lf 1144037459110920220) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 124809469132820) (lf 42336231399437) (lf 42336231399437)) (node (lf 893029) (lf 7674674279463350894614) (lf 893029) (lf 893029)) (lf 3506545))) (node (node (node (lf 1613957) (lf 14362402902) (lf 1613957) (lf 1613957)) (node (lf 792729753094504590) (lf 126458870415456) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14564352149) (lf 2056254) (lf 14564352149) (lf 14564352149)) (node (lf 8121147479) (lf 999902482375606308) (lf 8121147479) (lf 8121147479))) (node (node (lf 113811198697611) (lf 102263507845178) (lf 113811198697611) (lf 113811198697611)) (node (lf 101716906541208) (lf 963865985822670894) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101305037) (lf 96766418878476) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 114361826410556) (lf 3326223) (lf 3326223))) (node (node (lf 5972893719) (lf 8053424156) (lf 5972893719) (lf 5972893719)) (node (lf 56630151028807) (lf 1026938370838528086) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266394278) (lf 6936696429023057936404) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490125)) (node (node (lf 56628540137507) (lf 15301640236) (lf 56628540137507) (lf 56628540137507)) (node (lf 130305886822541) (lf 15234940950) (lf 130305886822541) (lf 130305886822541)) (node (lf 1040495) (lf 7674566195271317061658) (lf 1040495) (lf 1040495)) (lf 3416479))) (node (node (node (lf 79791760605869320014184452) (lf 17046683653) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550840499) (lf 963865983540641836) (lf 12550840499) (lf 12550840499)) (node (lf 1098997070428668052) (lf 127558584336488) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 113643491687329514818043960) (lf 7674674288259443916838) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5436219409) (lf 1008923973201428566) (lf 5436219409) (lf 5436219409)) (node (lf 33539064504365) (lf 8412724202890844700724) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332287299617) (lf 14765096972) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277089) (lf 118760409858116) (lf 3277089) (lf 3277089))) (node (node (lf 14564139161) (lf 8053506076) (lf 14564139161) (lf 14564139161)) (node (lf 4899528773) (lf 1022398488668962828) (lf 4899528773) (lf 4899528773)) (node (lf 108807751456828358694338600) (lf 103364025614356) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490139)) (node (node (lf 3288670245) (lf 12080037940) (lf 3288670245) (lf 3288670245)) (node (lf 114912858267791) (lf 1022425977802244128) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315726417) (lf 990900780007997466) (lf 7315726417) (lf 7315726417)) (lf 1105948)))) (node (node (node (node (lf 286731) (lf 126452897726492) (lf 286731) (lf 286731)) (node (lf 11745452195) (lf 113262180548666) (lf 11745452195) (lf 11745452195)) (node (lf 5436448841) (lf 1022431475763118118) (lf 5436448841) (lf 5436448841)) (node (lf 2007219) (lf 103364830920736) (lf 2007219) (lf 2007219))) (node (node (lf 9597722763) (lf 837765197128482862) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 1144027563506122796) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068487) (lf 81373255860236) (lf 135804653068487) (lf 135804653068487)) (node (lf 210015244697662) (lf 103365904662576) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 14161191059) (lf 126451891093509) (lf 14161191059) (lf 14161191059)) (node (lf 12685090993) (lf 7896125300132025040954) (lf 12685090993) (lf 12685090993)) (node (lf 827491) (lf 8560081961807954444302) (lf 827491) (lf 827491)) (node (lf 3473717) (lf 127558248792168) (lf 3473717) (lf 3473717))) (node (node (lf 10625756950164750401552) (lf 1026933971449659420) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1663051) (lf 15234875406) (lf 1663051) (lf 1663051)) (node (lf 1941675) (lf 6789122477532624715798) (lf 1941675) (lf 1941675)) (lf 3359083))) (node (node (node (lf 1335443) (lf 442373) (lf 1335443) (lf 1335443)) (node (lf 34637904994347) (lf 123159127523406) (lf 34637904994347) (lf 34637904994347)) (node (lf 1008921229322158224) (lf 12348842040) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8389566565) (lf 14899478560) (lf 8389566565) (lf 8389566565))) (node (node (lf 81000834017446539126980612) (lf 102263507337270) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307680279) (lf 1135002771930923054) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691900407449987383320) (lf 990879888347234316) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3260681) (lf 8560226100085774745656) (lf 3260681) (lf 3260681))) (node (node (lf 10256632912558071889926) (lf 15435874332) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 13624729795) (lf 8412724216084984234060) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 127552879132686) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195205)) (node (node (lf 88253503491431971867082756) (lf 126451891093532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249124496039062568972) (lf 1022401787874983958) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389501029) (lf 103364159832086) (lf 8389501029) (lf 8389501029)) (lf 3424627))) (node (node (node (lf 581639) (lf 15033491552) (lf 581639) (lf 581639)) (node (lf 1071953480082833550) (lf 126459138850916) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16443482329) (lf 124809469542470) (lf 16443482329) (lf 16443482329)) (node (lf 8523800631) (lf 8560226089090658467876) (lf 8523800631) (lf 8523800631))) (node (node (lf 927837190414786694) (lf 963882479369502796) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11584834534455804051498) (lf 9371972905825460846638) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 138553499295948) (lf 999902480764993548) (lf 138553499295948) (lf 138553499295948)) (node (lf 3277077) (lf 127555966140476) (lf 3277077) (lf 3277077))) (node (node (lf 3825475609) (lf 927837185984806940) (lf 3825475609) (lf 3825475609)) (node (lf 98531217821732469624815622) (lf 8486529217773582450784) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274597) (lf 87970862596116) (lf 7047274597) (lf 7047274597)) (lf 3244369)) (node (node (lf 127005338443943) (lf 17046683692) (lf 127005338443943) (lf 127005338443943)) (node (lf 8707800064226900869260) (lf 1022420479841370138) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 990882088310046746) (lf 7449927759) (lf 7449927759)) (lf 3539325))) (node (node (node (lf 1646727) (lf 95666437472300) (lf 1646727) (lf 1646727)) (node (lf 12550824083) (lf 963869282075574316) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587207) (lf 1859806) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072701) (lf 846767993571999782) (lf 2072701) (lf 2072701))) (node (node (lf 14026940559) (lf 117656670634070) (lf 14026940559) (lf 14026940559)) (node (lf 68723570860077) (lf 9372080995515052818484) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585320401054597152) (lf 81373390077966) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326245) (lf 127556503011396) (lf 3326245) (lf 3326245))) (node (node (lf 10403070090) (lf 963872580610506780) (lf 10403070090) (lf 10403070090)) (node (lf 5436416069) (lf 1022407284762116108) (lf 5436416069) (lf 5436416069)) (node (lf 128108541313192) (lf 990906277163565076) (lf 128108541313192) (lf 128108541313192)) (lf 3408225)) (node (node (lf 7046832169) (lf 123157382692916) (lf 7046832169) (lf 7046832169)) (node (lf 122609439694991) (lf 124809469231136) (lf 122609439694991) (lf 122609439694991)) (node (lf 1657385143260282928) (lf 118757591285786) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 95666571690012)))) (node (node (node (node (lf 548899) (lf 138547391594524) (lf 548899) (lf 548899)) (node (lf 12550758539) (lf 12483231802) (lf 12550758539) (lf 12550758539)) (node (lf 6510223377) (lf 1022425978875985968) (lf 6510223377) (lf 6510223377)) (node (lf 2023603) (lf 107762877497376) (lf 2023603) (lf 2023603))) (node (node (lf 10403045515) (lf 1035923580733145134) (lf 10403045515) (lf 10403045515)) (node (lf 103915996881045) (lf 1144031961552699436) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571270) (lf 82472767504396) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204511772910) (lf 108863462883376) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 12013756563) (lf 139646903238776) (lf 12013756563) (lf 12013756563)) (node (lf 103366442483872) (lf 9371864826031473524794) (lf 103366442483872) (lf 103366442483872)) (node (lf 1859779) (lf 8560136005003482988558) (lf 1859779) (lf 1859779)) (lf 3277113)) (node (node (lf 15100813457) (lf 1035945568885194780) (lf 15100813457) (lf 15100813457)) (node (lf 614467) (lf 1022405086275698708) (lf 614467) (lf 614467)) (node (lf 1958059) (lf 90170020102166) (lf 1958059) (lf 1958059)) (lf 3506539))) (node (node (node (lf 1089541) (lf 12483338298) (lf 1089541) (lf 1089541)) (node (lf 34637904994319) (lf 138552290541646) (lf 34637904994319) (lf 34637904994319)) (node (lf 680003) (lf 1130511271226540092) (lf 680003) (lf 680003)) (node (lf 2072821) (lf 8560081973902582349860) (lf 2072821) (lf 2072821))) (node (node (lf 112159649513604) (lf 123154228576310) (lf 112159649513604) (lf 112159649513604)) (node (lf 66524279136309) (lf 8412634127599762243630) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101272265) (lf 990882087370522636) (lf 15101272265) (lf 15101272265)) (node (lf 3244301) (lf 1044956072177893432) (lf 3244301) (lf 3244301))) (node (node (lf 83573018345606) (lf 98959536521244) (lf 83573018345606) (lf 83573018345606)) (node (lf 11953832472922519257092) (lf 9371972922318135263308) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798918) (lf 5903651739295679725588) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342661)) (node (node (lf 125906229436579) (lf 11677319212) (lf 125906229436579) (lf 125906229436579)) (node (lf 121510062301381) (lf 1130494776001740822) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389500973) (lf 114359276273686) (lf 8389500973) (lf 8389500973)) (lf 3408249))) (node (node (node (lf 1630343) (lf 15435874311) (lf 1630343) (lf 1630343)) (node (lf 11215841098488869093392) (lf 15436021862) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16443449493) (lf 124809469624400) (lf 16443449493) (lf 16443449493)) (node (lf 17114783959) (lf 14765293604) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214731791) (lf 112159112495180) (lf 2214731791) (lf 2214731791)) (node (lf 103916399648923) (lf 1008905279020384308) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202699579599) (lf 1044912086343729164) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211543) (lf 1802302) (lf 3211543) (lf 3211543))) (node (node (lf 10805780631) (lf 918833285130780700) (lf 10805780631) (lf 10805780631)) (node (lf 127008023044291) (lf 9298194966416557129828) (lf 127008023044291) (lf 127008023044291)) (node (lf 7047274569) (lf 91269397528596) (lf 7047274569) (lf 7047274569)) (lf 3211609)) (node (node (lf 1035920284480454790) (lf 112161863598126) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1695823) (lf 1022435873004388378) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 96767358402586) (lf 7449731119) (lf 7449731119)) (lf 3441023))) (node (node (node (lf 1646725) (lf 9060139052) (lf 1646725) (lf 1646725)) (node (lf 33538930286629) (lf 112155286749228) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104419557713788950) (lf 6493893502061884063756) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 208915598770236) (lf 11140579366) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 11879587985) (lf 1026943869269082208) (lf 11879587985) (lf 11879587985)) (node (lf 68723570810909) (lf 1008918473160097846) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025179345) (lf 6125039686479826386958) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375405) (lf 14765572166) (lf 3375405) (lf 3375405))) (node (node (lf 18143888236565) (lf 1135009369000722460) (lf 18143888236565) (lf 18143888236565)) (node (lf 7047094345) (lf 1130506869958737932) (lf 7047094345) (lf 7047094345)) (node (lf 892971) (lf 122060555845652) (lf 892971) (lf 892971)) (lf 3375461)) (node (node (lf 12416524455) (lf 139650057355316) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092566125297862) (lf 1022408385884373028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958547) (lf 1044957169676255258) (lf 958547) (lf 958547)) (lf 102263507337244))))) (node (node (node (node (node (lf 155653) (lf 113258757996572) (lf 155653) (lf 155653)) (node (lf 12416589993) (lf 15033172022) (lf 12416589993) (lf 12416589993)) (node (lf 8781650092016033906830) (lf 1022431475628900388) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 811091) (lf 91270202834976) (lf 811091) (lf 811091))) (node (node (lf 1646745) (lf 123154228576300) (lf 1646745) (lf 1646745)) (node (lf 93091568025198314593337364) (lf 1008908577555300396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653084887) (lf 6051198665889813790732) (lf 135804653084887) (lf 135804653084887)) (node (lf 1139548161054703804) (lf 14899527718) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1812111379) (lf 1035953267681312868) (lf 1812111379) (lf 1812111379)) (node (lf 16980091061) (lf 117655797940278) (lf 16980091061) (lf 16980091061)) (node (lf 123709890896033) (lf 90169483231246) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457327) (lf 14765654096) (lf 3457327) (lf 3457327))) (node (node (lf 33537051025421) (lf 1026932871938015260) (lf 33537051025421) (lf 33537051025421)) (node (lf 15638012103) (lf 1044959917515800588) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 5903651740395191353366) (lf 811051) (lf 811051)) (lf 3359079))) (node (node (node (lf 1597573) (lf 1089580) (lf 1597573) (lf 1597573)) (node (lf 33538124849165) (lf 123158993305676) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085573265) (lf 16845766704) (lf 123709085573265) (lf 123709085573265)) (node (lf 1859763) (lf 990906277968871456) (lf 1859763) (lf 1859763))) (node (node (lf 7453250302387237781643) (lf 918833288956182580) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857884217955877012) (lf 1144040757645852716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 7674539165976971395084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3416479) (lf 14899609648) (lf 3416479) (lf 3416479))) (node (node (lf 10182728842672787832836) (lf 442396) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103366442483872) (lf 9298185936127558189114) (lf 103366442483872) (lf 103366442483872)) (node (lf 107598678076773038304280612) (lf 107761669537806) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473723)) (node (node (lf 11476967587) (lf 1035951066443415580) (lf 11476967587) (lf 11476967587)) (node (lf 13893197963) (lf 1022425976996937748) (lf 13893197963) (lf 13893197963)) (node (lf 1663147) (lf 6789194535126662774806) (lf 1663147) (lf 1663147)) (lf 3441009))) (node (node (node (lf 1155205) (lf 14362001413) (lf 1155205) (lf 1155205)) (node (lf 97318524510351) (lf 138552827412566) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134467) (lf 15235252284) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 8560118002699601379364) (lf 2023543) (lf 2023543))) (node (node (lf 81605370723237347941498886) (lf 139646903238710) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11511308765289616048152) (lf 9371873826633658515502) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 23220338714) (lf 6789194529629104635916) (lf 23220338714) (lf 23220338714)) (node (lf 3211535) (lf 12616974396) (lf 3211535) (lf 3211535))) (node (node (lf 1677910037) (lf 117653515894812) (lf 1677910037) (lf 1677910037)) (node (lf 15369609413) (lf 9371981930616901648462) (lf 15369609413) (lf 15369609413)) (node (lf 128108608413863) (lf 8559982885914686996500) (lf 128108608413863) (lf 128108608413863)) (lf 3342663)) (node (node (lf 1026919682362613892) (lf 13825065004) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 130306155323533) (lf 124809334931478) (lf 130306155323533) (lf 130306155323533)) (node (lf 138554371768524) (lf 14899396630) (lf 138554371768524) (lf 138554371768524)) (lf 3219847))) (node (node (node (lf 598033) (lf 16912523388) (lf 598033) (lf 598033)) (node (lf 3691421747) (lf 139654889193596) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269854691524) (lf 124809469689944) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 13872496543863466164312) (lf 8560081975002093977638) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5435957261) (lf 1026933971449659397) (lf 5435957261) (lf 5435957261)) (node (lf 9224218816401005428890) (lf 927840487338524724) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1144037465621446862) (lf 118756651761676) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3178785) (lf 8560226106682844512324) (lf 3178785) (lf 3178785))) (node (node (lf 14563877013) (lf 112155286749212) (lf 14563877013) (lf 14563877013)) (node (lf 8486466157489772093574) (lf 1144040757646000230) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500738601) (lf 101165002326036) (lf 66527500738601) (lf 66527500738601)) (lf 3391835)) (node (node (lf 3288670247) (lf 11677925422) (lf 3288670247) (lf 3288670247)) (node (lf 114912858300615) (lf 1022418281220735008) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718383) (lf 103364428267546) (lf 17114718383) (lf 17114718383)) (lf 229381)))) (node (node (node (node (lf 286727) (lf 125353251864604) (lf 286727) (lf 286727)) (node (lf 3959791659) (lf 16912449590) (lf 3959791659) (lf 3959791659)) (node (lf 5436465225) (lf 15235055652) (lf 5436465225) (lf 5436465225)) (node (lf 2023669) (lf 101165807632416) (lf 2023669) (lf 2023669))) (node (node (lf 1006739467) (lf 139646903238700) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740181) (lf 112158239719468) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 7674512144379207122956) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089087) (lf 101166881374256) (lf 2089087) (lf 2089087))) (node (node (lf 10134659219) (lf 1135032459349426276) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705583) (lf 1144039658134208566) (lf 69823216705583) (lf 69823216705583)) (node (lf 1013431976714698912) (lf 91268994875406) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309873) (lf 14765719640) (lf 3309873) (lf 3309873))) (node (node (lf 33537050976269) (lf 1144026463994478620) (lf 33537050976269) (lf 33537050976269)) (node (lf 14564335817) (lf 1022425976594284558) (lf 14564335817) (lf 14564335817)) (node (lf 1941731) (lf 8559982887014198624278) (lf 1941731) (lf 1941731)) (lf 3539303))) (node (node (node (lf 1204363) (lf 11678048302) (lf 1204363) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 138552156323916) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8265082710607389065360) (lf 1022431476971077688) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8389599349) (lf 122060555943968) (lf 8389599349) (lf 8389599349))) (node (node (lf 42334217805837) (lf 98964099989511) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638441930791) (lf 7600869301964008489006) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526963769369) (lf 6493974566855176880140) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178761) (lf 936849882932035640) (lf 3178761) (lf 3178761))) (node (node (lf 12147957909) (lf 14362001436) (lf 12147957909) (lf 12147957909)) (node (lf 13356277955) (lf 8412643151291691417676) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 118756785979406) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3350935)) (node (node (lf 1351717) (lf 1035953265466703900) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 1044959918052671508) (lf 44535388872717) (lf 44535388872717)) (node (lf 1024109) (lf 990893083158052886) (lf 1024109) (lf 1024109)) (lf 3539313))) (node (node (node (lf 122887) (lf 15033171973) (lf 122887) (lf 122887)) (node (lf 1071953480082866342) (lf 15033368672) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14832787653) (lf 15235317828) (lf 14832787653) (lf 14832787653)) (node (lf 8121147447) (lf 103365099356196) (lf 8121147447) (lf 8121147447))) (node (node (lf 783705509597364358) (lf 1135009369605242938) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1531963) (lf 9298122879135705120814) (lf 1531963) (lf 1531963)) (node (lf 16980386013) (lf 7674674273965792755724) (lf 16980386013) (lf 16980386013)) (node (lf 3178773) (lf 118759872987196) (lf 3178773) (lf 3178773))) (node (node (lf 2214797333) (lf 138546786959388) (lf 2214797333) (lf 2214797333)) (node (lf 56630687948871) (lf 1035945570093285462) (lf 56630687948871) (lf 56630687948871)) (node (lf 8781695141208057757862) (lf 7674566191972782178324) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440975)) (node (node (lf 56628540203047) (lf 15435874348) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306960629901) (lf 16845553686) (lf 130306960629901) (lf 130306960629901)) (node (lf 909391) (lf 990879889286758426) (lf 909391) (lf 909391)) (lf 3441021))) (node (node (node (lf 1187975) (lf 17046741118) (lf 1187975) (lf 1187975)) (node (lf 12148170915) (lf 1144009971319816236) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269451923604) (lf 1859804) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2072827) (lf 990893084231794726) (lf 2072827) (lf 2072827))) (node (node (lf 9731956877) (lf 1026938371710943318) (lf 9731956877) (lf 9731956877)) (node (lf 33539064504349) (lf 9371954894725486215220) (lf 33539064504349) (lf 33539064504349)) (node (lf 193520556769360) (lf 14899314700) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227941) (lf 122060556238916) (lf 3227941) (lf 3227941))) (node (node (lf 1269787) (lf 138546787041308) (lf 1269787) (lf 1269787)) (node (lf 5436416071) (lf 1022399588180606988) (lf 5436416071) (lf 5436416071)) (node (lf 128108541542600) (lf 122055723302932) (lf 128108541542600) (lf 128108541542600)) (lf 3539291)) (node (node (lf 3825541157) (lf 102266661453876) (lf 3825541157) (lf 3825541157)) (node (lf 131406606508239) (lf 1022431475360464928) (lf 131406606508239) (lf 131406606508239)) (node (lf 7047094321) (lf 990906277566218266) (lf 7047094321) (lf 7047094321)) (lf 8925839388)))) (node (node (node (node (lf 548875) (lf 8926461980) (lf 548875) (lf 548875)) (node (lf 12550791339) (lf 117660227125306) (lf 12550791339) (lf 12550791339)) (node (lf 6510223437) (lf 1044959919260631078) (lf 6510223437) (lf 6510223437)) (node (lf 2056439) (lf 1044923081460006944) (lf 2056439) (lf 2056439))) (node (node (lf 10403029131) (lf 918829990421299246) (lf 10403029131) (lf 10403029131)) (node (lf 103916265447589) (lf 1035945568885194796) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 5903633720499123699724) (lf 122609976533143) (lf 122609976533143)) (node (lf 210015244632126) (lf 120958090723376) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 10403111059) (lf 126452763656294) (lf 10403111059) (lf 10403111059)) (node (lf 12685090977) (lf 8265060181606887161914) (lf 12685090977) (lf 12685090977)) (node (lf 843875) (lf 96766553096206) (lf 843875) (lf 843875)) (node (lf 3424567) (lf 1818844) (lf 3424567) (lf 3424567))) (node (node (lf 1297089471455625232) (lf 1035941170838618140) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5302231115) (lf 16845488142) (lf 5302231115) (lf 5302231115)) (node (lf 1958115) (lf 720658407912374294) (lf 1958115) (lf 1958115)) (lf 3391851))) (node (node (node (lf 1597587) (lf 1089590) (lf 1597587) (lf 1597587)) (node (lf 26941189349391) (lf 125358150811726) (lf 26941189349391) (lf 26941189349391)) (node (lf 1008921229187940496) (lf 15235219512) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389566517) (lf 127554087092256) (lf 8389566517) (lf 8389566517))) (node (node (lf 112709673787531) (lf 112159112134710) (lf 112709673787531) (lf 112709673787531)) (node (lf 34638307581975) (lf 1144009971319881774) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272279) (lf 8560009903114404757516) (lf 15101272279) (lf 15101272279)) (node (lf 3293449) (lf 114361557975096) (lf 3293449) (lf 3293449))) (node (node (lf 10256777027746147745798) (lf 983068) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 14161600707) (lf 9371954907919625748556) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 5903633724897170210836) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227973)) (node (node (lf 88255274414891845003001860) (lf 138546787581980) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121510062301387) (lf 1022405086409916438) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315693645) (lf 936831191234363414) (lf 7315693645) (lf 7315693645)) (lf 3539315))) (node (node (node (lf 1171591) (lf 15301910628) (lf 1171591) (lf 1171591)) (node (lf 1071952929991475342) (lf 15301804132) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832836757) (lf 1044959921408114758) (lf 14832836757) (lf 14832836757)) (node (lf 7986798679) (lf 114360215797796) (lf 7986798679) (lf 7986798679))) (node (node (lf 927837190347636870) (lf 1026932871938015237) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11584834534455804051482) (lf 1135002771931463726) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123710025162959) (lf 8560136003903971360780) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293461) (lf 13959299134) (lf 3293461) (lf 3293461))) (node (node (lf 5972959257) (lf 1008901980485435420) (lf 5972959257) (lf 5972959257)) (node (lf 98531217821735768226848774) (lf 9371972933313251541088) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755045) (lf 738671706910261268) (lf 66527500755045) (lf 66527500755045)) (lf 3359063)) (node (node (lf 127005338427555) (lf 98967723868206) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707854109071898132620) (lf 1130506870898262042) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927727) (lf 90170288537626) (lf 7449927727) (lf 7449927727)) (lf 3359103))) (node (node (node (lf 1187973) (lf 95666571690028) (lf 1187973) (lf 1187973)) (node (lf 837768498751226002) (lf 1135006070465789996) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 65426915254343) (lf 2056414) (lf 65426915254343) (lf 65426915254343)) (node (lf 208915598835820) (lf 103365233573926) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10805715085) (lf 117656804851798) (lf 10805715085) (lf 10805715085)) (node (lf 68723570860061) (lf 1008908577555300406) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025212121) (lf 82472901722126) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162407) (lf 114362497499206) (lf 3162407) (lf 3162407))) (node (node (lf 12483518610) (lf 1008908577555300380) (lf 12483518610) (lf 12483518610)) (node (lf 5973286981) (lf 1022408384273760268) (lf 5973286981) (lf 5973286981)) (node (lf 128108407095464) (lf 8560226080294565445652) (lf 128108407095464) (lf 128108407095464)) (lf 3473761)) (node (node (lf 7046897705) (lf 126455917625396) (lf 7046897705) (lf 7046897705)) (node (lf 131406606491847) (lf 1044959918857977888) (lf 131406606491847) (lf 131406606491847)) (node (lf 1657384043480219696) (lf 122060555894810) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 98964972404764)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138547525812252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 138550948364346) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 1022431476434206768) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056419) (lf 7674737335355692335136) (lf 2056419) (lf 2056419))) (node (node (lf 11476787339) (lf 95666438078510) (lf 11476787339) (lf 11476787339)) (node (lf 6936804533563976614036) (lf 1135030259721961516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191327264458147414166) (lf 5903651734897633214476) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204511772894) (lf 114361021104176) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 14161240211) (lf 1144052852743716988) (lf 14161240211) (lf 14161240211)) (node (lf 12617973936) (lf 7896134307331279798330) (lf 12617973936) (lf 12617973936)) (node (lf 1859747) (lf 103363622961166) (lf 1859747) (lf 1859747)) (lf 3309881)) (node (node (lf 123156108083344) (lf 117655797940252) (lf 123156108083344) (lf 123156108083344)) (node (lf 13893214411) (lf 1022407285298987028) (lf 13893214411) (lf 13893214411)) (node (lf 1859787) (lf 6936723451720333836310) (lf 1859787) (lf 1859787)) (lf 3539307))) (node (node (node (lf 106501) (lf 12483354682) (lf 106501) (lf 106501)) (node (lf 34637770711055) (lf 139651802185806) (lf 34637770711055) (lf 34637770711055)) (node (lf 679955) (lf 1022425979681292348) (lf 679955) (lf 679955)) (node (lf 16980549813) (lf 96768029491236) (lf 16980549813) (lf 16980549813))) (node (node (lf 112159850864772) (lf 125353251864630) (lf 112159850864772) (lf 112159850864772)) (node (lf 66524279136297) (lf 918829989548884014) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272217) (lf 90169349013516) (lf 15101272217) (lf 15101272217)) (node (lf 3260685) (lf 14765457464) (lf 3260685) (lf 3260685))) (node (node (lf 963853893275631750) (lf 3624239132) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 97926681079912863791333380) (lf 1035940072535146572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 6789095454835348815892) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162439)) (node (node (lf 810740302977712260) (lf 12080021548) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 130306155323589) (lf 1022413882503069718) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 118757322850326) (lf 7315497005) (lf 7315497005)) (lf 3424633))) (node (node (node (lf 204807) (lf 15436144742) (lf 204807) (lf 204807)) (node (lf 11879702697) (lf 138553901154406) (lf 11879702697) (lf 11879702697)) (node (lf 16443482309) (lf 1044959922079203408) (lf 16443482309) (lf 16443482309)) (node (lf 16577781975) (lf 14899511332) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288473615) (lf 1135019265209892940) (lf 3288473615) (lf 3288473615)) (node (lf 103916399583387) (lf 8264979113515059462196) (lf 103916399583387) (lf 103916399583387)) (node (lf 1144037465621446862) (lf 9395748876) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3227927) (lf 1818686) (lf 3227927) (lf 3227927))) (node (node (lf 12416393367) (lf 1008905279020367900) (lf 12416393367) (lf 12416393367)) (node (lf 127008023109831) (lf 9371981942711529554020) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274537) (lf 96766955749396) (lf 7047274537) (lf 7047274537)) (lf 3227993)) (node (node (lf 1035923583082487942) (lf 113261375242286) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535523106831) (lf 124809469181978) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718439) (lf 8560117997202043240474) (lf 17114718439) (lf 17114718439)) (lf 3473791))) (node (node (node (lf 1253521) (lf 102263507337260) (lf 1253521) (lf 1253521)) (node (lf 33538930286613) (lf 123151745204268) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511405016791359471638) (lf 7674485122781442850828) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1711436585663037500) (lf 114360350015526) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14027071633) (lf 1035951068523839584) (lf 14027071633) (lf 14027071633)) (node (lf 68723570745373) (lf 1026932871938015286) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025179297) (lf 6493974567954688507918) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440941) (lf 14899789894) (lf 3440941) (lf 3440941))) (node (node (lf 18143888236557) (lf 1144016568389681180) (lf 18143888236557) (lf 18143888236557)) (node (lf 7047159881) (lf 1022425976460066828) (lf 7047159881) (lf 7047159881)) (node (lf 909411) (lf 1044956069761974292) (lf 909411) (lf 909411)) (lf 3391845)) (node (node (lf 15637749927) (lf 12482723894) (lf 15637749927) (lf 15637749927)) (node (lf 8191291231262545068174) (lf 1022413883442593828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 958515) (lf 14899429402) (lf 958515) (lf 958515)) (lf 102263641554972))))) (node (node (node (node (node (lf 548869) (lf 117656804573212) (lf 548869) (lf 548869)) (node (lf 15637815465) (lf 15301640246) (lf 15637815465) (lf 15637815465)) (node (lf 1712209) (lf 1022435873675477028) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 7674638256163890004000) (lf 811059) (lf 811059))) (node (node (lf 1646761) (lf 125353251864620) (lf 1646761) (lf 1646761)) (node (lf 93091568025196665124454420) (lf 102262634922028) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881943) (lf 6493920523659648335884) (lf 122610110881943) (lf 122610110881943)) (node (lf 1139548161054572732) (lf 127554489745446) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 5570207763) (lf 125352379449349) (lf 5570207763) (lf 5570207763)) (node (lf 138551150198964) (lf 1135024762163740726) (lf 138551150198964) (lf 138551150198964)) (node (lf 123709622460577) (lf 7305658328797149446158) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522863) (lf 14899871824) (lf 3522863) (lf 3522863))) (node (node (lf 18143888187405) (lf 1035940071326973980) (lf 18143888187405) (lf 18143888187405)) (node (lf 14027399365) (lf 15234859020) (lf 14027399365) (lf 14027399365)) (node (lf 614443) (lf 6125012669280108625942) (lf 614443) (lf 614443)) (lf 3408231))) (node (node (node (lf 1138823) (lf 1105964) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 125358016593996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123709085556937) (lf 1022420481854636088) (lf 123709085556937) (lf 123709085556937)) (node (lf 1728691) (lf 8560226086891635212320) (lf 1728691) (lf 1728691))) (node (node (lf 1155085) (lf 1026919680013271092) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424645268) (lf 138546787581996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 990876589812301836) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 127555160834096) (lf 3514795) (lf 3514795))) (node (node (lf 10182836929063844724740) (lf 12482723868) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1597507) (lf 1135009369001230394) (lf 1597507) (lf 1597507)) (node (lf 130307766132933) (lf 108861181181966) (lf 130307766132933) (lf 130307766132933)) (lf 3506491)) (node (node (lf 12013838499) (lf 123153356161052) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 1022431474555158548) (lf 1679437) (lf 1679437)) (node (lf 9224444023323630321834) (lf 96767089967126) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457393))) (node (node (node (lf 1220741) (lf 14362386518) (lf 1220741) (lf 1220741)) (node (lf 97318524477583) (lf 139652339056726) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 16845865020) (lf 14430134419) (lf 14430134419)) (node (lf 8523817079) (lf 101166076067876) (lf 8523817079) (lf 8523817079))) (node (node (lf 96216999387275) (lf 918836587491065914) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416622761) (lf 8412679163596036030510) (lf 12416622761) (lf 12416622761)) (node (lf 23220273178) (lf 7674638245168773726220) (lf 23220273178) (lf 23220273178)) (node (lf 3244303) (lf 107764756545596) (lf 3244303) (lf 3244303))) (node (node (lf 2214797335) (lf 123151745122332) (lf 2214797335) (lf 2214797335)) (node (lf 8412634141899923931268) (lf 9371954913417183887446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805189808295) (lf 84672327663636) (lf 135805189808295) (lf 135805189808295)) (lf 3375437)) (node (node (lf 1368103) (lf 14362001452) (lf 1368103) (lf 1368103)) (node (lf 130306960629957) (lf 124809469149206) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 127553416003606) (lf 1957999) (lf 1957999)) (lf 3375485))) (node (node (node (lf 598041) (lf 16912449543) (lf 598041) (lf 598041)) (node (lf 3959857203) (lf 810743593928343596) (lf 3959857203) (lf 3959857203)) (node (lf 990910679371776148) (lf 1044959922616074328) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 13872496543863466164280) (lf 96768163708966) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3288604689) (lf 1026933973664432206) (lf 3288604689) (lf 3288604689)) (node (lf 1126002723126591642) (lf 963869284357554228) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139652943757518) (lf 122060555780108) (lf 139652943757518) (lf 139652943757518)) (node (lf 3211553) (lf 114362363281476) (lf 3211553) (lf 3211553))) (node (node (lf 12416458905) (lf 123151745204252) (lf 12416458905) (lf 12416458905)) (node (lf 8486466157489704943750) (lf 1144052852273938552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121032777) (lf 846758097967349780) (lf 8121032777) (lf 8121032777)) (lf 3440987)) (node (node (lf 3825541159) (lf 138550143057966) (lf 3825541159) (lf 3825541159)) (node (lf 122609573945543) (lf 1022420480244023328) (lf 122609573945543) (lf 122609573945543)) (node (lf 16040714415) (lf 1044919782925123610) (lf 16040714415) (lf 16040714415)) (lf 1089564)))) (node (node (node (node (lf 548871) (lf 125351036682247) (lf 548871) (lf 548871)) (node (lf 3959808043) (lf 17046683702) (lf 3959808043) (lf 3959808043)) (node (lf 6510223439) (lf 1130506871703568422) (lf 6510223439) (lf 6510223439)) (node (lf 2007267) (lf 990895282852429856) (lf 2007267) (lf 2007267))) (node (node (lf 1812045835) (lf 810743599364210734) (lf 1812045835) (lf 1812045835)) (node (lf 103915996995749) (lf 1135019264605519916) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609976631495) (lf 990873291277369356) (lf 122609976631495) (lf 122609976631495)) (node (lf 210015244697710) (lf 999902483180912688) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10403094675) (lf 1144039658604183652) (lf 10403094675) (lf 10403094675)) (node (lf 69823216672815) (lf 126451891093558) (lf 69823216672815) (lf 69823216672815)) (node (lf 1013431976446263456) (lf 7674638246268285353998) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375413) (lf 14899937368) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 963883575726948380) (lf 1318945) (lf 1318945)) (node (lf 15638077641) (lf 1022431474152505358) (lf 15638077641) (lf 15638077641)) (node (lf 2056429) (lf 84672461881366) (lf 2056429) (lf 2056429)) (lf 3260777))) (node (node (node (lf 1335435) (lf 12080685108) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 139651667968076) (lf 1433647) (lf 1433647)) (node (lf 941365585509941392) (lf 1022435875017654328) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121131109) (lf 1044956070567280672) (lf 8121131109) (lf 8121131109))) (node (node (lf 80999653353768227677749252) (lf 1135006071070359604) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638441930775) (lf 8264952088618760306734) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691792317210438467608) (lf 6936696424625011425292) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3211529) (lf 12348538936) (lf 3211529) (lf 3211529))) (node (node (lf 810731505810817156) (lf 15033171996) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 13624713411) (lf 927853681478058060) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229092) (lf 14765113358) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3547567)) (node (node (lf 55528357437477) (lf 125352379449372) (lf 55528357437477) (lf 55528357437477)) (node (lf 12249124497688531386436) (lf 15234924564) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 893005) (lf 101165136543766) (lf 893005) (lf 893005)) (lf 3359091))) (node (node (node (lf 188423) (lf 15033475168) (lf 188423) (lf 188423)) (node (lf 8781442908838841073806) (lf 138553498501216) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832787605) (lf 1022431477910601798) (lf 14832787605) (lf 14832787605)) (node (lf 8523800679) (lf 122056797044772) (lf 8523800679) (lf 8523800679))) (node (node (lf 927820697673220230) (lf 1144016568860000314) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 34638710399019) (lf 8412724199592309817390) (lf 34638710399019) (lf 34638710399019)) (node (lf 139103322218701) (lf 101164465455116) (lf 139103322218701) (lf 139103322218701)) (node (lf 3195157) (lf 14765490236) (lf 3195157) (lf 3195157))) (node (node (lf 3825410069) (lf 139646432804892) (lf 3825410069) (lf 3825410069)) (node (lf 98530627489893313900199942) (lf 9298194958719975735382) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 7969714097152671875092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457359)) (node (node (lf 88858040197222780681601030) (lf 983084) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854109071898132676) (lf 1022405086678351898) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909359) (lf 8560009910810986151962) (lf 909359) (lf 909359)) (lf 3473789))) (node (node (node (lf 1253511) (lf 17046683655) (lf 1253511) (lf 1253511)) (node (lf 12148170899) (lf 98959670804524) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269854576788) (lf 2056412) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2089211) (lf 8560118003799113007142) (lf 2089211) (lf 2089211))) (node (node (lf 10805715087) (lf 1026938371845161046) (lf 10805715087) (lf 10805715087)) (node (lf 68723570860085) (lf 1035926878395613236) (lf 68723570860085) (lf 68723570860085)) (node (lf 193520556769312) (lf 127552744914956) (lf 193520556769312) (lf 193520556769312)) (node (lf 3260709) (lf 14765555780) (lf 3260709) (lf 3260709))) (node (node (lf 3959660571) (lf 139646432886812) (lf 3959660571) (lf 3959660571)) (node (lf 5973286983) (lf 1022401787203895308) (lf 5973286983) (lf 5973286983)) (node (lf 128108541542568) (lf 1044916484390240276) (lf 128108541542568) (lf 128108541542568)) (lf 3318163)) (node (node (lf 7046766629) (lf 112162266251316) (lf 7046766629) (lf 7046766629)) (node (lf 122609573945487) (lf 1022435873407041568) (lf 122609573945487) (lf 122609573945487)) (node (lf 1657385143260479568) (lf 114359544709146) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 9060057116)))) (node (node (node (node (lf 286739) (lf 8053293063) (lf 286739) (lf 286739)) (node (lf 11745452171) (lf 123157785346106) (lf 11745452171) (lf 11745452171)) (node (lf 5436448785) (lf 15235072038) (lf 5436448785) (lf 5436448785)) (node (lf 2023651) (lf 10737926176) (lf 2023651) (lf 2023651))) (node (node (lf 11476770955) (lf 963865986695086126) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447573) (lf 117655797940268) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068439) (lf 6124994649384040972300) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204310388959) (lf 11811668016) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12013723795) (lf 126451891093511) (lf 12013723795) (lf 12013723795)) (node (lf 12685025441) (lf 8412634134196832010298) (lf 12685025441) (lf 12685025441)) (node (lf 1876195) (lf 8560117990604973473806) (lf 1876195) (lf 1876195)) (node (lf 3522871) (lf 15571058792) (lf 3522871) (lf 3522871))) (node (node (lf 10625756950164750401552) (lf 113257751363612) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 630859) (lf 1022399588717477908) (lf 630859) (lf 630859)) (node (lf 2056431) (lf 8560009908611962896406) (lf 2056431) (lf 2056431)) (lf 3441003))) (node (node (node (lf 1597603) (lf 442375) (lf 1597603) (lf 1597603)) (node (lf 34637904994343) (lf 126457662455886) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728595) (lf 16845832248) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 8560036937906308562980) (lf 7852564533) (lf 7852564533))) (node (node (lf 79174300680324) (lf 113258623778870) (lf 79174300680324) (lf 79174300680324)) (node (lf 93696104730989123407855654) (lf 8264979110216524578862) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384969) (lf 87970325725196) (lf 14564384969) (lf 14564384969)) (node (lf 3326217) (lf 118759604551736) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546404981246148614) (lf 16912449564) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8338874188302428700867) (lf 8486529206778466173004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 6789077440436839301140) (lf 1892455) (lf 1892455)) (lf 3260741)) (node (node (lf 88255274414894044026257412) (lf 139646433427484) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912724082829) (lf 1022407285433204758) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693613) (lf 10066837526) (lf 7315693613) (lf 7315693613)) (lf 3252619))) (node (node (node (lf 1237127) (lf 15301927012) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 138553766936676) (lf 1450033) (lf 1450033)) (node (lf 16443449541) (lf 15235334214) (lf 16443449541) (lf 16443449541)) (node (lf 7986798647) (lf 122060555976740) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 1026932874152804428) (lf 1187857) (lf 1187857)) (node (lf 11584825526706189451290) (lf 9372080992216517935150) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 140202833862871) (lf 103363488743436) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326229) (lf 14496235582) (lf 3326229) (lf 3326229))) (node (node (lf 5973155865) (lf 98959670804508) (lf 5973155865) (lf 5973155865)) (node (lf 127008023060679) (lf 9371981940512506298464) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498665) (lf 8560027921910960783380) (lf 57731273498665) (lf 57731273498665)) (lf 3424599)) (node (node (lf 783718705347707014) (lf 11677384750) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8707854107422429315212) (lf 1022425977399590938) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735119) (lf 747682204699901978) (lf 8523735119) (lf 8523735119)) (lf 3383707))) (node (node (node (lf 1253509) (lf 98964972404780) (lf 1253509) (lf 1253509)) (node (lf 1482805) (lf 1144013269854748716) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 15571116136) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436585663037500) (lf 936839987327385638) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 11879456909) (lf 1135024762768031830) (lf 11879456909) (lf 11879456909)) (node (lf 33538661785629) (lf 1135009369000722486) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025212113) (lf 6125012664882062114830) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227943) (lf 118760544075846) (lf 3227943) (lf 3227943))) (node (node (lf 12483518602) (lf 1026922976333217820) (lf 12483518602) (lf 12483518602)) (node (lf 7047028805) (lf 1022418279878557708) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 114359142055956) (lf 909421) (lf 909421)) (lf 3490145)) (node (node (lf 11342766245) (lf 12080578612) (lf 11342766245) (lf 11342766245)) (node (lf 122609439662223) (lf 15235022880) (lf 122609439662223) (lf 122609439662223)) (node (lf 974965) (lf 1044956070164627482) (lf 974965) (lf 974965)) (lf 98965106622492)))) (node (node (node (node (lf 1138821) (lf 139646903238684) (lf 1138821) (lf 1138821)) (node (lf 33538393350181) (lf 139650460008506) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709085573325) (lf 1022435874480783408) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056403) (lf 7969885240535582031904) (lf 2056403) (lf 2056403))) (node (node (lf 13624270987) (lf 1135002772535476270) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759972) (lf 1144037459110920236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 6051225687487578062860) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204511707358) (lf 118759067680816) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 7748434236364146507923) (lf 360476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12617973920) (lf 963872582892437562) (lf 12617973920) (lf 12617973920)) (node (lf 1876069) (lf 120955809021966) (lf 1876069) (lf 1876069)) (lf 3359035)) (node (node (lf 2617548835) (lf 1135024762163740700) (lf 2617548835) (lf 2617548835)) (node (lf 13758980291) (lf 1022413882368851988) (lf 13758980291) (lf 13758980291)) (node (lf 1859755) (lf 7674593214670058078230) (lf 1859755) (lf 1859755)) (lf 3285391))) (node (node (node (lf 172037) (lf 13691314252) (lf 172037) (lf 172037)) (node (lf 91277957943850287122169894) (lf 123159664394326) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761491) (lf 1022431477239513148) (lf 1761491) (lf 1761491)) (node (lf 2007269) (lf 828752495550857252) (lf 2007269) (lf 2007269))) (node (node (lf 1171471) (lf 126452763508790) (lf 1171471) (lf 1171471)) (node (lf 66524279136281) (lf 9371864819434403758126) (lf 66524279136281) (lf 66524279136281)) (node (lf 1008925627905540248) (lf 747674508118507532) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3293453) (lf 14899675192) (lf 3293453) (lf 3293453))) (node (node (lf 117657945956486) (lf 102258474057756) (lf 117657945956486) (lf 117657945956486)) (node (lf 11953940559313576148996) (lf 1144026463994839116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563297027211302) (lf 6936669407425293664276) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211591)) (node (node (lf 1026913085091496068) (lf 442412) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114912724033677) (lf 1022418280549646358) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484325) (lf 122060555862038) (lf 16980484325) (lf 16980484325)) (lf 3449251))) (node (node (node (lf 335879) (lf 1089656) (lf 335879) (lf 335879)) (node (lf 11879702673) (lf 139653412798566) (lf 11879702673) (lf 11879702673)) (node (lf 14832672917) (lf 13959454800) (lf 14832672917) (lf 14832672917)) (node (lf 66528306077785) (lf 127554355527716) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5435957263) (lf 1144026464464650316) (lf 5435957263) (lf 5435957263)) (node (lf 1126003273486450858) (lf 9297996781644673400884) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123160269340878) (lf 108861046964236) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277079) (lf 15570108478) (lf 3277079) (lf 3277079))) (node (node (lf 14563877015) (lf 1026919677798285340) (lf 14563877015) (lf 14563877015)) (node (lf 7896134315035445444742) (lf 1135032458745413732) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500754985) (lf 828743699457835028) (lf 66527500754985) (lf 66527500754985)) (lf 3277145)) (node (node (lf 1035923583015338118) (lf 117659421818926) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12322920481182758551622) (lf 1044959918455324698) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040911055) (lf 101165404979226) (lf 16040911055) (lf 16040911055)) (lf 3506559))) (node (node (node (lf 1384593) (lf 112159112134700) (lf 1384593) (lf 1384593)) (node (lf 31339638464533) (lf 138546787041324) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419007622332438) (lf 78074720927756) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104664395965) (lf 122060555993126) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14027202705) (lf 1135030260326170720) (lf 14027202705) (lf 14027202705)) (node (lf 12685107381) (lf 112158239719478) (lf 12685107381) (lf 12685107381)) (node (lf 123710025113761) (lf 7674566188674247294990) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457325) (lf 127556637229126) (lf 3457325) (lf 3457325))) (node (node (lf 33537319477275) (lf 927853678659469340) (lf 33537319477275) (lf 33537319477275)) (node (lf 13490512069) (lf 1022431474018287628) (lf 13490512069) (lf 13490512069)) (node (lf 909387) (lf 14765162516) (lf 909387) (lf 909387)) (lf 3424613)) (node (node (lf 11879653541) (lf 13690830902) (lf 11879653541) (lf 11879653541)) (node (lf 8781587041621250719886) (lf 1022418281489170468) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974947) (lf 127553684439066) (lf 974947) (lf 974947)) (lf 112159112134684))))) (node (node (node (node (node (lf 90119) (lf 123151744991239) (lf 90119) (lf 90119)) (node (lf 15637881001) (lf 15435874358) (lf 15637881001) (lf 15637881001)) (node (lf 53331750412365) (lf 124809469263908) (lf 53331750412365) (lf 53331750412365)) (node (lf 679987) (lf 96767761055776) (lf 679987) (lf 679987))) (node (node (lf 7379454317793767374980) (lf 8926461996) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103916265447603) (lf 1135009369000722476) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804250415303) (lf 6936642381429482881036) (lf 135804250415303) (lf 135804250415303)) (node (lf 1139548160517701820) (lf 6936804530807277813808) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1812127763) (lf 125353252028516) (lf 1812127763) (lf 1812127763)) (node (lf 34638576148527) (lf 1026943867054456886) (lf 34638576148527) (lf 34638576148527)) (node (lf 1013431976714764496) (lf 990883187016384526) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211569) (lf 127557308317776) (lf 3211569) (lf 3211569))) (node (node (lf 33537319477269) (lf 112158239719452) (lf 33537319477269) (lf 33537319477269)) (node (lf 14564270277) (lf 1022398488803180558) (lf 14564270277) (lf 14564270277)) (node (lf 13355938164704931299370) (lf 693636810148102166) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3424615))) (node (node (node (lf 1204359) (lf 11677319173) (lf 1204359) (lf 1204359)) (node (lf 90673421184014633310388236) (lf 126457528238156) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 123709085556881) (lf 1130506872911527992) (lf 123709085556881) (lf 123709085556881)) (node (lf 9224480056518695862450) (lf 114359947362336) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 24740957921293) (lf 1026919677798285319) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339772796967) (lf 139646433427500) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769431) (lf 8559982881516640485388) (lf 66526963769431) (lf 66526963769431)) (node (lf 3547567) (lf 846777889176649784) (lf 3547567) (lf 3547567))) (node (node (lf 10182836931263069331460) (lf 13690830876) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 4765294659) (lf 1144016568390189114) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132901) (lf 999913476015652878) (lf 130307766132901) (lf 130307766132901)) (lf 3522875)) (node (node (lf 11476983971) (lf 1135030259721961500) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 1022435872601735188) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 6936804516513626652694) (lf 1941613) (lf 1941613)) (lf 3482023))) (node (node (node (lf 1351813) (lf 14362001415) (lf 1351813) (lf 1351813)) (node (lf 131403519221903) (lf 125359358771296) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564352197) (lf 1859646) (lf 14564352197) (lf 14564352197)) (node (lf 8121147495) (lf 846766894060372004) (lf 8121147495) (lf 8121147495))) (node (node (lf 113811198713999) (lf 1026922978548154426) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622745) (lf 8486466139891008454702) (lf 12416622745) (lf 12416622745)) (node (lf 190221015138330) (lf 8560081960708442816524) (lf 190221015138330) (lf 190221015138330)) (node (lf 3260687) (lf 108864268189756) (lf 3260687) (lf 3260687))) (node (node (lf 3825410071) (lf 125351036813340) (lf 3825410071) (lf 3825410071)) (node (lf 1630279) (lf 8486529212276024311894) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 6789122476433113088020) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457357)) (node (node (lf 56628540153895) (lf 15033172012) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793800333) (lf 1044959918186889238) (lf 121509793800333) (lf 121509793800333)) (node (lf 909415) (lf 6936696432321592819738) (lf 909415) (lf 909415)) (lf 3391869))) (node (node (node (lf 598057) (lf 16912539772) (lf 598057) (lf 598057)) (node (lf 3959873587) (lf 927837185984806956) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269854691476) (lf 15235481688) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 13872496543863466033208) (lf 6936804525309719674918) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5436088337) (lf 113258624122958) (lf 5436088337) (lf 5436088337)) (node (lf 1548349) (lf 9298122882434240004148) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1044956069225103372) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 8560262135479863541828) (lf 3244321) (lf 3244321))) (node (node (lf 14563942553) (lf 125351036895260) (lf 14563942553) (lf 14563942553)) (node (lf 1646665) (lf 1022395190134030348) (lf 1646665) (lf 1646665)) (node (lf 8121032745) (lf 8560136008302017871892) (lf 8121032745) (lf 8121032745)) (lf 3473755)) (node (node (lf 7046766631) (lf 139649654702126) (lf 7046766631) (lf 7046766631)) (node (lf 131405666967751) (lf 1130506871300915232) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449747505) (lf 10335272986) (lf 7449747505) (lf 7449747505)) (lf 229383)))) (node (node (node (node (lf 155659) (lf 125353386082332) (lf 155659) (lf 155659)) (node (lf 3959775243) (lf 112162668904506) (lf 3959775243) (lf 3959775243)) (node (lf 5436465169) (lf 1022425978204897318) (lf 5436465169) (lf 5436465169)) (node (lf 2007251) (lf 8560136014899087638560) (lf 2007251) (lf 2007251))) (node (node (lf 1812062219) (lf 95666437537838) (lf 1812062219) (lf 1812062219)) (node (lf 103915996995733) (lf 1144026463994478636) (lf 103915996995733) (lf 103915996995733)) (node (lf 118211661586583) (lf 8559955859918876213260) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563640382) (lf 8560136023695180660784) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013707411) (lf 1144039658738401380) (lf 12013707411) (lf 12013707411)) (node (lf 1432179320012849198) (lf 139646433427510) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1013430876934635680) (lf 990888684574605326) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3424565) (lf 127557845188696) (lf 3424565) (lf 3424565))) (node (node (lf 1297054836503805968) (lf 1008919572671741980) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 15638143177) (lf 1022435872199081998) (lf 15638143177) (lf 15638143177)) (node (lf 1941707) (lf 6125039690877872898070) (lf 1941707) (lf 1941707)) (lf 3342697))) (node (node (node (lf 1597579) (lf 12080701492) (lf 1597579) (lf 1597579)) (node (lf 26941189349415) (lf 117661569302606) (lf 26941189349415) (lf 26941189349415)) (node (lf 1008921229322190992) (lf 1044959920468590648) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121131061) (lf 14765260832) (lf 8121131061) (lf 8121131061))) (node (node (lf 81000833945388945089052676) (lf 1144013270325116980) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339772698647) (lf 1008901980485500974) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691900403601495359512) (lf 7674566187574735667212) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3227913) (lf 7674728341350577111096) (lf 3227913) (lf 3227913))) (node (node (lf 47832447000599) (lf 15301640220) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161584323) (lf 963882478497087564) (lf 14161584323) (lf 14161584323)) (node (lf 8707908163813707907236) (lf 14899331086) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3178821)) (node (node (lf 55528894341157) (lf 1144039658134208540) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124497688531386380) (lf 16845537300) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 892973) (lf 846759197478977558) (lf 892973) (lf 892973)) (lf 3391859))) (node (node (node (lf 319495) (lf 15033171975) (lf 319495) (lf 319495)) (node (lf 1071953480082866318) (lf 139653010145376) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14832836805) (lf 1022435875957178438) (lf 14832836805) (lf 14832836805)) (node (lf 8523800663) (lf 11006361636) (lf 8523800663) (lf 8523800663))) (node (node (lf 7600842263877932630150) (lf 927853682350473292) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34638710399003) (lf 9371954891426951331886) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980353229) (lf 990895281510252556) (lf 16980353229) (lf 16980353229)) (node (lf 3227925) (lf 14899707964) (lf 3227925) (lf 3227925))) (node (node (lf 5972893717) (lf 918829986595848220) (lf 5972893717) (lf 5972893717)) (node (lf 98531217785703672605851654) (lf 1135024762164019286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 8560009907512451268628) (lf 1908841) (lf 1908841)) (lf 3178833)) (node (node (lf 88859811084653856798556166) (lf 16912449580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8117504253868195217548) (lf 1022418280818081818) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735143) (lf 87971265249306) (lf 8523735143) (lf 8523735143)) (lf 3506557))) (node (node (node (lf 1384583) (lf 17046757502) (lf 1384583) (lf 1384583)) (node (lf 12550824099) (lf 837768490630152236) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 127558584352872) (lf 1761367) (lf 1761367)) (node (lf 2056379) (lf 101166210285606) (lf 2056379) (lf 2056379))) (node (node (lf 11879456911) (lf 1035945571099918422) (lf 11879456911) (lf 11879456911)) (node (lf 33539064438813) (lf 1144013269855305780) (lf 33539064438813) (lf 33539064438813)) (node (lf 193520556703776) (lf 8559955861018387841038) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309861) (lf 14899773508) (lf 3309861) (lf 3309861))) (node (node (lf 102264984453258) (lf 918836583665713180) (lf 102264984453258) (lf 102264984453258)) (node (lf 7047028807) (lf 1022405085738827788) (lf 7047028807) (lf 7047028807)) (node (lf 1049465172316979368) (lf 9932619796) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375457)) (node (node (lf 3825606697) (lf 113261777895476) (lf 3825606697) (lf 3825606697)) (node (lf 122609439695047) (lf 124809335013408) (lf 122609439695047) (lf 122609439695047)) (node (lf 1657385143260479536) (lf 990910675612794906) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 95666437472284)))) (node (node (node (node (lf 548883) (lf 9060679708) (lf 548883) (lf 548883)) (node (lf 12550758563) (lf 126456320278586) (lf 12550758563) (lf 12550758563)) (node (lf 6510223433) (lf 124806381420592) (lf 6510223433) (lf 6510223433)) (node (lf 2023635) (lf 990899680899006496) (lf 2023635) (lf 2023635))) (node (node (lf 13624254603) (lf 1026916381478387758) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 1135024762163740716) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 675616914080448524) (lf 135804116066455) (lf 135804116066455)) (node (lf 1148555360443678942) (lf 107763951239216) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14161207443) (lf 138547391594616) (lf 14161207443) (lf 14161207443)) (node (lf 12416589985) (lf 918836586618650682) (lf 12416589985) (lf 12416589985)) (node (lf 1892579) (lf 101164599672846) (lf 1892579) (lf 1892579)) (node (lf 3211577) (lf 15571075176) (lf 3211577) (lf 3211577))) (node (node (lf 15100813465) (lf 1135020364117164060) (lf 15100813465) (lf 15100813465)) (node (lf 647243) (lf 1022401787740766228) (lf 647243) (lf 647243)) (node (lf 1958091) (lf 87970996813846) (lf 1958091) (lf 1958091)) (lf 3457387))) (node (node (node (lf 7158066364012550996100) (lf 1105974) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 13825409102) (lf 26941189316623) (lf 26941189316623)) (node (lf 712787) (lf 1022424880169648188) (lf 712787) (lf 712787)) (node (lf 16980549861) (lf 6789194542823244169252) (lf 16980549861) (lf 16980549861))) (node (node (lf 918813498284261508) (lf 117656670355510) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1515577) (lf 9297996778346138517550) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 6936714439023520940044) (lf 14564384921) (lf 14564384921)) (node (lf 3195149) (lf 122060556140600) (lf 3195149) (lf 3195149))) (node (node (lf 10256777044238889312262) (lf 17046683676) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1613893) (lf 1026932873280389196) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 82473304375316) (lf 57731273252903) (lf 57731273252903)) (lf 3293509)) (node (node (lf 88255274414894044227608580) (lf 1144052852273938460) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 121509793849485) (lf 1022408384944848918) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389501005) (lf 108861718052886) (lf 8389501005) (lf 8389501005)) (lf 3375481))) (node (node (node (lf 1368199) (lf 15436128358) (lf 1368199) (lf 1368199)) (node (lf 3288719405) (lf 139653278580836) (lf 3288719405) (lf 3288719405)) (node (lf 14564237461) (lf 1022435876628267088) (lf 14564237461) (lf 14564237461)) (node (lf 17114783975) (lf 1044956070835716132) (lf 17114783975) (lf 17114783975))) (node (node (lf 1140973581) (lf 1035940073407561804) (lf 1140973581) (lf 1140973581)) (node (lf 11584834533905444192282) (lf 837768490630168628) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 140202833862863) (lf 122055186432012) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162391) (lf 14899970110) (lf 3162391) (lf 3162391))) (node (node (lf 10268893333) (lf 837768490630152220) (lf 10268893333) (lf 10268893333)) (node (lf 118211393151171) (lf 1035953266674679908) (lf 118211393151171) (lf 118211393151171)) (node (lf 8121032807) (lf 90169885884436) (lf 8121032807) (lf 8121032807)) (lf 3178841)) (node (node (lf 8486285992611741450374) (lf 102266258800686) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854109071898083468) (lf 1022431474957811738) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 91269800181786) (lf 8523735087) (lf 8523735087)) (lf 3408255))) (node (node (node (lf 1384581) (lf 8925921324) (lf 1384581) (lf 1384581)) (node (lf 31339638579237) (lf 102258474139692) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104419557713788998) (lf 5903597691702104670220) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 208915598835772) (lf 120957419634726) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 14026940557) (lf 1026943867054456837) (lf 14026940557) (lf 14026940557)) (node (lf 68723570810925) (lf 963882476215304246) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025212065) (lf 693632412101591054) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260711) (lf 122060556255302) (lf 3260711) (lf 3260711))) (node (node (lf 102264984453258) (lf 102262634922012) (lf 102264984453258) (lf 102264984453258)) (node (lf 5973352521) (lf 1022420478901846028) (lf 5973352521) (lf 5973352521)) (node (lf 893003) (lf 118757188632596) (lf 893003) (lf 893003)) (lf 3514795)) (node (node (lf 11879653543) (lf 138550545711156) (lf 11879653543) (lf 11879653543)) (node (lf 131406606491791) (lf 16845635616) (lf 131406606491791) (lf 131406606491791)) (node (lf 958563) (lf 14765211674) (lf 958563) (lf 958563)) (lf 9060139036)))) (node (node (node (node (lf 1204357) (lf 139647037456412) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 113263388508236) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858316945) (lf 1044959919931719728) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056371) (lf 108862389141536) (lf 2056371) (lf 2056371))) (node (node (lf 11476885643) (lf 1144009971790233646) (lf 11476885643) (lf 11476885643)) (node (lf 9002857885867424759956) (lf 1144039658134208556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 6789095450437302304780) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1148555360443678942) (lf 1044956071641022512) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1220629) (lf 11677319196) (lf 1220629) (lf 1220629)) (node (lf 12617908384) (lf 9298167921729048674362) (lf 12617908384) (lf 12617908384)) (node (lf 57731139018789) (lf 1044913185855356942) (lf 57731139018789) (lf 57731139018789)) (lf 3391803)) (node (node (lf 2886000675) (lf 1144031961552699420) (lf 2886000675) (lf 2886000675)) (node (lf 13758980235) (lf 1022418280415428628) (lf 13758980235) (lf 13758980235)) (node (lf 2056395) (lf 990883187553255446) (lf 2056395) (lf 2056395)) (lf 3375473))) (node (node (node (lf 303109) (lf 13825515598) (lf 303109) (lf 303109)) (node (lf 91277957943850287122169870) (lf 126458199326806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728707) (lf 1130522266342981692) (lf 1728707) (lf 1728707)) (node (lf 16443547829) (lf 7674674287159932289060) (lf 16443547829) (lf 16443547829))) (node (node (lf 9961448974183116652550) (lf 8926462006) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11511025036863824265240) (lf 7896134300734210031662) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 5570650139) (lf 8560036924712169029644) (lf 5570650139) (lf 5570650139)) (node (lf 3326221) (lf 127555697705016) (lf 3326221) (lf 3326221))) (node (node (lf 117657878806662) (lf 112155286667292) (lf 117657878806662) (lf 117657878806662)) (node (lf 13758963909) (lf 8412724217184495861838) (lf 13758963909) (lf 13758963909)) (node (lf 131407277777095) (lf 7674539170375017906196) (lf 131407277777095) (lf 131407277777095)) (lf 3227975)) (node (node (lf 8412526037914533249156) (lf 12482723884) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306960662733) (lf 1022431474689376278) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906676941) (lf 14765178902) (lf 15906676941) (lf 15906676941)) (lf 3473785))) (node (node (node (lf 598023) (lf 1106040) (lf 598023) (lf 598023)) (node (lf 97318457376912) (lf 16912449656) (lf 97318457376912) (lf 97318457376912)) (node (lf 16443482261) (lf 15235416144) (lf 16443482261) (lf 16443482261)) (node (lf 66528305946681) (lf 6789194543922755797030) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 2214731789) (lf 963883578881130574) (lf 2214731789) (lf 2214731789)) (node (lf 1126003273486450842) (lf 8412634130898297126964) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139653010940118) (lf 8560226075896518934540) (lf 139653010940118) (lf 139653010940118)) (node (lf 3293463) (lf 108864805060676) (lf 3293463) (lf 3293463))) (node (node (lf 10805780629) (lf 1144013269854748700) (lf 10805780629) (lf 10805780629)) (node (lf 8486430125394151096454) (lf 1144039658134372452) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121032805) (lf 7674674278363839266836) (lf 8121032805) (lf 8121032805)) (lf 3342681)) (node (node (lf 1384489) (lf 123156980039726) (lf 1384489) (lf 1384489)) (node (lf 12322920481182758551566) (lf 15234973722) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040911023) (lf 990895282449776666) (lf 16040911023) (lf 16040911023)) (lf 1105925))) (node (node (node (lf 1646737) (lf 113258623778860) (lf 1646737) (lf 1646737)) (node (lf 33538661720085) (lf 139646432886828) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110882003) (lf 5682263784414951669772) (lf 122610110882003) (lf 122610110882003)) (node (lf 139104127525053) (lf 14765309990) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1204243) (lf 1144037459580928096) (lf 1204243) (lf 1204243)) (node (lf 16980091067) (lf 1144026463994478646) (lf 16980091067) (lf 16980091067)) (node (lf 123709890961617) (lf 87970459942926) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522861) (lf 8560262142076933308496) (lf 3522861) (lf 3522861))) (node (node (lf 15944730714125) (lf 963882476215304220) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027399367) (lf 1022435872064864268) (lf 14027399367) (lf 14027399367)) (node (lf 909355) (lf 14899380244) (lf 909355) (lf 909355)) (lf 3457381)) (node (node (lf 12416524453) (lf 13825065014) (lf 12416524453) (lf 12416524453)) (node (lf 8781650092566125297806) (lf 1022420480512458788) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974931) (lf 6789149504627947126816) (lf 974931) (lf 974931)) (lf 112155286536199))))))
set_option maxRecDepth 524288 in
private def p28710 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21dc438830710f51c7628985d30caa1c72278c4f1202b40543e3471d839614ea354c6a90e39416631885b10ce91bf63d386fca0af392c6b4827d1d5141560bf8bcca0a735440bf8cb4a0a33544827ccb502fe373a7c2c1af1c75371e21b84c28fa719d47c287d28e9b1e9c3a64cada09a32b40bf8dc6a09b05e40c28ca0a0970b447aacf550e393d1e1ef83091e8d412613986268eff083418382d08e230a043bf87a70e211bee3be87bd0df5411e0f08c128f0f1e1c3de874aa08b1e9c3bf50438b9e14e2357c7b50d5e01a2820c77d0f7a1f2a81fc7570daf1f0436b503d8f121d9a3d7c7c90f5e182281dc191205b40b436d50398eb21b363e186cca06f1b9c0ca5035820204ca819c15d02713df60c786b79efa1ada818c36108051c4e3de87128f631ef43d886088eb71ed43ad502f8dc61b063e086c0a05b1ed4373502b8f121c8a814c7c30d6d409e0b380f9010d409607d8086a0471adc3e186d8a04312c4358c0690d621d72487c75b0f6a1d42375c7b50dd511b6486890f010d05d6078808682e705d4015817288cb1194307846ca03f0ccc1958462873b09c4137839c9ea319b47a84fe78cda195c2ed86989e8b0c247f3476189de3d143b04f8b8cd63e2a80ec5910b1a16247fdcffb0d311d563de8754a0373bbc28f8e5a9e9f05b47a747278e5a1c9a3c4c7a70f110f7e18483de8fa71f4c38e90198d1e180416850179e961f1280ac7c90ee13e4e2898f92a02719342e7868ca02303bc0664fbb869614e23bac7751f75403e04c8170a01b0e6c1e6500b8712021a804c397200f10dc26046e98dd240163588068a00708042b8471b8eda1c6a800c43708f13fbe2598fee8d531aa437c4fff8b923f427fec7630d193fee30c82dc9ff3172434647978f2e161a34bc6590d2d1a8e35187c68ec71f4c3eb86a90d461f143b18f8f9f1e3fde2bb86789f530e542db8fa89feb19bc10982e09fe7084c2d24ff186860f327e8c7751fa23eea7f7c43d09393fb6308862508cd3f463b0868d0d5217d47e84feb8faa1d827ddc4c5098615f47dd4fe980fe020c0cd4f418cde3d027f3c6510d211dd63e987d70d521a8c3e287631fcd1a9635287749fcf131426185770bf219ca7f2c113027d3ece2e48fb29fc718e4233469d8cde1a727d0c5b91f413f8621f8441006d0b9633782e4894319bc32c869a8937128430b849a9fbf175c328830d0d1d3f761d183a1006d3f6e33987051fb319342e7868e8a7b144c29e4fd78a2e17741ad865b0a993f560fd81f50a593f4e28b851b03ad1e663cc85868f231aa43c885868cf719ec2c387c50faa1e423ccc79909821da63528768897712ec0434fd18f8a19ca7e7c66f05fe0b827e6c5b71f973f1c3398fc98f8a1aa43b087d31e793f1e1cb85d50bea17e43468fc5885e13021cfc7c90ec50e761cf839d006d10be21787629f8700cc0b84fc182d613127dfc5510a753ef67cb87d89f7717fc3464fb98a32146c01b4fb78c9e1a323a3c7a70e8d3ed62d78409072602ac1d74fb38ca21a327d8c5ef1f5f1f1c3e487a09f5b3c643cf4fab8c6219ca7d4c7d70d461d8c3e986a90f8a19cc2fc84c09f4f17243474fa58b7e16927d1c5150c6e16f42964fa18cf23e7e3e286a90fa61a327cece151ade061466d4f9b8426093a7ccc2570be11c167c287d28d4f1a9c38247018e023e5e3de8786847b083411e4f958412095c11e4f93869614f27c8c5870ece1e9c3cb4f8f898217e433b43df84ce0b42119c5790b0a17c411983de9f1b083413382d69f17132c31c86809f1313041d787610faa1d127c3c7611f0b1f543e247038f4e1c0a7c1c1d50bbe0762358c79d0d613e06195835e854b011c0fa81a1037d0a6e14d861105493dfe3668f7d8f861b927bdc0df031d0446088810f0c4d3de613482dc9c43186431284989c3b11fc24186269c37386c70e836b1c41386e1b683771c353dde0228161010d3dd62a183831ed115b60d081bc87df0fbc2b64f738bba0e6c2d24f6980ae3da27b8c05703f2021a7b7c10d02593db60f782be8003004400081eb03613dae086816102593da60ec803506c13d9e248848d0c4d3d961bf83e508613d8e02c8383010d3d8671985eb1c4d3d7e28b866d0cae189a05ac04301693d7618b8e949eb707d402b81a103b13d6602b81f703b53d5e0098007000201a41a686ab0e771f0439d4425884a021a7aac6a90f8a19ea7a9c71d0e4a1aa435287c50ed2130c26285f90aee19ea7a8c5e30d313d3e16a8607098d1a0e33585bd0c6e1a0a7a6c38d010d3d2e3ea871c9e930b5c7a3cf310d1d3ce679c84ea9e8b1f543b7442f8d461f5a214c42900fe10ba38fc71f0e4a1a8c35287d70ed21a342be84c49e5719bc17f8f2b0d053d0e13482a28a5714542954f4185be0b8430885910d113cfe36d87b50d893cf62ea83971e771a342ff84c09e733c643b746858cd61a1279bc515068614ca79ac6330b720bdc33a4f338d220b4c798c7d71e5f1f2438f4f2d8cd61a0a795c59105b93ca61c485709e4f1d843b186a90d461f143eb86731e4b15d43464f238b8219ac26786868e9f1b043e0874e9e430e5426247938d221f5c3518763072a16ec3c9860309811e4e2eb82090d1e161c3eb87c90f253c7e31585b70ce93c76336869c9e37099c16a4f198faa1f4a2b6c33106c915ae2b580850ad9) (ReplayFast.packedGroup 6 0x44ce17e8f1d0b323de2898c6590d35433631990cca25f055c09c4fbd9f7a1c72896c65b0a9144ae28986550f6144a610990f0a24f0be4892c6330ced448e35a87c4a243039c374c6e9031d447e315908e85a7099c169511d82ba04f288dc0f307a144661cd84dca22f07e40ed511580fa02040cd51138c16184434c91118b320b72887c5e304261e92886c1652217066c03e82c8a21301fc1a25107887a119a77bc4751ded441603d8432a20709a414f510182b204e287fc5e50b4943f61348626a1f71da43ee86908f8f1f1c3eb4fab8b623eaa069c09b01a543e610b82191fc143de04a80b4a1eb196c1ad843d09661262879c35b07f143c617e8f78a1df195c2ed869e9f3f10dc327862b1e4f3c9c26085770afa3e7c33950ed9e3213042be868ca1d700b413950e98a9e0d1c2a350e78ed2130a872c7050ce9438e2ef8546a1c306940dd509786560d72266c4cd212d437e2ed865707020e3c2a350dd8bb6195c2a6854703f615ca86dc5b11f95436621e8462818b0854062824ea1af0d1423150d58272127a869ce271c3e0f6c67f50d18352433e0fd81d4a19b0be433a50cb86721cac03450c98b7a18dc34050c7813a0ff2862c7770f6d430e7148e1f08ea365a860c21304a542fe15b829ca13b16f484e50bd8132032a85dc6a30f7119ee1c9867aa173056c09c50b78272127285ac62d0aa61992859c2070ae142c63be8764a15f132c2334211849e094410881d88e171c2c35650ad82c204b2855c21305b9429e85384c4a15302640694111822204b23ddc7bb1e2d429e7c38674a14b16e433a50a3826a428636b86a0a13f18f4295509d8c6e14aa84dc4c9068610f4259863d08c53fc620e839b0b7e13247f850998b7e3fc284bc5c10d01425604c80cca127097412d8086a123178c78e508f8b6e19ca7a7c5bf1e9d423632c8f50a0f7170431c907aa1170bfc34150898b7a3e2a843c62b210b16dc82690839f0e19ca840c0f101a141fe2e08f2ca0fb178434b507b899e1a0283cc0fb033541de24084bca09b10dc821c395098140d62f084d70d3d19ee10682f30cf53fee2038f029f77162434c4f95872e13027c6c11302713d3e31e83430a551f5625386628f9307f40dd47c3840a15c23e0c5e10d3d1d2e3a5875508ed1ef607780d087f7165c1fd47bb9d7a198478647b586560d823ccc3950f311ece1ca879484671764119409d80a602721d1c02507451eb61ca8f4e8f4f194c7dd47a58cda3fea1f1c51307c51e760c3904c8f37013481a47978a26410a3c6c5cd1f291e0e1838f8c8a4314442904121807a048229cc5130a7106d601f81b4836700fc0d941b1807e06c219dc04106750ce60208338867b010419e40b1807602c2056c03b015902be01d80ae826b013409a4133809a04ca09bc04d026d04c60268130824b00f409240bf809602fa061c04b0185030602580c0839f013c0e741cd809e0732093c03d024d06de01f81b6824700f4091434f80a20d3a1a8c05106a10d36028834c86a701441a9453b8a2614ea3bdc7c90ef51ad63ea86b48eef1f543c147538faa1d4a39ac79d0e691bde3ce86f68ddb1e7437646bb8f3a1aea3a0c79d0f191b1e3ce86c68e7f1e743a047338f6a1cca37ac7b50de91b6e3da86da8d9f1ed4367472d8f6a1cfa38ac72d0e291bfe39686fe8e931ddc3a447958f4e1e5a3c7c7a70f491df63de87ba8e1f1ef438747398f7a1df2395c72b0e711db6395878e8ebf1cac3af47438e561d0a394c76d0e511c2e3b6870a8ddf1db4377401b8f86006a398c7c30e611bce3e086f28c131ecc30446b58f5a18222c3c79b0b0d1ace3ca858680d31ad403446ad8d6601a2355c6ad00d11a86355806880371a8400d4fbf8b8e144c7df45238a22148a198c0590661419e0299066a0670154819501180a6404234ec5e30d391a5e33686969f07015c7c1507581ea02d27eac5151fa93e0602c8f809fcb01547f24f798cde3de21f7c05907dd15b60fa856c9ed701147b54f7583f63dd27b7c0451edd41ce04980b483ab015c0ea41d780ae075a0ecc05703b1077602b81dc86c301641b0436580b20d921afc05906bd0d7602c835c86c701641b1469b8cda1a6a34cc66d0d311a7e336869e83b7015c0ed41bd808e06f205cc04301710cd628c8334825b011409640cf80a6033a069c05301a5153628b854c8277015409d413f80aa04fa09ec0550279034602980d08197014c06540cd80a6033205bc043016d02ee02180ba8273015409c452d8a2a14b2298c5150a61152e28b854a8a93145c2a445478a2e151a0ddc0470375070e02381c2837f011c0df41c1808e07021a2c04906890b7633782dc85bf19bc16f42e18cde0b82171c66f05c514be28a852e8a67145429946898cd61a22343c66b0d0d1a0633586809fa7015c7e942218442087465d409d8196026c04e85a4a0e3198c3dc87c78f921f1c339506f9d0a17ac73d4d839d4a3a743308e8a9927324c699817f1b0541b6313811d014541ae2ce8219042e189c222c443088a00da834ce111d9213a476540a38b3a166c0518fb887c7173c29d433187c60cc41af5067813a0332832c5b5035e0892831c05909353c4669082371cf13bae7888e550a3e3baa818cd6302f237721d1c02f074640c2830c43d08d1417e0bc818519494176012802702e11de678c8778a0b7)) (q (ReplayFast.packedGroup 6 0x9f40968cf08da7013c6858b9117260144692848f0a8a118408b87e088c30144692804f1a16123c2a18d310a8a016c5c98b910c2218f48ed82a51a2e340c2308d2b0da6116469188a719e1123e0278d0b00a234945c98b910eb2076401881a9234e123c7b4813aa34f0144692804f1a161d640ec80310fc234ac7ad8d0300b618f48ed8d1708c234c41c1856e88c318f493286611a4622ac230827d19e11f860ae91a68eb3013c6858f5b1a060144692808501021d64695848906c200cc09d4759809e342c0fc8d1703f634c4040805b0cc222ac13e8cf106ab042c096405b80a23494930804f1a160144692805b06aa056c0ae8f691a2e34ac2a186611a61016e13a800900b60d54095925b19e21d64366812486ab0d54320804f1a1601446928b9317221f8292dc05b00be05640ae8cff1a56496c258449780a2349402d805f08de12242578d2a86ab0d540288d2507020df4041864108d210f4220813a86ab020c32080511a4a2e4c5c8810b06aa345c145849686ab01446928381010a020c03f864106a94996330851f1211498e39a875c914f09f428f88a68fc304ec01981170a8a0d821aac04f1a1601446928b9317220d540ec80310352125e247813a86ab34ac0278d0b00a2349402a8b931722150c2a28d31022e198409d87e106aa021a247c48f092e189a930c4931a5d3da604180811ed1497e0fc81d8a4bb042c0ab813aa4b7014469284e709d234a4697837f2346124c019813b00f63d9292cc15702b633c413e8d16a4af06840dd525584de085c16e50cf8a9a433c2a34e8d8a6608042954e4982c63dba290c62d0a4133466688e49043e3a3288dc0fb2235494e07983d2a4a303b485e524f8ca21a3a835c65b20d5493628b865b229d492e23483c708cd444e1809112a29f10f48a74f278c9e10dc7935249a1ca1a32923c43724851e9e28987a6a48b3e1c26352438ce63e1c7ca524189ae3c7291fc649094e41c291ec35b229a48c4251854d206607ec91dc03103a948e61a3840507f148de0ad813ca46b1ddc3e252338f9a1e3c2f6523186b6196c24c50378d5e40da917c55f0cc548b613c8522a45718e4796522981260b827b9c5171ee53cde31e8f36a44f47fc33152258cc6431429c52238d1e15fc16852218cca487e3be87a28f031e4437c47498e921e0290ec2010385486e13186b4a4333e543b487cf0cf1485e1818684a42b0e541d652138b9216b420985eca423082c168520f8b82450a906c2550bdd48262e486450abe4822905c6390d0948268f6868ea17f1f6c3ec90450efa148c33281ab217d481e30c829ca40b16ac33c51f9a3f21f6a8c5d18b0fb1480e2af852323fe1992900c43d097914862af8520a3ff1dec3dc47ab8dfe1eaa8fec2f30cf147ee2a88520a3f31e3c2f751f782d63f428fac5ab0ce547ce7d6868ca3e316ac3198672a3df0d0c235506b8cde41aa8f6cfad0bd947ae214843301e2100a08bc117022a189a8f4c09101d602d28f3c017001e0f6c060834d0d931d0c36451e58bbe092a8f1c10102490f5e2c4859707a10f3e1eb858f079d47861e583b70b49477e137821705c547761b48327024646e419c41cf8a6e073a8edc15b03f20b221ddc52507760d128ecc0df0076013408086ab0d9a47528ebc031005a05da8eac1850245474e0818179024547461c785708c7f18fc29951cf8e861b82200c32706710fee1fd8400a39b13a478646bf86721cac35f51cb8ae2472604084bca38f03f421951c580f612f28e1c3c10865470607b8430802b04c400a81cca37f0e0c1b151bd8c16185c23351bb8b12165c1e951b98e561b528dbc167097946d62f58f16a367021403e84308677154419d51b1822640ca7d8c5ab1f6146be1b786aea35b0ed41e185a4a35707ac01f804d028e4012377c20722951b4e22384550c4d1af608c862683630404091406583ea0752031c06500c6019c0d886ef0da61af48d4c121001e02b28d3c48902754696081817f0245468e1f2849306b9468604980b6a33f027c0b8519d8116030405790290d85466e09091710265466632c86988187022c0615197812203ac06650199e323d2c80c51958bfa18148c9c68f1e633cc4168519183fa06fa7d8cfb10ce545be7ee916ea31f05148c381070d8a1b6c099500b8092402a8c6d00500d21b743a18135002e0d325dcc04f009a2ee28c5c77d0cc93f863208fe108d141068208520a313036c06c8e04a30f023c060518581ce037467d518386ee316a3dac37d0f6946063be87d8a2ff2eac13f8c08a2fb0bec8bdc5b90cf145e63828678a2ef03cc05d517582b204f28b9c0ed01a145c636686d8a2df17742d2516d812605c28b5c0eb017545a62eb868ea2cf1c3c14151659e5a1644171512b84c644aa8b1c2131ea2186417251618c5619da8afc2df05c218642cc8698a2bb1aec368515b84260b921d8c3950761455e8029156a2b3191434851578eba12ba8aac5b70cf1454e089813aa2a31664172514f8c82189a8a6c5dd0cb60d6c2a3514b871e15ca8a4c1af0c6a148a889c63b1e59407617f9113203a3cb28a3c6470f61451607c819aa28718ec1818f2ca28306bc140506b84d241ac7bc513f85b2189a89ec42f0989444634d8f1d0c324442879c39b0bba43ca89dc63f0a5516062c084c0a27305cc6fd51378bc61a7a89ac5b90ce5) (ReplayFast.packedGroup 6 0x44be085912ea397081c8e85195871e472a2bdc57b2329493e133924ea6770dec99d5333829a4cca812c05520494c0606e9300a57b037495e52ad82924ab294dc0ef253547560a591d4a33b035c8ce440186da10029aec14923c5073e0f381cea16b191c85a534587064d121ddc38d07750f9e1c183e6a5a7059c9694fe182523f829adc20725dd4bb60fd92ec8a4316a429047a78ba21e9a8d1c37f2345030e06b80c2a50307f40de518981ba46228c2c0e923090f8e32683e28f37050c3cd47978c9a1e5a02dc04b00b503ae0759280a12f0df484b433186fe0cc27c0c37d1f0115b6023856ca49f082c18482d08f8f1f1c92752a5829e4a929acc16d09894d5e262842f885e1a3a9aac5750af2464a9a9c2050ae5498e0a4832708ea0cf493184aea6a30ddc07486a0a69f03dc05d534d8c7a14c29a5c37f07ca0d8a8c6c05108ea463494f80030dba04d29a4c04d02921aba89dc1bb227606f29a3c4c909c14d162a1835ea68703c41f69094a683163c1ff533f8bca0ff299ec1550d5d4cee0aa86610961003602087330d5e003419c533981ea41ca99bc0ef21791d3e3a7841aa66b16642d18402a66709f4093533181ee0f048d0532fa1ba15aa7a6c2051e994cb6050809f0b494cae07e820504bd4ca607d843287cf14fc1f3835ea5f303dc97c532789021372032c1a100c948562db9214a04b056481250fd8cde43f2992c243264703bc04e532187260eb298fcfaf0be1448e866826322454bce1bf835ea38b461c08392f284a301fc8e2424984a21664124531d8b9a08fa98dc4d509ae28ba924c63324914c662f18213049e0c543d2531785e225ca98ac1591f1947ee2d491faa62703b484a531188ea3b1a987c0f320e54c363159248a523040494841b1828606c2985d24d02594b1e249813a8d7b0d7496383608237046c35e530781164c1a984c56b1e6f16fc79b530781ae02ba982c5bf0a594c0e1c08086a603023c95e52cd828a4b3297fc051206d4bf61bf83e906b94bee1fa9196a073048c81c84aea5f30ef405b52f7871e4bc27f0c02b004e007c0188fe0a5eb09d409252f39e7e04c2978c16725614bbe0b482c8a5db150c0ec52eba05a064a974c17f25b94b9e1e380b6a4e749cc0c752e582424b8e7bf818ea5c303cc05a52df81c60eac05752dd811a02ba81dc145207604ca96dc14703e604c416092a18e361b7a948c14325424a4296cc08b01ae030296bc38106b921ae437886b010d4b562f08f1ca5a70e2c28284bca35f01448d752d1803e009c0434273834a09ca967c01d004a021a966c04d0dd10cb61968344a597003c05752c980a20c9c86552c78bba1522962c2952159474e0a591d2a5870a547b552c1812a025c2d252b5890a4ad2004c03d032a1b9437386cd0d5e00240915257847602fa0fac1f524ad4afe373818ea57b0f6c06052bb846e02fa946c03d25194ae601e814f06ee4a3295bc4cb24154ad60ae9152a56710f425152b1808603cc043473d86d20c9c1a683390e621cf28c8c3fb07360fe48dd85e523214abe3158674a0fb136483e42438486091c2d252ad88ea04ca955c4f703354aa635692a78e360afa952c123207212b2951c3f521294a868b88122a53f1cfc8028005069906460c88f7f02454a761be83f5212d3d3607e8f4ca53709140eb802d019d4a660208373200931fe04780be8f3b1e7463f817d190d1c6638c818902fa2db294bc475178d3ee604c8fb8a31f03648c74c2597b213a45eb4b9b97362ff4612827f173d2e3606c8b8ca52b09ec0a68120a527050c948c1010261411e2a88b3a97f32fe48238c08a51f054c0a58ba6a51b40143688122a51703ac8c8c09101951c665e8817b16ed0b0e80286610e320b0a5ffc5150a3646425d0c4cf06892e6e5ff8ba104f22e6a5ffc27b04fa2ffa944c0f101220f0405b4bf983da079c5fc5287a50e1aaa4d2c0df01ce2df24d1c9a3134946a635786ab0d721b348d452878d9a049a942c02500d602da3a0c2970e814a0e62d84e918c94a0604880cea4ff487c2f752618702498262ccc5909d2318a93ecba709d22e9293dcbeb02f22f5a5cacba308ea2e5235bc0df011a1ada93cc9b118e948262d492089363145428b89b0a07f04cc81f84ac936326c493bc5570abe26aa93ac0d720090d560ab83548d6f02b435b8190a4e71b8c36b81308e83145428d87409347145428b89a30aa62682386cf4b0e1949c60a28132a4df00ac096526d8c2a188428b8519093e12741f2835ea4d731d46338661186549a628b851b03b1499e1f69196a4cb05b46e352618a2e14642408360a4b740a405652598fe61fd404351c38fde1fc404351a798ce317c2748bf49ed30ee45e2c38506891ac602286b09363145428b88ab935a15444d848a783b2092a3f0c0f723851c2e38582588e8307fc0df46d398a2318c23a8bc48d6304340498fb88a8b2e140c28bac892f0e5c262448f871a118607e843080b7013402d8cf280bf1ac4256405d8b121644127405b97222e4c0278d0b00a23494247854508c2045c02d87e11a55016e369851d00b6013c68591db1a2e2e445c980511a4a123c2a28461022e150c698853500be017433085690e821d7424b925b02751b4e02d804f1a16476c68b8b9117260144692848f0a8a118408b85431a620a9468186d31a56198445592590eb3))) (q (q (ReplayFast.packedGroup 6 0x45c09c5357866e153c84e52c98aae296a3bfc2670efd466e080919aa413172c20693b0a07f196ca1a4f9986560d12799c6cf03612a362068f98901b10342f84809882616b42f847ff8b9217b23e3c5ad151912fe0a4903e8977103c1ee44ab8c7a11ac233834109750b5e320846308ce0cfc7994283861212ac14182d7126912ae31587c6857b165c1ea428385060c2479185c922b21f6c3ee90450e8e1e3c35282d7259212fc25592090a42104c02087ff057912ae4c1880d101216b41ca84130bda17c41d784eb09de159c2b280e109561ba2964c283256e0b5c496524f8c5e4b2216bc30922b21f5c797864b04ce05b416b44bf85061a0a194c603097e082c2d78794857b0c248ac87db208a1f6432582670a2218b48fc9373241214843d880e9057a0aec20b8329219548be316922e965710342098b2aa1cb0e1c23542d785ae15fc2c293569e6704ac043457b866e11aa169c62d0b66148a141c2e705a60a0c2bd8f4492973e0424f4947894e13aa2bdc7d71e5e15ea304c57d098d15ee173924f21ca252a1efc49d0cb63e02169c64b0c560f7a141c2e706060a0c3178f3285070c0c173830904ce192c304877d0e1e15ec21a86391e660ae496482830502199c2a7811f03561294233867f27ee511c7a287d71e5e0b4c9b4816d128d511e18492109e67192c133830926aa24e40b68f32a88705b49cb543586b6128a9aac20b28854396184943487bf099c18493550cea0f7c8725445a8820c8aa21c5c91e8d510603e807b059150fe0c18cb4a87b02ac1778cd4a8770bd4a1cc20904ae4e92872d35521c90f7e3e2857f1e960f7aa1bc20d209550d60b682d2a8671c147d55431a7121532a17c58923760f541c28430a85b0b140de542b80f6097a19ac357066950a610f8ce8a84f05940cd5167a2ce1f2aa12c16d0985508e3b487dd282d484690891588e43082c7a3471383961c8438982b4a843155c3258f970efa4f041558664a1d30e4c2f690e907b9507e3e687cb0f121df49de82ab278140ae2ab878320561c72a0ec38d08551f1e2e487c68b031f2c3e287b11fd61602913c55f244e1482889c3011ef21644889541b83964f02a0cc5570a71505e3228ff8a82b17247db54138abe37f29d3c2ef041616bc9d350658a2e15ac63a470d8b52095c8a486fb8df64192142c265041606bc16a870d0509504613286452325503e0bc8d76a3270c2c2eb820d23255036996816ea817095c8fc42778aa642d413b8522a813168c12752118fae3cbc90854078dc6064a9e4c3972791501634c869b0bc21372a01c1ab044d50062dc91e687c7154c1f1453d8b9e14f29ffc55f16a14ff62d48794a53707dc94d40cd81da03329fdc1f704bd4fe67658ed10cc23aa29fbc6370a594fd60558cc8a7e7196431353f1851a189a9f7c047008a0a8a9f6c35b0cb617748675223839614f2304c721244515ee2bd86090f621c9c911c7d9244515ee2c1857aa7d717248f353e98116035c05853e78cda178c7f953e58c6e14ca9f1ce2f1afa061467453e185b616929efc39b07a1326e0c58c9aa7bb4e24867521b8c96486a9edc5db0a8d4f662de8532a7af01240238532a7ab1d1c1d653d38a2617441cb8794a28f144c8a353d1a3d20ff29e7d2c101714e9e9d382d4a79b054c35b53cb8b7e0f4233dc5b70bb219ea9e4c5d90f294f1e02b80590a991bde0e686f70db94e7e2e3939ea78b0e541d753c383961e329e0c5c70aae191c29d53bfa12a093a9dec5570c8e19929ddc5bf0a5d4126019803520914c862049320a773172c9d653b78b0a0b529dac7ab0be14ece04180810ae54ec62d4855f0bd94ebe39486dea75b10242f6527f8b52157c93f9368a757176c32b8548a73b17841cd939ca75310741cd83d2a74f18143ca53a5815616ec11453a3872e131a9d0c1cb21894e7e2ab85eea73b10741ff4b618abe2d829cdca5b1416072c4f252038b52480a9ccc1870312323a9cbc395098d4e5696080b6a72703d405d53918b12165c1e6538f871215ca9c6c5cd0bdd3f0e0178fc2a7174b0483a538980b20d6401b538781ee41ca3bbc7770f3d431e2cc859d0b46431a5adc55716b54e160558780a023092c80882529c43388481984a2a70709bc9b382e48a573a342b8852a9fab3f540eb538180fe01f42b881bb0a59431632385c70aae14ec86286649e5314b47948532a6ff14cc74681baa6fb0e542c387950e4e1d9c3d64fc59f6e10dc7e2537b812602e23c8c7910f3d4de6727822319b5481e3059206a6ef153c2f7537584263de2213c5b10c62148a212c42708494dce2af9371a31645629b7c2070ae547e62e485a922b2157c8fc536d841241929b5c5530e394da631a855f25914d9e016803102e1429e1ca90a6a6cb16243058698a4530e549ac478184ae08243c08228a44348842f751ff8b6a18d42af92c923fe452265bc0ab05ea32da04ac0b9012a48a29b1c55f061a4b248c09158a6c30bdc10482571e6a1bfe83286ff0fa14396872868ea6bf154438e521184ca0ba4908530d856e0c6a964c2b90c961992004c14b001145be28b916e8f8f16ac3e3518d86da46320c8c14b032140e60a79038a5770da4964529f80a24a7a7c4c3951f113d1e3288f46a4c70db4931503b820e40ea8f3c6452619023e04792ba8d6f05ec35b51d981ba479a8e8c14523b1) (ReplayFast.packedGroup 6 0x4102930c15922a5442628a851901260f1c88492e6988f015408994ba837f54ec62586210c1a06fc7b4846717de13e45afc0fb14cb059c0cd41bfaa7602f462585930c42167428a85170a3614643068bf52a823e041be87b524c20d14269924b02e64454aa28313062a0bf493481bf049e2d8c5af8c4714c955162ce862305b9550605e85930b360ff498a86150c42145428c860d2a820d14aa2849f08ce13dc26e55458b36162c22784fb02ce0f4caa1c0f303355506310860d00fe020c1c392ab08cd54fe897849eaa7b057c83c553b98961174635550987025422a9cc6150c42015402c849eaa6f058c1c584bcaa6b162c3068680aa6703dc1e080baaa43014ca90553181da066a934d11524d152ee28d8519008652ea7e9c1f7048a3f4aa97c7b90cc554b637286cd266554ae0489074aa53014c02b8252aa4f17bc7d794c2aa4b145c28d81f703b1548ea5c88aeaa43011428d85190132043401b551f82da24daa8ec1fb03b1544e28a851b0c1a4a0414e494d92f625325adcb2916b631d2623cc152a26311aa8dcc111899460e8c1837b06f2315a8c1d18318c93da628a85191ed1304662d85371821545ea8b8c74aa33145c28d925eaa2f305429b8c54aa2b31d4625851f1815544e11a8c209653145c28a856a92f7544c59482fb12f5544e17882ef136d544696780b4aa1f0e3c6015055a0aa42d60c2817b172d300e1028f309803300c5b883ab180130de85a867496ef2ddc61b83ab187942d685d90b4a55f4abc332550d83f6075a82ad0551731542e1de8344aa13145c28c848906c1541e26483449687171c2e58b4296c7302c610821f17092d7e6058c3304fa2eb25adc51716b6157c2a88b6296b7145428b8b5b16bd54162f58c20aa07145428d9280aa03003c8ea4fb982263ee2a7fc38b08611c36104870ca15f10f42598639215d53f626a869aa9f7155c52e54f981be052c0c2818e82eb0e2c0ba54f78b563f2aa7ace2f1e1613a478153418b124d02850c375214150a602180471cb250a475054f38a9e4c128b3d1670ce953c62db862b0aae48cc84754ef8c5641c2a76cf051df60f6c69754eb8bc20e6c2014771880e1dc4a74c39f0d46410c2fc908ea9cf01c403684bca9cb33846f6817f1ae9538e2ea9474a9c3176c32b93c6a9bf0e041c583f8a9bb0be4a6154db80660d72a6cc1f903a9128e02a80590945388630c8e20a9af090c04e54d58732131aa69c4751b854c0e02c9302a907282418689e2a07b09a4a414f93872e401c81e8f92a793180c9e454d186064adaa67c39b083a0ff2a66c2f104160c2ca65c5d70d1d532617f92b6a72f080c12f530d8b720bec33a42b58f8a3fac9cb423d860e099c11e877f056a0954173930ca74710dc9d153b58b5a173412b93b52749531e12a82489f27194c7c947138caa1c4a9fec51127f9531631c86809eab3d5416a4f318a2e14542b747d38b6e4f12347c7d30d1e17ec798468f8d1e17d43e954c38b5619d2a60c2f10b72082c39287cf02da19d42fd82d4a97f081c16454bd840206f210bc26f042e0b92891c513086e448a304cf191fd610dc3048fb69f2717447c950cd8b6e4332a5dc093006d43ee87d84c4a97319040238045054141ae320826927de41aaa5bc47720020d3c15491cf026111ee32486670cc60aa423d54b58aa61e9aa59c607098552c680b9058a44b19241a585d124491f5632487d4a75b172c9d650418b6241047d554af85fa05caa56d2c101694abe85d92aea957157c2e682571f6111ee23d854f068e4f6aa54c3470f2f154c3cb54a7861627921f1c7cd0f961e243be83e3055642d2912c55324494eb62af93aca94b0c2c8fc54a38abe462aa50cf050a0a38c2876cfeb21d9527e0558ce8a93b0c344914a7d85de29f2a4dc28312d552661418a0aa86750cca0b51818c8a505c8c0922ea92f286c89489e4a92b05b43ba54938c9e266aa48c0f52341523e10693c8a91b154452c46938b921a4a98ec2572639522e07e842ca91315449fb52e582964b92a43c60b1ea148f62ee923c8a7b0144027853ca90b1e2429c548385fa0b7a838c6470b56155c83852358b564f0491a8672a903051c954442f885e371aa3fc9e504ae273a8c5c6452316505a561c5cb0b9a2b0a5aec5570aa22d72a3ec5e107f151ee1c08360a10716dc2ff85f52106410a212c63d06860f3c7468424a8f30e547e254778b7602ac7c45015881a16ac27590150ce551d6322868ca8e7054c0f886e8a8e346ec22783d6a8df07dc0d3824103a951b68c08fb6802b1b6c37a8014a8d7022c05f546982be3dbaa33c6d10249519605c937b04320b8aa31c02b00f604b2a30c2f50e21517e21b8f88997f154c0e58cbea1ff084c87f545d86e60ddc90a52298e4a1da4914545b897e000c02f54599efe049a21fc465087e0d12a2bc1012519006e21c801aa0cb14548325383842e4e0a047c0db011d47661b591d8a1eb134c87a453d8c9a14f28a4c5b5229142fe31690bea24718cc891545580fa15ca388c5b5229206bc388471384ce1c4c3bf54538b123cb29edc65727b5160e3b2876b0f621c9c2c182d4a88f020ca235451834e0772a27c1fd0645485e1cf90068c7718ec90b544d8b7a4f5aa25c55f2869512603d842aa88f01ec21647718ee213aaa1ac5cb081a17b29fbc5c70bd94ec62de9142a6e7)) (q (ReplayFast.packedGroup 6 0x145428b804b037e19844848551122906fe5bf81bf171d067663580a318961aac03486cd0ebe4cec5d38b7f23a644245ec411d8a2a146c0ef811d03e607b40de8bfc823b077c28b851b185e07940ec8c128013047405180df189631ac7b49183033a205422e8009175520560518c4b030a11745d5419d98d6028c625819d102a061422e8b9e902b312c6358f69033a047405180df00762e348c189a325fe30a20cec11d01462e346258c6b1ed2460c40a819d08ba2e9a0cec0a301be00ec62585150a321984525819d08ba40840288ba2902b047405180df00762e346258c6b1ed2460c0c289a3176a198440a9036976b2ed462749a38a2a14641be83450992268a08ec0a3171a312c6358f692306145c62c92832a7649f408e8c2d03e62ed462787b5092647445e04bb583e6028c0c280df0076145428d80510d561b34093933304ea0704602411d8146312c6358f69250654ec93e818518b2139c06f803b171a460c02484e9185619840f9811d1222313402886ab00d21b343af85930b3606c42578bbf08de01547dc83fd09b924460518c4b0a2e1ed424991d1177d04760518185189631ac7b48c5901be029428b8c25122231347c083f502392446081805125192416488855112092ece5b8874116e9243e1bb841b121e12b25ccc051009e303a5c6c153170305446164ad781ce2e324cccc65252e314a4c9c5150a2e2cec2af8b34931b041c25f461b85de2b5a0dfc3c722d5028e0518bf51896263430d86150b2618845c880ed18e206fc0cd83f502b2127c34c84de931b31ac4a8c4f718e11b3ea828c748c37115c2278bdb0d9e301c30d46cf8b36162c07d92528c37113c22b8bdb0b26166c2c5851707a60cfc27d84b30f6a0fe48cb8b90867f03cc53241bf81da18540688f5109c106761be95068147312c0df833f0c36312c051819c849b0b740b9419d8a2e0f647c085150ad626c462d83db18a502f63fd881705061fda051cc4b014618847b4860d017a119a085c143233502f61c280fb07b2141421840a3989649a428b83d91f0202f4024815f033a01540858bc30145067662585150a320e141a283a524d203ec1ec819d0d724c1c1268b80833b312c22b851707b23e041c2926900921b3c0ce46f5aa2e23ba0cecc511702067463146cf870a03ec126c4fd0861073e27e953c833b035c01d815f01f6012c05e85930b3a0db43679349131a2ef43a08f71176a2edc0ce81cf1806081c1268bbb010e087c11b8872839f2edc37a8bc7039e08dc11d8c168d9f057c07d85150a36077c04380570d9e06f45fc46cf83be3cc230dc51707b23e0430a86210a2a14645f483db17d62fc41c28f6924d20d145b783a50076035c98386b90d9e1d6c30d845717da0db48978bb3093e11d49a481491332077c257855d1e622fca30dc6150b2618843068b9908ce06c427c8bb3090a542a19fc1bf1896186c19f8be912a2145428c837d068a145c3da8f81017a164c2cd83ff09262ecc4c983c717dd264e1d2859b0b162dbc1e9930708ba1ae47998b9892a32fa428b8f8107ca2fc219fcc4b0a2a162c28b851912a20e147b480fb24d20d1460c833f27522ca44c989910aa2314a60cc5150a320e141a285171f02107407d8f69067d254605e8c4b0b26166c28a851724f20e244a88f810f6a0ffc26991150add25462cd8593017a0ff428a8c4b24f20e2428b856f017a164c2ce820503f63064607824d046e25425d0c6bb0159186e0df8c4b0c36317c28a8519070a0d141d2919d1741305e18b8c16980f141419f4bc3a4c203ec30a862108ae126427e819a9753050ca2b4ba1a4d22e1219fc33f033526361b6933c8c370d1c0df80bd0b26166c20283fd0c36312c5f785150a3226444c6854f07122e848208996931b145c4c98515132215445f9461b989652ec62581bf0b360d1c2c980bd080a0ff430a861b1752113c4c684f70d3213824c6c6150c42126493086d313192ea628b89930a2a26442cd858b0a320f4c1a283890aa231a230dc59b068e164c05e840507fa312c40180490b16028c5e1861b07a62f6a30dcc4b068e166c2c980bd080a0ff4401804901462f0c30a86210c1a188c30d906d128203fc06e804b089e2ea45bf8c6302b2145428d92ab09ee445407c81bd183a087c6024ba982b2250428a851b17524aac27b911501f206f45b14ba9928214544c8851b17524ae40ef81ad037a301a5e1c3470c2a188422b810b093e263422e8c6108ea2f0a5edc6210a2a14643068345070e119a0dfcc4b037e2f6caa08bef0a2a14641e3834500fe02eaaa0cb6f20aa11745f74bdb837e312caa08c6b08ba2f6aaa5cc752a0a317a5edcc4b017a31ac08e8bdb2a96166c7b4859307fa1854aa684f72a1555365d4817f1701552e2cd8f690b2604741fe844f0c2a188428a8519093213dc7f48345268e552630a95478b261a6208ecf690092164c2cd86210c46145c02c8f810f6a028c1ff845d092604725edcc4b18d602f428a85192a8e0d14264859b18963da42c983fd089e18543108bdb09321a649a34bdb89ba2f6aaa3c07f01064aac5ed554583d6017a19fc0490c42145428c8083010201b403d8167067e0d12aa0cc4b297703cca5d8c6aaa171a6426d433f85ae1884306833f08ce057c968812ca9770f1c05d52698a2a14641c2950a837f06fc63850418c62) (ReplayFast.packedGroup 6 0x218c41f843d097a119446f88f111ce40243b487cf1f56241c79b84d091bf2e7c431883f087a011c5d988df210e233c79b8bb097672e7c4318bb3107e10d4024862b008e2ec429985a724852ed625386490ccd20fe5d98b9f10c601140248469094a217441f884d0c5640525d9cb9f10c618f45d8c85d107e21344298bab8b623eac3e6878f28951d863b0904c974f153c9a64ba5886e48625d1c04500923d44848860b0c2e2e442798468973f01d4022804900f218e47a88b9d8c2e196425e8468972f16dc8534b958c4a11aa5c8c04500922e3e305861708d52e36109801f003a05c41724b8783da0dd48e8483982da20e25c1c39b08612dfe055816d19512df66438d4902f634f25bdc1511ac12dd6111887496e7231c31b88ca96e322ec31b88c096d716c42dc888496cf18ac91f4ad784a63f9c0ec49a5918222b415c89168df7452417486fa934702ac40e499384fa199248ac045009212cc23249118b563f6a31bc6372899242602b80530b46165c129490581de4fea1bec37d1f3123de01d804b24e9238e03e808124de02d2469c7c121de0d8a403c14524e51d6e816818e8ea3112422c86268def157c2e485b10c8a3fe43ed91e72316411491646e782ce1976280819a88e7001419b86210c1a11a220dc6150c42127c1bf926c869f057c0cd41bf82be4aaa093c1272a0606fc06f812701b22d9c7e98b7316e200144d2819d1706147c1a78b7b0a6e145428b8a50837f03640df8b90869f0fa428b851925e506fea958126833b0e346014195864e0d3209dc6f70261049e0728c208147077c0f881ed014500166258005089e31aa081c0df23a64574396400596520012051c5150a3606f45fd40099e7e4a4a002c00503be002428a851b037a54645fc409182f640ea002cc4b18d611740028ba701464a3c0048091037e312c6358f6918ae039c8c1810317b2049c8848b7e824f00140518c4b18d63da48c1928f174e315c0738009012206fc01e86ab0d9a47448ea8bc101fe42e2048c0910146312c6358f69000a315c0738009056e460c28a85170a323e041be83d9068a117426483a5078e4a3c5d3841b16fe0d3c0c28751100e1aba048cc4b18d63da4051818d234d00166258c6b1ed2028c04880a3000a13a40048c4b18d63da48c1819d037e054c28a8519027600f4355806920521b343a18195068a01fc4828103184a049c8d08b7c824f31340c291d523a2049c00b8bbf04ea0d448ed951a832b312c6358f69014613a41d283c716fa0614a8080ae8277028c0028c4b18d63da422e927c823b1aac814872c800b00246258c6b1ed2460c0ce81bf023a028c0a982b70a2a146400283a5068a11740ca813b069e017c2378473246e2e52239c1bf02a60adc1a7805f0106040c2378bdf136206145bd847522a62daa09dcc6b18963da48c18009033a146428a8005074a11740ca86e7068a020c03f81bf023a028c0a982b70b26166c884916b016e0ff40158473007a040c02f8bd508de11d409d8bb088e7054c28a8ba3172e2e1c1ed93010d8a1d6c35784ad096200fc47184730cba480a373c1bf0146054c6258f69120a2e9401e805e832b312c7b480a315ae45ac4d24005989631ac7b480a3012231ac6258f692306002408e819d000a06fc0518153056e0654373834f170a1aac814872d11a611745d148d39ed211741ec8ba5172e0f6c2f58b87173a205607790948dcf312c7b4845d078e2e945d183db22d62e1a0cacc6b18963da48c18009023a06740df80a302a600f435786e7032a2e141e390210aae264a0cac0a3030a0652396c17b25b90d3e01e803f00762ecc5b441bfaa322e62002c0a302a6312c7b48515037e2054482841b0ea21d6c2588c550e5a46bc002834f0aa623dc26488d2920b11bc051815318963da4626805108ea2efc0ad915317ae040c22e8ba4820705e4081481598963da4051809181aa2b5c4d2809125cd06fe0a984ad0eae1cec0df80e701ca2b5c6268c1b06a63f4c60841bf895a1d74487929f189906766258c6b1ed2028c28a85170a323e041be87b507b20d14237845d074a0f1c26481bf134a06720dfcc6b1896145428c837d068a0f1c22e8f6901463164274927d12222df20cec153095a243c3af8b7d174a00ec0c2880700d104760518153189631ac7b485150a2e146462d928301ce04747c0837d0f6a0f641a2846f074a243a08ec0a302a6312c6358f69250604745c18c5b01ce460c629805100761aac366800908ba017c5d5846f133247540ad80ff0275047662980510146312c6358f6918b6039c9418153230611745d5803d037d00266258c6b1ed2460c05185150a322e3408e8009033a319462d8b832506039c22e83c717560d1401e837d18a601440dfc05f0d5626643668c4723a62f720cecc4b18d6047400480a3171a3da48c185150a3211740ce8c2d18562dd45cf84e901ce0f1c01e834506fa30a4028805f0d5611d43668bbd23a6311c5e7419d989631ac7b4845d102a047400480a3171a460c0df8c6b189611747b480a3120a315c5d38b7f01ce44240ce86ab184a1b348e9490598d6312c22e8f6901460634330890509d249f45be83c7221245ac93d8c2515ae040e081928c920b31ac625845d1ed2028c0ce8a4b01ce2b5c264916b16f9205628a8517007a2e9c3308904837f312c635811d0012)))) (q (q (q (ReplayFast.packedGroup 6 0x1f1478c87cd0f1e41142d585c90002190444688a51152157c29091590bde17b41d3823127f91e5e474863d0f2e1f1478c87cb0efa00047ef889726d2226a3cbc5c928f23f34474863d0c1e182c3e68789116e12cc45a90f509a612641a388bf11761e5c45e48e991061f1478c88e78b920004a3c88951fbe22da470c0010c8a226a46dc20d29951a3e178868e91af0114023864105fa3d0a467c2fd10f522e67fc87058e0a47d2459c4f9079d21fe44486371109217602380490b7e14ca42bc5c90bdd21160268ba890670bdc924470982f605e464846eb8c62423a169c17702da374a158c2ef10250006000863d0c8221fc42b82b10086011c375830505a62494463884511410b4e42e82d3050620ca375c0010c222e322d9c24f1f060922000c85710ba1c242d988ad0c5e215c384885d0b6622b4000888311ea10dc16986eb0c8a01d403b88c1134a0b2492782630f7230c43d745b38b660b4a384c6eb10ba0ac438482d28dd70004441885d008e01242a7934d0dd60b4c7cf855f11d51bae02480470a9e4d3442b86eb10b9220e0228049087a12cc234487f90ae0ac400082d3008e012403b807911064d342b888890b923f34a3c887f21ea2202441c88505620e5442b82d310ba17247e28883286623d2441c04500920b4c158885d10ae4604252855f0c5a10f42348641282e462c7d489a490af000403b80790c6e15cc169885d0562011426590af0c6e0e542e487531f8a23aa3a9c55f1e290f8e2e49478856300040228043008e012403b80790562236479b84c907c6241a158c00105a6011c024807700f20ac434888d50c6e4d3446d85710b563e7c7e588d121ea233a35ac645008a01242328915094a2344a3686628d23011402180390046011c024807700f23cdc2648465079e245420284f9083a15cc1ae8ceb29423c5c6bf8eef1df6052c06f856725750ac600080450086011c024807700f2147415884c907c711941e784f90ae6406c78b42b18c5a144416986450162129425982b10f6e48ba158c8d105a63c643a9843720021a4435a82b1116502c631680450092119426588db1f3e16c433988d11f961f3421e88cf0f1211a487a84d30c16235ca548498800321741f1800111660b4c14188c52252228c15c80b10c5a528a140c2b904c60a0240cc04d21451e462b984330be7010c0248ced1de20eac78345b391820a0c89488ca87c702c442e82d30b660f8c252918087c718b41698045009217cc4708791211e3e7c3e288e91e3210f4234860b103223ec7ec83e31171206603a801f06b643523c8c2d3008a01241ca88fd0c7211a421e88e90b923f122f9c04500920e542ea8fcd1f8a23f4474863920c116ce16980b110ba16cc2e4855f082647b4a0b421b8bfe3fe2058c0b100020b4c0398043008e012403c85f31496241c46c863d0a66169c219821b110d17ce16985f311f218dc47e87078c561e4444145f385a602c40008073008e012403c85f30c6e18f429985a708661c1c46d887d0c561e4689a87c51e32505a383c043008e0124383821b8b92104c6708e531dca31742f683a904361e42384c645008a0124315911f0f961f143be8feb0cc61294234843520851c1e444911f0b92104c91945f38162000446a807300ee01e42b98b8281630004169807500e6011c024807700f2153c9a688d511f2241c219841311760a0c4639129114a0b2415c8eb280030b4c83d80471e6e000405885f30dd7157c48545f385a6000405880471e6e17cc2af82d311ca2dac7e545f38162153c0238f371f3e157c475914d04b3155c48040b18a9e41ec0238f37120e245c31880b10aa2244c8a68f2711e102c683d8917008e3cdc48390db11cd000603b8079008e3cdc2b982d3008a010c6768d810002241c2d485c920f6245c409817f1fa10006023807700f23cdc2b980471cba01146c0804319da41ec00080b10be619044d28856816301146c0804319da01d403988191e2e06149558e3280030b4c2e48645074a08b431585ab107e47d47d887cb043e03840f482590efa1c2438386650dd640a400080b090af01d403b82c91d7d20fe315827f04fa4aba169c83f05a623745d8891920f6011c79b890d0c5a01dc03c85731232246c5cf8045008e360472e91f50f961df44c98ba28be701d4022804900f2215a169c83f00ee01e45ce86370ae624645cf82d304ea246403a807711860b2415c8ebe85a701dc03c8b9d0c6e15cc5d8883f1232243431685ad074a2e7c0398043115e2e8c3df90450f1e0b4ca6888ff0866104c66f888b043e17ca5d8c83f176224625cecb9d107e246448d862b173e423c3e5877d17462ec632588c2974722bc32080450092198c33284a5056e11a43129522973b20fc48c891b0c562e7c84787cb0efa2e725cfc07500e6011c024807700f2153c2af934d08d92e7641f8919249e230a5c1c43308263c1a42bc465240211aa429c043008e32e2426cb8307a921160d78cb6907f21745d1883f087a2114324884d094e10d45cf88630c5641c48fa88570f9616043aa877d08f620ca41fc04500922e745d1883f11be213423486290c7a18e442988630b6219cc3e5877d176221145d9c4a70c9248ba5d8c075003e136485b4b9d907e2e8c03a807920fa12f246fc075008a012403c860b173920fe5d18075008a011c0248079173e) (ReplayFast.packedGroup 6 0x1e42d591f50f9a1f143c78feb09820e442be8fb10be2153c20286bd07f91ad600f88628c6f10341a58ef285a742ec92742b18072000444f854f0aa64eac44c401f803e0b4c158864127de450c30c8fba85631ad44548637114a41ec15888a28d6b007c03a804700ee09d435a86eb1c9609f41648ea88dd709d437c46b584ea007c03a804500ee1bac6b446919d2233241118e3a803f0c0c00f42598abe09621d4c6352281007e17382d3203a01d40398043003e007403b807920f605dc1d49259114221d45bf88a28753007c169901d003a05dc83d87e5075219c4021804716e6231443d81af015620e464e43a98c6e09942f9869107522352348c5f304ca011c0b683a910fa06bc6e945f3800208341058870875305b491482d485a700e4169907b11b90b4e01c82d3115e18dc4868043008e222c0d789a319750ac61d282b10c6e01cc03b80790abe1e42169c03912320ac431b890d00e601dc03c920f0ae610cc46e855f0be50ac631b82b11016000444b803900ee01d4039807908da010c83d88d509962e4481a825f110a239421682570156102466242b18c6e000403a807300ee01e4158889b238615cc169907b11250b4e000855f0086132c67380ab10e10ac615885110b521734409907b256e23641738395270a221a158c03905a641ec15892b729a2157c17388af0e1a222a169c55f256e534417387f30e1a1faa158c07700f218dc2b9800100e6097c158887d0996157c12b8e9e8563007c00e901d02ee01dc03c86370ae60ac443d816d0abe132c6fa42b18156132ca688853035e20b201cc039110e0b4c15886910ffa0ea435a81af0e0e1e5a3fec25710e91a461d482b100e6000403b825f0086011c3fe88751c7633241118e9105fe1a4445184cf28511ff6039800100ee097c1d48045008e1ff471d8d5b04fe3a4417f905b1d291ff616983a905621ad4039800100ee097c0238f848d6b01cc000807704be18dc0228043008e221445282571c76356c664888304fa3a44745831310160614703403985620ea431b82d3000201d40398043008e01dc01c82c904be1ff417f86b5110a229412b82b91d0e38dc1118cc28d6b0b4c31686b504ae4d8c43a46b585a60c348fc40398d6a0ea401c82d30bae0ac4322807700f218dc2b982ff10fe01cc000825f11022dc2441c0450086088c13f8c849103010c023862d0b52157c71c9221198e3a3c13c8b7490ff0b4c12b88768d6b01dc03c83a90c6e15cc32282b105a600e402280471102095c43f887b10ea18b42af830b0d6a4dc413c827b1aa9220615882d300720004039807704be220443f94a510f5220603b8079075218dc2b982d3007222045b988a506164842440c0470abe47e471c830b035e2282158c3a905a6175c01c8045008e0c0c46b829b056e0ac432287fd16e221dc31685a90abe095c91047fd85a600e4186828310f6502c5b942b191ae0b4c2eb8887117e2324158872087531ff41d4800100e6011c03b825f1c751ff601c87fd05a50ea601c82d307521ff612b88888ff305fc6ec43a980720b4c2eb80450086011c02489170c8a1ff46ad8cc90ff222241048223075222b4317827d035e48845d3890a87530ea416947fd80e6000403b825e8ff300e42d788888fdf011c02493d70a62169c9bb4797808e392c17f879705fe010c0238cbb008a355c00f801d02fe05dc6e9479785a61fe4a0888128e0f010c02382208df301d403b86eb8df20b2437546f9808a011c13c827b1aad1bae02280471c8a09fc6b146b584ca464a348c2d30412175c3f988a1274a0c2c80c86f88753175c01c88d711823d1c46542d385a60ea40008039113a172443886b506021a4235ac00105a621c42e483a90c8201140238f430d23223c3908890875319040008045008e0b9c7a1888f11220a0c44d42d38002223401c889d0c6e225c16981af10e10b4e0008039113a21c40008043008e0b4c7918893196e1fba169c00100ea01cc00f801d008e01dc03c82ff11220b4c8e143a7808e01249dd42318616236a01cc23100721f1478c88e11ff108c601c87c51e323f7c01c87c51e32505c45f4039807247d47d5862b008e236479b8906807300e42d580730086011c03c83a508660e9c2098e5319c208c43e6911f0cf2088c443423180e601e401c83a50866010c1d3841319c2012477283a9008e394c62e85c90d2216ac000878f0f2a17b42f8854f0a3e4d34483889704624562348c4130b56000402380490fb61f5c3c786a30bda17c4375854f269a225c12b8884874f00e452580390e0d02c62098f028073011402180390046011c024807700f20e9c05888830d22119435a8f37079e15cc202841d09f252841ae8f171cb633ac6bf8eef02963bec0f680df25751ad602280490d22119425283a70b92011c46c862b0d6a46042a7934d11a91a460588883074e16ac2e484c90ffa23447e8864f1ffa05b417c88c511ae228a058c3a70c7a1a44264845111b202c446a46918c820e9c022804908ca245425287970d2222a479a88868d2318f48c0869111a91e5e3e28f19282e17247db88f0874f0e9c3cb862923e91e5e1d385c928f2220c847862b11e10e9e3e28f190f9a1e3c2d585c9008e01241d3934d0c7a153c44185ef116a095ca0a8880874f1e5c3e28f19074e220c47348b58b920004a3c8894874f)) (q (ReplayFast.packedGroup 6 0x22be0009430915b00049c448a980024092452c0011e99228e00090f8914300048b744458002111244fc001212522760009026873b00041ce489b80023f7244cc0011ee1225e0008f62806f000401b40878002021a44ac66f02e520fe66a821f1c9515ee310857b00091ede927883f0f6d224e33693f28263051c09847818b9a1e023f2c2b30fc91e5e0b38796900f041c40348918c4a3882447c62b295522362d493ac911718b4912442f8c9e10ba444c63528c1218e2d0886288db102423648878cde43fa37dc20b0df522160ac819a9107056495548818c5648d2389c3070e250a161748284801b050c006419586d20652024c641009121fe122890488871964a7e44398872535219ac443066921f62e48ac290f7035ca3548778c82440a43ac64121f90a76320829c85471904151429f8c820a7a438c641217d09de2fd82768f0316bc3c0486f8b2e50ba431c591218d217632d923c8977172c25d47118c6a1c42429c62d244d0a1631a8284907f18bc90d48398c5e4d8a416c1492319048602092ba803b16b4990401380020e3c1029026801b040409040078756003435c80af000e004c00e4829821a403a3f7c2fb05ee257a1e9c05300b21fbc1fd84df10de014c02c87ef10260f4c41e94c510ce420c7d490130d1a216c2e288228d0f0bfc34348238cb64f1a3bcd4170ef214821e9c7ef00b2014c1cd881307a6207603580250169204e2c4858f07f9202e305860f093d1ff66588e230756385a3f9c15302a2199a3f7c4e100b2014c3f5d4ed10811f9611a81e300290a8632082a082b7121488e413d82b604e409e8495022d1ec63de83f726451e5e7f484bc823b00ec08e4791829a0614a968f7a8f0f3334676866119c50d36363873f0182004c1a6476f829a09f415f472d864e0da419e470d8076035c350470782624ebc18746ff8cde09a492646f980fe01f42b846b58c92172c1a585570d5314e43c383dc8cd3179486045f381be1cb22b7c03d0076320228ec5cb0f1e1d3420490e888db0e4c2e583dc85830b049508136875308e411b8e76874f343c68382351a390b46209904d1fd61dbc4a342258b5e082412b82248563000430f839d1fe5098613182b9075109666b4818519a9075e017803302ed01e61b9833880ef293c5018309142900860bd802080eb190413682a280e70524099404986023d0a023c7250e4e1da43e88ff7098d0116109824a80870ab49494039a2ee008e9c9831e804300ec06f92cc803b01041d583712195000601c8023008a00040eb88cc800300740228261297219049f7831100ee000401081d500e614740118043008e01e47f3856f0092099c44888c9119e285c2a981cb197e38d410f8e62809301cc00e88bf008a0984a5c864127de3f9c45e82b705ce1ad431885b1186d011635a80730c62000403a8045111e52ac43b4045808a1ad412c82f100910966024804504b21ad203ac0450d6a01cc31885b10002226c45f820d060e412c17888868093011403986b520b21f147a580490f961df403a82b700ee000401081d50c621dfc32582b10cc90126000889b0efe22fa022c0450d6a3eac0394045803a008c45888c90c9600044488039119a01d415b80770042075435a80730c621444320804500921f343e587890efa1ec49b58435142e4eac2a78669094a11a203ac01d0d6a01cc318802300020114023829b00ea224446494ab119d01d600e8047008a0a6c17386b500e617cc03a801d008e011414d82e700ee000401081d50d6a01cc318851d007201e4168889f111e226c2b993ab20b2507c44c42d18046000482d86b500e618c418394ab117d01d6a5882d080e7008c03988c900460004039889100920074463887b008e095c2e686410a62153c35a862b1f6101ce35486b5003a1904039888510ba21dc43e888700ea096617987ea80eb1dfc80b8f1e80e70e9c35a82f10d520004010807703aa1be43d0801d0c8200e403a807300ee01e42e682570bde1fbc2a7846d120e4eac12c46f98d6a3cbc351877f0cea18ac45f46eb89ae0d72354c00110510e9e35a801d008e01242d3863f16d5075e13388c28047235c00e401f84120bbc9d286a90efd00761d3882d003e000402280471fce1be40eb8023003a227444c85ab1136191c6c0883f1cb9075e02380490a624d94297401d8df2008403b8001074e3f9c0eb86eb00391be61d38fe700ee01e42b846eb9dba08ec7424023874e3f9c12c89130aa2241a00ec01d00e6000401180cf1a3e008403b8001074e3f9c0eb801d00e6008c067882d008a011c6848d0119de08d413f827d1a2234641888d148b47168c1e846bd84ae4db21d3c82d074e1f2c3be801f0072246c31988c312320ae43258b9f0cc90e9e01c801f123620b431994dd1039008e01c8023105a1bac35e88ff1116007c01c891b0b56000444f85cd1e6a4d843e6890d0f1e17c42f784130a9e0e9c46e46eb8072000444f825711151af600f80390046246c000889f105a01d40398043009201dc03c86bd11ba10741cd83d1111616fc17b82091e6a1bfc23646bd804600e40008073008601dc12f888b27ea2072011c0011052008c12b88228047178492088df0bc200740008073019641f441686b50c66011c024802311e2225445b85cd24fe3ec45d388ea804701dc000802103aa20b431984370046) (ReplayFast.packedGroup 6 0x2dae0298b6a956724545594cad995a3c1c1b78ef2995b0de41b58efc995707f4101829a990f3d3c0de4c7b98f6037c0738cc498f732ac0718e0498c3318467d80d7195531de63d8c77190d3276209840d143d31de07180dd18ed321e65780d719f931ee06f80e701b231ea642cd8d1b7233cc9808db6990305440a28d3498f303646944c69a31246146864c658aae4ffa631c14b28b2063a630c0df01b231e262ec38f0979316e2d5862b2a4d2136426843298b314942e14c5381b633f2628c14b031d2a862af855115411f960a287e4989f036c0708c76989b040409a4333a12e0d74199846a989736046188dc485870dec1614c4781ee10ca3a5c1070e9530de0a5817925c6474a618c4bd08de30be3cd9171036130b61c0848902ba12f2615c041219530a623a88ee91b70b1446d4c258b3e163433584d1089e446a60ec66d09bd04ee1b8832702751ae62c5859b07a11abe3648194815f038c35086af0d821ae496c8407015d0a4632082910c4d306e027804b19f1079e60d81e703e2078c73641e79836397c0f38e88983707940f981ef1cc5306673781e31d15305e13d827f1c79304e0c7902f017d30468dc872c981f4e4c05a85bf2581301e45a838f21c5301627a83bf11e12ff60fb81d48087050c156804317f74a8415f4bf393fa0c344ec4bf1926602ac4e6479d96fa06243ce4b2d882610345964bef8cb6127a5f5d13d28e9230e855888724aa230a5f4c181030632025beccad16f9003e11b800e97bb08e4159800e97b73c0c67483ab1dd920fe68983db1d311a460f581ef1c75001e1b8800684431a44110883e8ff31fe466445d98b7208241cb85d917b61e543b387cd1f2a17e489a4bdb8c0617dc9214bd9839622025ebc6a323e92f567f3856a979f2f1c5e789370612248a5e7cbc7179e18647a84bcf923e0c1c4914bc784d224925e1c7fb05e2206a5e0c28b1ed52efe07a9396977b135c96a43ad8b5a1e3c3a383ad26ae17b2158c62305611a3e105868e977719049f84bb18b725332376c20b05e23d1a0dbcfbd1fbd06d621e84b508d102b6086916c8003014c0004061801a1b4435d86ed036e06d4030801101592ea60d181ba974f184431284629747053c0a981551a8d2e7e2ca859f07f9027e04c809f049d2e7601e91a897230f1c8d04b8d868a0e94081456d81fa0e3421645298a5215b2392c08128551afe105826502da0b5439287690d7d06a60d481d8970705e46bf4b7faa3e28725bacdc3055a3af25b9c08508652bfe2748dec86170c1c1858afe96e32b446fd4b6b81de021a5a9cd631aa235146488d591a6e05ec4654b0f82fe2112585c0ab13892b46496816d14292b3e07680ef06412b0e1cd85dd07f91dae3b3876b0e8e1bf439383af274a179c9d34ac180ae07ec0434ab59afe05e47184aaf8e8e0e7c352801895473cb42c882e0953f06940e04a998236189c8758176952317342e585c7158123666b58ec119ae062c46c4a8f884610840434a6b8b1e16240298059080523666b58ec11c9a2364535401f84ae007a53fd1cd1e09263e4c08409131d29ae13f893892bf0ba4177895f0612255228fc2230a3e27224d7c1d904a5269603f808504bd268e66882211d45264e6ec8ded0bd637f2482c2ef1209246e2c885892a5124664f4830d13a5245e48b8b2116120c1c5674917922e2ad41868af2922f0c2c1848aae922b0c244f3491386160c1c50648bb91761f5a00ac16d0029243696792d102ed242e958802525c1241e2bb84c4920b082c2dd937c920313041ca8a0e91773cbc1cf816d26b2130c2c288ba91ff391c753827d1ac900661ca85ad0826006426248fd84d606f247dc1cb1f2511c63248f970efa451c29c84710cc523e62e992228e9304340b84739a2261d2480e89f88a4718b439c877d0a4619940d582b705391d2617f86830e911ede15c864b0ccd1d263db8749203a26bc17a85af203a0bfc95b8f2316a62ce42098395015623e49e28ad10e8a3fd47f58fc08e931d243db8275203a0bfc0d78f2323fe2cf44da9255012a070465b4749a03a2c2c3db901d05fe16d4a648b0f16123c8c57f896d072a02ac2af841322921d241d747b7a03a2a9c3db94c915391ede80e8a7f203a2a7c17f87b702d64da43dc839f1e463c8454747b7a03a0bfc7fa91df14d60ae431a85110abe4da43db93a10f7e10dc551878f15324fb49048a909113157c44448f984124ed247ad0110132094a478c083220923ae2d6841327ed23a6872846691cf0a4c0dd480781be05ec40348e5853a09ac0ea47e58fca4afa470c1012529237e07692a28e3f038c97446bf82da099417593590e3e4eda00cc4ef02f64f12005c00b003201a4395833c82774b7c1d586be802b439c46b400f83c6005436280bf001e004409d48dd855a04da46dc31b03fa0a7246cccd70446393246bc7dd0d2523561ca9245211d234631c8468919f095c9c648cd825a00c40dd48cb855e201a464c5ab22f250522e7c5cf1f6d231e64c8ce308ea3372462c3850859230e138889a918303d412f401da0121d9c3a3801c917f0d2c23648bd82d640f245dc60705a90ec601d80410b6e0ec23a5c147055a04c49508f6c82eb194c1a585d1072e10dc3a583dc800300040ba48b780023ee245ac00126051096000842485af000416b44ab800212aa458c00127b9))) (q (q (ReplayFast.packedGroup 6 0x3b7215ec5890579314e6348c529913165c2c480fb01e63222694ce9b1cf63acc6dc8d391a51350613e8042801f036c0074d3981b6051c0074d3585660abc7564ca59b6a36841558dac991334e488d4333994a13cc69a8d41194a13cc1288453066632226a0cda7194b0ccc9058db3194a13ec1998ce6994b0ccc9058db306661e5c12880bb1949339e7178ecd02fa37da644c0bb0f3902c649380b11259263e0be81791acd0cce4c784b909f6135c199844908a6116422b8c8902c612949c98d4b0f86339c9a6829903fa2332673c17514a238b462ecce71be9263e1998163097a3fa486f856118ba094492e845308b2115c64482551b9619b49c98311280a186430a869509ba35046a790c90c761a0467d8813048a34d45288551131e339c6f28d8b1bb5339e0bd8ce69a9f353c1f885c3060a0a649a64d4f9026427c66cca511e2932266e58c8909f613cc6ca838f1b6d32be22c8d48993f332467685eb19c132266e5833302c631742298d9486670ccc2798caf1ba64e4c18a8255089e114488e831105fe0c0c7f39195191234d42a88a5120a2353c66c8c9f1b170ab46c54de19fce46526efcbbb21c134d64968d351265374e19984f31aaa32bc6e9830325de0c826e9c3331b4f13cc7f48dcc9a2b369c6ad4caf866613cc2684333995e129418a8d1509ae12e46e9863921920ccc86e939316fa05d268accaf062a09546e58d552726374c31c90c909ba4474340914b19f6458c7a883110c76195c5c787b5102621fc2a88a511a12345468f4ad78bc62b5a6e9ccaf27260c545be8db287e30fc4a6b4dcd89f646da6e5c38b09f2372647884bc9b6f3f9c85983209b4f36042f58d74995f369c27d84f9097232ba6d9c933124e24ac6d4d087126932be7f38321216636520bac929195e24ac0ba89309b4f09446bd8fe71b3b46546ca4cd1828a33a46688d2c8dd307bc3744d959e063a842f58f149af70e2c2194d7392fa3c0a465c8cb1c4d35c66ad85eb1b01232e6dc8ded1cf6232c7594d6d9bd635c40bc8e229ad7389c6ba81791bd935966b28e0696fb2df47174c9d9afa38bc0bc8df68753264c45a81791ae90e9e1d483a7193a3a4a6b2cd5b02f2376245acf611c0d218e6aa8251097a22d41c3841705ba42ac4314d57925e355c6b0c55f12650a3614690e09abf43dc8f04d57926624b44958b67126935068ad886305c934ce43a8d18813b17843368b57013a032c2c7802f29be51ec6994d3f8736426266ccd6d030a3362646c1471919168e2c885a280bb093c02e85a2999f09a4a324cb1830e3782652ccb1194a333c0bd8dde994b05f465241a99eb606a41504cd39aaa4bba659ccd31965332e6a18185194d32be4948409124d328e4de825713a9322e6578ca3191605ec69f4ca382f206146514caf9b9232bc0bf8cca9a77162c2cd83cc91fb23f414f4d39889e46ea47ec8fd0535327611d8e60993718ac9234b018c92192c3238b0099073274641840914613236157800e97d306144be426b84d60a82598d0df16624f6a426c84d079d2df682f8d4102f632323cec79d16fa2fa464d8d38993f327c0c28d3a99a74e6466981851acd355604291c889e32d6463285ab09e219e26a7c17902f6323a5b6d05516de2da685a8b6902f22db26a4cd490ea1352e33685170cae3d7c6a4c28f1a31351e3da8b8e9a7b08145b54ca583123292658ce0d1962060c6e54d3592560b444934d338bc247aca3e43a987520e9a68fc9271a3b104c4964b3f8c664052598d3ab06ba00d40ea4b2b96562cfc59584091661222e498892f125624a444589329a0318bc3d7952e9967383c6a7818b196532ee2af8557166932066408cba931f384c6808d9492fb263c209840d12f9345668a8d4f196605fc6e648aba4ee22aa1b1c38106c534660b181109a2b417c6bd4b4383460702556c5c916852aae6d38ea70566399a28ccaab081a2ab2223c4470a320d12688c9bf05da273a596cb2d1495343e31c846a96c331447bf91d28f8f16ac2d787c696bb16ac919912496b32d745b08b589a0b0144027804b1a09337e04281c299bb0e3c8014c89a13a0e3c6774b95807a010401d8c888f232e543c84cc7890209447b24cbb997634cc0a38d46990732745114c7b871e15cc99780810ac12e560728c7a8f2331ec07480e1195d1c363868d7319be1e44728403f807a00fc01d8c82909b0e2c4264b5787f60e0466e4a51972a294c2ab8a508ac30e0483b45598ac215942ac8b568df7331c0f581f31cad15464f48a0713f626f450285510df515ee306857a9a1b079c3744d099a123aac6d982af1ce934266848da905563672684c2ad056639a2683c2ad056639aa680c2ad056637fa67eca5514a653bc5284b958abe523220bc6111729104620b84111445146628c904899f7269439284bc99df15c42b5820127b133762f083ff07f60e841b04c6981ca31a266bc5e30421314e6298c689903052c6404c5381d2314a668c08b1ef6304c372825724b5332e6a584531c452a7e54f81c10a36189a5c3c1eb03e638e2386cda91abe3ac47578e3f170e332a061c70d0d82030a663ce4103da3ae2662c05703ee021a0a7c14d029e3ad2661c0e301ae34a265fc03d250d0b0e0f982c296f72e8c5bd4c6598ca292a63cc0e718f132ee0a6814b0286364265cc6d10d764ba265bc0e71d35) (ReplayFast.packedGroup 6 0x2cda01cc03908a61122090ce41024105a61c7852b0ad502761de88c48073027401c830121de05a41e0909125162d5c429421f871e1f0a0bace33131e32c46a2409d82d24e4c10f403982d2087c07a830121de05d43e083a302d20c040ba8039013a4d3c285409d8f8218548778dc9212202720bac169043e4ce40ba80390602165a0bac21f02d203d48d080390602087c709850b190643bc2528d6d02e911261808f1287470e8c1de8b8e8747351c8c8421f82d20c04877821f074647a45ab83c11b950e8e10f8169232e11241d18853860243bc1b184a5099e200a1d1c16926f605a405d8169043e112401c830121de129437c83a902e9087e18090ef10a60e2c10f8d4711a5087e429838b060205a401c821f21de4244945886f0bc20e8a437c30102d200e410f907310a60c040b48039043e0e2c2168597a1de3434252859690a700e418090ef0a1636721d1d4eb074602da2cbcc9d1c4111261e088a68073112418090ef25a605a43cb85010072343478e8597213243bc66c4039862a00e2224c30121de214c68692d308921e5a429d17702d119766848d28895703945b0421f84a203dc2854169843e05a418090ef1a1a41ec7a784c90f2e355a0b4c3012122087c43781690956142c20e9080895721bc9f18169043e0c048778d0d1e9e424412884ab01a2032c85e869f073600bc5c794df171905a6437821f060243bc6868f4f094a4f8c429865d10de087c18090ef1a1a3d3c25293e310a6016c43793e3189e0c0410f909121de34341288d5509561a7c3058617171e23a43da84bd29d605040b494ff166121be10f830125a646ec78e4853a73a222a255c5e110dd087e18092d5043d0276128809c843f087c255865d1c260c046f090ef06c6129426590ef100753b46e9465d8602424467d44ab8956087c70983010a162fa2255c21f02ce03e432e8301043e3c7434d8617062a1624877860b222203e47098de106c612945c788e9066e46dc0b988e90f86214ca76852d066607f440184aa843f087c723821f060212945338dcb089e359c8778f1d0b12427c4454a67843e0c0487784a50d363c7418f83210c16185c2c4816911d212f4285842d00fa510417e829302e63ca4706421f860243bc1b1909125a645cc3cb85010972365466e90ef0ae207ec84894ed074e3a846748e59043e299a709c38b2915378684887bc95432a844e44dc9871637226e9ca39146e53bc51a4dcd81c2038c74d4db79b6e1a6a12cc2591c21372e1c584ff1b91359e72688b4932b41444c8c7091ace3512429d4ed066626544c88b0110a536de78e861922a1334677883ab19d931862d585ad1311313e6278c60916706240c38c90914f13fc214486399a236fa375c14b028a34da2bdc37506de3b7a224c5011b290cce6fb8d7d02fe33a2180c3330af604348b683010af6114c22b88b31ba50c06aa484490cae0c041c787c31b9a36da180c4490d2a18642bd8333021a0c04126d19f04990c062bd845908ae0ccc08681630cda04b414c853102e205cc99683010b851126199857b08921bac43a81728dd715ec72483328af70ccc43180930af613cc12880b48af70ccc45388630af6372c68686570dd645b263dcba90b491bae1c7866d0066046c31e8c7b0dd639426e5c33326f6218a453c33310c6229c2798cc784a241ca453c8a709f20ccc431809320ea3652453ce13066609448d0886390c637846638863114e13cc26e8dcb07ea41ec7a793db1aad36065288d8119d9229e1998cc71c7e135c0b99367114d38fe1998cc72686218c1e78f4f253a0e1c6e692b51aaa12f40b49367037a38fa663c863198e37867f38d0c998f331c26b83331f864b5c2798de127b633626f0cf4f10c5331e6f0833310c6446426e8fc31cae0e2c7a78cc721ba41ec6e58d579aae397e5288ced1c6636060c28d809caf17841fe8fe728f539461c7932e90c7218c0b983329c9b327c0c28d149b9713ec3cb486390c613ec26b8fe709e612946e54e479fce0e3c3e18db69c831a4475f48a79fce425440a90a900fa178c10988a69b974f8c0ba48639aaa372c26e8e4102d24bbc17e901d09a2218a720c3331b961e5c6aa92b5203a3f9ca02831d232a182c30b82fd09a211ac9b387b5037638fe37d8ce91c5e36fc6be8cad23a138f606c80df18f938e613780369c6b4ce41904e238c66491a70bce271c0733840c28d7497d338bc6748f0317d235f267ece0b1b2e0abc701433399fa13cc70b83329c433d3c4454e179fce3434709cfe71c1f3d3c66c4d0d871e15c4100930896632cc445a8d1506c6076c01e8cad1a19335e7f38cd69c1b32744454e058bd63b925c6c8ab19da38cc6c08b8d1bf937fe0bc81871bc537d60a1814d1b5937ae4fb89bb05e227aa6b8c39b267d0ea645a8993075205e46b84de58d2230626edc5c70b9a27826e9d53708ae0f3a6abcd57125e16c449a4db38e4a0c8a6d3d07b0609313e0728c4e9b17088448e4b5396a6362c8274d4382fe060466a4cfd866613741cd85e120f63f9c8ca8f4f19fa058ca9b845708a615849e883ce99fb46543cb84a514a233f46c08dfd1c6616a40bc8d56994f350c0c58ca69b172d4c0bc8d67830a32a26a7cced1b0238cc0818dfc82433afc7528f071dfa3bc46e2814701d204826a5c14502a236b269ccdc51b4a17ac6dc4c698bd6)) (q (ReplayFast.packedGroup 6 0x104c0c746eb8dd61b0436b8c8502661e6c0838d4496c3373c6a88d9720a630c2048cda51bb233246ad80911d351bbe190858d8dde4d6c14982870c7e16348a7498f970637ea38fc0f11af50d46193836906a1063e3c88b31131e063c37186e50dae40a438f8d371762324238fc79b1b1a1c7c64c4b318f2236e47138b311bd9263e6a88cb51b9e263c6cb45f388fe13843368ddf112503065b084b720f2030219dc4f11c6503060108b6107161f8419d8d7b0852035407883d9229a17cc0604991822e224431340c18042113c25b845314a211bc71980c11b02122462545f3889e4274268433b804210f42288f4f0676384c241865b07d3294478b433b8042114425b833b090a122c639937286772d841c580210fc2114c1d2844f0676313c23783e88adf29446a743e98ade26442f9433b9e9e0e942378d271cc20fa48a6833b1b02396a2b7c56f1b2d26464c8856f19252d86731802116c23174241847f067e22d422884531c262e4a5cac17f13252d860108c9f18ba120c23f8d3908a212d425b84531c2634544c9817f18611d0e9648a5e8d931e6c1a686dc867722d469383d91c190a9602886ab00d21cc43a1833a83cf07b40f981e7054a38da060cced1dfa3bc4698819501161b24060457b8af607c40728051172a1a84355873b0e623bbc19dc32706760d422b7c56f009a32d46a88e331c0e38640a1879b03e2038485045f396c217cc0a2818f17631b8c37286d720524b2c0994b93875234545c980e5196d2e4e69c846f19f517ce6c686eb0be52d8664c8b31195117ce7be85f296630514083875b02650246048879b082635b24c7c79b20464ba2427c10724e1212e425884e90b30e6ca3e461f9416298c50d9355139d14f6436853d10b100866358020805f120462a4021804200bc21e861f14ca445437c914b0cb618f4709461f804200bc53286f90cb62d84010802f14ca44548a580ed131e2d7c21e833f1762187c61683fb1b39263e2418485005e059c19f907914ca03b45b0861f88de3372017cf13090611fc010861f00420e3c017898f09062d8464e8e0e931f121423780f72382311c1e18e6107b20fac9c394ad10c72f845fb8bcb231e2e4a017cf13004211fc241802f0c3f384c190863d0ddd00be4318483005e11fc01082e70746383c22b8459131e187c5ed88931661383e240847f01622ec469f8e5109c100be83d86391be600ba431cf130042399c23f84850906218c5b0cc6d195d218e5d888628043365401084b52382311c8a68e0e8043008425b8b611cd241e46ca4e69a25e4f8a5b0c021090a12dc5b0907918b92d866ca8021090a396c8978b609cb712d469380f1229a10cc7a788ab1e2d2d8601084b7189e3e345b040219b2a008425b9078804300846ca4d619cb609f46bf4021896e12d4010817305fa3dbc9f18d60804339a422b8eed1e2a38bc6df8ea119d237dc1ba81f1004139a625b84b5193a35864318f4f1ac139861f68d269a7f34fc47448af822645b2427c84f206d00be86484b5087a18e4340846b0b120d140178033006a36548a5856b03f622ba474d14b1cc215aa426c16915823f5a1ead18f1a610af61cd907d08ae129442682bd07aa16fc6578483090e23a42014d61925e358462548638716311c6bd93e301e2218a733c56b229646cc730c1fb1fad337666e8333016133761d28e6119d23a8466e8d2c9cc7121462e4e619afa1e6c6df4e539266394c49a4e57926624dc49282831245394ea778930800f038c003461f8c22187a5bdc14b16f530962808c248123037c0484915860e245246ec14511b9233e2d788ce9c9b0564a984e478b5650d23b7c1eb0edd39060a191e2989b050c6264b8783de2e1a473c15f2a8522de0ff88e68743014c45b433587420cd271fc607296d11ee303847a9c5b0524a2d46a98ba21aa208ec0df02391bde31786f69c5718cc8b34e218b8e53c2458c65b116122be32d88ae967f24a449a892d167e2482634cc691da5384e68681729ae70e8c6b94e0d9c3e1cf470c4e05a88241ca65cc3d9229a22ac65c8cec90c7313c4314df38cd654d46a44de1a0f602ea4bec97d1e09372e2ca859f08050f562c6859f07a90cb631c90c90d0211ac196858906fa0fe26e4c8ab1895367e4a4893d050624ea6cecf03066625f26b6d0230be5355e1c58d4781f610c269dcd751ca63acc7698d411b71218e71788631d4134a674a8da5055a3a2a693c0f129fd2a66686866b06062a62686c66f227d33ee3cd86d70dc6314266ec6d90dba40a436393e904ae21ea66ccef11c0a3a5a65dc2ad0556367a65cd19d1a6112ae7138d75095637b25b0cd7d1c5e32745b08df69963038c65c4c5d9e0a46d4751461f8c3e188c6a4400f9b8635fc75e8d2f1db63a8c7418143055a003a5f4c5e528124cfa5d8c63d23dd02f605e881e91d323a449b8933171f460449747fd879e1ff4716830199760c025c6cfa71f5a215a474d1e911d12d5e0a581229663262c2e489891316261c2d591e69657039c06c8d2694cf16ac9f5498f9a7635242c6859f079923a66728df302f638aa469d0f705c9229e1cd88130799222e0fe844890df275c48a89d490a725f45968b2b0abe31723e0d1f30be1165e2d485af1391142e4fc89bb13ee27ac5d889d2889323f40e143bda1ee0b821d1ce2f19d205ec6fb4301a08e) (ReplayFast.packedGroup 6 0x28e146832d01620bfc0b9866b0c72120c6a4800f20f64e4c18a80a3089e115484e914d08050cb600780b120f64e4c17f8315096e12d414680a3065a114c227845508d6427412d8b6b07410cb683d8639087a12d4340832d0b12163c6f9848707f111ae058800f20f64e4c14682ff062a028c229844f08aa42748a683a101de42f4201c40320a21c245288cca880722ac6a78cd108050e868a684b7096a0fec244817307410a36058866b09d611fc241846b09d615442408483090a11fc058866b0146003c18a867d0cfe38746a484b5099e113c9c984f127b64274188828d190629443868e2488d718e4657846b088f18e425a84830cd60c0c17f90c920f6111a146c1fd0519154627084eb89d602c431c84b7087a12d4051800f04aa0c4418a830305fe41ec864939326a615bc6f984571ede0d54096865b0ffa009c429889f1eb234242a8456f88d625f41a281d716f913c6102821f26a6196c299828d0c4d13ae00780b1099e4e4c05182ff12fa114c18a81731906322a22ac44f0c7210f425a821f17624d4a228d067048509ce1398e3088073c1c6708e271aea061445543e989a20e8a1eacd2d1b7e37dc8c78e2e86af0d5c01b43a196c2263c6e442bd98ca104c18041a5848e1ef2067c2ad1ac502c6051800f06220c5406784b5096e06949c980b100a62b3c44f90bd09a23c0c1d18d1e81630f6423784d11c5e3aec76c8ce91a5a4b6405886c51cd21b6c46e8dbe834b003c06784b7096a0c5418883a5034a014c5678d3d113e45347a791e9217a15bc22982bc834b033c1cd800f087a0c5405184a5034a34fc8a683d5090612045cf83fd1ca632bc1d08c9c87ab033c05181a51a7e45341cd800f062a12941fd83ff090e1654a388e53195e4ce464e41a5801e033c21e84b507b20c54051846f089e11440d28485090612047098ac31026087c2958192834b0e6c1ec846f07f60ffc8798489090e162410f852b1c26064e52881a4819f003c18a83110146064c9c983d5159e014c25a84b7113e033c04c84d11ae50f56007819327260c540518c771906389c78184a508a635d47018c6304ea2cfa0c9c4b5001e064c02987bd096e227a1cec98f20a109ce6bf818519d5064e25a800f062a0c44051819308fe12142418481073a19b47a88fe70d320e84a3880f504be077c0fe8caf094a11bc6408d3b04e6374a1d0d3391c2611541eb439d89c2064a139d0d3081a103c37594068327003c18a8311014609cc898846f1c623c1476d8dc31a5e3af45958d4b11ba1b5c3718193081a28e451d918f067f16ac7ff4273801e44c40ae8055113e21f42448315014653b451c8a3b125238c42d58fd1225e2e0a0d2cdc51c660f546fe41698b564c7c90240a3896e003c05193390716118418a91c707360e940b48f1308fe120c73083eb1c2622540b9905d0c220b6c45287510b4a16fc9f18cb882d3028c0d2847f090605a20d2c00f0716471c23080fd198a3f5c10f8f4f07d105a62288e128147003c1c591c720f60694007838b08c20c5412a82e70146058c0b440a385ce003c12a838b08c20c540d280fd198a05a48e380a305fa04b415e802b20e9028e00782e7014505a683e8405094a32740b48934834b003c1c591c707720efc3f08461062a0e9407e8451096e114c662884d1fae3d3c2b741698b5619e43e687cf0f1e1a942f884eb0b92293a051c38b08c241f420282551fae187c2d586790f9a1e3c2f880918b92171c52e4021922a0c344eb400f801e028c048954b071600843f085150a2e146c18181c118ea2d8c55040a38042003c048954b0716114c3f086cf000a145428b82e7094a05a40d28c75170a028c1ba84f1179247445d641a5aa960e2c3f0844f0b26166c23784852a120e848f58403074a355c6108c7517ea2eb462a814b0af505a600780912a960e2c01087e10d9e145428b82e7094a114c0608b6909e24192060c5150a2e22ac83240918042003c227860d0b16145c0b4405d84fa38ea007c021089e10f4228809101820c4c53291150df2452c32d8b3109a211445328c250c4e3f9c076806b067e44540b3907908a6113c64485a30b7e3cdc02e85a51ee62eec0d281d5073a4d1c1398115001d163678882350472342a021ce8b1b4a356c0218e94895735bc66d817f1bcd10463fc8d5a81231044060838f0042113c228809119de1342048c411004210f4048865b09a2114454c409181820e3c01080910fc21294228844f082245ac2558483090e196c1fd8cef100512ae060838f00420244208844f087a11442688de116625152208c021089e114406086ef17b5063e1ad8ac28123008422780c10122472c32d858c812326445c98021089e12dc21e845101820e3c229846f031e104432d84ab166223a404844118f220e3c23786f90ae22b040ef8b53119632043c8838f16c21e6c208884a8957063c268802081232d846418091191612aa0c7cb930042113c22880c117b6063c474839b27952f6e2b585f38b7e05a20c7c02117260e944c884510182114c32d818f03f6150c8a592b30be63cda0c7cc810f2211bc5a9818e9763196c5984b938182399c010844f087a11441c78b9308661be432d8b3109a12e4e733844f08a216fc0b486ef8cb61bba4c8c48b004211446168485087a31cc4c84b318cd619fc18186271d1a4384299479b9662))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c2c1608f1497b711dc2da405d9b4a344c6948e6504761c1a021c04300ba356a4becdbf1cfe3aec750897d1a592f161b683731dbd2eee83d8ae496f703d45bd4b7d887a2df25d8c49f06fa118a5d6cca70302060c6474ba395560ab41558d9a96f72db49ca4b538a865432586c4831a312c266838cbb1b552b566bc818b19c90b0633082c086930d2456a4af3855a198496d464d8c8a19443264aeba3d2092256dc1550292368a56cc161297d183e33793e0863341d418c435781820d5c1fd449d8c16183c24e464d8c9a2c32543c04d1c590b0615682c0922f292c56c82b914f62c245a98af288ff0ab440c437986f22b6c77f83751dc10de61bb8378829b2dec5d1814c88ef11dc543847e8e1b054c386430b8616104c48b414d9c1205340a88d4c86f30dc41bc8ee695b70dcc1bd8ee295b3292c5758ad905062b6a5cfc2eb05ea29da5cac71917c92e4e40391b305912e1e60b8d5304f235725c1c1f91f0529be12480f325c243dc53743d788b60f5a5bec35508a6127202fc37700bd2dce92a91d696db03d46af4b6b9ac637740bf8ccc8b6b16d46f14b6982be0442100d21d040216fc63d45b59a8635a2115c1af0b6a08aa26dc4db1d9d1d8620987608a3b176c32b851c96cf155c8fa8faf1c8d2d963ea8b670f7215dc90b4b61872e2faa546c25702d10d962e58a8c86c70d8c1b244c785d6131a3e8c4370b011ede31787b68eff1f443bf4b538c8a1afa23fc2f308fd131e13284c6956f134467446bf85ea1afa1a4c349156d2bc653a941695bb29d47fc4aaf8bae3e823d6d17715ca32722fec7ad0bf911de543847715b92a1e17a82eb05f22a1a53ac7db0fae2abc3ee47ef8c6622e2302c6050fde0be453a405d80ba3a2a3a7c3db0e9d2bbe156870695cb02e4a3180ba95a700b457c47778aae1dda560c1ab29e52af65a782b916090ad615a90cc956318ac3198ae486cb407c1b24a73a8820c82482d42309891eb617c82fb14e11e9e31591f48ed718ac986476584c616dc7154663a2f645848aa8a8a8c0b2bc417a8aa88bfb2b9c17a8a96849f177c12745f78c562bbc3198b648bd33fac7a587ac8ba316bc105816d156a0e54055876a87bb0e5448282ef07b9156e37e94388a7316bc12b82090451131e0b68ac087bb17dc1ee44bb9c2233540bd8de288fb33a4766818b1af911de17582ef14e5103e30b8468881718ac33143e1a6560c821eec6030bfa1814263434995620a0c569420f8b5618ac2ab86472986316c3e687cb0f121e3c3be93c10a7217b49de866303c60d24207815500bd02fe1a585d10ca6144c21b8397157a1d9c3b2874d0f121d541f083dd09761e9c23b847d0bd2102c2ad9349291e4f4c362820f017d2cfe3b487cf22c12cce1328d00966316ac64d4b2b8c562a9a58fd07b068a2342483c16d120e160a3bbd41b0eee233a238d3bd054e11c257cc5bf15f1228e87888a310e9160e33a87c51fd605b426284c30b0a181c7aa44c78b06131a57fc3971f22402257cc3430c7a4dfa3a7c0dd0e9e461a567c55f229114762d6851c8d530d2c3544ac1886e160c6e34abd82da4e8a55ac43728852ace2ab8c5a9537471c99483208e0b18ac38294169533178c0224561a0f64e4a0b1c1630ac12a0e3378d3294ff35a470881791bc529be0168f83049d07460e891e48fa31c9c3e8920493672ad46fd45598ab23b324c8c4531d9922d64c988b502f6327a4c7ccdb1d2a03844bc497d81b63232062cf83018910be186842e92f33a546da8d211d5a323473c41e7970e079c72181e91d11240e3b18ff891d331a474a48dd9abe02ea465cd15172a327a43eced91b7e3aec750874b1bed214e06b91c4909b536418e47e99b7638a46f88ed51d6a0ab43f4484b83ca07bc732482d9c7a035c67f41e783e2079a35cc005066e1ae221fc43f1fc5201e041807b0861200e57f8dce8ffb32d42748ce08ff329fc71841a383464a02174c2e91bd51c2e11a81e30e151fa66dd880719c51f86156813085d3344417482f714351ef6316855f0b92505c8c587db056e1e3c90683188f231e443de82fb05e62a0a3deca9b05de2c7a3cdcb1316660a0c57c4791934e4c5c4a24751855a20b2386c1490e190cbe1978bc48dd703dc3754713a3022722386c1551b211c265e7829e8ddf081444b8d7104bd1bae9a790f723591b3e7858dbf08ea3be230fc61708c5163e04182c88af73b342b7ce2f031233a22acce2f030e35f22a8c91f293a24da2a2c07f28a913c62098bf289d707f404344899b7a0acc73e44879566275a161c15505851216478944116e60b2223fc2fb14dd11ae1788d9e874325e41d089b288ab529c50d43ff87fe297a223c0832891100e086940c87ff526450d43f9a3d202e49a7809707fd0e86a4d89b686770a0c501432d92ca0a0c4b94237846e08d411c8cf4846f33dc11b8dd486172af41858b18854b33c411b8d58851b03c4218421f85721c4a0f6c027004a05c45b687e88183014c02c83fa81633f1c7e48676814745dc674402faa2e240a007c00f0146540c28a851705ce0c4418a90650ab200bc0588c6a805f001402085150a2e11bc6058c3317ea419462f81ed02a2049c6328413054a00bc63840b18a2e087c252840507161f848e3845320f6145428b80c10a8a0cea051c0b10c7219ac19684831c3a35240518447082d) (ReplayFast.packedGroup 6 0x2041898315222a3fa4a3480970cde3b6475d80a11e16063c0aa805b1afa33a47508d2d1e0600f466181ef04720ddc80280c30eba0f6420681210959063e994867d1152351c1cd81c30d2236fc6be8d411cb102867f4800f236d020604b82d905b64d9c0c7810d1ede3dac807817101420b0422f808106421c9456b866f09be13847b388870bca30141fe42c1831e3dbc086900f1c923dac9b3809705b602040dd814101060c843928ad706aa137c2708ed908de10f465b85710581183e52589df149a271c4478a468977276c51c8a371386223c51943b3877e0ecc307418fa6ce025c17f93e309a22be416c84bb14fe063c1eb84dd280a44642f0860b0c2e183c1e2803908d10f5e32c843d11260f5c34c440f9fce178426c839b07fa1a643da840e848f44641fe418f89a2025c33784df09c210f41cd800f031e403c99b8247264a0fd408983c5101611a20c7c18f0ad6397a53fcc8f064112ee04b82ff27c613441df83b30c1e0fac27084dd09762e4c1904a67949629345338a4e9007200c6f8494b9cf234d46da4917961a430c6484203a0f6080a463ca7f18b6305c6a8486f81060214164423793ca26e44f3940113c505e670a8d6f02f2379a11ac237054a08d411c817919f11ff62c689de8cff0f0421445198b1a19fc28c8f068f6305649b9467f990a3afa33ec3eb1a8d16d60ba841088b300b40dd43d5892a4dca101c6392192435a0bac58d10de263a090c46f09c5025e0b98121012e0c5c18882210242025c1018311062e03d41ea8fe7197602d405d802d0f9205d483f9487177d05d60b98ce709a23cdc2b58a5102e90f5609080f5012e0c4418b817309c202d405d802b215a339c1e583d50cd641fc3068b7b0bca2efa1eac17318950c2e945817307a9025e09081730616116488a8fe9062a03e404b867d1fce1f0c12f8f510c162f6c341907f265216d233ec09708b2048407c8a65110a0c547f49115061605cc27084df17b61a0c83d8573265232e45ed86830b6b16d4a7282bd1759025e090845901f2445404b8fe723d202d487b825f005a178c4d7450b82da286204bc459024203e418a9115061605cc27080b521ee02ec12f802d012e17943e4850b0cd641fc2e0860d0b4912ee83e908d134a118222cc30b02e6265418e812101ea338a185c1210616106e07c834e86170c7425d8cf7063a0c1433f867d06163f9c25d817308ba33bc84e83f194a21c32185c31d097605cc1d184df09c210f41aa831d060a116465b866b024212ec0b9867d0cfe0c2c12e85e508ba33bc84e846f07b21c34632841b07e2064a185c4df09c210f41aa831d060a116465b866b024212ec4d2907b15360c2a386cced1c6605ec6fe44bb97760c12242c94b118e2902185cf5909c20f6426f817318d2245c3f4841b18421c343fe88030f6233fc67e88531b2d04861858121192605cc8868994861704841858313192612ec83d848515b205cc45a44bb860a0c2e09081612216324c0b9822198e612ea090cc9302e60884090830b132a03ec7f386f909e305cc465430b99260884090830b01f603b426f84e102e6539425588cb0df20d6c0c78be909e10c2e6498cdd0243088403d807d00fe324c1aa88cd025a00cc0188441021e0c6c182907b0c720c2c7af86f903b23e8c1a2832101f603b466083610241252e5f88a288243197466c8c9f14a20482185c22100f60c6c182907b025a1104018803300fa23341aa807f1926138426f8459196e1be47d18345064203ec07681d9049219744c78a5119a22fcc1854221992605cc6808d091a0e44547f4822108663f9c688447789ba196421e894b20c108866838fe9222a34246808c9302e6369c2da84770d0611242b9822111962eb47b290dd154134266808c931a0e44547f4888514ca342421984e109be05cc21e8cb71a213426649907b1a1134462b888ca9a1305cc1828bda9a0f34046498cdc9a030d3c1904cef8ad633bc9f28e8d0106233267dc9bf13a226f414189cc99ef05cc1d14cf5a3321372207c60b081d33760b989949927324ca208cdd19c737841824c9399ba0c14649832099c316340214cdd86360c7c665c0f3284d330632c95471125142e182847717ca3114621905707964b042f2850a87ab11bc1ec83d508de0f6426883c1031e3cdc0c9c56b03252ea68e58bf70ad5070e5d48fa5038532ee0b082c8997310f465bc35b17dd32d65168a29195f283c14189fc994f0fac37544f180ee13c41854c93a0f645da648ce1b1aa233fc6cb90d30d92387a647c2071acd32367b58c4e9917510405d4bdd82c2238c164458f81b62f72103c2070b1e15ca644c1eb03e63972642c27d1cb932067568c7b856639ba639cc73287e373a639c17d031232a2634ce0b18d2377220dc41b234d31a60bd8ccc98c751a423e4c5da062382a5d1d331189d2aae5d18aab1b5e0abc7384c5b9bfe06046e74c4f91660962625c47714fd22ce4598cb5031635420dac43d06fe0e1424c860b036930b67648ce1030637b2612c37f0ff130863fe817b1005305e0be8d4497ef0d0c31e846897d7375c6ac817f19812f966be8df703023b3256dc43d001e492a23fc14708fd04861d5812080bb3a7456d805c961b13a4a078df088b319ac22c84532a6a2c325d7cbaf17c205e45fb46fb8b1a3a54732823b1a250b0637d8dbf1d76)) (q (ReplayFast.packedGroup 6 0x54cc0b98293272603d45b683cb078e178c2f0825f1d1a0b02149c03f05fa0c640b980952a660a1c3368081076e47841e583c70bb60c84149863f0ad60ea21dbc03f06320c0c2684287812a00fc320828727262b6c26f4287812a47a401f82fd060619041908293058a0a1c16383f72a6605cc62984d107960f1c31f8179175e01dc09e840307520edc27144039ad63d9c70e891687ef05cc64e43d794220a0c51d43cd84b626ba1dbc56b0a8a15cc44b838d15850de62a283a8810316642d08591007e02049c58237007e020405985990b4216449e78319078e43dc03f86eb2716190419082930a664dbc1d44319993a02cea57803e8103166401f82fd0102025414a912f01660c64a3786990cb20e8c2298379056231a21bcca03078a1fa218cc03f012a08de14a8320816716642d085910805020601f86410b42020404a828f06061134313829505fa0b9c89781730c860c84634946f05620eca04bc3ed0519025601f82fd19b902061d1803f05fa16642c885a1265a05bc08693e2807f020401f859d0c46025c1729339261e29cc8394081812e00fc040809500863d04059861120fe08da059c66f28ca0b8c2cc821921ee2db49709444812b010c17f80968087010c040803f012e0ef4059809485eb212c60c41819d9635dc0c08df0846f45dc05d93932889079e17a89f6808708dc1bc803f012e010c4738ae511c60edc1e593e7118232ec19040438102025c11b8217007e0de4a99866f23d2458c7f383c903ba0f1c1e583191fd2445466580f3062a22140dd857111ba14bc0f385e11a2a294428c8042863300fc11b808106f23f9ca998319064221bc85983a88633025c337803f046e02041e48379078e458c10b953301ea2db43e4825f11a6178410286110a620b0625d860f081a35aa11bc097007e0de417380810cde47a410b82c111ce445466580f3062a22140dd88dd0b8a3e0c5378de519c208da160c09706f200fc18c83cb076e0b9c1e6831101ea0b0447184e1110e097a160c09706f200fc3378b6d0b8a0f2c1db808118ba05e41608887268d0b0616c82c1046d0f3601f832117ba0c840408097042e00fc1bc82e70cde47a40bc8d65288223742e28b8315d608d411b431989a20de2059c0b301e6510418c437981020de401f8be511ce339a1bcc09706f2020401f9163079a41d418a8725005604b464e43cd812e00fc1bc808122c6085c7f381dd23d20f3466580f3110a25f21e6c321288202d401592c519390f268bb80bb272629ca1bcc0970cde00fc04091e90f5a138465383790b220f2440982e509be1844312848108c50de604b866f007e02043d684e1194e0f4c1cd82e7079a0de44738fe9222a03cc9788fed11a50de664e845729ea299a040c03f261e02020b0c0ad0ab1020601f8e051c6900fe040803e80bb2e145fa817b17bd00fe01f809702c244541eb8161222a3fa401f8097042e0b2c18a831306f20d540af834f025a41e406a80ed01fe09c417285910426075432e897907ee114c22f845d00ba4dfc2d1858d0bd615cc66889d886f3025c17f816106260c54173803f042e44542558b6b08220de4109916305ca0b64138910107660ab464c8d8d02fe34da1d9ca0d137a282c2e48fa086f3075465182ab17d5058601f80970cde05847fa879d05be184430c8271022242b46d942b185620ab41558c951b0a05ec6c742b186f20abc65e8e0102f637520e1c45f0221058604b82ff05ce00fc10b899507460d54229816106221f2463487e907660ac44d281c31fce11743e1870d269a2942158c99506aa0e8c22987e918d219bc165822d04260b9430886190222020c23f846107d60ac223fc1551842365c4018e15020e2bba158c06d01062a6c60282b083870b6412581c30572197c4fc88b913ed058604b803f0746265410b8321116e058456c90ad288221bc22e870d269a09c444c8a5105ca22d42cc8b9307ca152a1fbc35512f90f5e7fa910d029e0c6a1e2ca09094e28021d9ca0314960ae44f843799b26325c0bd8d8685b30b64325865114c10b66504864514190b060e1824b05720c344fc424b93aa28345058aaf1379070e4f18a61139a2abc52f403f807e0206311859d012e0b7417f8c6b09a21ae42c98615074a1a6400284e109be0f641f2846f0e7a315201fc097007e4d9c0e18fe9222a092c040908b203a15cc27084df229a076488682c10cd2053e07c825e8103025c01f80810386092c88a8fe928d24174268910d058203e444e819b0e4a4c6485584e10c2218940a788c28497092c92842c1807e0c6a0e1c03f191a070a125d00f04e242aa0e1c03f0639053e1e28468818703ec7b240a185f20bec4dd4081807e318c2bd803f812e0bfc16d82d9010251a47f49115062a0c4c05084d126ce2be40dd857303ce00fc061814f1fce0f5c0ec91b7280a13742078695049649420a7c0971fd213440619367222a51a416c866f09c2137c8a6800f193e34546e6814f03860764474846f05824c5469c42c18202063a0e1ccad06f2116c7b3418f88fe320440c40c38cfa0eca050c081062a025c050931307ee494416d824b03ea0f640768a651c9a237c9a183131db23aec785869119d236fc7818ef901c61d42050c081062a44547f480c31fce15c40508d9482433aec78586611e2902860508fe928d219f48de86988187) (ReplayFast.packedGroup 6 0x46dc95584a2800f00140358025000e114c05a81ec800f001400380b300d6009405a805d005d03460029539024e016402b80550a2e319c5e4951718523152059c12700b2015430a86210a2a145c25194e70da623cc47688ef0aa631ba02ec007000a01b4035806f00e21674311800b042a0b74486402faa72049c02c80550a2a145c4028817101e20442a98998800f0014093805900ae015430a86210a2e001c251802f09fe1b4c37a402f800a001c286845309924a140f6400789ea0014093954b00b2015ca81802e800b31c4068817517fe017401f80b3062e092c003800508362e6a0bac0d10166017418b824b0c46106c14f400597fe001419b85152a2a2572059c1ad01a206742298007016605d20d6c0d100ba092c311803f2a2602ce0ce87410166092c0039533076d02ce00392790496162c3068f2d033a092c0f080b2833b0174068824b033a001c93c419d8c46145428d83b9007d05d6a818005066e145493595151359001e068805d18063fa4068858b0c1a001c7968c0307060674a87828f00ba167431191a708e607841718791187a30ec5e88175042a0c2a0bad39323d20e943a78b88800f03440ce85152a1e0174002833700160c54a8191a71342001c2b084cf128a260460081af0606256a003c0d100ba0c54a87800b033a14548d38473062209ac4d082e70a9e095400281e1134e16c482c87cd208a1bf42138945035a05d4114800718bd05d628a89a10b62292c2bf82090416479c4a9897322c62d6a068cb2904960704068831b0e8205d20f0c05d0d620f1a0bad53302e90706125805d0a2a145c2b5821d0c46145428d81e10381087631182a3007e26c460f8c41181245fc10e893884972ca402e800b24f1017602e84f518e101761ba805c83c30ac414f405d92a2078402e80d12a062ca41db41e180ba11cc3588b2924f202ce5fa8c4302fa2f7a02ec28f09ce1434059847301a2540c188826b00ba548463b81e102ae454c2378493054200140208c671816551461941e1aa065494125828f000a010428a85170ad649ac5fc902118cd017605980d106225494a81826b00ba001462f8b8503c2001a059c4c90a2a145c9c980b2878f1ae4268402f800a0cdc28a85172a2a00ba1dcd28105450ede0028515188631d45c2851f18150ece1c584ff238d05d600283370a2a05d21bac4f318e10a861508fd317310c2e00283370b36162c1e889810f222dda158c005066e162c28d81ff2275078660581e1182909ae1358b8117d90a86028804b17150a3e002837106e6315a135c15502a62f8a127cfcd1441092e027804d176d085638c8b9516de060c5e6421180e201ac21941d385f626e20dec0f516da02ea0d9ca3703270f5c4ff415182e6467c7bc408185de0bec50d400b801605444738081001600fc0a882990a2a145c2b58005066e0c540bad51516c627220a8c0810a2a002c311851b007e0c4c15091150379049e038806f1e61002e040800500820cdc30a85930c46145428b82e7007e09d4181856b02ea0c44a81869905422d6c5fa90651866302ca8a812716b20dd46448151001616ac33c81b318d61f1437884531e321db493590130ad105d601f82fd01020344635953302e60172068c5150a2e02ce2b5954a810300fc13a8081013616542cf866d062a0c4c44a8be11892308c61a874b1796221460e84e101da03ec24983fc8137020401f82fd062a0c4c059817523d23fa404b809b09b242348b9409b82e603b41a791151fd2064c46580d10ae23f5c8f2809b0199034685e80d111963f5c2b8419381da0d3c5328885222a014c01f826b0352074c2708cb7019211120bac03f010202cc32081750cb21ec40c9828f229d064e7f3803f09b21904007847682eb00fc04080b30c82064c0409115007e02cc18a81750562085410885e509c1085612480570c82196c12781d3042a11145f7862704da22b20bac081222a00fc181831301660c5417e82e705620c2c473828f02be0ecc0ba82d91a52092a1d9c1db03aa00c4985430ba22a00fc320826b12fa05cc2da9177078e4182135c06504d60752158c00f0165064e0ac83d48167020418a803f05fa137c7f380b301da3fa488a834f012e15c48f484f08167020426f8fe706260c5401f830304ea3fa488a879719ae02cc8ba830b11ce057c83c81db0ae2064c15883c5131e329469482b320dd0c2e26e8797007e1904a02861708ce11a426883b9081d0ac652587fd1b0508de34892a8832737c46dd8ed51d6a1d2c74e4163a6ba46e420040959da613a476a4081812a02cc11b808118da114c3369347225e0f6460e846f0c3a184c24f83f510c5020601f8641012a0a3c0b1844d0c4e08dc059808103263f9c4498695223247842d285bf0ad60fc20c9c095225e00fc147816308a60c0c2268295064208dc059829901020bf4173819323c24d1c26f85e50615064e01f86410c4e190c63484df08de3d9c5f783b305624d1c79b887f07b2064a0b1c03f012a0a5411b80b305fa0c0c173912f02c63f9c1d191e91db238bc6fb8ebb1b7e34b46a58ad1055a03645058a071412471418cc62b16cd058e1d191e909c2329c53394f508ae058c4534237816600fc181823727260fa211bc03f046e0252160cb091db10a4e65282ad18f50a1e1ff8a62812b025401f82fd06061904143866d0632))) (q (q (ReplayFast.packedGroup 6 0xbe486685c902d21f345ae82550e8e153c2af832127060c7c90a8a33116e0cdc9a6424f803a13d437f82fd07ae4cc47e18c4f225e4bcc24d424b880a109c12584371f3e28a4a3b89cc8497093c517417f803a13d420284e702fe11bc21e9231046a092c147842f13da289c51487cb0c5e0cb4488428f8b560e5414787cd0e8e0ebc05582b4851f423c8f8862b13e9092e00e817f087a13d4918846f09ce28b4434804f94c2013c52e4235800a108c2108875046a0b141638a8e846b0bf425d8323240e04ac275417f803a10140bf8a21148216dc1ca862b0ce61f343a38b0b075d05fe21b817f1f3e0fc20bfca2d14c216dc1ca862b0ce623543e6816b0e8e0ebc052817f0306088417e828e842b16ac3158178833b505c52f417985e6160a00ec4c9046a08540ce823502f20cdc28684d7212e143426b801d18c21434125892b1fce0a8c2048ef3069624c2151cc9b130d092e26b8928846b05e41e5405f854608d4125805f0fae3fe200ec989133a00744cb42a38b920f42135c6450ca225a202fc6a3073e11fc88f805e846b267c4db898b210e26d20bcc26b02f2085626a850c82f305e428641ed946a28dc517842513fd05e60bc819d04d6112c22d84d7212e08d452d81ed148628e452f83970d6905e60ce826b042a135c84b845b089605e411ac6570bb63d7c2a693db1ea243420bcc17308ba2654151817922d6359419080c5222e08d41f44215833a09ac26b845d1fce4e0c256821509e20c2c7f385e304260f347cd430b895a085427186630f9a1e3c37e87cb1fca425c2d5937b090a3e74315830a87d3128c4ec43dd82da0f721dcca2914322ad4520419385b23e9c1148193195d079e50982831401028605081e7139d0ad64e08821139a013c4e542b187d2198c30487c484d7143415a819d08a2001422e8baf1ad6265446382a301760b9c6b2807f00fa0ee42698cfb05621f1c2f3826b03da095c62c857123ce279c2ef93ce87730ee42394451833a0ad422e84ad04290fa62e483e8856b05cc0ce800526f6116c225845d02d612b44598e17189e384c32182b509a607b43b18ff908a10ad61db89030569145617e8ccf0f3913c640a8a732129138e17388b3095a5244a228b9089770bf443b44ad85fa333c627447785f611da255c20d041226fa251c9e3210e277223fc987209a266a23dc44514c511de17989be851f298c51689f9051e1d945064473948a298c5308a2d086e18ac5bf88d4856b29145318437056911c659282ef15491186a8f8ca088a328b430285f7172d111617d89d0882b280418689dc80bf262c7cf897e809f18ac8fa87cb0efa1f343c785ab29de2204710939f277a013c0f1841500bd10ee17d82f3150906760ce89351266249c1e5850d09aa421c495401b8876006a219c3951209109631591f50f961df42e3855708e222021d8c64707510cb6a1089fc832718ac8fa87c51fd63c6479e832d2462064a196c62b23ea1f343a383b1072a19143e28f191f4e17247a587cb0efa1e3c3c485ab0a7a0cb450389fb29de2204710939f277a05b49d3945d082a0554385440f8c2218645be906086170c2c9cf94211945017e0aa805e87e328a453083e3148106760ce850d09ce0fc426a84d314be298c5158a3903da505c2d683951c4e3c043ed87d702a61d1c1cf8fb5075e1adc26243f18a1a0edc26b8a5f1456290c51c81ed072a402435a87670a3a296a1dbca630b920eda0cec5ab0a1a0fc47e5819d143e28a42698f9f14410fc6286840f09aa134c1f88403945a100c2fb91f50f9a1d1c51d8fb513a1100e17e840302d60f5a207c5ab0a1a103c21384d7084a05cc4638d6b05ce48143e28feb086617e421b85831622102458d4433a84a2402217d1f5224e18ac570442794c228b48438a44881f16ac286925d081e135c2128173084e28a45108c9b143d109e2d5850d09ce109c7138f011dca36e46f6817b06e6517c4c6442789ae09ac2049087263510962d58425084e28844f68e23143d109e7f38395084e1314826816b22c6290451f89dd138a1ddc50044278ece1da43a687cf23ea449c3158ab115c622fc57644259fc20bf40a8903c881f103c1f8cb7f07e20bcc2018b18881f103c2fb8a2d210a2912207c2fd07ae05ac5168403872a100626287690f9e0fde90291f505f62caa1f8c5ab240a1f147f584c509860e542fc85831631071e0e3853a87d3290c505842f13c90ee62e483b707720bcc0ce8a0e87af333c11043d584c61c421e8c98928f226721e5c927126a067449b40ef800a03bc22842b5945a0ad44fc43c98ece1e3c9dc43c79442510c50943b9a40a1f1478c8ff9282a19440ce8af6876f290ca3c8a2a8753171ca0c43938a26155c5994375a9f62982196cf452842285a062c0bb272601f4062430b93e6272c513943b13c10ac61d482a3a7262652150c39308121aa2147c9f914c20ae4506426b9452102451b424b8c8a524a062d16b017202ec124802d018908a650c8309141108765168409147508561e4899483db28e42048a2a83c30bbc2e840b3899202ca0dac38b03690706052882c80bb020c02e41ad81ca1f920cecfa921063fe20bac6011c7d02be02580ae824f17ec23d40d181b2304a059c5bf084901760428c06805f16e43474007865a292a002cc6b0c2a1884002807100d601b400380d10a02) (ReplayFast.packedGroup 6 0x66c74d80ed01e6344c66484531ab6040474a87e10dba1b1c96c83cd1d4504de24281051c0e3a842298d5b02ce10446d28fe919960c4c6648e91031630c2082c1371bb2041474e814b236236920a5c1051d3a3a842298d5b0296332406f8187036306c4628414ba3d23a8468981371bb2041474e93311d363a8c0a583cd890a0f64993883e829704dc6ec93311d36041474e84851d46113c74b8371256a36942298d5b01b2331c23784810d923a6209bc14b01be036409b414b9d42041474e8453186e356a09bc4731991041623d8187029612142438cc901be0414496912f1266129c6d283cd026e213c6ec92c31a510f360a5875a820b356c17381871d4612144968933094e24ac21e8c2f1b4a12542758b5723a604146ec8173079a18e42618b3f126913ae2438cc901be061c0a592e2890f061c242892d09d2121c74d41879d4612140c38cc9031213aa0c3cea3090a061c6ec817d09d50fce29f83f3237d061e24280ad1ab6061c275450d88ba3a5a278c6cd0dca3142275c00b1d21138e0b68706895b068497644a387da3a8a208c48508223a6c07d8884890f54cc7504411890a2214897931502b2121403f80ed01e6121c6898cc9082234748ce448787b220fc75192c70926536a242cea1095a12146d28055094a121c00e44859d42121474d84f51d4512162518e9d06ee138c68984851d42139c00e80591d3211d48ec84be8947128c75044e3890a3a8402984a3003912b674e84a389e63a8a243c4f71d45121675184f71d4111fe1f2909683631b9436681b088f7063418f414b828a052c6d2912f1ab511ce8f48d1288b3390413a8459016911c608091ab04fa519a00ac16d002a235c2ff86070ed24d642c2857d1e9111860cc8197010d08e650b816d1261012e045804b01be00ec057903681a308e406840098566002492b445b9a160abc679445185e60bc448e444b807e37ea08bc117206510ee1ee8a7a885f0074284434d83ee0d320cec4f709e60672213ca6113a2109c21782fd06062874531820b0ed617a43e2442f885e298421d89d1084e16ec39c912914c6279c31586750ab61f3221dc9d10156109c50e817308c110be50689d1074a333c50e801f018a279a213c9d108f60bbc39c8a1c884701548314421822e04fa20ac5ad2771102634189c88807171c55943e389760f5608681508797071412a8a98872709a443842a185e63d4c10594c105aa1da4a59423d9fce24c44918655072608f448f908d1292250c2ab907b127e0f2c150894087972ef41688944847b0e4c1e589490396174c32a93c10f0a1e2c79786a70e2a08f21c9c6550a260f2c1058393123e174c0e5830720f60f542dd83e3072a161a1f1c6a70e2a1c9c11e43d58396261c9e0870127850e4e32a908d07aa0e4c83d897e87273d44305908d086e0e4c2668926872741ec1e58987130200e425385571e1e0e4c2b593b112b10f561e585bb211a082c2e383d5086e24aa1eac5130f310f2e80e8a17203a258480e907b12de24f44bb8557079625cc95b84cb0c764224173895712ea0ae41ea43cba03a24f42d789770aae171c20985ed0eee1ea448f86a5211a251c4b843c78c4a113414f4379887611c21a6c06511c90ac615884cb0c721a1483d908909661294a64830302e600e41bc8173069a0f1ca4f8a8907c62a021e3cb151632460458b4379a69e4e4c57280bb22ee0de21a6c16d1bed0ac62598039126624dc84484a5171d09ce06e83db0699017e279801c80470f1c00e84f30992114c01c84a50ce2100c02f83cb04e60ac40118c4e856305ac173937b056210547ce42738ce21294201805f018a09ca1e5c671094a0f2c201ca45126e29845068a2d086e18ac84788d50f9605ac3be85150f6e27e21e3c01d09e6132422983c702e619c434583cb9366017a1e3c671007211ca1dcc487122628721a2c2f113a108362e68a8c803b132c00e417f9746231a00ec19d02fe007427a81eda12243bc49a8931124624cc5ec891e833b0674106801d02fe13d484890ef03da279450d8a5b14be06f48158a0a83db13d426481ec833b083400e817f099213d484890ef088606740f6cf1d0b121a6c30b860b288e43bc8998db727063f0c7b78469070a23149c08344833b07b41cb819d0c5647d43e28feb20120f1c50989dd1442180c33d419d8b560672106c01d09ea4b540bf419d94b20ee44f18a190a261d9c1068ddb0f2901162f2804482ff13241e584c9033a05fc00e84f502e637ec0dec16d1435001600281bc8087001402141c3800a070a04dc00501350806002820087e300145b44111800a04421f4c00515050f5e00288a28523001414843d1800a52b21e6c0051a190ede0028c0e827b001409e432d800a221a185c00527150b1e002932c856b00149f342a3800a21d2121c0050485046e002811a851f00148a74117800a045a127c0051ecd092e00285a4846b0014313419d82fe007427a84e7049608d4202819d145628e43ed87d7072a16b43a3839f075e38c47868fb5279a125a11ac405076e10f487a82351456297c505874313ee16b4927921f0ffd092e531817f899205fa0f3c8db04bd064e1ee8aa682ff05fc00e84f50496079c21e81930fae1a8c23b920483cf0fc47cf81e684972dfc89c417f803a10140bf824b0806093c14794f7143d0a3e7e68a3713de)) (q (ReplayFast.packedGroup 6 0x1fdc0e58e848233172c40641178caa23e2063c1191c7205ba000d14d071e3f5c0fd865b0bba4f1c21e903f02ba021c00083fb018e2172000c43d207e05748a68fd703f600048a58dcb0c7a045a11bc05300b20304a75821084372f1c14742158b7e14aa106c2fb0419070627b805e83771d9c3ed821b098106b624d849d087a0f7c86c41938bca3e6a09ac6390136133409a418783de07cc2f741358136422404d90af029644bc26586390562436419b84d509a604d432d856b29922ab4a688bbb030e06b45938193167906b628582291bcd061e0c3877913923c54a4f8300830f2dfca098b39293e27220a5c09b2992026c26a8e568137052c26781370cd6061c04d81ad09b210a46418ded1d9230b40be91771c4d06b601f801f196a0b6456e8426830f007c11e8927126624dc68f8395282e17243ed878f075a484c2af892e812b025470a414ba416052c09b866b0136395a0a5c6390cb23eec3404137a03a0bfc0a5826f04d204dc26784e10e723fd4845803f27da1544003891f0d2622ac3ed878f2426261c4b189591072260a0a5c63905fe459209bc2ff1e8104d621e8bb082630fa4a9f4007847a26a4003894505fe1a0c4b289a1026a444c4ad40bb817604dc9d8901d15a205cc181907b1fd244549948573029604c447e414b862e264a05dc137203a05cc181822127624074568817320f602ec9a793930a8a264a09bd01d007e05cc5b84117822e122c88e401f940604dc4968a4b007e007c5278283282e28543ed866f04d244a43c489df2836292492684de803f24b409b803f1496280c428801f142a44a41eb89c713be195c3bb8a48803f24b409b800b003e277c0a58a4d20f6288c4e380c52879052e49682151495007e5018267125a292c183814b149a41ec511801f138d052e2d5862b05e650da09bc92d0296293409b8a1505e6061c4ef877f1405061e496814b149a04dc50a82f3138e061c52785c90e42280a0c3c14b149a44dc8778a4b140619645248425147904de0a58a4d125a271c17d8137149e43bc5258a490b8e2acc440825504ae071454c89de826f292c0a58a4d125a271c17d85ab0c5619d43e690450e8e04dc4ef912913e22b3c5238187144602ac7da8a310bca0fe455b4187a7062be20a5ca4b030e052c17f8f231446280c4e381ad225227c484591ff148d06b65018a4f0c8a277c18687928297292c0c3814b149d061e496901d20f6271c50a8a032122288c00f89de830b002c848414b8676285209bc9c7125a0bec31590a50f8a3c647ef8a02826b47fc525413188360c6a085d12f0272029e136829e80cb182c30f40179822048a001c81d002e33fc63e806d004e00a40378065025a33c40c287f50006346c13f81368007000c68b80571a16015467983111a4206b4004406598fa005c0e08cff0006345c02a8cf304ea019414a8cf102020614972406580aa33cc00b8cff18fa015c6858d1b03121fdc1598d20802f31f40018d1700ae009c00b8cf1215a0a5c14a8d031a36088c18b80090492163443940178006345c02b8313062e346c0048249031616343f840038216000c678805519e604c402b845b189a051c68581e517f5000e053813100ae015422d8d0b03ca33cc0a380591a4a01ac012805b016e052c1d281870dbe1cdc09a8003002e1ab419c80651a4633fc97c8c78830f042c02b805508b6342c0f28cf3028e4a9a053c10b00ae015422d8d0b03ca33cc02c8d2500b631f401d814b29021fdc053887882970da41b68d2308ae34aa085c02900de09d409b8275021504de0dd8d028263015467980591a4a34bc23a8d2b08de01b403884bd09e634b2085c06d004e1d62082c1e5055e2062032c15f01e6066c2648d2c8013041470384111b4a04dc74e8149009a12140048d5b02be239c1a79079199203540768e9b0076344c1bb80651d220c4c7458e951a52042ca34812d1bb200cc07f885302622bcc1ec883f0dba3a949a282f511ed042e13a8299046d019624281051c0e00246ad88e719920b9c03281831bb202be086815128d1019624281051c0e00246ad88e719920d3c0768d13011604dc74e815f20f23a6c1bb803b082236940a4892d1b1602bc7508065052e3a2c17a81f303423a940c386c320524b7c2864065820a381c242815f222a2332004c1051c0e121409b8e9d082236940328e91029633240c5892d1b16042c13a827b1d16509c7ae80d501da344c045800903ea3992085c10b094e24ca0a5c065020a381c2428ccb063501960828e0708223694080803d090a445409b8e9d06263a2c74a8d2915e61f8441b8ea50dbe1b6436e871b0d9a1dbc71d814b00f611640828e07090a0c4c2088d291b4a04047458e950fc21b7c38d876f1c763fa4664830f1d36019468984a3051901960828e07082236940808e8b1d2a1f8436e86c70116035c004887b1cca08b4032430f820a381c18984111a523a2c6d281011d2a1f8436f871b0ede38ec36e86c70db21b3439481371d3a2bcc752803d029201341bb80e3200a0bd40d081871a2646946ec9251045a0c3c1658172830f022c95e887b1d3208b45a9414b8d8e041470384851fd244542088da5026e3a740a4804d20f2066c9588e9b01aa03b466483771a26401404592bd10f60bd474c822d03422d4a09bc1051c0e10446d2848502ce3a8409b8e8b20f2) (ReplayFast.packedGroup 6 0x153c723801f02ea00e40a984c90b56172c2f684050a1e19b40cc819717aa13241a180b30b7e4e441e84175847a24d432c89291ea2247c2ec891c82a705bc2a7892901de08f449a87e30fce249c0ba892b09aa007c2688ffb29d2420c3b8856d283a111c83c87b9001203547178153126618ac25486e90cc905d6494816f0a9e08f449a85b7079241320b7c16f124e05d40c9c92b126608f46d44175847a05bc493892901de135400f84d108523fea0b7c92901de08f449a8f4f125e05bc49584d5003e2eac499416f926611bc07784dd047a24d47a7892f0b6218c426484371fce1924237892f0a2224a449888ab069652d477e87850f120d8c3bd87af0f7e190413b892081df08f40f640c781de094a001c003018d04d600181c080bf000c02f411b800610ba084c00308c10306001819c8047000c011401d8006007205ec00307ad004e0018012816f000c83540b3800602ca043c00305ad01c600192f680df000c452406d8006402a035c00311410166001889e80af000c44e40558006226a029c0031eed00de00180368087000c043402982360542013c0271416407483e89fb140208f483d89fd03c226f2013c6710052280426c8026805319c40138a090c5616ac33987cf0d4a1f147f587cb0efa1d5432483d909ae007c3ea84a70fa2401c6e385570aca13b4333810907321fcc0ba4027941620c441a85e121de281c504862b0b5619cc3e5877d0f9a1e3c3c485130b8e155c44094ef0c8e4e7c9de8027030e17b40aa839126a21e54379822f033e0732013c5c70aae0ea491c85ec804b148c3d1400380a6016402b800307f62104001805707d1000e012800309be009400f94e110b6009c0218840804f02f40128057004e01640298813001648aa013c025003e00a4a70885b008621042f080268087000c424805700b218da014c003004a137a013c027004a000c02b824709a1009e00180251092015c1e98039056900960018057017a01b4035806f00e200943ef884910d65384060885b108202fc41d826d07bd0096001805700b2014c42485c90c9e0094420868d28f21f6c41e9045299e13249c88ac31fe20cdc42d885523f618c431a886729a220ba012c0030d160f64272400380b2009c0128055000600a424d823102e204d2014c4b3000702f4001800b001e108a001c46f04be02dc0148057017a009c0128867003e05bc41d800305e6231c2299068805302dc014804304d202f412f8057103a15ec268845d0b460b72021c25f017a01b4035806f00e25444627402980ae02f402c8027004a00a4029804306ae1faa05bc25f017a01ac012806f00e218e4915907f0d06162405b85731046064c0e58a511965072e0368027222604b20c9c025017a01ac31c907f016e097c110806d00d601bc038890c82d3114c342405780ae064c0b48027004a072c0b8809a8397015c0c982110b8205a431c8423001e133c344419382d2015c0c981cb061e13fc21141cb82d2015c035805900aa01c427c84d310161334216419382d213f4282842282d3015c0b490c90c76215442f882f106e47fc412416982d2132c02b416980ae0844267821100ae1704343884900da01bc035807102d221ac05e94150fae0e7c932883a82d3015c0b483391f1601ac0388237086105a605e884900ae05a4108800b1e4505a6a70885b080a135c42083970d6a217a02bc1690326072c118805729c2135c1ef405782d2064c11881cb1056015c029858d039d08c643385ab00da01ac037807109aa134c4358fcb1081072e0c9886702d201b4035806f00e2072c26a84d310d653dc42041cb804a02f4013805300ae092412a817102d2064c27c84f51092073c1fc826d02da20ea0c9c86700da01bc0358071032621ac2e4816929ee210420e883d28f2072c42441cf80da01bc035807110d6212432788670b5610141e64193a262538496a909107bd05a603580710862064c0e78405017a01b402b805300de219c435883b0b561724179823102d2531c41541cf817a08dc26c8867107621242d592651f0e47f20c9c405017a064c136886710560834412419380d601c42188405039e0b9c05e806d00d6014c037807110ce21ac41285c9041a05a441582550325073e03580710862097c05e81cf02fd097e036806b0335073e036806b00b2009c029806f025a43c4894825f266a073c18f417f82fe1562107c5cb041d0a860b682a08823026c26f43f980b201546f78de908ea36221f4c05900a653b21efc83710b6212442088fb10550f362e487c0875b3c34a698efa86773ce4346433980d601c453585c108590c3e1588508856b016402a86ce820b051c082426d9212246c15a40c189ae0302131c2570011000e029800300b2015477c8dbf1e0637dc71783db231d091e02c8053048e13720aec2630fa102f60ae881b04da08f405e426d82ba206c39c82ff102e09b40b58f2308662002147c5a90f7909b60ae881b102e0bfc39c806d00d601bc038903d1fea496484587f7123e20e440741fb8baa2d820aec15d103e17242d591f702ba207c2e485ab00da01ac03780710fee19440fd903d24b220cc3f641fb8fee1fec0ae881f0b921bb43f641cb8966108a0aec81729c220442e3867100ae014c0ae87f10bc6092412987ed04aa084c5e18ab282bb205ca7088110aae01bc038857100ae)))) (q (q (q (ReplayFast.packedGroup 6 0x65429a85370aa615541ec8e7322ae041694d80d71a3503d61b7803b01c207c435586a122ae1cc439d872d0aa60d42074c0e701b23b3476492891a3502e675481e503e639cc2948ed080b7014402d929d1d8d02d696c8d1a8107149ca5e407b86da0dcc763832b1d8901c665891a480bb0b14a27829c80a73d3c029863d0686017430e85f308d1017602e808300f501762df863d06863a347a780e927be017457c802d0df202d202ec3430b7e3d3c31e8e8d01d24f7c8f480530172133c79b839b074a09d40dc8071116e0a2403d807f071e0e0c87b90730dde0fec99f83fd00ba0b8c2f0800901ea220c2c689d7123e0d2417981811ad23b1476381631b6103d600488c701e903a61c6841f008501c679b81b900a602e42df863d06863a347f88f4f07364f7c8f480e91216446c038838321ee1bbc5fb83fb267e01741e38009001603d62c6891e81d30d0c2df93df23d23cdc0dc827500a602e431e8e8d1fe23d3c1cd807b00fe0d9c1c7838321ee1bbc0a68bf707f64cfc02e8c53078e3414005891f00120bd465f82a480f70d0c31e821480a702e422984cf0b7e18f41a18e8d1e9e3cdc1d2807b071a107c1e0805300860504095815702be2be40fa80e90cde2ee418291d705d230fc5f38c27181a30e45e98b7903ca0dcc08e40e99e6e3d3c1c685bf0c7a0d0c746841f008604ac0af8053073608042f283e080f70d0c79b85bf0c7a3a349ef807b119a3d3c14c829701d203d4079829705320c8a074d1e90dde0c6a03dc07b02562b4c05a40b98b7e18f41a18e8d1e9e40341c68570813f07f402b4093a55a473c23a835080db0cac1f383bb25da150c0d383310495018e102806c80bb3f5491d806a80ab51cc27740119f5e2232002c00507d619fa006c04d03d609f45ce800d00c61b440088ba08093140c00e40458842447489791bc8083104c1e6401987360cb2003c73929921724003805d21160bfc7918019149601042d48045082628a2022c5c9008a2cbc1808b3b23da173a022c5c9072a3f140dd8b4b0f1e5222020cb4928f22cda00cc7392992172402e908b05fe505c3ed87d70fba1d1c3c7839f0d4a01042cb85ed18ca157c00c404185fe5324003901d09be422c02e856b1e460af478b400780ba1ce4326908b05fe3c8ca6485c9000e1a343ed87890f1e294c52885a91496172432692130bda215c57e8b3b165a09540db8fbf1576071402240078e7253242e4805d0c9a422c003868d0fb61f643c4877d00822d445838c652836493c566912915d1010639c864d0b921a343ee86a50fae0e7c3ec877d0fb61e3c3a382ff1e4600649098afb166a06dc9278ab922522b7a00ccf230602155c00c89aa800f16a42af862d0e7253242e4800700ba1934237908b0ad618e417f91810d1a1de48c581550fb61f5c19b804106e61e3c1cf90610bda215c0c3912f01d2495402481dd01260e4c02a409388de04dc6fc8dc11d02041c082405586e605ac086946908723c8424b8171121e30ac04c84e9183501268948ff528d20a3a003c73900ba0bfc0038619215617243268f230d1a01243eb8bf3073e0b7c1ca8fc0809318e4003848305fe18640b4908b05fe3c8c92a82dd009208645a180b911b1001e3358639094a017439c864d087a0bfc79194c9203a08d4151826f04e2024c44884e1007e052c02a900f000e17247fc833b0fb6101420987030f121e3c99f8bf3129e06744c2409385fe19ac31c843d046a09c425b84b500ba024c7fa80591f8605c41af85e5013d024e049863905fe3f0c551409380ba19ac31c843d046a09bc151908b153e120417f8f2306fa09c425a84a50e7200dc1af821905c2024c72480991a1e04c44d181cd11b104c61d993411e59017617f863900ba067c098820503ee073a098d08b00ba067c3358639087a196c11a82710dfe0bfc79194c9203a07440e5846320c2103c098835b09c1072e32d837d0396127c392813883a319ac31c805d087a196c11a826f2116067c17f84b5096e452c02c81d5039f514c89641cd8e26520a0e0c21303a1067e335863900ba10f432d823504e21bfc17f908b2456162418d865b087a21bc10390ad225a151c0fc835925de2c7a02ed11305fe5324791922b0b22162431c908b1f9e067c85586190c4a070418d831d04b60974a3481cb08d201748db41cb86fa4e3c87141c18c4a18646698207178223441be8546833f0bfc31c908b24aa48ac2c481c1033e186479541c1a1160bfc92a94c91e4648ac2c485911f9e18e4a348f2b0c321894867837d08d20e048db419fa19e21342a4820707064d4c191404984d20bfc14f942d009106760ce8a8b27862bf20cec5572836233c53c419392ae086c4b8409b82e6026a0bac9eb050627a20b7c3551fdd054e26a84a080030d6c00040ef823224d405980ef126d046608c80b31cad046648e81191242422c499892f23fe248a08cc91d29a219040598937003e24cc2e485af0c8a248c72b9129123e15447ef825704121f6c8fc8b8d0dfa1c0c3c7892f0a9e08fc08c88090b7a14b48ce940281df1c1449940b381de02cc26c892b09ae007c11e893502a6249c0b7854f126618ac5b2416f81de02cc26c892b09ae007c11e89351e9e24bc7d587cb12661df45d9415381de02cc26c8192816702cc11e8935126618ac5eb87a0816724a411e893502de) (ReplayFast.packedGroup 6 0x11d401a8d69019a45cc8cb808919aa350c09b8079108a010e0ef80b902ca010a03cc0511b6200d46b48101028600f41c48ed10bd63a4418b82450172063c761406980b63b2c0288db109ce0fb48cb809719aa0e141c6806880cf017c01a8d6900a236c40338079185d01c60288db1006a35a40a18ec5075601c203cc06707ea139c02d8ecb00a236c401a8d690202050c237929d1d8a048c36886bb0e6a01e4764906925f6033466a808925bd01e6078837f25fa10ac19283a500f1019e02d806720d200d46b492fb11be0232033d34300f5017e01a80671d9e017c00f813517ca01b6987847c80bf00d42ac805f003d019e033805b1d9601446d880351ad204040a18c45254a048c1bb837306f60db43658ec91d8a3b4476386d7189a01b473982b31d85019e02d8ecb00a236c401a8d690202050c026846f1d9e11d476381230da2019c95c9299020a3b22033c0511b6200d46b481010286048c36a875f00b63b2c23a8ec700ce12c403f8e1101164a42047c1f1062e3a42045c2bb1d520c5c045407f80a236c401a8d690202064202dc0511b6200d46b4810100fe139c02d8e1101ca064403f805b006a156409a8ece811700240f181f103d239cc76884ad1c95016e02d807f9d9e022c76480511b6200d46b481010286013405780b500fe059c9288d1b01ba3b349559367222a03e4004844f1d8a0dc40ea8e7303c6024a03fc08b1d9202d401a807f04b247a468d808f02e6137c26e85e10f4a094487b407f81163b2470880e700fd02d60458ec9006a35a46f180b51c22039c61b40b59bc600d46b4816701de550c6a140af81de02bc01a8d69016a378c5f28d4301e61b9a05ac0af02ce022c764819b01da02d2057c08b1d9200d46b48e1101ce30dc6f180af016b346c0478173221e137a057c0511b6200d46b48e1101ce04040a1803b006a47a412c4093807a4a34802803f0da24bd2047c0511b6200d46b48101028611bc24081331d8e1b741b582728117022c5af8e108117022c6f18ecd2a66335403d80511b6200d46b481010286048c08186cb074a1b04047407b9bc600d46b4807b17c9022e5af808b08de01446d880351ad204040a181330dae1b8c708809329f23352049d3311d99023e1c58c4708521c7c66a83d90169022e01a808f0126022c7674093871646da047c38b236e05fa045c0511b6200d46b481010286384408e803a80ff01446d88035036235a201dc4f1024500d604580351d9203ec0684035812602bc6f180df01aa022c07c800901da346c0798cd500762644765837702260f6403f83db1d8e0d7401a807d026231fc047822d03aa39ca098c08b01be03cc66a8093015e378c06a80f9001203b468d803b13223b2c1bb811307b20f6c76390971d8a0eac03f835d064a1b143998078822701446d88107230e1b1436d9349255a07c40f18ec701fb3b447ba8e7281a3034476640df9d9a022c068c1bf1d9d02be057808a8127022c0578ecf0116037c6f180931d8e3b34248848d00a236c408380d11d8a26447658373029211bc045815f188a070c320829100e6093c72586dd0dc20a2c3af8ea9095e46ac9fc80d5112e081418d40939bc60344762832700a236c408389911d960dcc0a4846f011601cc25f80930db21b7437087310e7e1d7c03c833d032a12bc1d2855307b2101c7688ec901f6507206fc4f71d99022e04589911d95034622e8ecc8117129404581130262007a045c08b044203ba045cecd08a604ec834845d1d8a3b2c66a81131d9e01446d88e11028a20a468d808b027a050406f8ec301a23a4407e848f00d23d94763414180a236c40a28140827b01446d883e5262204f20a0c0511b62136c7618b731fce4d2c7638069091e5474004858f1ce5037e708813b00a23b3c76688291a360434229906908ba3b14765845f089a335406f803b022636c40268c4508de04f40a08ec7049e2f04754803f04ea09a421482c303ae05dc1df8ed107ce0b1a0a0cecb00a236c41a3806917de0e342b58215085104f61ec83e525b21abc763413b803e044e767805f1d99041623f8ec481cb039c0728ec881d3037c0748cd481d714dc73940e581be03640728cd51a3610748b540e5988a039406f80d91d22335468d916b01d60ed41e1824280a30144767408d9a86378a03dd5331a85016e2808ecc80a3056c082805100b6335406b80e301c2346c7648e9107da069427e8cf509c101460288cd500b7041409d8ecc80a3044c7548ecb02aa04f40a08de3020a05640288ec7092601ec963925d006603fc6b491a31d9201c41d58ec500b602e4946405182263aa4765815506da00ec028808d200a1b4409e8de3234a44bc6b4408d827a378c046814102263aa4082815903de07cc05c8e911da204dc0378ec8827b4c540824113988a04f430880ef0282044c1264141820a44bc6b48de317ca350c09dc0f3110504de09d8ec481733aa40f580b91c95041608280ee826341a4a998ecc823b039c06f80d91d9233549338d1a820b44bc46388af189d03d613a803e80f70ddc03d91a31d9101a60a484751d8a3b441b7803b009a03d4748811d0e5a498c397872b0e760d440ca85350a6e15741ec8e73020a01a208ec04d1da23b1423a814901ea3a44252836f0076047439d8757095e4fe42b186a101be0c5c708411d81ea3a441b7803b06a2)) (q (ReplayFast.packedGroup 6 0x3ab46fa8db5129651bc5fe824503ea0b846908e4f261e336c028937901ae003201dd31500cd00c6018802100b6004c18a80f9062e066c7f48a6502b200ec021803d27661f0c7f385df000a31247568ed50f220edc026827b094e01442a080610325010e18a868326a500f601d80131fd21f0c7f3803d06f201a201dc0f90026066c0ac8a650062096c0108315062e010c01d868300c60a7c01e861906f23d44034c06112ed018e18a831713ea0ba403181f5155500ee44588fd00d100c60099115029d008618a80f9062e00ec0188021000601c498a91010056045406582df1cde377468b82cf0476275a038c317062a00ec018802118f636b2010cbfd1eb249547f38021077100c618a800304b608b418a831700620a7c43b88fd0c324ec47a8807b292e11dc5e740318076016c18b807104fe39140fa87c91cde00c415991011b5901c618a831700e21a2c03989bb24aa3fd43e4930f1c8a088c6664071862a004c4fc9091221e00fc08c82e88077016c18a8317055a01c401e827b007601e425d92551fea1f2498789bb1b32088c64c4079862e0c54038801300f242447a88619053e01fe01f80ee80f301c401e805b04f601cc18b8315053e00ec1568079261e32640c58bce80f70c241a28a6280f30c5c18a805b007a09ec039807104b623f401d82ad00f20b3c6c64079a762286c23b892480774c548ba803b1fea4234039c9eb061227e2038c05b00e209ec01e407185560ab418a831700e212ec92a891917fa27e48af93151b4101c618a831700e60c1c48a8fe713a63d640384073862a0c5c4f5834d00e300ec652405b80b6004c07c888480b735bc69b8317019d013602d8db480873ab476a86611db9004e021814f062a4adc0098197009a51a4096810f05be015a026c315256e004c07c8057009a1b9c038930f0779013618a8013256e015c07c804d1fda0b7487b807188fa03ba026c317002607f4102804c80d3018c4fa406785be09c48804063970e23fa02bc2e90005014666d818b1add00ee89780a72201004e0778317062a01440318129256e010c07c8013026a054481e80051db600ec34d861903cd00ee1dc845500420bcc4fd4013862a004c0288ba711b6019c0844013862a014495b864101f212e437380570026027c46d853104d200141bc87530075018e320829f0c4a105c280846880b70abc73c405181f2065c0318315256e0c5c028845d08ae019c08488db04d244bc02d83150212236c07c8197198a0c5c5e78ead1daa36d473c8edd1a6a19844b4406780862692030c3a108d6253202dc00502420de2028c315062e0a6c655844906820422021c04300b603ba021c19700b212e402880430c82096c18a80f9062e19b45de85e31ea242447f38617240e04d404384631eb60d042e181a3018d016e0cb805900a20c540219375062e095403084c922ee000c0b984b900b61f1c033854f10ae1e7c78c941706f1019e1bc8787030637c46ee86611bf90186028831500864dd401e805b062a010c9ba80510b920de40cb805909720c5c12a8ebb1e16197c3308fb100bf02044e7405b92f62a241798aa880a30c5495b4043862a4adc01e80f904b6065c021889700260c5417490ab1fea4c5430c8625261e51a424f80ef0bfa11f409a83ac8087065c02c8315062e00f417492551fea1f2498a930f28d2010c077847d009b04d475e87bb1ac227d2021c0f90dce13ec1c38eb71caa3bac6de8d7919ca2b5413c822300c100f618a80028077272417782fb1645005e8f48016806b12cc0d640179bee005c76c402d82da26fa00bc333074633a40c18035002e09d414a912f062a21f200bc183006a057c0768355025a36fc01580ff0626032c75d822d055a051c2714003800600140748e10800b000c62280171a36037406b80db1d9233547488ecf09fa00147664017a3d2000c66a80e31d923b3c1f684fd1fd20a32001c05f09ce01446d880351ad204040a1802d00b63b2c0288db1002e11d4763846f00063b247678377006a35a40a1803d009a3114368900500763aa423881e503de07cc7258e731d223b440d0854316a60fcc04183ef0482092a01dc0511b62013401a8d69007a050c02d8ecb00063b241bb86d1200a005c23a8ec708de017c8348317001207c40f180fc802f016c76580511b6200d46b481010076005c365403b80a236c401a8d690286040402f84e7005b01a476740178dae01ca001cecf00a236c401a8d690202050c0018e1102fe00ea001c05f09ce000c0618ec68007000c02f84e700b63b2c0288db1006a35a40808143009a0db423a8ecf0126010c07d802d1d8a005c21483a501ea058a00bc05b1d9601446d8847506da00d46b48101028640e48ee8017074a158ca0e8ed0808700d46b480511b6205fc61740038006014402d8ecb1b62010c763847507b2346c01a8d6900ce1b22034c12301ea0492033c05b1d960db4763804387ca3b3a001c0031d9d00b61c280428007017c273805b1d96000c1b38377012e3b22001c05f00b6019c76380691d9241a4016809924a205cc7e18003215500b6076805b1d9601446d88475006a35a40a1803d009a378c03d83d923d23354038807f010a0e2403c8ed1019600b404486a10e76075407583528113023c05c407f80e200d46b480511b62010c587407b81da016c76580511b62) (ReplayFast.packedGroup 6 0x5c69684e71c5e0364938814525d501466fb810708de139c27e84fb1e063c2c1bb84be8087001c060807909aa13f40cc81590926134c89781391e0600ac08a80cd1df234b419983db11a606ca019d1f50f9a1e3c3a685ab081a490c11993c8802b16e41058f550b8e0ca48a34007802a001a016c5ad00e1005601984cb0562141c83d9089002a03bc0288a24802b19aca6884cb056218e4019850f00860cdc01687790029010e232806507e100ce31c84cd00264224158803300c2119a019c01329a22eec01984fd008500be89489e6801b0be40774001800203bc017800b002a003452f402f802a297c077802f14c228247d987d70d4645f44e6402f802a297c0778001149627348be87cd0f1e1e2437e82fb141200bc4f18073041a50e42028a2910b20d1c877811714b100be00a8a5f01de273401789f522520a8450c402fa26e196452086431412005452f80ef139a45f4319815c801b00bc0014001800227d400694d114be0bf400180ef005f0bec4e6400d801a29842e4800113ea534452f8a19139a08a4017400184ea0034530800101dd0036059801514be16ac04089f50c66449c17c87cb0f8a3fac006808321de2964504912b02a610dc520408389aa020a006c0b314be27d4319800d14310206059801514be273417d917d00061f147a582fd0101020e52084d7174a28da040ca5f139a0bec50c850b04163c6c5044077866a00da023c6770cf217e42fd8579008e0b5202bc5ab004e28045d289fe808703bca648cf680670ac426585070a12057c01940078086001c00a802d20f632ba021c0ef002a001c021802d02ea015c15c803f005a0e943458cfb01563af46458cea80af00540168007008605d4322868b13f603bc35f8cfa8087001c0168303002a03bc7918057050601dc040804314f1020600a802d15e203ba03bc02d00ae0c0c79185c9005a1a2c00a879b050610ec077405786063c8c01680150c8a015c58983950d162b4403b90fa80af0c0c79180ef005a0054a0b8a75141d010e17788bb282d00b607780810106010c01687391642021c0408a9d07ba07842e385cb168a2d5402b8b40810f00b40408739010e014609a8050810f05cc2084043808600b44e840438102014401687390156104c5bf81731bda54cc654402d8e7200b48a185890086169c043823d0176020400a808905a22712044c0ab072a022426287670e8e104c1d7408982da0b44509402d810e08f439c8015007e05cc8779091005a112c0b6823913ae1ddc4fd402d805a37ea043c081047a020e265805081031ce4041808720f608f45078081011228941738015211200fc877909113fa27b4513821f13b102263418adf05d6000a040c3032762483c2048b15010208f2041c739010641ec50740838e72021c83d823d002a02248a1858929a2010c5108083017502264f6823d002a09944fe82b911122702043d07b1459020e93290b1176501ce2d789e306ca28da00ad07b01de001c0448015007e01ca00ac089149628a49d891430b12169c043808b05de020c2888395011a2a9c00a85c903760b343d9408d9452021c0448a4b228616242d3808b05de104c0218a95086e3e240c487608117104c54280ab072a4f143a287471fd606ec8268b27163a010e021869681135324a6884cb056242244fa80ef00a202240b9850b162e2cdc14281af023e374466f843e8113014454540878606000a041c9ad05de2722040c2ef000501ee086807503fe0a7a03cd12f1939000600089f500f205cc285807b099637da03dc9f50002012403cc00714be18cc17c80b11e4e1d8c51b8a41202643d452c400193ea1a2c01f807914be18cc17c80b1224e3c9c3b19013146e1f145208a59000210d416c90ec80f3001c039c1730a1637ea038c39508264f540dd406382ca018a034c00b01dd019e37d803b13a9018e03183130142000a031c31305924adc88a4061865e119202dc01d0a1d015e21e800080a30e9431d8051031a016c028818d00ae0e8a019c6390c7619ac0888033070a019202bc0572415016e9bd8bbb19390146028805b015637dc016c0070059016e717863b28d20144052817305fe11f202bc2ff02e501461d280a31c5d00ce31d812d00661104101404d978a3ba41b48ef480930c1402b404389aa026a018c62f0501009632a81c68043096c0e04001800248c2009c4ff009100361798906800b009418a8005001a00c411e801312d6014402d895480270094009831701f2066c0ac834f062a0014006823d004201343848042804b00c401240439d5a010c13d8d6e80b70bdc49d404381f23ab46da8e79028e079415f87170d9a23841a78d6e80630c54002800d0062010c18b80f900260d3c18a8877006202840024031800e0c5c18a80f900260d3c0188005001a2e7c30d8a6c80a30c54894826911b6053a012c315000a00344b6802500a2003418a8005127625ac17b85b912aa40f4894816b123e175c7e84025800e00344b0800d12da09ac4b483150d06259c00282551276165c2e491f90abe257c2f78bcf004901464b0896b05e224ea026c96112aa0bb44b54031995600c2021c04305e629f2021ca7705f62bd201ecb751db50036006815f0026451201dc293129500c634188fc804307dc18b8fe7047a06a4174400d80b60c5418b8021006212ec92a803b000a))) (q (q (ReplayFast.packedGroup 6 0x139c030907d02d6371c060406180461a7c81e803e807307147eb8060806b026c0098035016900de3b9876709de00dc045839520863c843018013016a03bc0bd817d0f02021a01bc0370136008c07780bd2706023c00980b50b9a033c04380a115f216bc04185f10f561af201bc2cb0e46004c05a80ef006b035c3c180ae80270074009908d0181004e01a8037226e004c03f40358136004c04780a30c9218bc26380ee8027007c237803901de44a406b817300be37c2008c01d0102004c32080108027007404085ab0b960f6425984e708de01e410e8a2d006a004c0778f0107ee1f343a3878f242a1f4ca2e85ed0be20cdc054854f04aa07c48308a87225e34e203cc01d29ee0202008c6290c7a000400880791f9a1bdc5124011945a295c008908e8103020404540358966441c0778017225e00d2040c001013e538c3ed878f0e9a12cc21e846d082a0d1c066865b0932005c077407d8a9e3d3c041407b948a16ac0368c9b000101e67e689ec80db01e403680b923ea1f343c489ff00ce015c4ed8a35283628da03cc06d017247d43e28f1914763ecc4ff406d817218ac51b40678bc600ea024c04901dd015e2ed803a80a319dc33c85f51e49011e0b694951f0e011a026c39f0d463e3a022c17901dd010e0218a3f063228ba021cb3113fe109451a403b803a33d478e401d888600747a88bbd1fce008c000803b09ce28fc42380c1145e210c5098451041d00ee00e8f51212204d4305844300722ef47f383630cda0114367401d888600e4059803b009a046c00e8043074500ee026803a8087110c01c804300b6013600280508087110c01c84fd0076110c7f3934b01ee2ef404e804d09fa04d427380b300f23c2c6fb8dbf0d9e263201dc443007200ec00e850f01664e1c9f1403b888600e400e8fe724ba02b40b993830166010c2bd92c303ba00ec02b80ae80a301447f38443177a01b403382631389019e5de84431fce01440368a9100ce2ef47f380b300f6144c25585ab0012095c57f89c280f7285c4e582a1013101b64eb89dd13c2209c4ed80bf01dd014622180391fce2ef401186990d36166409a80ef270607748788051074e27744dc89e1016a27544e986530b5e448a033c0cf0011008e0338037177a195c01185e3042601f49c1808c804700dc5de90a90c32195c32c8023000a02cc036945105b61bec00181d3016901b616e806d27060772011c037177a42a432c8fe50c32195c03d90f105ba0b9c059802301020c840578a09140e09542014023a22e0c4496194410df641cc05a802327c501ee01b859905b63c740018135008603ba033c037177a195c32c86190cda456c16f82e51b6e02242c8859928a204d481e80b300da01e41d190f706165104033406d800a45d41898066806f00dc00f40539d5a48dc6da403780a600dc32b8a09015e53bc5034053806e19641e2403780a6195c32c803700da01ec7f28fc32706021492f84891dad021616081d9010a35541b080dc80f736dc036c619014e00dc077803f00160f54001806d008500de30c86570c2e01ec05d80ef1f8600fc005803681771864053c06905bd01ee6db911105fa19647f2807b0176424405340bb8cb2334ca20886f25aa10c43fc40a7a22219647f2807b0cae0206053832080f7195c88a83130d3a036203ac0a101dd017e2538000806f0b7410c82df24aa00dc040874900be01ec03a8ba9190d029e7ac803a812f028c04c80870eee02d2029c0530cb22712044c0d321520b92029c6570c32014c2f1821322b602245de936700fa02360ec88f480fb01f412d93be8113186402990ab00d24242029c053003e19645de8657011203044ee8a3f148228bc2dc82090a26174c1cb86b31f2e506a044c6591401014e04486570cb2186402989bd152a2a4c31585ab0aae2f6453490ab22520b9c53882d30ce9014e04486570cb2182c077917d05f61f3437e878f011a014c04b8ac72872223c11288cf14422b045a34053811a0224077917d0f9a1e3c32b86590c86025c2ab85c70632233c4758abf1442037c0298ac4812f03bc30c84e7012d023604480ef22fa1f343c486fd05f6139c32b86590c32182c5818b4b011a2b2404bc18521550236a1c871d044a4d7c510854f03564c145a440898cb2029c04480e3011a18bc06a86570cb2025c06180a70c86155c2e385af2742431491083cb0175038e32c80890cae025c06180a722521ddc05d40df9f5641043e6873d290903766de8ef71e11036e10b8ff505c20b7c2cc821904e222c206cc1db0075018e03180ee81a7084c069405f87c605ca024c47700bd001e00380488143001c05040d7800e06f202fc00700bd03560038abc81a3001c1ff40cf800e51fa066c0070e85032e0038864818f001c43040c3800e2c12060c007148502ee0038aca8173001c51c40b5800e2792057c0071415029e0038b4e8147001c52f409f800e298a04dc007143502660038a5a812f001c5a64093800e0c12047c00713ed02360038ae68117001c5154089800e2a5a043c007139d020e0038a548103001c2684073800e1344259801c80e3001c1434061800e4e6a028d08122e6143a021c2e702c215ba00bc007002e05ac26a84d30086298c51c81fb14bd010e26a84d3067e28ec1cb8400802f001c02180c11b7e0144003846f0182010c6df8df7020e) (ReplayFast.packedGroup 5 0x4c00087a70c5616ac32d80190b0210d41518045143900660068a0d05b2004c13386ff1439004e000801f001e1e9c3e5877d0eaa18ac0068a4500be10dc3e88bb5055211e2006c02100320034007804d00261f5c3e28feb0eea05ac81e802280430064014800e80330124006800f117a0cfa009c04d0fae0142006c0130042003400780190053011c0774019801e18cc00c86730f8a3c64011cfb313f50036006800e8033003c2ba8577001a0062010c013001e0084011806c8043003c00980210ca21fba010c00f002603bc89387c51e323fac3e690450c663c9c3ba901302d6085c33789bd1402281c9f6914d01b6084c010854f000a0b942d9914904e2012c502852500d5008e00680b0802701d44f486510b92003c7d089ba801f00ac057800f0116004c04780371f661f643be80a326d201f49274013a25200d401b400f8b5a00dc2e480af0ca2032c0638395001e007c20981bb005a00f47d9833b14ea1d1c3c787dd06e64f1490986a501c20152007c0370b92003c1d280132252031407780870156008a009c3a5002600a4040806c805300dc05780b5061a19448b487db0e0600e43c680868047023c0578ce9014601cc15c80631999003ea3c80c08017003c00e8041123e002c81e803f1b6d002e0078041123e0074011869b0cde002c01f864100510106029802300820074011869b09ba014e00e907d0d1600dc000806d003e18ac0194041a06a501201ec5ad008100ae06880368033449402687c50fae3fac79d400f80463d42002c06905ce00147f392d522621a2c12a8001006e01b45988403147d0016007801924ba00147f2813f005641d41ce80ee8033003c18882e7007a02bc50688c91401003e00f800f000a3c4c3fc953300ae014c4788807077e00640b980ef012604ac4ca405380ae00143fc805900a644bc0da4057862200143fc872500de1eec0004053984a126a01ac5c90069012e0648076806f004c04f4035816a004c04f80af061a01c404382090146191406780971f4e16bc0048b8d0fb61f6400287250ace159437e87030f1e1df43c6931d0be207142028035011e0bf4134800300ba230401b82b71c2a02dc66d80c100a60624097804a806f000c05780c70196042c67e829d1a9606ac8908189044d00d63db84a500b6025400f4013806a1e2400980b5015e00dc877801d006a1e3c00980b50b9a018402b84d90146030403c80830b52157c06785ee80f3028c01a878f002602d403c854f119e021a03cc01f05a23d3c0454061815e00d43c48013016a00de04c941b014500d601a801d003d00d601b8723006a03ba01bc037081a01b43b380ef0bc2)) (q (ReplayFast.packedGroup 4 0x1b487a804e800b03bc0008003001e13242d58005148a01ec7f8841d086e295c1fb86310f9a1f1437e8feb02f2130450e8585000e0cdc1e789d1014a0bec1158539005e27e2003c0ef001e0004001800507ee1f34822807b1fe2001c52b4005800613240778001001e426c00b8a5707ee1f348228005066e001e2908a60800b12cc86c806508ca19040b7400180021c1400740038006004c0058006800700340078a0d002627e44e88f350f961df438787cd0e8e000c00282e7001229840188261249e06ac52b854f001e4d3479b83370bd648545164003801a003c001844501dd004e00f800f0002004c00c801b002a009c02140158032000400d8b010026003c00f801500be1e9c005800f000218ac3e5877d0816155c50b82670fa10056000800b001e18ac2d58a13147e099c07782f323fa1f343e580151389006e00c80130016003c000862b003e16ac2ed91f50076009c00d80451425006e000864b0f961df43aa800f0c56017c09387d08033004c00c85db233100660098001003e41f4007862b00da019c18c803313c1004e00780010c56007c2d5800d141a21b443482d90f4e1f343e587890f1e1df4009846f003229741ba809111020c649de94ef076200942f681c902aa0a9c25484191eae451c00d86aa80330034506800f05b2) (ReplayFast.packedGroup 1 0x1801d001e03bc0008005145a0fdc3e28feb000e41345224007801e00040028a2d10d2000c273846f0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28710 : (runProg 6 (evenMask 217) (s28710,get4 s28710 0) p28710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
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
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h45 h46 h47 h56 h64 h78 h79 h86 h91 h95 h96 h106 h109 h120 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s28710 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4004 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z4957 u15 15) u79 79) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2028,Z6370,Z2028,Z2028⟩,⟨(R u57 Z2922 57),(R Z7414 u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4154 u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1310,(R Z5106 u86 86),Z1310,Z1310⟩,⟨Z2220,Z6733,Z2220,Z2220⟩,⟨(R Z3205 u128 128),(R Z7630 u47 47),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4674,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1533,(R Z5476 u91 91),Z1533,Z1533⟩,⟨Z2493,Z6957,Z2493,Z2493⟩,⟨Z3539,(R (R Z7836 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨Z658,(R Z4842 u78 78),Z658,Z658⟩,⟨(R u68 Z1853 68),(R Z6018 u47 47),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2731 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z4049 u15 15) u79 79) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1090,(R (R Z4993 u15 15) u79 79),Z1090,Z1090⟩,⟨Z2061,(R (R Z6490 u64 64) u128 128),Z2061,Z2061⟩,⟨(R u121 Z2942 121),Z7474,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4258,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1338,(R (R Z5184 u86 86) u124 124),Z1338,Z1338⟩,⟨Z2240,Z6769,Z2240,Z2240⟩,⟨Z3319,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z461,(R (R (R Z4735 u15 15) u78 78) u79 79),Z461,Z461⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5571,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2581,(R (R (R Z7008 u64 64) u95 95) u128 128),Z2581,Z2581⟩,Z3593⟩,⟨⟨(R u65 Z840 65),(R Z4883 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1909 117),Z6130,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2750 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4080 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1156,(R (R (R Z5026 u15 15) u79 79) u124 124),Z1156,Z1156⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6562,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7518 u46 46),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4362 u91 91),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1419 u32 32),Z5263,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R Z6817 u64 64) u128 128),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3382,(R (R Z7738 u47 47) u95 95),Z3382,Z3382⟩⟩,⟨⟨Z546,(R (R Z4757 u78 78) u86 86),Z546,Z546⟩,⟨(R u106 Z1752 106),Z5737,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2648,(R Z7064 u46 46),Z2648,Z2648⟩,Z3647⟩,⟨⟨(R Z915 u86 86),(R (R (R Z4909 u15 15) u79 79) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1965,Z6214,Z1965,Z1965⟩,⟨(R u117 Z2787 117),(R Z7290 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4113 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1235,(R (R (R Z5055 u15 15) u79 79) u124 124),Z1235,Z1235⟩,⟨(R u106 Z2182 106),(R Z6674 u46 46),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3072,(R Z7574 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z346 4),Z4526,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1497 u95 95),(R Z5360 u124 124),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R Z6873 u64 64) u128 128),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3430,Z7803,Z3430,Z3430⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4799 u78 78) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1815,(R Z5866 u124 124),Z1815,Z1815⟩,⟨(R u56 Z2678 56),Z7123,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3733⟩,⟨⟨(R u4 Z973 4),(R (R Z4932 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2003 u47 47),(R (R Z6292 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2846 117),Z7360,(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z3963 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4025 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1027 53),(R (R (R (R Z4963 u15 15) u79 79) u91 91) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u56 Z2033 56),Z6394,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R u57 Z2929 57) u61 61),Z7439,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z175,(R Z4182 u86 86),Z175,Z175⟩,⟨Z1316,(R Z5114 u86 86),Z1316,Z1316⟩,⟨Z2224,Z6740,Z2224,Z2224⟩,⟨Z3209,Z7641,Z3209,Z3209⟩⟩,⟨⟨(R u1 Z404 1),(R Z4683 u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1566,(R Z5493 u91 91),Z1566,Z1566⟩,⟨(R Z2503 u128 128),Z6969,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3547,(R (R Z7843 u46 46) u47 47),Z3547,Z3547⟩⟩,⟨⟨Z666,(R Z4847 u78 78),Z666,Z666⟩,⟨(R u68 Z1860 68),Z6062,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),(R Z7184 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4054 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1100,(R (R (R Z4999 u15 15) u79 79) u124 124),Z1100,Z1100⟩,⟨(R Z2077 u120 120),Z6506,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z2946,(R (R Z7482 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z243,(R Z4302 u124 124),Z243,Z243⟩,⟨Z1344,(R Z5192 u86 86),Z1344,Z1344⟩,⟨Z2259,(R (R Z6778 u64 64) u128 128),Z2259,Z2259⟩,⟨Z3341,(R (R Z7696 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u106 Z476 106),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u1 Z1668 1),Z5586,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2602,(R (R Z7026 u64 64) u128 128),Z2602,Z2602⟩,Z3611⟩,⟨⟨(R u65 Z851 65),(R Z4888 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,(R Z6158 u47 47),Z1931,Z1931⟩,⟨(R u56 (R u53 Z2754 53) 56),Z7242,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩,Z3831⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4088 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1176 u95 95),(R (R Z5037 u15 15) u79 79),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2166 106),(R (R (R Z6600 u64 64) u95 95) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3002 57),(R Z7528 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z323,(R Z4410 u124 124),Z323,Z323⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5282 u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u106 Z2385 106),(R (R Z6828 u64 64) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3390,(R (R Z7758 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4765 u78 78) u86 86) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1771,(R Z5804 u124 124),Z1771,Z1771⟩,⟨Z2661,Z7072,Z2661,Z2661⟩,Z3677⟩,⟨⟨Z932,(R (R (R Z4915 u15 15) u79 79) u86 86),Z932,Z932⟩,⟨Z1969,(R (R Z6230 u64 64) u128 128),Z1969,Z1969⟩,⟨(R u56 (R u53 Z2808 53) 56),Z7301,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4117 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1268 121),(R Z5064 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2186 106),(R Z6694 u46 46),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3076,Z7582,Z3076,Z3076⟩⟩,⟨⟨(R u4 Z353 4),Z4594,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1505,Z5397,Z1505,Z1505⟩,⟨Z2472,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2472,Z2472⟩,⟨Z3472,(R (R Z7811 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1822 4),Z5958,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2690,(R (R Z7136 u64 64) u128 128),Z2690,Z2690⟩,Z3739⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4937 u15 15) u79 79) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2010,Z6322,Z2010,Z2010⟩,⟨(R u56 Z2871 56),(R Z7379 u46 46),(R u56 Z2871 56),(R u56 Z2871 56)⟩,(R (R (R Z3976 u15 15) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4032 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1062 117),(R (R Z4968 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u56 Z2042 56),Z6426,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2934 121),(R (R Z7452 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z202 65),Z4198,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1322,(R Z5147 u86 86),Z1322,Z1322⟩,⟨Z2232,(R (R Z6747 u64 64) u128 128),Z2232,Z2232⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7651 u64 64) u128 128),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4697 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1643 96),Z5523,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6980,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3568,(R (R Z7849 u46 46) u47 47),Z3568,Z3568⟩⟩,⟨⟨(R Z780 u15 15),(R Z4853 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1871,(R (R Z6098 u64 64) u128 128),Z1871,Z1871⟩,⟨(R u117 Z2741 117),Z7191,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4061 u15 15) u79 79) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1131,(R (R Z5005 u15 15) u79 79),Z1131,Z1131⟩,⟨(R Z2081 u120 120),(R (R Z6529 u64 64) u128 128),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2951 57),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z251,(R Z4314 u91 91),Z251,Z251⟩,⟨Z1353,(R Z5220 u91 91),Z1353,Z1353⟩,⟨(R Z2268 u42 42),(R Z6789 u46 46),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3355,Z7721,Z3355,Z3355⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4746 u15 15) u78 78) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u65 Z1698 65),Z5687,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,(R (R Z7036 u64 64) u128 128),Z2610,Z2610⟩,Z3633⟩,⟨⟨Z885,(R (R Z4895 u78 78) u124 124),Z885,Z885⟩,⟨(R Z1949 u46 46),Z6170,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2758 53),(R (R Z7256 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4096 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1180 u95 95),(R (R Z5042 u15 15) u79 79),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2174 106),(R Z6642 u47 47),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z3012 57),Z7555,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z332 u79 79),Z4478,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1469 u61 61),Z5302,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z6845 u47 47),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3417,(R (R Z7768 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z563 4),(R Z4773 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1789,Z5838,Z1789,Z1789⟩,⟨(R u56 Z2667 56),(R (R Z7081 u64 64) u128 128),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3691⟩,⟨⟨Z950,(R (R (R Z4920 u15 15) u79 79) u86 86),Z950,Z950⟩,⟨Z1973,Z6254,Z1973,Z1973⟩,⟨(R u53 Z2818 53),(R Z7316 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4122 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1280 121),(R Z5079 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2191,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2191,Z2191⟩,⟨Z3158,(R Z7588 u95 95),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z367 68),(R Z4610 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1509,Z5417,Z1509,Z1509⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6900 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3496,(R (R Z7817 u64 64) u128 128),Z3496,Z3496⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4817 u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1831 4),Z5974,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7159 u46 46),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3759⟩,⟨⟨(R u4 Z989 4),(R (R Z4945 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2018,(R Z6338 u47 47),Z2018,Z2018⟩,⟨(R (R u56 Z2883 56) u64 64),(R (R Z7391 u64 64) u128 128),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩,(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4042 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1069 117),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u56 Z2050 56),Z6466,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u121 Z2938 121),(R (R Z7467 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4234,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1331,(R Z5164 u86 86),Z1331,Z1331⟩,⟨Z2236,(R (R Z6763 u64 64) u128 128),Z2236,Z2236⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R Z7672 u64 64) u128 128),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4726 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5531,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6999,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3585⟩,⟨⟨(R u96 Z804 96),(R Z4871 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z6110,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u117 Z2745 117),(R (R Z7214 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3808⟩⟩,⟨⟨⟨Z35,(R (R Z4066 u15 15) u79 79),Z35,Z35⟩,⟨Z1137,(R (R Z5010 u15 15) u79 79),Z1137,Z1137⟩,⟨(R u57 (R u45 Z2100 45) 57),Z6540,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7510,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4342 u91 91),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1398,Z5252,Z1398,Z1398⟩,⟨(R u106 Z2279 106),(R Z6802 u46 46),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3375,(R Z7728 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4752 u78 78) u86 86),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1734 u42 42),Z5697,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2634,Z7053,Z2634,Z2634⟩,Z3641⟩,⟨⟨Z899,(R (R (R Z4904 u15 15) u79 79) u86 86),Z899,Z899⟩,⟨Z1961,Z6184,Z1961,Z1961⟩,⟨(R u53 Z2762 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4103 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z5048 u15 15) u79 79) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2178 106),(R Z6662 u47 47),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z3037 121),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4502 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1479,(R Z5320 u91 91),Z1479,Z1479⟩,⟨Z2444,(R Z6854 u95 95),Z2444,Z2444⟩,⟨Z3424,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z577 68),(R Z4787 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1805,Z5855,Z1805,Z1805⟩,⟨(R u56 Z2672 56),(R (R Z7106 u64 64) u128 128),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3726⟩,⟨⟨(R Z967 u91 91),(R (R Z4925 u15 15) u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1977,Z6274,Z1977,Z1977⟩,⟨(R u53 Z2822 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4132 u86 86) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1299,(R (R Z5090 u86 86) u91 91),Z1299,Z1299⟩,⟨(R Z2212 u47 47),Z6719,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z7604 u64 64) u95 95) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z377 68),Z4650,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1519,(R Z5447 u91 91),Z1519,Z1519⟩,⟨Z2485,Z6933,Z2485,Z2485⟩,⟨Z3527,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨Z653,(R Z4824 u78 78),Z653,Z653⟩,⟨(R u4 Z1837 4),Z5992,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2725 53),(R (R Z7167 u46 46) u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3775⟩,⟨⟨(R u68 Z1004 68),(R (R Z4951 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2024,Z6350,Z2024,Z2024⟩,⟨(R u57 Z2917 57),(R Z7395 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z3994 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4008 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1013 68),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2029,Z6378,Z2029,Z2029⟩,⟨(R u57 Z2926 57),(R (R Z7422 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4162 u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1311,(R Z5108 u86 86),Z1311,Z1311⟩,⟨Z2221,Z6734,Z2221,Z2221⟩,⟨(R Z3206 u128 128),(R (R (R Z7631 u47 47) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4676,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1539 96),(R (R Z5478 u91 91) u124 124),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2495,(R (R Z6958 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3540,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z660,(R Z4843 u78 78),Z660,Z660⟩,⟨(R u68 Z1854 68),Z6022,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),Z7173,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4050 u15 15) u79 79) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1093,(R (R Z4995 u15 15) u79 79),Z1093,Z1093⟩,⟨Z2065,(R (R Z6492 u64 64) u128 128),Z2065,Z2065⟩,⟨(R u121 Z2943 121),(R Z7475 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z225,Z4266,Z225,Z225⟩,⟨Z1339,(R Z5186 u86 86),Z1339,Z1339⟩,⟨Z2241,Z6773,Z2241,Z2241⟩,⟨Z3331,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5575,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2582,(R (R Z7015 u64 64) u128 128),Z2582,Z2582⟩,Z3594⟩,⟨⟨(R u65 Z843 65),(R Z4884 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1913 117),Z6142,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2751 117),Z7227,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4085 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1158,(R (R Z5027 u15 15) u79 79),Z1158,Z1158⟩,⟨(R u121 Z2123 121),(R (R Z6566 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2999,Z7520,Z2999,Z2999⟩⟩,⟨⟨Z304,(R Z4366 u91 91),Z304,Z304⟩,⟨(R Z1420 u32 32),Z5267,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z6818,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3384,(R (R (R Z7740 u64 64) u95 95) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4759 u78 78) u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u106 Z1755 106),Z5746,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2649,Z7066,Z2649,Z2649⟩,Z3651⟩,⟨⟨(R Z916 u86 86),(R (R (R Z4910 u15 15) u79 79) u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1966,(R Z6218 u46 46),Z1966,Z1966⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R (R Z7291 u47 47) u64 64) u128 128),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4114 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u57 Z1239 57),(R (R Z5056 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2183 106),(R Z6678 u47 47),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z3073 u64 64),Z7576,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4529,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1498,(R Z5370 u124 124),Z1498,Z1498⟩,⟨(R Z2452 u79 79),(R (R Z6877 u64 64) u128 128),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3469,Z7806,Z3469,Z3469⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4801 u78 78) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1816,(R Z5867 u124 124),Z1816,Z1816⟩,⟨Z2681,(R (R Z7127 u64 64) u128 128),Z2681,Z2681⟩,Z3735⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4934 u15 15) u79 79) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2004,Z6306,Z2004,Z2004⟩,⟨(R u117 Z2847 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R (R Z3973 u15 15) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4026 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u53 Z1032 53),(R (R (R Z4964 u15 15) u79 79) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u56 Z2036 56),(R (R Z6398 u64 64) u128 128),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2930 121),(R (R Z7443 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4186 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1317,(R (R Z5135 u86 86) u124 124),Z1317,Z1317⟩,⟨Z2225,Z6742,Z2225,Z2225⟩,⟨Z3211,(R (R Z7642 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z415 65),Z4686,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1568,(R Z5498 u91 91),Z1568,Z1568⟩,⟨(R Z2504 u128 128),(R (R Z6970 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3550,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨Z669,(R Z4848 u78 78),Z669,Z669⟩,⟨(R u68 Z1862 68),Z6074,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2738 117),Z7186,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4056 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,(R (R Z5000 u15 15) u79 79),Z1101,Z1101⟩,⟨Z2078,Z6510,Z2078,Z2078⟩,⟨(R u57 Z2947 57),(R (R Z7483 u46 46) u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z248,(R Z4303 u124 124),Z248,Z248⟩,⟨Z1346,Z5197,Z1346,Z1346⟩,⟨Z2261,Z6781,Z2261,Z2261⟩,⟨Z3351,(R Z7699 u95 95),Z3351,Z3351⟩⟩,⟨⟨(R u106 Z482 106),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u65 Z1689 65),Z5657,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,(R (R Z7030 u64 64) u128 128),Z2607,Z2607⟩,Z3613⟩,⟨⟨Z864,(R Z4889 u78 78),Z864,Z864⟩,⟨Z1937,Z6162,Z1937,Z1937⟩,⟨(R u56 (R u53 Z2755 53) 56),(R Z7244 u46 46),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,Z3832⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4093 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1177 u95 95),(R (R (R Z5039 u15 15) u79 79) u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2167 106),(R (R Z6626 u64 64) u128 128),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3003 57),(R (R Z7530 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z328 u79 79),Z4414,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1447,Z5283,Z1447,Z1447⟩,⟨(R u106 Z2386 106),Z6833,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3412,(R (R Z7762 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4766 u78 78) u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1782,(R Z5808 u124 124),Z1782,Z1782⟩,⟨Z2662,Z7076,Z2662,Z2662⟩,Z3683⟩,⟨⟨Z935,(R (R (R Z4916 u15 15) u79 79) u86 86),Z935,Z935⟩,⟨Z1970,(R (R Z6232 u64 64) u128 128),Z1970,Z1970⟩,⟨(R u56 (R u53 Z2809 53) 56),(R Z7303 u46 46),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4118 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1270 121),(R Z5072 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2187 106),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7584 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4598,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1506,Z5402,Z1506,Z1506⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z6882 u47 47) u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3491,(R (R Z7812 u46 46) u47 47),Z3491,Z3491⟩⟩,⟨⟨Z599,(R (R Z4811 u78 78) u91 91),Z599,Z599⟩,⟨(R u4 Z1825 4),Z5962,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R Z7142 u47 47) u95 95),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3741⟩,⟨⟨(R u4 Z984 4),(R (R Z4938 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2011,Z6326,Z2011,Z2011⟩,⟨(R u56 Z2878 56),(R Z7384 u46 46),(R u56 Z2878 56),(R u56 Z2878 56)⟩,(R (R Z3978 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4038 u78 78) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1064 117),(R (R Z4970 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u56 Z2044 56),Z6442,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2935 121),(R Z7459 u95 95),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z206 65),Z4206,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1325,(R Z5160 u86 86),Z1325,Z1325⟩,⟨Z2233,Z6749,Z2233,Z2233⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7656 u46 46) u95 95),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4698 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1644 96),Z5525,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6981 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3575,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4854 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u53 Z1874 53),(R (R Z6100 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2742 117),(R Z7193 u95 95),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4062 u15 15) u79 79) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1132,(R (R Z5006 u15 15) u79 79),Z1132,Z1132⟩,⟨(R Z2082 u120 120),(R (R Z6530 u64 64) u128 128),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2953 57),(R (R Z7488 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z258,(R Z4322 u91 91),Z258,Z258⟩,⟨Z1358,(R Z5221 u91 91),Z1358,Z1358⟩,⟨(R u106 Z2269 106),Z6791,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3357,(R (R Z7722 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R (R Z4748 u15 15) u78 78) u79 79) u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u65 Z1700 65),Z5692,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z7038,Z2611,Z2611⟩,Z3635⟩,⟨⟨Z888,(R (R Z4901 u78 78) u124 124),Z888,Z888⟩,⟨Z1952,Z6174,Z1952,Z1952⟩,⟨(R u53 Z2759 53),(R Z7259 u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4098 u15 15) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1181 u95 95),(R (R (R Z5044 u15 15) u79 79) u124 124),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2175 106),Z6646,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3013 57),(R (R Z7556 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z333 u79 79),Z4489,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1470 u61 61),(R Z5310 u124 124),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2432,Z6846,Z2432,Z2432⟩,⟨Z3418,(R (R (R Z7786 u64 64) u95 95) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z564 4),(R Z4777 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1790,Z5842,Z1790,Z1790⟩,⟨Z2668,(R Z7086 u95 95),Z2668,Z2668⟩,Z3716⟩,⟨⟨Z956,(R (R Z4921 u15 15) u79 79),Z956,Z956⟩,⟨Z1974,Z6256,Z1974,Z1974⟩,⟨(R u53 Z2819 53),(R (R Z7319 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4124 u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1282 u91 91),(R Z5086 u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2197,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2197,Z2197⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7596 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4612 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1510,(R Z5424 u91 91),Z1510,Z1510⟩,⟨Z2481,(R (R Z6916 u64 64) u128 128),Z2481,Z2481⟩,⟨Z3498,(R (R Z7822 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4819 u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1833 4),Z5978,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2718 u120 120) u124 124),Z7161,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3761⟩,⟨⟨(R u4 Z990 4),(R (R Z4947 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2020,Z6342,Z2020,Z2020⟩,⟨(R (R u56 Z2885 56) u64 64),(R (R Z7392 u46 46) u47 47),(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩,(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4044 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,(R (R Z4977 u15 15) u79 79),Z1082,Z1082⟩,⟨Z2052,Z6470,Z2052,Z2052⟩,⟨(R u121 Z2939 121),Z7468,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4242 u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1335,(R Z5176 u86 86),Z1335,Z1335⟩,⟨Z2237,Z6764,Z2237,Z2237⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R Z7677 u64 64) u128 128),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4730,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5533,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7000 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3586⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4873 u78 78) u124 124),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u117 Z1900 117),Z6114,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2747 117),Z7217,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4068 u15 15) u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1146,(R (R Z5011 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u57 (R u45 Z2102 45) 57),Z6542,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u121 Z2979 121),(R (R Z7511 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4346 u91 91),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1403,(R Z5255 u124 124),Z1403,Z1403⟩,⟨(R u106 Z2281 106),(R (R Z6805 u64 64) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3376,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4753 u78 78) u86 86) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1735,(R Z5699 u124 124),Z1735,Z1735⟩,⟨Z2635,Z7057,Z2635,Z2635⟩,Z3642⟩,⟨⟨(R Z911 u86 86),(R (R (R Z4905 u15 15) u79 79) u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1962,Z6186,Z1962,Z1962⟩,⟨(R u53 Z2763 53),(R (R Z7286 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4104 u15 15) u79 79),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u96 Z1213 96),(R (R Z5049 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2179 106),Z6666,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z3039 121),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4506,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1481,Z5333,Z1481,Z1481⟩,⟨(R Z2448 u109 109),(R (R (R Z6855 u64 64) u95 95) u128 128),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3425,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u68 Z580 68),(R Z4792 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1808,Z5856,Z1808,Z1808⟩,⟨(R u56 Z2673 56),(R (R Z7117 u64 64) u128 128),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3727⟩,⟨⟨(R Z968 u91 91),(R (R Z4926 u15 15) u79 79),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1984,(R Z6282 u47 47),Z1984,Z1984⟩,⟨(R u117 Z2843 117),Z7351,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4134 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1300,(R (R Z5095 u86 86) u91 91),Z1300,Z1300⟩,⟨Z2213,Z6725,Z2213,Z2213⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z7622 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u68 Z378 68),Z4654,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1520,(R Z5448 u91 91),Z1520,Z1520⟩,⟨Z2487,Z6934,Z2487,Z2487⟩,⟨Z3530,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨Z654,(R Z4825 u78 78),Z654,Z654⟩,⟨(R u4 Z1838 4),Z6002,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2726 53),(R Z7168 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3776⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2025,Z6354,Z2025,Z2025⟩,⟨(R u57 Z2918 57),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z3996 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4016 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1015 68),(R (R (R Z4960 u15 15) u79 79) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2030,Z6382,Z2030,Z2030⟩,⟨(R u57 Z2927 57),Z7428,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4166 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1313,(R (R Z5112 u86 86) u124 124),Z1313,Z1313⟩,⟨Z2222,Z6736,Z2222,Z2222⟩,⟨(R Z3207 u128 128),(R (R Z7632 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4681 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5479 u91 91),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2498,Z6964,Z2498,Z2498⟩,⟨Z3543,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨Z663,(R Z4844 u78 78),Z663,Z663⟩,⟨(R u68 Z1857 68),(R (R Z6026 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2735 53),Z7175,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4052 u15 15) u79 79) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1098,(R (R Z4996 u15 15) u79 79),Z1098,Z1098⟩,⟨Z2067,Z6494,Z2067,Z2067⟩,⟨(R u121 Z2944 121),Z7477,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z228,Z4290,Z228,Z228⟩,⟨Z1340,(R (R Z5190 u86 86) u124 124),Z1340,Z1340⟩,⟨Z2242,(R Z6775 u46 46),Z2242,Z2242⟩,⟨Z3337,(R (R Z7687 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4737 u15 15) u78 78) u79 79),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1659,(R Z5584 u124 124),Z1659,Z1659⟩,⟨Z2598,(R (R Z7021 u64 64) u128 128),Z2598,Z2598⟩,Z3595⟩,⟨⟨(R u65 Z845 65),(R (R Z4886 u78 78) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,Z6146,Z1924,Z1924⟩,⟨(R u117 Z2752 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4086 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1161,(R (R Z5028 u15 15) u79 79),Z1161,Z1161⟩,⟨(R u121 Z2125 121),(R (R Z6568 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3000 57),(R (R Z7521 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z310,Z4374,Z310,Z310⟩,⟨(R u96 Z1431 96),Z5279,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z6823,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3385,(R (R Z7747 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4761 u78 78) u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1761,Z5801,Z1761,Z1761⟩,⟨Z2659,(R (R Z7067 u64 64) u128 128),Z2659,Z2659⟩,Z3671⟩,⟨⟨Z917,(R (R (R Z4912 u15 15) u79 79) u86 86),Z917,Z917⟩,⟨Z1967,(R Z6222 u47 47),Z1967,Z1967⟩,⟨Z2806,(R (R Z7292 u64 64) u128 128),Z2806,Z2806⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4115 u15 15) u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u57 Z1242 57),(R Z5057 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2184 106),Z6682,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z3074 u64 64),(R (R Z7577 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4530,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1499 u95 95),(R Z5387 u124 124),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R Z6878 u46 46) u47 47),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3470,(R (R Z7807 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4806 u78 78) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1817,(R Z5872 u124 124),Z1817,Z1817⟩,⟨(R u56 Z2683 56),(R Z7128 u95 95),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3737⟩,⟨⟨(R u4 Z978 4),(R (R Z4935 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2008,Z6310,Z2008,Z2008⟩,⟨(R u117 Z2848 117),(R Z7368 u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R (R (R Z3974 u15 15) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4027 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u56 Z2038 56),Z6412,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2932 121),(R Z7449 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z180 1),Z4190,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1319,(R Z5136 u86 86),Z1319,Z1319⟩,⟨Z2226,(R Z6744 u46 46),Z2226,Z2226⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7649 u47 47),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4690,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1571,(R (R Z5500 u91 91) u124 124),Z1571,Z1571⟩,⟨(R Z2505 u128 128),Z6976,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3563,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨Z758,(R Z4850 u78 78),Z758,Z758⟩,⟨(R u68 Z1863 68),Z6078,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2739 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4058 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,(R (R Z5001 u15 15) u79 79),Z1129,Z1129⟩,⟨(R Z2079 u120 120),Z6514,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2948 57),(R Z7484 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z249,Z4306,Z249,Z249⟩,⟨Z1347,Z5201,Z1347,Z1347⟩,⟨(R Z2264 u42 42),Z6783,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3352,(R (R (R Z7704 u64 64) u95 95) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4744 u15 15) u78 78) u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u65 Z1692 65),(R Z5660 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2608,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2608,Z2608⟩,Z3620⟩,⟨⟨Z877,(R (R Z4891 u78 78) u124 124),Z877,Z877⟩,⟨(R Z1945 u46 46),(R (R Z6166 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R (R Z7247 u64 64) u128 128),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4094 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1178,(R (R Z5040 u15 15) u79 79),Z1178,Z1178⟩,⟨(R u106 Z2169 106),Z6630,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z3010 57),(R (R Z7536 u47 47) u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z329 u79 79),Z4418,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1449,Z5292,Z1449,Z1449⟩,⟨Z2388,(R (R Z6838 u64 64) u128 128),Z2388,Z2388⟩,⟨Z3413,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4767 u78 78) u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1787,Z5809,Z1787,Z1787⟩,⟨Z2665,Z7077,Z2665,Z2665⟩,Z3684⟩,⟨⟨Z938,(R (R (R (R Z4918 u15 15) u79 79) u86 86) u124 124),Z938,Z938⟩,⟨Z1971,Z6234,Z1971,Z1971⟩,⟨(R u56 (R u53 Z2810 53) 56),Z7305,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4119 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1271 121),(R (R Z5073 u86 86) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2188 106),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7586,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4600,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1507,(R Z5409 u124 124),Z1507,Z1507⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z6883 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3493,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R u45 Z609 45),(R (R Z4812 u78 78) u91 91),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u4 Z1827 4),Z5966,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7143 u95 95),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3756⟩,⟨⟨(R u4 Z986 4),(R (R Z4940 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2012,Z6330,Z2012,Z2012⟩,⟨(R (R u56 Z2880 56) u64 64),(R (R Z7387 u64 64) u128 128),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩,(R (R Z3980 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4039 u78 78) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1065 117),(R (R Z4972 u15 15) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u56 Z2046 56),(R (R Z6446 u64 64) u128 128),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z2936 121),(R (R (R Z7460 u64 64) u95 95) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4218,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1326,(R (R Z5162 u86 86) u124 124),Z1326,Z1326⟩,⟨Z2234,Z6751,Z2234,Z2234⟩,⟨Z3254,(R (R (R Z7659 u64 64) u95 95) u128 128),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z427 65),(R Z4699 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1646 96),Z5526,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6990,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3579,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3579,Z3579⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4856 u78 78) u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z6102,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u117 Z2743 117),Z7200,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4063 u15 15) u79 79) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1134,(R (R Z5007 u15 15) u79 79),Z1134,Z1134⟩,⟨Z2083,(R (R Z6532 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u57 Z2955 57),Z7499,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4326 u91 91),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1363,Z5228,Z1363,Z1363⟩,⟨(R u106 Z2270 106),(R (R Z6792 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3359,(R (R Z7726 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z517,(R (R (R Z4749 u15 15) u78 78) u79 79),Z517,Z517⟩,⟨Z1706,Z5693,Z1706,Z1706⟩,⟨Z2613,Z7042,Z2613,Z2613⟩,Z3637⟩,⟨⟨Z889,(R (R Z4902 u78 78) u124 124),Z889,Z889⟩,⟨Z1954,Z6178,Z1954,Z1954⟩,⟨(R u53 Z2760 53),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4100 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1182,(R (R Z5045 u15 15) u79 79),Z1182,Z1182⟩,⟨(R u106 Z2176 106),(R (R Z6650 u64 64) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3014 57),(R (R Z7561 u46 46) u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z334,Z4490,Z334,Z334⟩,⟨(R Z1472 u61 61),Z5312,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2433,(R (R Z6847 u64 64) u128 128),Z2433,Z2433⟩,⟨Z3420,(R (R (R Z7790 u64 64) u95 95) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4784 u78 78) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1799,Z5846,Z1799,Z1799⟩,⟨Z2670,Z7093,Z2670,Z2670⟩,Z3719⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4922 u15 15) u79 79) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1975,Z6266,Z1975,Z1975⟩,⟨(R u53 Z2820 53),(R Z7323 u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4126 u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1288,(R Z5087 u86 86),Z1288,Z1288⟩,⟨Z2198,(R (R Z6710 u64 64) u128 128),Z2198,Z2198⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7599 u95 95),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4614,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1517,(R Z5429 u91 91),Z1517,Z1517⟩,⟨Z2482,Z6919,Z2482,Z2482⟩,⟨Z3501,(R (R Z7826 u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4820 u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1834 4),Z5986,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3762⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4949 u15 15) u79 79) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2021,(R (R Z6346 u64 64) u128 128),Z2021,Z2021⟩,⟨(R u57 Z2914 57),(R Z7393 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4046 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1087,(R (R Z4978 u15 15) u79 79),Z1087,Z1087⟩,⟨Z2058,Z6474,Z2058,Z2058⟩,⟨(R u121 Z2940 121),Z7469,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4246,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1336,(R Z5177 u86 86),Z1336,Z1336⟩,⟨Z2238,Z6765,Z2238,Z2238⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R Z7681 u64 64) u128 128),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z436,(R (R (R (R Z4733 u15 15) u78 78) u79 79) u86 86),Z436,Z436⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5556 u124 124),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2560,(R (R Z7005 u46 46) u95 95),Z2560,Z2560⟩,Z3589⟩,⟨⟨(R u1 Z814 1),(R Z4874 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1903 117),Z6122,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2748 117),Z7221,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4076 u15 15) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1151,(R (R Z5022 u15 15) u79 79),Z1151,Z1151⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6546,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7513 u95 95),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z281,(R Z4350 u91 91),Z281,Z281⟩,⟨Z1404,Z5257,Z1404,Z1404⟩,⟨(R Z2293 u124 124),(R Z6809 u95 95),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3378,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4754 u78 78) u86 86),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1736 u42 42),(R Z5706 u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2639,Z7058,Z2639,Z2639⟩,Z3644⟩,⟨⟨(R Z913 u86 86),(R (R (R (R Z4906 u15 15) u79 79) u86 86) u91 91),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1963,Z6190,Z1963,Z1963⟩,⟨(R u117 Z2784 117),(R (R Z7287 u46 46) u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z4110 u15 15) u79 79) u124 124),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u96 Z1216 96),(R (R Z5050 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2180 106),(R (R Z6669 u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3066,(R (R Z7566 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R u4 Z341 4),Z4510,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1495 u95 95),Z5338,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z6868 u64 64) u128 128),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3427,(R (R (R Z7796 u64 64) u95 95) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u68 Z581 68),(R Z4793 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1813,(R Z5860 u124 124),Z1813,Z1813⟩,⟨Z2675,(R Z7119 u95 95),Z2675,Z2675⟩,Z3729⟩,⟨⟨(R Z969 u91 91),(R (R Z4928 u15 15) u79 79),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1998 u47 47),Z6286,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2844 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4142 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1302,(R (R Z5100 u86 86) u91 91),Z1302,Z1302⟩,⟨(R Z2215 u47 47),(R (R Z6730 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3203,(R (R Z7627 u46 46) u47 47),Z3203,Z3203⟩⟩,⟨⟨(R u68 Z379 68),Z4666,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1527 96),(R (R Z5451 u91 91) u124 124),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2489,Z6940,Z2489,Z2489⟩,⟨Z3531,(R (R Z7832 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z655,(R Z4838 u78 78),Z655,Z655⟩,⟨(R u68 Z1848 68),Z6006,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2728 53),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3778⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z4954 u15 15) u79 79) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2026,Z6358,Z2026,Z2026⟩,⟨(R u57 Z2920 57),(R (R Z7397 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4002 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4023 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z4961 u15 15) u79 79) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2032,(R Z6390 u47 47),Z2032,Z2032⟩,⟨(R u57 Z2928 57),(R (R Z7433 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4178 u86 86) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1315,(R Z5113 u86 86),Z1315,Z1315⟩,⟨Z2223,Z6738,Z2223,Z2223⟩,⟨(R Z3208 u128 128),Z7633,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4682 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1564,(R Z5488 u91 91),Z1564,Z1564⟩,⟨(R Z2501 u128 128),(R Z6967 u46 46),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3546,(R (R Z7842 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨Z664,(R (R Z4846 u78 78) u124 124),Z664,Z664⟩,⟨(R u68 Z1859 68),Z6030,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7179 u95 95),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4053 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1099,(R (R Z4997 u15 15) u79 79),Z1099,Z1099⟩,⟨Z2071,Z6496,Z2071,Z2071⟩,⟨(R u121 Z2945 121),(R (R Z7478 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z242,Z4291,Z242,Z242⟩,⟨Z1343,(R (R Z5191 u86 86) u124 124),Z1343,Z1343⟩,⟨Z2248,Z6777,Z2248,Z2248⟩,⟨Z3339,(R Z7688 u95 95),Z3339,Z3339⟩⟩,⟨⟨(R Z466 u42 42),(R (R (R Z4739 u15 15) u78 78) u79 79),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u1 Z1663 1),(R Z5585 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2599,(R Z7024 u47 47),Z2599,Z2599⟩,Z3596⟩,⟨⟨(R u65 Z849 65),(R Z4887 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,Z6150,Z1925,Z1925⟩,⟨Z2753,Z7238,Z2753,Z2753⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4087 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1165,(R (R Z5036 u15 15) u79 79),Z1165,Z1165⟩,⟨(R u106 Z2164 106),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3001 57),(R Z7522 u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z317,Z4398,Z317,Z317⟩,⟨(R u96 Z1432 96),Z5280,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z6827,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3386,(R (R Z7753 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4762 u78 78) u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1765,Z5802,Z1765,Z1765⟩,⟨Z2660,Z7071,Z2660,Z2660⟩,Z3675⟩,⟨⟨Z926,(R (R (R Z4914 u15 15) u79 79) u86 86),Z926,Z926⟩,⟨Z1968,Z6226,Z1968,Z1968⟩,⟨(R u56 (R u53 Z2807 53) 56),Z7297,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4116 u15 15) u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u57 Z1248 57),(R Z5062 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2185 106),(R (R Z6686 u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z3075 u64 64),Z7578,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4542 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1500,Z5388,Z1500,Z1500⟩,⟨Z2454,(R Z6879 u46 46),Z2454,Z2454⟩,⟨Z3471,Z7810,Z3471,Z3471⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4807 u78 78) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1818,Z5954,Z1818,Z1818⟩,⟨(R u56 Z2684 56),Z7135,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3738⟩,⟨⟨(R u4 Z980 4),(R (R Z4936 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2009,Z6312,Z2009,Z2009⟩,⟨(R u56 Z2869 56),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u56 Z2869 56),(R u56 Z2869 56)⟩,(R (R (R Z3975 u15 15) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4028 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1043 53),(R (R Z4967 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u56 Z2040 56),Z6422,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u121 Z2933 121),Z7451,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4194 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1320,(R Z5137 u86 86),Z1320,Z1320⟩,⟨Z2230,Z6746,Z2230,Z2230⟩,⟨(R (R Z3233 u61 61) u64 64),Z7650,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4692,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5507 u91 91) u124 124),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R Z2506 u128 128),(R Z6978 u46 46),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3566,(R (R Z7848 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4852 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u68 Z1864 68),Z6082,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2740 117),Z7189,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4060 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1130,(R (R Z5003 u15 15) u79 79),Z1130,Z1130⟩,⟨(R Z2080 u120 120),Z6526,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2950 57),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z250,Z4310,Z250,Z250⟩,⟨Z1349,(R Z5215 u91 91),Z1349,Z1349⟩,⟨(R Z2266 u42 42),Z6787,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3353,Z7706,Z3353,Z3353⟩⟩,⟨⟨Z503,(R (R (R Z4745 u15 15) u78 78) u79 79),Z503,Z503⟩,⟨(R u65 Z1694 65),(R Z5677 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2609,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2609,Z2609⟩,Z3632⟩,⟨⟨Z882,(R Z4893 u78 78),Z882,Z882⟩,⟨(R Z1948 u46 46),(R (R Z6168 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z7248 u95 95),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4095 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1179 u95 95),(R (R Z5041 u15 15) u79 79),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2173 106),Z6634,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3011 57),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z330,Z4470,Z330,Z330⟩,⟨Z1450,Z5297,Z1450,Z1450⟩,⟨(R u106 Z2391 106),(R Z6844 u46 46),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3415,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z561 4),(R Z4772 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1788,(R Z5814 u124 124),Z1788,Z1788⟩,⟨Z2666,Z7080,Z2666,Z2666⟩,Z3689⟩,⟨⟨Z940,(R (R (R Z4919 u15 15) u79 79) u86 86),Z940,Z940⟩,⟨Z1972,Z6250,Z1972,Z1972⟩,⟨(R u53 Z2817 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4120 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1279 121),(R Z5074 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,(R Z6702 u47 47),Z2189,Z2189⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7587 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4604,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1508,(R Z5416 u124 124),Z1508,Z1508⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6899,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3495,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4814 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u4 Z1828 4),Z5970,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2716 u124 124),(R (R (R Z7144 u64 64) u95 95) u128 128),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3758⟩,⟨⟨(R u4 Z987 4),(R (R Z4941 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2014,(R Z6334 u46 46),Z2014,Z2014⟩,⟨(R (R u56 Z2881 56) u64 64),(R Z7388 u46 46),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩,(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4040 u78 78) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1067 117),(R (R Z4974 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u56 Z2047 56),(R Z6458 u95 95),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2937 121),(R Z7464 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4230,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1328,(R Z5163 u86 86),Z1328,Z1328⟩,⟨Z2235,(R Z6755 u95 95),Z2235,Z2235⟩,⟨(R Z3258 u128 128),(R (R Z7666 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4722 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1649 96),(R Z5529 u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6991 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3582,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3582,Z3582⟩⟩,⟨⟨(R u96 Z803 96),(R Z4857 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z6106,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u117 Z2744 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1135,(R (R (R Z5009 u15 15) u79 79) u124 124),Z1135,Z1135⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6538,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2977 121),Z7501,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4334 u91 91),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1394,Z5233,Z1394,Z1394⟩,⟨(R u106 Z2272 106),Z6796,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3373,(R (R Z7727 u46 46) u47 47),Z3373,Z3373⟩⟩,⟨⟨(R Z518 u15 15),(R (R (R Z4750 u15 15) u78 78) u79 79),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1712,(R Z5695 u124 124),Z1712,Z1712⟩,⟨Z2623,(R (R Z7052 u64 64) u128 128),Z2623,Z2623⟩,Z3639⟩,⟨⟨Z890,(R Z4903 u78 78),Z890,Z890⟩,⟨Z1959,Z6182,Z1959,Z1959⟩,⟨(R u53 Z2761 53),(R (R Z7277 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4102 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u56 Z1186 56),(R (R Z5046 u15 15) u79 79),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u106 Z2177 106),Z6654,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3036 121),(R Z7562 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4494,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1473 u61 61),(R Z5313 u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2435,(R (R Z6853 u47 47) u95 95),Z2435,Z2435⟩,⟨Z3422,(R (R (R Z7791 u46 46) u47 47) u95 95),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z574 68),(R Z4785 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1802,(R Z5854 u124 124),Z1802,Z1802⟩,⟨(R u56 Z2671 56),(R (R Z7094 u64 64) u128 128),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3725⟩,⟨⟨Z966,(R (R Z4923 u15 15) u79 79),Z966,Z966⟩,⟨Z1976,Z6270,Z1976,Z1976⟩,⟨(R u53 Z2821 53),(R (R Z7331 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4130 u86 86) u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1290,(R (R Z5088 u86 86) u91 91),Z1290,Z1290⟩,⟨(R Z2210 u47 47),Z6716,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7601 u46 46) u95 95),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4649,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1518,(R Z5445 u91 91),Z1518,Z1518⟩,⟨Z2484,(R Z6923 u95 95),Z2484,Z2484⟩,⟨Z3503,(R (R Z7827 u46 46) u47 47),Z3503,Z3503⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4823 u78 78) u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u4 Z1836 4),Z5990,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2724 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3763⟩,⟨⟨(R u68 Z1002 68),(R (R Z4950 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2023,(R (R Z6348 u64 64) u128 128),Z2023,Z2023⟩,⟨(R u57 Z2916 57),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R Z3992 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4048 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R (R Z4991 u15 15) u79 79),Z1088,Z1088⟩,⟨Z2060,Z6486,Z2060,Z2060⟩,⟨(R u121 Z2941 121),(R (R Z7473 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4250,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1337,(R Z5182 u86 86),Z1337,Z1337⟩,⟨Z2239,Z6768,Z2239,Z2239⟩,⟨(R Z3263 u95 95),(R Z7683 u46 46),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z440,(R (R (R Z4734 u15 15) u78 78) u79 79),Z440,Z440⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5570,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2576,(R Z7007 u95 95),Z2576,Z2576⟩,Z3591⟩,⟨⟨(R u1 Z823 1),(R Z4875 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1907 117),Z6126,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2749 117),(R Z7223 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4078 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1153,(R (R Z5024 u15 15) u79 79),Z1153,Z1153⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6552,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2981 121),Z7516,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4358 u91 91) u124 124),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1415 u32 32),Z5259,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u45 Z2313 45),Z6816,(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨Z3380,(R (R Z7732 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4756 u78 78) u86 86),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u106 Z1749 106),Z5732,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2645,Z7062,Z2645,Z2645⟩,Z3645⟩,⟨⟨Z914,(R (R (R Z4907 u15 15) u79 79) u86 86),Z914,Z914⟩,⟨Z1964,Z6210,Z1964,Z1964⟩,⟨(R u117 Z2785 117),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z4112 u15 15) u79 79) u124 124),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R (R Z5054 u15 15) u79 79) u124 124),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u106 Z2181 106),(R (R Z6670 u64 64) u128 128),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3068,Z7567,Z3068,Z3068⟩⟩,⟨⟨(R u4 Z345 4),Z4518,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1496 u95 95),Z5357,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6872,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3428,(R (R Z7802 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R u68 Z583 68),(R Z4798 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1814,(R Z5861 u124 124),Z1814,Z1814⟩,⟨(R u56 Z2677 56),Z7122,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3732⟩,⟨⟨Z970,(R (R Z4930 u15 15) u79 79),Z970,Z970⟩,⟨(R Z2001 u47 47),(R (R Z6290 u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2845 117),(R Z7358 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z3898 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4146 u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1305,(R (R Z5101 u86 86) u91 91),Z1305,Z1305⟩,⟨Z2216,Z6732,Z2216,Z2216⟩,⟨Z3204,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z387,Z4670,Z387,Z387⟩,⟨(R u96 Z1530 96),(R Z5453 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2491,(R (R Z6945 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3534,Z7835,Z3534,Z3534⟩⟩,⟨⟨Z657,(R Z4840 u78 78),Z657,Z657⟩,⟨(R u68 Z1851 68),Z6010,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2729 53),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3780⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4955 u15 15) u79 79) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2027,Z6362,Z2027,Z2027⟩,⟨(R u57 Z2921 57),Z7412,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4003 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28710 ok28710)
