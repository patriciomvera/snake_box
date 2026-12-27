import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s22110 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 100064484524086) (lf 548869) (lf 548869)) (node (lf 3959808043) (lf 98963563118638) (lf 3959808043) (lf 3959808043)) (node (lf 1549287205854937112) (lf 12617908323) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3211529)) (node (node (lf 10403045515) (lf 139646433132551) (lf 10403045515) (lf 10403045515)) (node (lf 135802102669479) (lf 9298122882434240004148) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892455) (lf 936845489046421518) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 118209782210711) (lf 126454441230382) (lf 118209782210711) (lf 118209782210711)) (node (lf 125907571876035) (lf 8412679170193105797178) (lf 125907571876035) (lf 125907571876035)) (node (lf 8523735087) (lf 108864269058118) (lf 8523735087) (lf 8523735087)) (lf 3219847)) (node (node (lf 990895282853200012) (lf 138549069316208) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 121510062301325) (lf 1144034160576168026) (lf 121510062301325) (lf 121510062301325)) (lf 17249001689) (lf 125351036813317))) (node (node (node (lf 1089541) (lf 981886982408585274) (lf 1089541) (lf 1089541)) (node (lf 1450152) (lf 102262098051118) (lf 1450152) (lf 1450152)) (node (lf 9224362949183415074970) (lf 124807724630084) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326229)) (node (node (lf 2214731791) (lf 119855828041818) (lf 2214731791) (lf 2214731791)) (node (lf 11511025036863824265240) (lf 918834385179476022) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 62129454227497) (lf 990899680093700116) (lf 62129454227497) (lf 62129454227497)) (lf 3473749)) (node (node (lf 10268893333) (lf 100066162016310) (lf 10268893333) (lf 10268893333)) (node (lf 15503777987) (lf 1144016568390123578) (lf 15503777987) (lf 15503777987)) (node (lf 974931) (lf 120959568052294) (lf 974931) (lf 974931)) (lf 119855827861509)) (node (node (lf 12013838499) (lf 1144013269854748716) (lf 12013838499) (lf 12013838499)) (node (lf 62127843418129) (lf 140754333827084) (lf 62127843418129) (lf 62127843418129)) (lf 1153056760913526968) (lf 100064484048942))) (node (node (node (lf 1630343) (lf 112155823800327) (lf 1630343) (lf 1630343)) (node (lf 12550824099) (lf 1035945568885194798) (lf 12550824099) (lf 12550824099)) (node (lf 14832771233) (lf 1022435876628267088) (lf 14832771233) (lf 14832771233)) (lf 3227943)) (node (node (lf 1812111379) (lf 1135033558256893957) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150620029098) (lf 963870383332311094) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 811051) (lf 103365905481760) (lf 811051) (lf 811051)) (lf 3391845)) (node (node (lf 12550660251) (lf 1144016570537721914) (lf 12550660251) (lf 12550660251)) (node (lf 14027399367) (lf 9371927886321861476428) (lf 14027399367) (lf 14027399367)) (node (lf 1859763) (lf 17181425758) (lf 1859763) (lf 1859763)) (lf 117658348462166)) (node (node (lf 30239724199971) (lf 112155823800364) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698569875) (lf 1022431474689376278) (lf 14698569875) (lf 14698569875)) (lf 208915598884980) (lf 138546786975751))) (node (node (node (lf 1384593) (lf 117653516222469) (lf 1384593) (lf 1384593)) (node (lf 9002857885867424759972) (lf 819754093865517108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1859779) (lf 792718206208000012) (lf 1859779) (lf 1859779)) (lf 3178809)) (node (node (lf 10182981044251920580612) (lf 112160789856300) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 139650796011678) (lf 918836584202731578) (lf 139650796011678) (lf 139650796011678)) (node (lf 7584194637) (lf 1044931881579905060) (lf 7584194637) (lf 7584194637)) (lf 3539307)) (node (node (lf 12684845197) (lf 981902377114878038) (lf 12684845197) (lf 12684845197)) (node (lf 13758980235) (lf 1144040757645852756) (lf 13758980235) (lf 13758980235)) (lf 2023543) (lf 139648580960263)) (node (node (lf 7046897705) (lf 1144031961552699436) (lf 7046897705) (lf 7046897705)) (node (lf 52232641470535) (lf 124809335013408) (lf 52232641470535) (lf 52232641470535)) (lf 1153061709118619886) (lf 98964972896308)))) (node (node (node (node (lf 548883) (lf 1144014369836744758) (lf 548883) (lf 548883)) (node (lf 12550758539) (lf 918834384642424878) (lf 12550758539) (lf 12550758539)) (node (lf 1777879) (lf 12752126051) (lf 1777879) (lf 1777879)) (lf 3178765)) (node (node (lf 9887652990688889487364) (lf 981902372551442439) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076653869361651925158) (lf 9298194940028278063156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 108203214782563297027211302) (lf 6789122476433113088020) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260743)) (node (node (lf 7896026205551489900678) (lf 837768497341087796) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1026930679425286276) (lf 9371909862027747311674) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856913489) (lf 12617908318) (lf 62129856913489) (lf 62129856913489)) (lf 3441021)) (node (node (lf 105014032031895) (lf 100059182383148) (lf 105014032031895) (lf 105014032031895)) (node (lf 8707800064226900869260) (lf 1135033558256975974) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577667257) (lf 126450682658821))) (node (node (node (lf 565253) (lf 102263507779642) (lf 565253) (lf 565253)) (node (lf 1466419) (lf 963882476215304238) (lf 1466419) (lf 1466419)) (node (lf 1810651) (lf 127558584074344) (lf 1810651) (lf 1810651)) (lf 3277079)) (node (node (lf 5436088337) (lf 1135026961925505114) (lf 5436088337) (lf 5436088337)) (node (lf 12416639129) (lf 8486421108292781178934) (lf 12416639129) (lf 12416639129)) (node (lf 15638257865) (lf 120958091444246) (lf 15638257865) (lf 15638257865)) (lf 3211609)) (node (node (lf 12416393365) (lf 1035927980457377846) (lf 12416393365) (lf 12416393365)) (node (lf 1646665) (lf 1026932871938080844) (lf 1646665) (lf 1646665)) (node (lf 679987) (lf 140751448440912) (lf 679987) (lf 679987)) (lf 98966650789940)) (node (node (lf 29140078370853) (lf 981884780365135916) (lf 29140078370853) (lf 29140078370853)) (node (lf 1712329) (lf 1022405086275698708) (lf 1712329) (lf 1712329)) (lf 1153055660596461752) (lf 8926167086))) (node (node (node (lf 335897) (lf 981896874993221637) (lf 335897) (lf 335897)) (node (lf 11363446580124630417428) (lf 1035947767908483118) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 17248755873) (lf 140752723771472) (lf 17248755873) (lf 17248755873)) (lf 3522861)) (node (node (lf 12013707411) (lf 138547391594608) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 9298140897932261146678) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1941731) (lf 120958091526176) (lf 1941731) (lf 1941731)) (lf 3539301)) (node (node (lf 12550627467) (lf 1026932875830526028) (lf 12550627467) (lf 12550627467)) (node (lf 14564270277) (lf 1135019264605814860) (lf 14564270277) (lf 14564270277)) (node (lf 8389566565) (lf 17181671518) (lf 8389566565) (lf 8389566565)) (lf 119857371717722)) (node (node (lf 127005875314855) (lf 1135019264605519916) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933972254741) (lf 124807187480602) (lf 48933972254741) (lf 48933972254741)) (lf 141304224653501) (lf 819754097153851444))) (node (node (node (lf 1646761) (lf 119852807913477) (lf 1646761) (lf 1646761)) (node (lf 1499191) (lf 8486340042399976734772) (lf 1499191) (lf 1499191)) (node (lf 107598678076773038304280644) (lf 103365905317900) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359035)) (node (node (lf 12147957909) (lf 125354929586220) (lf 12147957909) (lf 12147957909)) (node (lf 21475295264) (lf 8486421110491804434490) (lf 21475295264) (lf 21475295264)) (node (lf 7315693613) (lf 103365905530918) (lf 7315693613) (lf 7315693613)) (lf 3441009)) (node (node (lf 12684894357) (lf 1135024764445753430) (lf 12684894357) (lf 12684894357)) (node (lf 14698504387) (lf 981902374027870294) (lf 14698504387) (lf 14698504387)) (lf 7986798647) (lf 100064484048940)) (node (node (lf 15637749927) (lf 1144034160575987756) (lf 15637749927) (lf 15637749927)) (node (lf 103367511432038939215151126) (lf 124806382256164) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249067261) (lf 1144013269854748679)))) (node (node (node (node (lf 1138823) (lf 102260219002885) (lf 1138823) (lf 1138823)) (node (lf 1351139264859291660) (lf 1035927976698888238) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 52232909840411) (lf 118759067770968) (lf 52232909840411) (lf 52232909840411)) (lf 3326221)) (node (node (lf 918813498284261508) (lf 1035945570965700694) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076653868811560468630) (lf 7527109351664846848054) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076870068535266394310) (lf 103365905383444) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457357)) (node (node (lf 3825410071) (lf 981883685417205812) (lf 3825410071) (lf 3825410071)) (node (lf 12027664485213765386246) (lf 9298140900131284402234) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1657386792662171728) (lf 114361961414736) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3359103)) (node (node (lf 855771900802187406) (lf 119852807602220) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 14027382927) (lf 1022405085738827788) (lf 14027382927) (lf 14027382927)) (lf 16443580633) (lf 138547391594540))) (node (node (node (lf 1613957) (lf 1135009369000722439) (lf 1613957) (lf 1613957)) (node (lf 3691405347) (lf 1144026463994478638) (lf 3691405347) (lf 3691405347)) (node (lf 1810637) (lf 1022431477776384068) (lf 1810637) (lf 1810637)) (lf 3277083)) (node (node (lf 14026940559) (lf 125353251962980) (lf 14026940559) (lf 14026940559)) (node (lf 1531963) (lf 963870381587464246) (lf 1531963) (lf 1531963)) (node (lf 1049465172316979368) (lf 140752253534230) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359067)) (node (node (lf 14564139161) (lf 918836589168787514) (lf 14564139161) (lf 14564139161)) (node (lf 7047028807) (lf 8043744298613848326220) (lf 7047028807) (lf 7047028807)) (node (lf 2007267) (lf 17181671600) (lf 2007267) (lf 2007267)) (lf 112160789856261)) (node (node (lf 125906229436579) (lf 1135007169977434156) (lf 125906229436579) (lf 125906229436579)) (node (lf 1728595) (lf 1022431474555158548) (lf 1728595) (lf 1728595)) (lf 1007675) (lf 119855827861550))) (node (node (node (lf 1187975) (lf 1035940071326973957) (lf 1187975) (lf 1187975)) (node (lf 101716973740197) (lf 1135032458745249838) (lf 101716973740197) (lf 101716973740197)) (node (lf 140752254009504) (lf 140752723837016) (lf 140752254009504) (lf 140752254009504)) (lf 3457327)) (node (node (lf 14161207443) (lf 1144052852273938437) (lf 14161207443) (lf 14161207443)) (node (lf 16980091061) (lf 9298185933928534933558) (lf 16980091061) (lf 16980091061)) (node (lf 1958091) (lf 120958896832544) (lf 1958091) (lf 1958091)) (lf 3457383)) (node (node (lf 102815008776331) (lf 1144026466142371916) (lf 102815008776331) (lf 102815008776331)) (node (lf 15638143177) (lf 1026938369496236116) (lf 15638143177) (lf 15638143177)) (lf 7852564533) (lf 126454441230341)) (node (node (lf 8486322021408760414342) (lf 7516880940) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12544308436063486623764) (lf 1022408385615937568) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 9445872513900345000124) (lf 963869282075574277))) (node (node (node (lf 2885787659) (lf 126450682986501) (lf 2885787659) (lf 2885787659)) (node (lf 11437512781245968695334) (lf 9298077846437966217268) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 134705812644037) (lf 972874285931233292) (lf 134705812644037) (lf 134705812644037)) (lf 3506491)) (node (node (lf 10256777027746147745798) (lf 139648580960300) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 14161584323) (lf 963872580610719802) (lf 14161584323) (lf 14161584323)) (node (lf 16980484325) (lf 104465954111544) (lf 16980484325) (lf 16980484325)) (lf 3359091)) (node (node (lf 14832607393) (lf 1135026963469008986) (lf 14832607393) (lf 14832607393)) (node (lf 44535388921869) (lf 9298185951520720978006) (lf 44535388921869) (lf 44535388921869)) (lf 2023639) (lf 5637505029)) (node (node (lf 12416589993) (lf 1135033558256893996) (lf 12416589993) (lf 12416589993)) (node (lf 1108004270019068102) (lf 1044959919126413348) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3187075) (lf 100061195714565)))) (node (node (node (node (lf 1335443) (lf 963872580610506757) (lf 1335443) (lf 1335443)) (node (lf 1360147563759878182) (lf 102260219002926) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 104576584825607806998102042) (lf 17181311075) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326223)) (node (node (lf 10671480971) (lf 1144031961552699399) (lf 10671480971) (lf 10671480971)) (node (lf 3825655849) (lf 8486340043499488362550) (lf 3825655849) (lf 3825655849)) (node (lf 1908841) (lf 120958091427860) (lf 1908841) (lf 1908841)) (lf 3244369)) (node (node (lf 5972893717) (lf 1135006072748081204) (lf 5972893717) (lf 5972893717)) (node (lf 13490512067) (lf 1035930176393625658) (lf 13490512067) (lf 13490512067)) (node (lf 958563) (lf 972885283463430212) (lf 958563) (lf 958563)) (lf 3473791)) (node (node (lf 10805829777) (lf 139646432821292) (lf 10805829777) (lf 10805829777)) (node (lf 130855843971214) (lf 124807321583628) (lf 130855843971214) (lf 130855843971214)) (lf 17248886969) (lf 98959536537605))) (node (node (node (lf 581639) (lf 1144016568389681159) (lf 581639) (lf 581639)) (node (lf 12148170899) (lf 7516880942) (lf 12148170899) (lf 12148170899)) (node (lf 192420910940246) (lf 1022435875957178438) (lf 192420910940246) (lf 192420910940246)) (lf 3277089)) (node (node (lf 14027202705) (lf 1144039658604183652) (lf 14027202705) (lf 14027202705)) (node (lf 11585104749883086422042) (lf 1135007169977679926) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 892971) (lf 936845489851727898) (lf 892971) (lf 892971)) (lf 3162463)) (node (node (lf 1270064576834265106) (lf 1026922980225876026) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 5973352521) (lf 9298122895628379537484) (lf 5973352521) (lf 5973352521)) (node (lf 2023635) (lf 120960776110168) (lf 2023635) (lf 2023635)) (lf 10604290132)) (node (node (lf 8412526037914533249156) (lf 963872580610506796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698602707) (lf 1022405086409916438) (lf 14698602707) (lf 14698602707)) (lf 2056379) (lf 8926396462))) (node (node (node (lf 1253509) (lf 1135019264605519879) (lf 1253509) (lf 1253509)) (node (lf 101716973625493) (lf 1144040757645852718) (lf 101716973625493) (lf 101716973625493)) (node (lf 843875) (lf 5903624713299868942348) (lf 843875) (lf 843875)) (lf 3506485)) (node (node (lf 1220629) (lf 10603577388) (lf 1220629) (lf 1220629)) (node (lf 140200551866527) (lf 9371981917422762115126) (lf 140200551866527) (lf 140200551866527)) (node (lf 1663147) (lf 103365905514532) (lf 1663147) (lf 1663147)) (lf 3342697)) (node (node (lf 14832378011) (lf 126454441230420) (lf 14832378011) (lf 14832378011)) (node (lf 6107521035) (lf 119854284357716) (lf 6107521035) (lf 6107521035)) (lf 2007221) (lf 10604290160)) (node (node (lf 3825541159) (lf 1026938369496236076) (lf 3825541159) (lf 3825541159)) (node (lf 1761367) (lf 1022424878290599968) (lf 1761367) (lf 1761367)) (lf 1720444884832141422) (lf 1026919677798285317))) (node (node (node (lf 2885902347) (lf 138547391594580) (lf 2885902347) (lf 2885902347)) (node (lf 101717107957911) (lf 98963563380788) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003074085041039229092) (lf 1153029266142167052) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408193)) (node (node (lf 118208171548823) (lf 10603888686) (lf 118208171548823) (lf 118208171548823)) (node (lf 46734412161093) (lf 102262098264122) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523751535) (lf 1044936280431722552) (lf 8523751535) (lf 8523751535)) (lf 3539315)) (node (node (lf 14832607373) (lf 1144039660281905252) (lf 14832607373) (lf 14832607373)) (node (lf 12249124497688531386380) (lf 1135024762163953750) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 17114783927) (lf 117656804573228)) (node (node (lf 3154485291) (lf 1144052852273938476) (lf 3154485291) (lf 3154485291)) (node (lf 1108004270018969750) (lf 1022435873809694758) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3514795) (lf 1026920777309929477))))) (node (node (node (node (node (lf 90119) (lf 1135007169977434117) (lf 90119) (lf 90119)) (node (lf 3959775267) (lf 1135006070465789998) (lf 3959775267) (lf 3959775267)) (node (lf 12691760790363645214744) (lf 15235252400) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3227913)) (node (node (lf 7453250302387237781643) (lf 139647037456468) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669463) (lf 9298140896832749518900) (lf 135802102669463) (lf 135802102669463)) (node (lf 57731273252903) (lf 140749300678670) (lf 57731273252903) (lf 57731273252903)) (lf 3342661)) (node (node (lf 6715326495144419672198) (lf 10604118062) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 125907840311491) (lf 8486466146488078221370) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114718439) (lf 114361827197008) (lf 17114718439) (lf 17114718439)) (lf 3375485)) (node (node (lf 990895282853150860) (lf 139648580960368) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 121509793800333) (lf 9372081016405773746266) (lf 121509793800333) (lf 121509793800333)) (lf 17249001657) (lf 125353251864620))) (node (node (node (lf 106501) (lf 1026922976333217797) (lf 106501) (lf 106501)) (node (lf 11879645328) (lf 1135009369000722478) (lf 11879645328) (lf 11879645328)) (node (lf 1126020317460381850) (lf 124808529936464) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162391)) (node (node (lf 5435957263) (lf 1135026961187028997) (lf 5435957263) (lf 5435957263)) (node (lf 101717107974297) (lf 7896125297933001785398) (lf 101717107974297) (lf 101717107974297)) (node (lf 13282128667113555558440) (lf 140747421237268) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490133)) (node (node (lf 10805780631) (lf 963870386419318838) (lf 10805780631) (lf 10805780631)) (node (lf 127008023044291) (lf 9372080998813587701818) (lf 127008023044291) (lf 127008023044291)) (node (lf 974899) (lf 140750777352262) (lf 974899) (lf 974899)) (lf 126452897726469)) (node (node (lf 8338730055520019054755) (lf 837769590141796396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1513254010118275088) (lf 1022408384407977998) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 1153056760913395896) (lf 100059182383111))) (node (node (node (lf 204817) (lf 963882479369502796) (lf 204817) (lf 204817)) (node (lf 12550824083) (lf 117655261069358) (lf 12550824083) (lf 12550824083)) (node (lf 17248788641) (lf 124809335406672) (lf 17248788641) (lf 17248788641)) (lf 3375405)) (node (node (lf 1812127763) (lf 1135033558861054054) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150620029082) (lf 9298122883533751631926) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 614443) (lf 104465417109536) (lf 614443) (lf 614443)) (lf 3424613)) (node (node (lf 14698143899) (lf 112160789921868) (lf 14698143899) (lf 14698143899)) (node (lf 14564270279) (lf 1035940071998275660) (lf 14564270279) (lf 14564270279)) (node (lf 1728691) (lf 8560226106682844512324) (lf 1728691) (lf 1728691)) (lf 117658348077063)) (node (node (lf 56628540203047) (lf 963882476215304236) (lf 56628540203047) (lf 56628540203047)) (node (lf 981902380672499858) (lf 1022435872735952918) (lf 981902380672499858) (lf 981902380672499858)) (lf 208915598884972) (lf 139646903238702))) (node (node (node (lf 1646737) (lf 117656670355540) (lf 1646737) (lf 1646737)) (node (lf 9002857885867424759956) (lf 8486322028001467220020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1859747) (lf 792721504742932492) (lf 1859747) (lf 1859747)) (lf 3227961)) (node (node (lf 83418980840614172431630340) (lf 10603888684) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 2621496) (lf 7896125300132025040954) (lf 2621496) (lf 2621496)) (node (lf 7584194605) (lf 140749300858916) (lf 7584194605) (lf 7584194605)) (lf 3285391)) (node (node (lf 14832328845) (lf 1026938373388664918) (lf 14832328845) (lf 14832328845)) (node (lf 1663171) (lf 138546787516500) (lf 1663171) (lf 1663171)) (lf 8523800679) (lf 8925855788)) (node (node (lf 11342766245) (lf 1026940568519524396) (lf 11342766245) (lf 11342766245)) (node (lf 52232641470487) (lf 1044959918857977888) (lf 52232641470487) (lf 52232641470487)) (lf 1153061709118619838) (lf 1135006070465789957)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144014369366392839) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351104630041640972) (lf 100061195714606) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14564384921) (lf 15235268784) (lf 14564384921) (lf 14564384921)) (lf 3195149)) (node (node (lf 9887797105876965343236) (lf 1026938371710943318) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076653869361651925142) (lf 1135006070466281524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135805324288199) (lf 7674566191972782178324) (lf 135805324288199) (lf 135805324288199)) (lf 3375437)) (node (node (lf 7896026205551422750854) (lf 918833290633904180) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1026932878448541828) (lf 8412697184591615311930) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13577312605488510992464) (lf 127555966730344) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3473789)) (node (node (lf 105014031999119) (lf 102258474074156) (lf 105014031999119) (lf 105014031999119)) (node (lf 8707854109071898132620) (lf 1144040757645934694) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17248985321) (lf 7516553221))) (node (node (node (lf 1155205) (lf 102263641997370) (lf 1155205) (lf 1155205)) (node (lf 3691421747) (lf 981896874993221678) (lf 3691421747) (lf 3691421747)) (node (lf 14832853197) (lf 124808529952848) (lf 14832853197) (lf 14832853197)) (lf 3326231)) (node (node (lf 9731956877) (lf 1144034160575987717) (lf 9731956877) (lf 9731956877)) (node (lf 12416622761) (lf 918834387058524214) (lf 12416622761) (lf 12416622761)) (node (lf 15638257833) (lf 140749300744214) (lf 15638257833) (lf 15638257833)) (lf 3227993)) (node (node (lf 14563877013) (lf 100066162245686) (lf 14563877013) (lf 14563877013)) (node (lf 4899528773) (lf 112157702914124) (lf 4899528773) (lf 4899528773)) (node (lf 111830139851395718072385586) (lf 120960776011864) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 100066162417718)) (node (node (lf 55528894341157) (lf 1026920777309929516) (lf 55528894341157) (lf 55528894341157)) (node (lf 1712273) (lf 1022408384810631188) (lf 1712273) (lf 1712273)) (lf 1024123) (lf 117656670355502))) (node (node (node (lf 598041) (lf 981896874993221639) (lf 598041) (lf 598041)) (node (lf 11363716797751741530148) (lf 119854284357678) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 17248690337) (lf 140754334384208) (lf 17248690337) (lf 17248690337)) (lf 3359023)) (node (node (lf 14161191059) (lf 139646903238768) (lf 14161191059) (lf 14161191059)) (node (lf 12685107381) (lf 9371927874227233570870) (lf 12685107381) (lf 12685107381)) (node (lf 1941707) (lf 96767761432608) (lf 1941707) (lf 1941707)) (lf 3359079)) (node (node (lf 14698111115) (lf 1035940075085283404) (lf 14698111115) (lf 14698111115)) (node (lf 15638012101) (lf 1144026463994773580) (lf 15638012101) (lf 15638012101)) (lf 8389566549) (lf 119857371365383)) (node (node (lf 127005875298467) (lf 1144026463994478636) (lf 127005875298467) (lf 127005875298467)) (node (lf 64327403610133) (lf 1022431474957811738) (lf 64327403610133) (lf 64327403610133)) (lf 141304224522429) (lf 837768495663366196))) (node (node (node (lf 7379454317793767374980) (lf 119852807913479) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 31339772796951) (lf 918833285667848244) (lf 31339772796951) (lf 31339772796951)) (node (lf 107598678076773038304280612) (lf 104465416945676) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391803)) (node (node (lf 810731505810817156) (lf 126454441230380) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4765294659) (lf 918836586081779770) (lf 4765294659) (lf 4765294659)) (node (lf 8389501005) (lf 1044931881714122790) (lf 8389501005) (lf 8389501005)) (lf 3457393)) (node (node (lf 14832378005) (lf 1144031963700510806) (lf 14832378005) (lf 14832378005)) (node (lf 14698504331) (lf 9298140915524447191126) (lf 14698504331) (lf 14698504331)) (lf 7986667575) (lf 100059182366727)) (node (node (lf 11879653541) (lf 125351842578476) (lf 11879653541) (lf 11879653541)) (node (lf 103367511405016791359471638) (lf 1022418281489170468) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2105599) (lf 1144013270459334708)))) (node (node (node (node (lf 1204359) (lf 102263507550266) (lf 1204359) (lf 1204359)) (node (lf 11068532857727317475340) (lf 100063074762798) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12765696389844703002698) (lf 14765391971) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162383)) (node (node (lf 1171471) (lf 117656670568534) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 837769591886659638) (lf 1515577) (lf 1515577)) (node (lf 9076870068535266394278) (lf 104465417011220) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490125)) (node (node (lf 5972893719) (lf 1026919681690992692) (lf 5972893719) (lf 5972893719)) (node (lf 12027736542807803314182) (lf 9371927876426256826426) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1657386792662138960) (lf 14765506736) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3383707)) (node (node (lf 1318945) (lf 125351036829740) (lf 1318945) (lf 1318945)) (node (lf 130855844004038) (lf 1022408384273760268) (lf 130855844004038) (lf 130855844004038)) (lf 16443580601) (lf 138546786959367))) (node (node (node (lf 122887) (lf 1135009369739460666) (lf 122887) (lf 122887)) (node (lf 3691405331) (lf 117653516222510) (lf 3691405331) (lf 3691405331)) (node (lf 2072797) (lf 124809335308356) (lf 2072797) (lf 2072797)) (lf 3178785)) (node (node (lf 10805715085) (lf 1135032458745249797) (lf 10805715085) (lf 10805715085)) (node (lf 1414197357163462698) (lf 981884780365381686) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 909421) (lf 103365905432602) (lf 909421) (lf 909421)) (lf 3391835)) (node (node (lf 7969822190145161576596) (lf 102265185271866) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 5436416069) (lf 8412679180088710447180) (lf 5436416069) (lf 5436416069)) (node (lf 2007251) (lf 17181311070) (lf 2007251) (lf 2007251)) (lf 112160790323276)) (node (node (lf 125906229469349) (lf 1144014369366392876) (lf 125906229469349) (lf 125906229469349)) (node (lf 5839167571) (lf 1022435872601735188) (lf 5839167571) (lf 5839167571)) (lf 2072827) (lf 125353251864622))) (node (node (node (lf 1253511) (lf 112157702848517) (lf 1253511) (lf 1253511)) (node (lf 101716973740181) (lf 1144039658134208558) (lf 101716973740181) (lf 101716973740181)) (node (lf 140751985574048) (lf 127558584336488) (lf 140751985574048) (lf 140751985574048)) (lf 3522863)) (node (node (lf 12013756563) (lf 1144052852743716988) (lf 12013756563) (lf 12013756563)) (node (lf 138551150198964) (lf 9371972910223507357750) (lf 138551150198964) (lf 138551150198964)) (node (lf 1958059) (lf 140752253616160) (lf 1958059) (lf 1958059)) (lf 3211625)) (node (node (lf 120409073901723) (lf 117658348077140) (lf 120409073901723) (lf 120409073901723)) (node (lf 1663051) (lf 1035945568885194836) (lf 1663051) (lf 1663051)) (lf 7852433461) (lf 126454441484390)) (node (node (lf 1035927981061849222) (lf 138546787287084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102762974708232082422267924) (lf 96767761473568) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 9335178535360133824700) (lf 963869285229969460))) (node (node (node (lf 5033271307) (lf 7516880901) (lf 5033271307) (lf 5033271307)) (node (lf 11437512781245968695318) (lf 9371864822732938641460) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 134705812644005) (lf 120958091362316) (lf 134705812644005) (lf 134705812644005)) (lf 3522875)) (node (node (lf 84023517546404981246148614) (lf 100066161770542) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1613893) (lf 981886979388637242) (lf 1613893) (lf 1613893)) (node (lf 15906676941) (lf 882806693846089784) (lf 15906676941) (lf 15906676941)) (lf 3391859)) (node (node (lf 12684796045) (lf 1144034162723766362) (lf 12684796045) (lf 12684796045)) (node (lf 42336231399437) (lf 9371972927815693402198) (lf 42336231399437) (lf 42336231399437)) (lf 2023607) (lf 8926167084)) (node (node (lf 15637815465) (lf 1144040757645852716) (lf 15637815465) (lf 15637815465)) (node (lf 972895731106496662) (lf 124806382272550) (lf 972895731106496662) (lf 972895731106496662)) (lf 3260675) (lf 100064484294710)))) (node (node (node (node (lf 1597587) (lf 963872583764852794) (lf 1597587) (lf 1597587)) (node (lf 1360147563759878158) (lf 963872580610506798) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1126020867820241098) (lf 17181311099) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3178773)) (node (node (lf 711647915559436422) (lf 1026940568519524357) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3825655833) (lf 837769593765707830) (lf 3825655833) (lf 3825655833)) (node (lf 62129454243941) (lf 140749300727828) (lf 62129454243941) (lf 62129454243941)) (lf 3342673)) (node (node (lf 3825475609) (lf 1144013272002838580) (lf 3825475609) (lf 3825475609)) (node (lf 14430052551) (lf 9298194943326812946490) (lf 14430052551) (lf 14430052551)) (node (lf 958547) (lf 120959433834564) (lf 958547) (lf 958547)) (lf 3506559)) (node (node (lf 1319057) (lf 819754091852234796) (lf 1319057) (lf 1319057)) (node (lf 130855441318030) (lf 1022435872064864268) (lf 130855441318030) (lf 130855441318030)) (lf 17248755897) (lf 98964972404782))) (node (node (node (lf 1171591) (lf 1144016568994218042) (lf 1171591) (lf 1171591)) (node (lf 12550856883) (lf 138546787287086) (lf 12550856883) (lf 12550856883)) (node (lf 14832836817) (lf 124809335324742) (lf 14832836817) (lf 14832836817)) (lf 3326241)) (node (node (lf 7674638256168252850316) (lf 1144039658738401380) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11585104749883086422042) (lf 1144014369366638646) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 909411) (lf 120958091477018) (lf 909411) (lf 909411)) (lf 3318163)) (node (node (lf 1270064576834265098) (lf 1035930179480633402) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 7047094345) (lf 9371909871923351961676) (lf 7047094345) (lf 7047094345)) (node (lf 2023603) (lf 17181409374) (lf 2023603) (lf 2023603)) (lf 10603888647)) (node (node (lf 1026919682161262724) (lf 1026922976333217836) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14430134467) (lf 1022408384944848918) (lf 14430134467) (lf 14430134467)) (lf 2072701) (lf 7516569607))) (node (node (node (lf 1384581) (lf 1144026463994478597) (lf 1384581) (lf 1384581)) (node (lf 134702591025317) (lf 138546787516462) (lf 134702591025317) (lf 134702591025317)) (node (lf 811043) (lf 792714907673067532) (lf 811043) (lf 811043)) (lf 3359031)) (node (node (lf 46732801122323) (lf 98966650126380) (lf 46732801122323) (lf 46732801122323)) (node (lf 140200551833759) (lf 1135007169977909302) (lf 140200551833759) (lf 140200551833759)) (node (lf 1941613) (lf 104465417142308) (lf 1941613) (lf 1941613)) (lf 3359083)) (node (node (lf 10403094669) (lf 10604118100) (lf 10403094669) (lf 10403094669)) (node (lf 1679563) (lf 1135026961187029076) (lf 1679563) (lf 1679563)) (lf 16980549861) (lf 10604306544)) (node (node (lf 7046766631) (lf 1035945568885194796) (lf 7046766631) (lf 7046766631)) (node (lf 52232775721031) (lf 1022425977802244128) (lf 52232775721031) (lf 52232775721031)) (lf 1720444884832141406) (lf 1026919680013271092))) (node (node (node (lf 5033385995) (lf 138546787287047) (lf 5033385995) (lf 5033385995)) (node (lf 105015777091751) (lf 1135006070466052148) (lf 105015777091751) (lf 105015777091751)) (node (lf 8707908163813707907236) (lf 140746884366348) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440961)) (node (node (lf 118209782161559) (lf 117658348077102) (lf 118209782161559) (lf 118209782161559)) (node (lf 55530505183301) (lf 1135009369000935482) (lf 55530505183301) (lf 55530505183301)) (node (lf 7584210991) (lf 140749837828152) (lf 7584210991) (lf 7584210991)) (lf 3252619)) (node (node (lf 846764701211852940) (lf 126454441312358) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12249124496039062568972) (lf 1144031961552912470) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16577781975) (lf 119852807585797)) (node (node (lf 3020251171) (lf 819754091852234798) (lf 3020251171) (lf 3020251171)) (node (lf 1108003719927611542) (lf 1044959919260631078) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3547567) (lf 1026920779524898870))))) (node (node (node (node (node (lf 155655) (lf 1135007170581987382) (lf 155655) (lf 155655)) (node (lf 3959775243) (lf 1144013269854748718) (lf 3959775243) (lf 3959775243)) (node (lf 1549287205854838808) (lf 12617908347) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3260681)) (node (node (lf 1155085) (lf 981902372551442437) (lf 1155085) (lf 1155085)) (node (lf 135801968320663) (lf 9371927873127721943092) (lf 135801968320663) (lf 135801968320663)) (node (lf 108203214782563847118798918) (lf 140752253468686) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162439)) (node (node (lf 7895918115861830975622) (lf 138549069316142) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 918844288368394372) (lf 963872582355566650) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958119) (lf 118759873708120) (lf 1958119) (lf 1958119)) (lf 3391869)) (node (node (lf 88521357582479) (lf 1144052854421438588) (lf 88521357582479) (lf 88521357582479)) (node (lf 8707854109071898132676) (lf 1144039658134306916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577798361) (lf 125351036813319))) (node (node (node (lf 172037) (lf 1026922978548154426) (lf 172037) (lf 172037)) (node (lf 1450128) (lf 1144016568389681198) (lf 1450128) (lf 1450128)) (node (lf 14832853197) (lf 124809066807384) (lf 14832853197) (lf 14832853197)) (lf 3211543)) (node (node (lf 2214731789) (lf 1135026961791287386) (lf 2214731789) (lf 2214731789)) (node (lf 12416639157) (lf 8043699250522946633782) (lf 12416639157) (lf 12416639157)) (node (lf 13282160193960214593576) (lf 103365905399830) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3424599)) (node (node (lf 12416393367) (lf 981884784928833590) (lf 12416393367) (lf 12416393367)) (node (lf 15503909063) (lf 963882476215369804) (lf 15503909063) (lf 15503909063)) (node (lf 811091) (lf 972891880533196880) (lf 811091) (lf 811091)) (lf 10604290092)) (node (node (lf 1351717) (lf 100061195714604) (lf 1351717) (lf 1351717)) (node (lf 1712333) (lf 124806382075918) (lf 1712333) (lf 1712333)) (lf 1108019664322756792) (lf 102263507337262))) (node (node (node (lf 335889) (lf 963882476215304199) (lf 335889) (lf 335889)) (node (lf 1482805) (lf 1135024762163740718) (lf 1482805) (lf 1482805)) (node (lf 17248755921) (lf 124808529166416) (lf 17248755921) (lf 17248755921)) (lf 3440941)) (node (node (lf 10134659219) (lf 1135033558256893959) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 8486484158687564480566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 109412288176133264657432618) (lf 882802294725836832) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457381)) (node (node (lf 12550627475) (lf 963882481047224396) (lf 12550627475) (lf 12550627475)) (node (lf 15638012103) (lf 9298194953222417596492) (lf 15638012103) (lf 15638012103)) (node (lf 9224480056518695862450) (lf 140752253927494) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 117658348478550)) (node (node (lf 88859811120682653817520134) (lf 1026932871938015276) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933972369429) (lf 124809334931478) (lf 48933972369429) (lf 48933972369429)) (lf 1711436586065756268) (lf 139646432821255))) (node (node (node (lf 1384601) (lf 117653516222471) (lf 1384601) (lf 1384601)) (node (lf 9002839869819446395028) (lf 9371765743541136310324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1876069) (lf 792723703766220812) (lf 1876069) (lf 1876069)) (lf 3277113)) (node (node (lf 10268876947) (lf 117658348077100) (lf 10268876947) (lf 10268876947)) (node (lf 21475295264) (lf 8043699252721969889338) (lf 21475295264) (lf 21475295264)) (node (lf 8389501029) (lf 1153029267752779812) (lf 8389501029) (lf 8389501029)) (lf 3375473)) (node (node (lf 14832607387) (lf 1035945572643422294) (lf 14832607387) (lf 14832607387)) (node (lf 1794251) (lf 139646433362004) (lf 1794251) (lf 1794251)) (lf 8523800663) (lf 98964972404780)) (node (node (lf 11879653543) (lf 119854284357676) (lf 11879653543) (lf 11879653543)) (node (lf 52232641372183) (lf 140752723378208) (lf 52232641372183) (lf 52232641372183)) (lf 1148555360443678910) (lf 1135006071070359604)))) (node (node (node (node (lf 1204357) (lf 918836587491065914) (lf 1204357) (lf 1204357)) (node (lf 1351139264859291684) (lf 963870381587218478) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1777865) (lf 124807724531780) (lf 1777865) (lf 1777865)) (lf 3244301)) (node (node (lf 13758472331) (lf 1026938371845161046) (lf 13758472331) (lf 13758472331)) (node (lf 9076626847213796245654) (lf 1144013269855240244) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135805324288167) (lf 7969714097152671875092) (lf 135805324288167) (lf 135805324288167)) (lf 3391821)) (node (node (lf 1677910037) (lf 98966650388532) (lf 1677910037) (lf 1677910037)) (node (lf 1026932878649892996) (lf 8486484160886587736122) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1657386792662171752) (lf 17181409456) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3506557)) (node (node (lf 720663361889681550) (lf 5637521452) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8707854107422429315212) (lf 9372081023002843512934) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17248985305) (lf 8926396460))) (node (node (node (lf 1220741) (lf 1135009369000722437) (lf 1220741) (lf 1220741)) (node (lf 3959857203) (lf 1035940071326973998) (lf 3959857203) (lf 3959857203)) (node (lf 16980353243) (lf 124809066823768) (lf 16980353243) (lf 16980353243)) (lf 3162395)) (node (node (lf 10805715087) (lf 1144034160575987719) (lf 10805715087) (lf 10805715087)) (node (lf 12416622745) (lf 9298077847537477845046) (lf 12416622745) (lf 12416622745)) (node (lf 15638241481) (lf 120958896750614) (lf 15638241481) (lf 15638241481)) (lf 3277145)) (node (node (lf 12416458905) (lf 1135007172259708982) (lf 12416458905) (lf 12416458905)) (node (lf 5436416071) (lf 1135019264605585484) (lf 5436416071) (lf 5436416071)) (node (lf 2023669) (lf 140751985311832) (lf 2023669) (lf 2023669)) (lf 100066161770503)) (node (node (lf 88253503491431971867082756) (lf 1035927976698888236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027432137) (lf 124807187431444) (lf 14027432137) (lf 14027432137)) (lf 1040507) (lf 119852807602181))) (node (node (node (lf 598057) (lf 1026932871938015237) (lf 598057) (lf 598057)) (node (lf 11363716797751741530132) (lf 1135026961187029038) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 140752254075088) (lf 124809335472216) (lf 140752254075088) (lf 140752254075088)) (lf 3408175)) (node (node (lf 10403111059) (lf 139646433361927) (lf 10403111059) (lf 10403111059)) (node (lf 139100906021045) (lf 8486529194683838267446) (lf 139100906021045) (lf 139100906021045)) (node (lf 1941675) (lf 140749300826144) (lf 1941675) (lf 1941675)) (lf 3408231)) (node (node (lf 14698373275) (lf 112160790151244) (lf 14698373275) (lf 14698373275)) (node (lf 14564335817) (lf 9372081008709192351820) (lf 14564335817) (lf 14564335817)) (lf 8389566517) (lf 119857371734106)) (node (node (lf 819747502366670982) (lf 119852807913516) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12544308436063486623812) (lf 1022435873004388378) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 9445872513900345131228) (lf 918833288956182580))) (node (node (node (lf 1006739467) (lf 125351037140997) (lf 1006739467) (lf 1006739467)) (node (lf 31339772698647) (lf 7896125296833490157620) (lf 31339772698647) (lf 31339772698647)) (node (lf 107598382910851810972958756) (lf 882802293383659532) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3440955)) (node (node (lf 1237015) (lf 10604118060) (lf 1237015) (lf 1237015)) (node (lf 13356277955) (lf 9298077849736501100602) (lf 13356277955) (lf 13356277955)) (node (lf 8389500973) (lf 140749300875302) (lf 8389500973) (lf 8389500973)) (lf 3482023)) (node (node (lf 12684894349) (lf 1035947771666677850) (lf 12684894349) (lf 12684894349)) (node (lf 1679437) (lf 9371927891819419615318) (lf 1679437) (lf 1679437)) (lf 2089207) (lf 102263507337260)) (node (node (lf 12416524453) (lf 1135032458745249836) (lf 12416524453) (lf 12416524453)) (node (lf 119311441748119) (lf 124807187562532) (lf 119311441748119) (lf 119311441748119)) (lf 2105597) (lf 837769595174993974)))) (node (node (node (node (lf 1204363) (lf 102260219002887) (lf 1204363) (lf 1204363)) (node (lf 1351139264859242508) (lf 1135007169977434158) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 12765696389844703002650) (lf 15235514544) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3211535)) (node (node (lf 1215980696489771014) (lf 1135024762163740679) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3825655861) (lf 7896044233139708969014) (lf 3825655861) (lf 3825655861)) (node (lf 9076843046387410583718) (lf 882802293920530452) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539277)) (node (node (lf 2214797333) (lf 1035926880945750068) (lf 2214797333) (lf 2214797333)) (node (lf 98531217821732469624815622) (lf 9298185936127558189114) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1657386792527921232) (lf 17181425840) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3408255)) (node (node (lf 158331889188880) (lf 126450682675244) (lf 158331889188880) (lf 158331889188880)) (node (lf 114362766901390) (lf 124806382059532) (lf 114362766901390) (lf 114362766901390)) (lf 16443449529) (lf 139646432804869))) (node (node (node (lf 188423) (lf 1144016568389681157) (lf 188423) (lf 188423)) (node (lf 12282405043) (lf 119852807913518) (lf 12282405043) (lf 12282405043)) (node (lf 16980353229) (lf 1044959921273897028) (lf 16980353229) (lf 16980353229)) (lf 3211553)) (node (node (lf 11879456909) (lf 1135032459349426276) (lf 11879456909) (lf 11879456909)) (node (lf 1414197357163462682) (lf 1026920777310175286) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 893027) (lf 104465417060378) (lf 893027) (lf 893027)) (lf 3473755)) (node (node (lf 1269787) (lf 963872585442574394) (lf 1269787) (lf 1269787)) (node (lf 5973286981) (lf 8486466156383682871372) (lf 5973286981) (lf 5973286981)) (node (lf 2007219) (lf 140753059053672) (lf 2007219) (lf 2007219)) (lf 112160789856263)) (node (node (lf 810740302977712260) (lf 918836583665713196) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 6107603027) (lf 124809334915092) (lf 6107603027) (lf 6107603027)) (lf 2089211) (lf 126450682675205))) (node (node (node (lf 1384583) (lf 112159112429644) (lf 1384583) (lf 1384583)) (node (lf 103916265447589) (lf 126451354222638) (lf 103916265447589) (lf 103916265447589)) (node (lf 1153042465383121056) (lf 17181728988) (lf 1153042465383121056) (lf 1153042465383121056)) (lf 3424565)) (node (node (lf 14161240211) (lf 1144052852273938439) (lf 14161240211) (lf 14161240211)) (node (lf 105015911309471) (lf 1035927977370370102) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859787) (lf 140748226543648) (lf 1859787) (lf 1859787)) (lf 3228009)) (node (node (lf 10805797013) (lf 119857371365460) (lf 10805797013) (lf 10805797013)) (node (lf 5167996995) (lf 117655261069396) (lf 5167996995) (lf 5167996995)) (lf 2072821) (lf 126454441230343)) (node (node (lf 1384489) (lf 139646433132588) (lf 1384489) (lf 1384489)) (node (lf 12544308434414017740820) (lf 124806382223392) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2089087) (lf 981883680853491717))) (node (node (node (lf 1812062219) (lf 8926396500) (lf 1812062219) (lf 1812062219)) (node (lf 11437512781245968597014) (lf 981883680853753908) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 128108474179749) (lf 140749300662284) (lf 128108474179749) (lf 128108474179749)) (lf 3350935)) (node (node (lf 10256777044238889312262) (lf 102265185058862) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 46734412128323) (lf 1026922976333430842) (lf 46734412128323) (lf 46734412128323)) (node (lf 16980484301) (lf 936849889374634040) (lf 16980484301) (lf 16980484301)) (lf 3424627)) (node (node (lf 14832279693) (lf 125354929684580) (lf 14832279693) (lf 14832279693)) (node (lf 44535388872717) (lf 9298194958719975735382) (lf 44535388872717) (lf 44535388872717)) (lf 17114783975) (lf 117653515894789)) (node (node (lf 15637881001) (lf 138546787516460) (lf 15637881001) (lf 15637881001)) (node (lf 1108004270019068054) (lf 1022425978204897318) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3416479) (lf 100061195714567)))) (node (node (node (node (lf 1597603) (lf 963872583899070522) (lf 1597603) (lf 1597603)) (node (lf 1360147563759845390) (lf 981886979388424238) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1126020867820241050) (lf 17181925552) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3195157)) (node (node (lf 1187857) (lf 1026940570734198874) (lf 1187857) (lf 1187857)) (node (lf 3825639465) (lf 9297996782744185028662) (lf 3825639465) (lf 3825639465)) (node (lf 62129454243881) (lf 7969822183543728963604) (lf 62129454243881) (lf 62129454243881)) (lf 3375445)) (node (node (lf 5972959257) (lf 837769596852715574) (lf 5972959257) (lf 5972959257)) (node (lf 15503794375) (lf 9371981919621785370682) (lf 15503794375) (lf 15503794375)) (node (lf 958515) (lf 107763951452228) (lf 958515) (lf 958515)) (lf 3539327)) (node (node (lf 2617548835) (lf 1026919677798285356) (lf 2617548835) (lf 2617548835)) (node (lf 1712209) (lf 124809334849548) (lf 1712209) (lf 1712209)) (lf 15638143161) (lf 98959536537607))) (node (node (node (lf 1237127) (lf 112155823800325) (lf 1237127) (lf 1237127)) (node (lf 12282388643) (lf 139646433132590) (lf 12282388643) (lf 12282388643)) (node (lf 17248788697) (lf 124807858077766) (lf 17248788697) (lf 17248788697)) (lf 3227941)) (node (node (lf 1204243) (lf 126451354222597) (lf 1204243) (lf 1204243)) (node (lf 105016045559963) (lf 8043744286519220420662) (lf 105016045559963) (lf 105016045559963)) (node (lf 909387) (lf 140749300776986) (lf 909387) (lf 909387)) (lf 3514795)) (node (node (lf 10671579283) (lf 102265185501242) (lf 10671579283) (lf 10671579283)) (node (lf 7047159881) (lf 981896876469731404) (lf 7047159881) (lf 7047159881)) (node (lf 2056419) (lf 120959568166982) (lf 2056419) (lf 2056419)) (lf 10604306516)) (node (node (lf 1026919682362613892) (lf 1135009369000722476) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14430134419) (lf 124807187447830) (lf 14430134419) (lf 14430134419)) (lf 1711436586065756268) (lf 138546786975749))) (node (node (node (lf 1646725) (lf 1144026464464650316) (lf 1646725) (lf 1646725)) (node (lf 134702591025301) (lf 139646433361966) (lf 134702591025301) (lf 134702591025301)) (node (lf 1876195) (lf 7231790286609372577804) (lf 1876195) (lf 1876195)) (lf 3408183)) (node (node (lf 46732801155093) (lf 100066161770540) (lf 46732801155093) (lf 46732801155093)) (node (lf 139650796044470) (lf 1144014369366868022) (lf 139650796044470) (lf 139650796044470)) (node (lf 7584194661) (lf 882802294994272292) (lf 7584194661) (lf 7584194661)) (lf 3391851)) (node (node (lf 12684845205) (lf 138549069316180) (lf 12684845205) (lf 12684845205)) (node (lf 13758980291) (lf 1144034160575987796) (lf 13758980291) (lf 13758980291)) (lf 16980549813) (lf 138549069389948)) (node (node (lf 3825541157) (lf 117655261069356) (lf 3825541157) (lf 3825541157)) (node (lf 52232775720983) (lf 1022431475360464928) (lf 52232775720983) (lf 52232775720983)) (lf 1720444884832075870) (lf 1035926877187244037))) (node (node (node (lf 9597722763) (lf 139646433132549) (lf 9597722763) (lf 9597722763)) (node (lf 105015777091735) (lf 1144013269855010868) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003056068993060733092) (lf 792721504877150222) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473729)) (node (node (lf 100615985488019) (lf 119857371365422) (lf 100615985488019) (lf 100615985488019)) (node (lf 55531042086981) (lf 1144016568389894202) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523735143) (lf 12752224432) (lf 8523735143) (lf 8523735143)) (lf 3449251)) (node (node (lf 990879889287708812) (lf 1135033560538775654) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 121510062301381) (lf 9372081014206750490710) (lf 121510062301381) (lf 121510062301381)) (lf 16577781943) (lf 119855693643820)) (node (node (lf 3959791659) (lf 98961684070446) (lf 3959791659) (lf 3959791659)) (node (lf 1777753) (lf 101166881726520) (lf 1777753) (lf 1777753)) (lf 3383707) (lf 1035927976698888197))))) (node (node (node (node (node (lf 155659) (lf 1144014369366392837) (lf 155659) (lf 155659)) (node (lf 12550758563) (lf 837769590141796398) (lf 12550758563) (lf 12550758563)) (node (lf 1549287205720621080) (lf 16845865136) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3293449)) (node (node (lf 42334217707533) (lf 981902375437156438) (lf 42334217707533) (lf 42334217707533)) (node (lf 7010591510958326464662) (lf 9298185932829023305780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 108203214782563847118798886) (lf 792721505279803412) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227975)) (node (node (lf 7896026202252887867526) (lf 139648580960302) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8412634141899923931268) (lf 9298122885732774887482) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2089199) (lf 14765490352) (lf 2089199) (lf 2089199)) (lf 3416479)) (node (node (lf 87421577519247) (lf 98959536537644) (lf 87421577519247) (lf 87421577519247)) (node (lf 8117504253868195217548) (lf 9372081021903331885156) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577798329) (lf 125353386082348))) (node (node (node (lf 303109) (lf 1035930177802911802) (lf 303109) (lf 303109)) (node (lf 11879645328) (lf 112155823800366) (lf 11879645328) (lf 11879645328)) (node (lf 16980353243) (lf 15235514556) (lf 16980353243) (lf 16980353243)) (lf 3227927)) (node (node (lf 5435957261) (lf 1135026961187028999) (lf 5435957261) (lf 5435957261)) (node (lf 12416639145) (lf 8412634131997808754742) (lf 12416639145) (lf 12416639145)) (node (lf 15638257893) (lf 104465417027606) (lf 15638257893) (lf 15638257893)) (lf 3178841)) (node (node (lf 14563877015) (lf 1026920781202620470) (lf 14563877015) (lf 14563877015)) (node (lf 8486466154191170060422) (lf 981896874993287244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811059) (lf 114361021218896) (lf 811059) (lf 811059)) (lf 10604290094)) (node (node (lf 29140078338083) (lf 963870381587218476) (lf 29140078338083) (lf 29140078338083)) (node (lf 14027432081) (lf 1022431474152505358) (lf 14027432081) (lf 14027432081)) (lf 1153056760108089528) (lf 112159112134702))) (node (node (node (lf 598033) (lf 963882479503720524) (lf 598033) (lf 598033)) (node (lf 31339638464533) (lf 1144031961552699438) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564335777) (lf 1044959922079203408) (lf 14564335777) (lf 14564335777)) (lf 3457325)) (node (node (lf 10403094675) (lf 1144040757645852677) (lf 10403094675) (lf 10403094675)) (node (lf 9224218816401005428890) (lf 981884781841825846) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1958125) (lf 936845490254381088) (lf 1958125) (lf 1958125)) (lf 3506533)) (node (node (lf 14698111123) (lf 981896879556739148) (lf 14698111123) (lf 14698111123)) (node (lf 14027399365) (lf 9371981929517390020684) (lf 14027399365) (lf 14027399365)) (node (lf 2007157) (lf 140752254074968) (lf 2007157) (lf 2007157)) (lf 119857371365381)) (node (node (lf 127004935774371) (lf 112157702848556) (lf 127004935774371) (lf 127004935774371)) (node (lf 64327403610181) (lf 124804636852246) (lf 64327403610181) (lf 64327403610181)) (lf 208915598835820) (lf 139647037456430))) (node (node (node (lf 1646745) (lf 117656804573268) (lf 1646745) (lf 1646745)) (node (lf 9002857884217955877012) (lf 8412553066105004310580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 57731139018789) (lf 828759097855115276) (lf 57731139018789) (lf 57731139018789)) (lf 3326265)) (node (node (lf 12147925139) (lf 119857371365420) (lf 12147925139) (lf 12147925139)) (node (lf 2621472) (lf 8412634134196832010298) (lf 2621472) (lf 2621472)) (node (lf 7315693645) (lf 828759099599945766) (lf 7315693645) (lf 7315693645)) (lf 3408241)) (node (node (lf 10805747853) (lf 117658348290134) (lf 10805747853) (lf 10805747853)) (node (lf 1663115) (lf 1144052852273938516) (lf 1663115) (lf 1663115)) (lf 8523800631) (lf 100059182366725)) (node (node (lf 12416524455) (lf 1135026961187029036) (lf 12416524455) (lf 12416524455)) (node (lf 65427317907479) (lf 1022408385884373028) (lf 65427317907479) (lf 65427317907479)) (lf 17249067261) (lf 1144013270325116980)))) (node (node (node (node (lf 1335429) (lf 918836587625283642) (lf 1335429) (lf 1335429)) (node (lf 11068532857727317475340) (lf 981884780365135918) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1777817) (lf 124808529838160) (lf 1777817) (lf 1777817)) (lf 3260685)) (node (node (lf 13758505101) (lf 1035945568885194757) (lf 13758505101) (lf 13758505101)) (node (lf 9076653869361651826838) (lf 9372080995515052818484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 128108608413863) (lf 792723704303091732) (lf 128108608413863) (lf 128108608413863)) (lf 3440973)) (node (node (lf 2214797335) (lf 963869286907691060) (lf 2214797335) (lf 2214797335)) (node (lf 1630279) (lf 981886980865081402) (lf 1630279) (lf 1630279)) (node (lf 13577312605488510992464) (lf 107764891648068) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3539325)) (node (node (lf 855771900802187414) (lf 117653515911212) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8707854109071898083468) (lf 1144052852273938544) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17248985273) (lf 138546786959365))) (node (node (node (lf 1351813) (lf 1135009369605242938) (lf 1351813) (lf 1351813)) (node (lf 3959873587) (lf 1135019264605519918) (lf 3959873587) (lf 3959873587)) (node (lf 16980353229) (lf 17181425763) (lf 16980353229) (lf 16980353229)) (lf 3244315)) (node (node (lf 11879456911) (lf 1035953265466703877) (lf 11879456911) (lf 11879456911)) (node (lf 833265998702641304) (lf 9371864823832450269238) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15638241449) (lf 120959030968342) (lf 15638241449) (lf 15638241449)) (lf 3342681)) (node (node (lf 14563942553) (lf 1144014371514466358) (lf 14563942553) (lf 14563942553)) (node (lf 5973286983) (lf 1144026463994544204) (lf 5973286983) (lf 5973286983)) (node (lf 2056437) (lf 14765391966) (lf 2056437) (lf 2056437)) (lf 102265185673274)) (node (node (lf 88255274414891845003001860) (lf 100063074762796) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027432081) (lf 124807321649172) (lf 14027432081) (lf 14027432081)) (lf 1007707) (lf 119852807602183))) (node (node (node (lf 79791760605869320014184452) (lf 1026932874152804428) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11363716796102272647188) (lf 1144034160575987758) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 120960776274080) (lf 124809066037336) (lf 120960776274080) (lf 120960776274080)) (lf 3440943)) (node (node (lf 12013723795) (lf 139647037456496) (lf 12013723795) (lf 12013723795)) (node (lf 16980091067) (lf 1026920778115612726) (lf 16980091067) (lf 16980091067)) (node (lf 1958115) (lf 7969822190140798730272) (lf 1958115) (lf 1958115)) (lf 3424615)) (node (node (lf 102815008776339) (lf 1135019266887614540) (lf 102815008776339) (lf 102815008776339)) (node (lf 15638077641) (lf 981902372551442516) (lf 15638077641) (lf 15638077641)) (lf 7852564565) (lf 125354929856612)) (node (node (lf 1035920284480454790) (lf 125351037141036) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12544182333624451366932) (lf 124809334964250) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 9445872513900345131196) (lf 98964972666932))) (node (node (node (lf 1812045835) (lf 125353251864660) (lf 1812045835) (lf 1812045835)) (node (lf 65424767508503) (lf 918833287546896436) (lf 65424767508503) (lf 65424767508503)) (node (lf 107598678076771388835266596) (lf 936845488912203788) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473723)) (node (node (lf 10256632912558071889926) (lf 138549069316140) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 13624713411) (lf 9371864826031473524794) (lf 13624713411) (lf 13624713411)) (node (lf 7315497005) (lf 103366442483768) (lf 7315497005) (lf 7315497005)) (lf 3539313)) (node (node (lf 14832377997) (lf 119857371545690) (lf 14832377997) (lf 14832377997)) (node (lf 44535388921925) (lf 8486529212276024311894) (lf 44535388921925) (lf 44535388921925)) (lf 2023655) (lf 112155286667269)) (node (node (lf 15637749925) (lf 1144039658134208556) (lf 15637749925) (lf 15637749925)) (node (lf 135804250415303) (lf 124809335046180) (lf 135804250415303) (lf 135804250415303)) (lf 3162371) (lf 918834388467810358)))) (node (node (node (node (lf 1335435) (lf 102263641767994) (lf 1335435) (lf 1335435)) (node (lf 1360112928808026126) (lf 1144014369366392878) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 12765696388194831515674) (lf 127558583976040) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244303)) (node (node (lf 10671497359) (lf 1135024762902249558) (lf 10671497359) (lf 10671497359)) (node (lf 31339772813353) (lf 8412553067204515938358) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076870067985174806694) (lf 936845489449074708) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178833)) (node (node (lf 3825410069) (lf 98966650617908) (lf 3825410069) (lf 3825410069)) (node (lf 12027736550504451858438) (lf 9371972912422530613306) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 974965) (lf 936856486444400708) (lf 974965) (lf 974965)) (lf 3441023)) (node (node (lf 1319071) (lf 138546786975788) (lf 1319071) (lf 1319071)) (node (lf 130855844003982) (lf 124807187365900) (lf 130855844003982) (lf 130855844003982)) (lf 17248887001) (lf 139646903238700))) (node (node (node (lf 319495) (lf 1144016568860000314) (lf 319495) (lf 319495)) (node (lf 12550840499) (lf 126450682986542) (lf 12550840499) (lf 12550840499)) (node (lf 69825364451415) (lf 140754334285892) (lf 69825364451415) (lf 69825364451415)) (lf 3244321)) (node (node (lf 14027071633) (lf 1135032458745249799) (lf 14027071633) (lf 14027071633)) (node (lf 1414197357163397146) (lf 100063075008566) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 893003) (lf 882802294323183642) (lf 893003) (lf 893003)) (lf 3490139)) (node (node (lf 1270046982567772170) (lf 981886983952089146) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 7047028805) (lf 963882477960216652) (lf 7047028805) (lf 7047028805)) (node (lf 2023651) (lf 120959433932868) (lf 2023651) (lf 2023651)) (lf 10603888645)) (node (node (lf 1026913085091496068) (lf 102260219002924) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6107619411) (lf 140752723279892) (lf 6107619411) (lf 6107619411)) (lf 2056411) (lf 126452763508782))) (node (node (node (lf 1187973) (lf 1135019265209892940) (lf 1187973) (lf 1187973)) (node (lf 103916265447573) (lf 1135033558256893998) (lf 103916265447573) (lf 103916265447573)) (node (lf 827491) (lf 792711609138135052) (lf 827491) (lf 827491)) (lf 3473717)) (node (node (lf 7748434236364146507923) (lf 1144052852877934716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551866551) (lf 9298194941127789690934) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859755) (lf 828759099465728036) (lf 1859755) (lf 1859755)) (lf 3309929)) (node (node (lf 10805797005) (lf 125354929586260) (lf 10805797005) (lf 10805797005)) (node (lf 6107537483) (lf 1135024762163740756) (lf 6107537483) (lf 6107537483)) (lf 2007269) (lf 126454441500774)) (node (node (lf 2751782949) (lf 981902372551442476) (lf 2751782949) (lf 2751782949)) (node (lf 12544308436063486509076) (lf 124807187529760) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 14093884496544902529118) (lf 981883683739484212))) (node (node (node (lf 5033287691) (lf 138546787287045) (lf 5033287691) (lf 5033287691)) (node (lf 11437512780695877238806) (lf 1026919677798547508) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003074085041039229124) (lf 990899679556829196) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375425)) (node (node (lf 100615985504407) (lf 112160789856302) (lf 100615985504407) (lf 100615985504407)) (node (lf 55531042021443) (lf 1035930175722389562) (lf 55531042021443) (lf 55531042021443)) (node (lf 7584211047) (lf 972878686393663544) (lf 7584211047) (lf 7584211047)) (lf 3473779)) (node (node (lf 14832607381) (lf 1135032461027147876) (lf 14832607381) (lf 14832607381)) (node (lf 12249124497688531386436) (lf 9371981935014948159574) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 17114783959) (lf 117656670355500)) (node (node (lf 1400875) (lf 139646433361964) (lf 1400875) (lf 1400875)) (node (lf 9076770979996205891734) (lf 1022431475763118118) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3482023) (lf 981884780365135877)))) (node (node (node (node (lf 7158066364012550996100) (lf 981886979388424197) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879645328) (lf 1035930175722176558) (lf 11879645328) (lf 11879645328)) (node (lf 1126020867820175514) (lf 124809335210040) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3277077)) (node (node (lf 1140973581) (lf 1035947767908483077) (lf 1140973581) (lf 1140973581)) (node (lf 3825639449) (lf 9371783759039157452854) (lf 3825639449) (lf 3825639449)) (node (lf 62129454227529) (lf 120958896734228) (lf 62129454227529) (lf 62129454227529)) (lf 3424597)) (node (node (lf 5973155865) (lf 918834390145531958) (lf 5973155865) (lf 5973155865)) (node (lf 14430036163) (lf 1135009369001164858) (lf 14430036163) (lf 14430036163)) (node (lf 974947) (lf 140750643134532) (lf 974947) (lf 974947)) (lf 8925855751)) (node (node (lf 11208532131) (lf 1135006070465789996) (lf 11208532131) (lf 11208532131)) (node (lf 62127843418185) (lf 140752723214348) (lf 62127843418185) (lf 62127843418185)) (lf 1153056760913527000) (lf 100059182383109))) (node (node (node (lf 1368199) (lf 112159112200268) (lf 1368199) (lf 1368199)) (node (lf 12282388627) (lf 981902372551442478) (lf 12282388627) (lf 12282388627)) (node (lf 17248788689) (lf 1044959921408114758) (lf 17248788689) (lf 17248788689)) (lf 3260709)) (node (node (lf 1543675923) (lf 126452763590758) (lf 1543675923) (lf 1543675923)) (node (lf 103916399583387) (lf 8412679167994082541622) (lf 103916399583387) (lf 103916399583387)) (node (lf 909355) (lf 140747823890458) (lf 909355) (lf 909355)) (lf 3375461)) (node (node (lf 10671579275) (lf 1135009371282964538) (lf 10671579275) (lf 10671579275)) (node (lf 13490512069) (lf 9298140910026889052236) (lf 13490512069) (lf 13490512069)) (node (lf 1859795) (lf 14765506654) (lf 1859795) (lf 1859795)) (lf 117658348077061)) (node (node (lf 1368103) (lf 1144016568389681196) (lf 1368103) (lf 1368103)) (node (lf 14698569923) (lf 1022425977131155478) (lf 14698569923) (lf 14698569923)) (lf 1711436586065756268) (lf 138547391594542))) (node (node (node (lf 1253521) (lf 1144026463994478599) (lf 1253521) (lf 1253521)) (node (lf 134702322458773) (lf 1144052852273938478) (lf 134702322458773) (lf 134702322458773)) (node (lf 1892579) (lf 7674512144379207122956) (lf 1892579) (lf 1892579)) (lf 3424567)) (node (node (lf 10182836929063844724740) (lf 102265185058860) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 139650796044446) (lf 9372080996614564446262) (lf 139650796044446) (lf 139650796044446)) (node (lf 8389533805) (lf 120958091558948) (lf 8389533805) (lf 8389533805)) (lf 3457387)) (node (node (lf 14832328853) (lf 139648580960340) (lf 14832328853) (lf 14832328853)) (node (lf 14698520779) (lf 1135033558256894036) (lf 14698520779) (lf 14698520779)) (lf 16443547829) (lf 138549069406332)) (node (node (lf 7046766629) (lf 1135024762163740716) (lf 7046766629) (lf 7046766629)) (node (lf 48934106488855) (lf 1022435873407041568) (lf 48934106488855) (lf 48934106488855)) (lf 14093884496544902529118) (lf 1035926879268028468))) (node (node (node (lf 10403029131) (lf 139646903238740) (lf 10403029131) (lf 10403029131)) (node (lf 101717107859607) (lf 8486466143189543338036) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003074083391570215076) (lf 103365905334286) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522881)) (node (node (lf 118209782145171) (lf 125354929586222) (lf 118209782145171) (lf 118209782145171)) (node (lf 97926090784102505085681668) (lf 8043744288718243676218) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927727) (lf 107764757430340) (lf 7449927727) (lf 7449927727)) (lf 3187075)) (node (node (lf 990895282853200020) (lf 1144040759793533030) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 114912724033677) (lf 1135026961187209306) (lf 114912724033677) (lf 114912724033677)) (lf 16577650871) (lf 119855827861548)) (node (node (lf 3020251147) (lf 1026919677798285358) (lf 3020251147) (lf 3020251147)) (node (lf 12691760790363645214744) (lf 124806919225400) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3178761) (lf 1035927978779656246))))))
set_option maxRecDepth 524288 in
private def p22110 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ee01781ba860f00c4183430580620c12185c03106150c260188308861b00c418642c18b720b02161c5b905850b162dc82c4858f16e41634d718b5635c223dc45d08f511fe22e847e8ba716cc2e945cd8b661732728c5ab1ca11ade01f86b68bdf17bc0054e5989ae0824103854507770eec1de801e8107135c04146a9823200a4354408389aa020c6e24e5799d233bc1368ca4890f13f42434e558a6214dc2cf4e5389d206ac10643f984760b541fc4e518b5e16b45c14e4f80820fca724c5630aca2dd26bcc2a91c9111de2ab8d7908ed16a607d840a8b4f169c29685a89c1f10347074e4d824e04942d14e4b82620aba205c40b07e53926153806a852300f401f82909c5715cc15480f7051519ce33986811c5517162d585c49c8b116427f85691c89391e10087109c8b070c24347118a0219a62d587108bfb17f43344e438a660fb42d1464f8c9e0862720c54909ca16fe2d585be8c8f1bb43234e3f859638f6016802f0ab235fa71bc5491c6d38ee2b58d869c7318b409b4e3789ca376a71ac2011b6117062d585c09adb08046b64dab876e10dc20a47118b7e36ac3884e33886e175a2e2c5c50cd138c6387867f05c51aa61e486a89c4b06ac7124e1d8ab23872717c237045220bc716c5b104020aca715c71d1bb138a611b82cb04cd389e0fe8db09c4b154422b84e903f211ac1068e238d861bf43224e2184560a541384e1f9b5219ba70ec02d005e08d470e464b8e26192a70ec2a504c92fee0eb8bfa9c27384c0274c4b9b0a19da61bc5710812167a362c6ed0d892e866258c3706ea2e822f8c0330be1386e27e84848c071bec301804e8c771a6c0ca86750c75386636186fd0e111aae35584049c2f1a9c311c6ff0c45383e207806a8de71c1c379852a8c0b18140274701832a383c31346a99c2a0384354861d8e02187270ac335080d384e70686009b3b02fc078460b9b3a182a32fc6fd0cbd1bd637e86f50a55384631986138dfe184a355c6ab1c1f1bec31b4e0d8e02182a705c34d0b3d382605b806a8c0b181407086e30c3d368e203804f1b461ab231ec6fb0c7922ee45c88bb00d5381e058806a9c0b35641714e0383fa0ada2dec111023e0fa2101cd5d0a9612dc2de41ad83fa080c0d646a58dfa1a92700c6ed09ee1b7a6e8c4f9086e15946e84dff8d0219ca368c6ed0da11c4638886690bb316b42ec8523056537f66c287029b6316c46d84dfb8ac613f42eb4df9893614326fbc35b0709373e2dc8d4f058e354412082431b9d37d60ca81370c6618b637f862c9be7368c0274d4f8b72136410382091a9d37c60ca82a10cc718dc37d86629bdf0edc1f445fd8bfa190a6f6c4f90bad1b7e36f84c48aef15dc2f04dcd8b5615942ed47058b72150c12082431b9a108a2fac5f50e0937ae11d8db49b7716bc1ab84eb1b7537a60a08de28d631c4c35845dd8b5a17726f3c5ab09da170c6f2c2e70e0a1c1c33c4db38b7208ec6d94de38b7208ec16a82c28bcb16e416c85e4844b36ac3254221844a01841104de181260e5a1fcc57f02020a421f9c3f90a720fca6efc5011bbb16b42b385d886c70d9c1b1801e9bb716b42de86531bb316b42b184fd0bb1122622c84889baf117c28283250af6125a6eac4eb0b8f152c2e34dd383d2078c23c4dd19ac2175a36dc5fd0db6131236ec4c504321b74383864c8d6f117c23181ce8bf317e435b46b38e0e1aca6e7c36b1b9b0da400f435d86c20d7400f4dcb8bae360e6c186b29b93138c38885fd0dca14326e3c6cf0e2d37162308463003d1a4637686909b8714346e0c7050e0e1b9a2f8c5f10c26025213ac29b04ea043c1744dbf9aae1b926dec4e31abe143432587130dc936ee38a85f50d661c442fe87030b7a146c2094db989f236de2d685d89b6b15fc080828a8ca736ac38845fb8bf6194a2efc5ad0bbd193e32786cf8dfa1b3a6afc1f904311ad66af84c48ca30e7428845df83f2177a2fbc4c50d6a1bb436f45df8bbe1c642fb8651043136ce16a82c09b6308bc15945d78b5a175a6d7c201043136b63588dab8e261c0a6d4c6ed0ca1369e32886ed0e31369606280ea839b00fc0e64da38dc618126d0c02f03c6067c0dc4d9f8c3a3676380863482770ee420e41398276001c09c4d9b819603242a240058006001409b4d99846e0b026cbc23505153656016812900d5363e24783451b1d364e0cf81b69b2315641314d8f807e074400e83269b1b01041a2806a9b170abc2ac82668d0b1bfc34243ad875a01aa2e2c5fd0e0617122e7c5b309e2156c2e74d898a9616b42b283b31b0f361c2e287030bfa19a437882b3098214aa6c3c4b5097214ac15986f50dfa19b26c2c7130cd10aee2d6822f0ace0aec6b785d89b0717d438a4d4d9a9a108a6b5c4570aa213a46b54d8182020fd26bfc23704cd35f622e84769af71c74173867f8bf619fa6bcc3490b3d35de2e184b9056535d6181801e9ae716dc1dc8365083535c62a684ed0b7d35a615a851d1ad135be38a866b8e0e19aa6b6c22d056535ae0d5846e9ad30adc25c85be9acf16b435886b30bfa17d438187150b7a12cc2eb4d658a0229526b1c5ad0a0207e42ec8d61898a1c546afc7070db935762d783b50825356e28082e30bb2356633b8d578e261c426aac4ed0b85354e2b385da9aa310842a182c69a9f10846a6c3bf0782007a6a5c5790bc9) (q (ReplayFast.packedGroup 6 0x3cc61d283048b0b16442c285449e5f041c796c0d1019e151200bc017015a06160c2809a9e57131c2688388871f0e3c26583868c7702a431d83a29e53090410382c69e4f02a4792c637032919d631180ee8917008c05385f287df122c1f783268733157c23f4395872a0e6217fc2ff0cea1842791c22703e207cc2d34f218c1a022a2f8c4c709a20e2a03ac0750be13bce26f8ef29e3f0cc43014f1d89be3c6e2a685be9e3308d4777453b8aba174a147c1dd004e00d40888df2850f0a3c29d82869e2f046405f83df01e53c560f982228c0f1b443034eeb81563baa789c0d30a893c460d081b884bf07bc00c8d9b04be3c3e23981b89e1b155c23c40898c1a022223ac47506113c2e1be83049e13129c1834f078c4a18740704f05817e3c0e070861b1dff188c376461580da025477f86149e0311c41844eff9c1a022a2eccd571b0a176233cc6790cee19ac6ab85d89dfb150429b828c9df716c477c86d90cde1c642ec4ef98a3e149c77bcdb71deb35bc1594ef39b8616fa778c22b052a092a777c57305113bb60878ee10186185c31380f09dd701f40484ee987861512773c4b31b6d3b9629182b29dc702846634ee180ea025276fc0a9014631f276ecbc107ba311276dc05f01353b662b18dd91b8e1baa76bc53b0a860fd276ac2010435355619f8d54815f02bc10f4ed3896a1bd2768c5050396125a767c5010bad3b3632a824c9d9708ac74d4ec98a96398a763c4e71d59385e1ab837a8807385c2014ec59cb20b0275ac5731d693b0e27585c29d8303340824273852a08ac1394eb9854a3ae275fc23b0a893ad62ac8eb49d7b14142bd8325092115460d5855108d53aee26182b89d7308d46c84eb78a96170275ac2a50b453ace25c85be9d6308d415282609d5f157c2a249c789d6271a20ac3b508293ab617e846e9d570b841614ea98596364a161c2cb05853a9e11b8e591b253a9672c82c69d470e941ad8e818a0a3a0224ac55709293a8609081029d3f070c10c49c789da271a74ecdc71c893a6e22c85690de90b0e11b82c29d3312642494e978c06185a74ac3b7076a2d52749c12702113a4625d85d6863f08dc131431b870e0e2c18f831b09e60c22747c54b1c0636b46a94e8d896e16fa745c14d1b9d3a261d983cc9d0f08dc2a24e858bf21c6c2ed4e83886a174a73bc3b51ced361e1af8d86892b15bc24a4e81864a0e4a73fc2f10609359e6b38413096e12f42df86530bad39f62a986f49cef152c1018d6708261c5473b4e7b9aae104c73bc4bd0bad12562538491092a131c6d28e77039939e632985be8e1b1a8c3864e77833e11e273ac5bf1cbb37f415a442f885e3972739c4330b9939c60f481cc9cdf1acc20944ad89e2156c2e64477895a11da736c081013539ae1d584529cd307d42584e6785960b1a6b4c4e71ad111461d2842f08a1399638a86b31aa5398e27685be890f07840ec848684071acc2fa82029cc3188c2f94e5f886616ca72ec4f50b99396e26585cc9c870e941ad83929c3715b42f04e0389d616fa6c0c3651b0136ae2758dab1ba336b42df45778a0e15da6d5c3b71b3b0d5c2094d87884a106a6c0c429083535de0f984b09adb0ee420d4d6985fa11a26aec56d1ab7141c2f0439589a20e526aac2ed064d354e1ab8d5c9aa316b46e84d4d8b56361a389c5ab1aed080e2d582028e0f16dc6a646ff8b5635a237ec5ad1ab511de22e84768bbf14042ef46fb8b723542243c459090d1be62bf8d808def14e472146f18b6235b2376c0351b391bae22c8e1a8dc716b46d541ad804e06b2370c5b11c051b7e2d58d548dab13ec6af46cb8b5a354a15bc5b1056d11a622b846881bf009406f448588b212120d7c027035d0bfe01482fe8113008c044408b8046022a079c03501e503c601a80f081eb00d407a40ef806a03ba071c02501c502560198094838b00dc0e240e1804a0382189c03906250c5601c8314862300e4188431780720c5a2edc5ad0bb51a36383868c8d831c1c36046018e26180235ec7130d95196e389865a80171b8c005463f8dc618fa307c6e30c1d1a2637186888d0f1bec36a46418df61902313c6fb0c4d1a0637d86868c931a0432446a38d7a1a8a349c6bd0d251b6637686de8d871bb437546558dfa195234fc6fd0d3d1a0e37e86c28ceb19d434146d78cea1b62357c6750d5d1a6e33a869a8d771aec36b45ef8dfe17ba35cc6ff0d7114ae37c852a8c0f1bdc29546018de214aa262c6e10989013e303804e8bff180402745f38bfe013a005c5f300150ace2d882b2856b16c415a42b98b620ae22e1c5ab0b8510662d78418882716bc20944158b5e105220bc5af082d11ae22b846a88db115c236446f88ae11ba2bbc5b50aed374e0f181cc9b4b11746e94d99805a369209dc5b70275364e2dc8d989b1f078c6c94d4b83d2363a0e7c03f039d074601f81d083a700fc0e9432780820c9a2f1c5b50bc517862da85e08ba316d46a541b7805e06da20fc5b7083d10762db841c859316e416444238b6e108a20dc5b7083510862db84208b6716cc2e841a388c6068a24bc45f092d041601e8104820f00f4083410b807a042a084c03d0211026e01d809a812300ac04840eb805a03aa081c03d020511e622e847888fb117423e449588be1252249c45f0925124622f8490836b00bc0da41bd805e06f20dcc02f0371) (ReplayFast.packedGroup 6 0x27405280a7013e33046818c7f069e161c0358d0502463f0c11c8ca486a331a46a580bd19220d44022801b0c0a0ca47cd836d08e20cd47dc4471992231a46a58f9b06da0d4405e80450c0a0ca4070861b0c46006c6828fb90652006c6018c0706560ccc6808d0307de161c7968cc1194a167423842fb86da0ca423282fb060e33fa7cdc351017a038430f860f1806301c045806f00da32cc63f80cd01aa034c6528f9b1f8b16146824f9b817a01140708f9b0472340c7e1c3911a01352e1a88c91004a011400d85e31a0a04641e48cff1a0e0d2c182836d06fa340c05383390d33180c34c83a286a300d46a58ca484a30d441284fc187923eec1c18cfe9f7f029c7b8cc691ed705bc6834f3d8232045c682859d19dd352e00c801b007200dc6a58d0119d203fc1a2848f064d3c3e01c86049a9700e401b8d01009a33a22cdc0a9022a02f41e48d9e8b2732946018c071e65161e09780b704b511c605e80ed1f0603bc1ec82691a96395a140c39118fd097e0538d02847302f430d86231f2506e613480ed0026003400c809d00d604c40e68e56824b178c6824045808a33bc0f08d0b03ba33640ec8ce903aa300c60381b90196097c29681248373011467781d919d2075400c81cf008a33bc0ee8cd903c2342c00c81d50472129c0dc4251825e3e6211cc04504723642092c019039a073c11f8f3c808b01142cc8d0c809b123c0e84045808a075400c8d0b03b63efa024cf6b0329011600a8013001a006400d8c03180e08fc1288cd903ae077c6748d0b0502011424782850776164c2a2404584a233640eb8ce90502077c685823f04d20494652804d0092075405e8c03180e340415482a50b2616746cd8d0519220f7c7b88f170792189467f8e0d008a006c6018c0706960c24182847106da151406a8cb31a0e0e0c7d88c68891b0d2c18442518ae60942142c345064d09466038c03047e0a142a2801903aa09442ab81b8850b09a40658285192111ce682859b1a190a160248125194a02f407786250c3a0a1412280de850b075400c81b4824b07546018c07024a0a14677827f050633a40ed81d71a163c3c66c4285824a161c6018c0703b207740f08ce919b2342c1428472824b07547e08cef024a12341574e09802600341a38e089f83075400c81d91f7f0734674447388e63cb27c4c5951e59161e062848d019e3642246cfbf1a16161c0ea8c03180e123413f857d19d23c3c0eb8cd8891b161c0688c03180e123467481d71f123362246c1251f7e342c2c380c5019e07546018c07091a3c3c6c54fbf8b0e03446018c0703be078466c8cef1f1315bc128458783aa00642c38d0b03b607846748f8919dd161e6018c070b0e15647964587818a033c296858704c53c3e06880191e5a09447874fbd83a233a27ddc3c91f730c1467f4eaf846a3aba7dbc2ed067e0c127dac16b1a0d3ece053837501153ec6037808a9f5f043c38080f09e0f07d40354bfb821a3c1c5fd4fad89960e6a7d5c09f06ea18527d4c34900d53e9e036809f01293e9679681048bc7165c68643118722340417583e50621012e30c86130d3618cc1d1804b032915e62bc85e29e3f00e478f425b801a004c035425184b609442a24fa38de61b342444fa187060c1212ec5710ade0c9a129c0eb04a609742a24f9f8756383a7cec505092511d61a584748c0b00943024f9b804a046419c86049f3300ac059806a9f2f07f42ec4f958ace0a547028db686170bc41854f9387be03c210ac0c1048e037a105c20b09720852239c4731b413e4608780c30e0203ba7b7cf6f01c13e3e0eb819d035d3c160868f049b3f06546cf80e09f1b00a419a8df29ddb0d1c7854c3d81423bb209fc2a51879040e01e80cd1b8a04fc0814c35975204645ef4c31821a2fee05f80ee97e330c461a8333188d2f9e5f38bfb17e13e2e08e811517653e2613f81d080fb02ac03e809a97cf077c0ed8be698630cec19b8c309f0f185c04a4c1784b230f25d1c03700662e8a5f9cc1703b62fca7c2c0c10d51100e20180f08c17182c0ca4c3d88ba118c61e4f83821e03c27c0c039006a2efa7bfc5370a7e0fd27bec097072d3dee26184169ef3117423181ef03712f665ec83c917bd3dde22e846106113dd635d804e9c170a4c1714c4f8a6e14c41a78e0a987b07b40dc4bc7987a313c1ef8bc69ee707940e7406788ba117c03380650961052e2ad85d2828f052c0a3801e8ba3141c2e84f71855e09a420180f29edf188435783fe9edb0bb41844f6b8c6a187406f4f6983ce07426ccc1211b310b061208207058139c624b8e7109213d9e23f81ef1af93d8e0a984231ec53d961af8425083d3d8e0a987070591108e2a184228e0f136410382090e0d0b5e16b85d09ec315cc1454f5f9b5a105a7aec5070bc93d6e7318dc11e8d3d6600c81cc8e0b0494084442388460dac3824f5787720fc27aac3250af60fc2719c5651c653afe2dc8ebe9ea737fc38e8db69ea3073c1444f4f893613dc7a34f4d83d6087a7a5c10107e53d266db84bf05653d1e271850c9cd71b6c3214199833239aa349c6930d8d3d1627c8efa9e87129c2d24c4b98960b8a7a0c2350a893cfe0fe82b29e7b15f42a24df7874a37da360c6c10dcd3cee6ab8db69e7308e4073826288d3126c2344f378a72169279ac573054a365a753c5b91d4d3cce06780d10b09))) (q (ReplayFast.packedGroup 6 0x43c0528195009a33fc0148003018a32940568cc1021e00d402286370c72180c7c683291a0a04ac12d404d8002340c001834701ca096a000c0ad1982000c0628ca50196032402280bd003602a4091812f18d204940148cff000202ac0268d05065e3eba026c013001a04ac7d44001824a00040268d0b0036000c06480cb024602b466080a9018a329408780c7196602f400c8c7f0336340477086170d02189c189809d01dd066e092802919fe006c19f8305024a00a467f80450006031465280ad1982006c06480cb024604bc63483831a0d04960228003018a32940568cc1003603240658123024906160548470809b006c00180c90196048c0568cc101520314652810f006a011405e8c03180e06142f98623009a34047c98fc4830b006c014802719fe11d466c404d868a02f40228003018e32cc0628ca5015a330400d80c90196048c0978c690152043c00980190c26188c0778269009a395c6ca8ee1015631fa091c32906760cb468581231a0104be0118125821e162a091cc03180e0ccc19c8cff1a0a3c041f78544816716242ca8d9a815b3ed4001409d84d2066a001c045017a004c0068c91024a342c128812f1a0a0cf404e825f04da048c0018d03016e38240358cff06820f247878d00800702741368123025e34146488003079233fc05980390066340463f833f015a096a059cc91013a0334659826d025e3414001825f024a342c19e8251004a011400d85ff1c1a061403180b31f7631a4140c36d1f6106166488015013a0334659826d025e34146838251024a342c19e804504be00942f9861302de31a40378095030a31fa001c09d04da048c12f81251a1604bc682833d04a2324402280bd0026003430280e1007200cc001861f1a0231fc30780ad00d60cfc67f8fb31ee109b612f809d024a342c0978d0504a23244660826d1a060a042cd8cfe850302f46cf8025008a0a0419f8d011e3e3c92140cd07019a32cc00d8fbb1f820db4634806f04df182c045426d813a03340bd8c9104be0494685812f1a0a0cf41288045017a0d4467f83c90c0a00e401982811a01097e04e812f1a0a324400d826d079233fc683825f198202a40528d0318d20d1c7e0425f824638240b7825e84db09b468081251a1604bc682833d04a2324405e8f6f07b63422136c12f1a0a324400d826d079233fc683833f1f6e3f041be825f84be31a2136c251192202f407081251a1604bc682833d04a2056631086af080d02760978d0504a2324405e8ca5013a33fc1e4832f1e05027665281251a1604bc6828251192202f4197809d19823c0c19e826d065e00d40ac426d865e00d40128045068e340c05480f282b3341c19e8025008a006c7e08c69014a03ce6f986ad080902767b883171a020cfc6528035024a342c0978d05067a09446488025008a02f400d80f319de04b412d809d015a17fc3028c7f1c1a0562079cd01067e0cf40128045017a006c6028c011ede0f2c1e28fbb061211940798d0304d70df468340f3806a029c245804f0c461aec07984a3094a09ac136826f09ee3e8a18bcca5006a0494685812f1a0a0cf41288c91008a02f400d83171e2e1894311861d01c2341c0b78c690916340c1a3837d1f750d4600d834706fe0c1218bc019024a342c134819b025e341419e8251192202f42f18e5706a20abc12280df0c361a1418b45e384d23d622ceceff0be5066e24084831f7905667dd806d06da022a097c1251a16066c681833b025e330405481591a020d0c1288c91004a01142f18ca5019a049c659825b0b3a31fc019860d9d2e3b822f1c025008a162e054858a8b3b02ac66080a919220094022858b194a03340bd458b806a11c66f983318c7206520dcc30506da0dfc30a8c68833710ec683415984a204946858c91004a01140cd8d03069a056465280cd024e32cc12d809d01623c7c2388c7e82b332440cd8d03069a094405e8013001a00640ac809d037201ac07781310c4a33bc30e80df048a091c0da8cd882b332440928d0b066200e41288025008a05620cdcc03180e066c65285879a1a10062c685811e59066e01c81251a160cc4648802504a201140978cc1015205662f98623017a03bc1348039008a0494685833104a232440128df30c3e02f406f8245052a392c677412f84a204946858c91008a004c006812f0802340c19d819b194a00d42c58d010b0e0d2467f8fbf004a011478f860d1a0e05bc0ac8c69196601bc7d9458b8336329401a81251a161004681833b025e09440228013001a0d0c2c3cf9900d631a404e80ad091631fc309806d0129066e0978013001a161c6808343033601aa2c3c0cd1966049468584011a0604bc1288c91004a0114009800d0036161c67f83491f3201ac634809d00de3c7c306808b06da0c122c3c039019a32cc19d8025008a3dac634806f014e384c7d944718c2e3b82128cc91021a046408b8ca51a0a09446774401869a161a128cc03180e08e62c48f88824b32440098239024a045408c8cc104a234121a8c123025a395a197c3dd1a11049611c8c91003604942f18d05079233fc683834b1f41049609280bd1922038431086af0472006c1a88cff0696101c200832f06720f646808d03050a0dfc7844351992202f407086210d5e385211cc2390b16343211ccc911e7a31a46a58c91017a004c00680e106a2) (q (ReplayFast.packedGroup 6 0x195474d8ef1171a1b4e0d2819c81bb03741678984833b155c253849508f211f419f82ed09e60c1206ec465059e23544688b8f13f22a3c0ce8adf01ba297a0cec2d50da503760fc84fb0aa6138c14a822b05c619f433d86471b521b0c32a89c7041a0864288850d049a029c0ef81c3067603740ce412b825603aa191c0410646007a659c1e7039d32967568b4c9923137424d8f4f0d82154263fc30b0a89301e1da8416980b10cc0704bfb82820b124e3c4e304211bde1c7838b00620d72376c1410d111bae0d88d748da717ac46b88d30d7711742b985571d7e16e41658141032e1a24266820704121ab4178801f1e5a063a356c47f1ece06d2344c23b05aa0b2233ace33076e10dc73787148cc33d1c36d86e48cbb06fc10c464f893214322c8c4ff0b2118fe04b83948c73031408244878ace355c6c28db7097e36c21e0ce410e0636146ab854909ca39d415b8523097e36da1b5c429028d0da627d8486828f0da40a3841d083e0f041b5801e86d30efc1b4841a8c4f15f408083251d020fec1c183bd06c50eb61d783ac8c4b039c0bf45918386193c2c8462189f23e5230fc1f91ca5186e1008e411bfa36c230ac5bf0e0636142b38db1097e166a135c703097e09aa308c4291d15183e1dc8d868c1708ec16345f389f614045b245e383f239ac10845d183f235c4729859d8c921c3a2cdce791b6d164e78d8dfd0de1164624d8e448b1708b479f45898b723a922c3c5b91d890c262d6830885df137c177404b8152012a129c12904a5161608a8d9e894b16e472c43118ace0c42246c0a50c29122e2a58e888297137c0a5448789be143223ac0c31f5d11ce087819488d312ec77c442f89f636f2203c4f91bb90fbe22e8eae8797044c7c943c5813e185205ac0b51e99066e168819a870f0a9478c43838afa3b420f5c1eb036d0dfe0518ee286fb158c243435189be271a1a2c5630dd504962f6812486730cfc7b6432f85b61742194c19f1ba50c5e0178d8e86233d4c6d8430988b235846ec42fb9c623c72177ce791bb90aee08c8f6e8503312c378426d9bfe1c3c2e0426b9b0a0aca12fc4b309723bda12dc57d092d0946379865d04e1091e2b78490847310241f942159b4a073a05cc0b9044506e6275835706ed06be2dc8e86833710d429d4159829205146e2414b9cc604be6e08510824b1554217412387e615c437b83f081df13ec10d40e585aa0b0a071c45909ee1b6a070c4f1029503561c3838b09e63db2069c4dd08d1032610082ba80d306ac66c404f817e2fea022c3951aaa3edc1ad8505072d00361828fb705de0e4a000cc03180e003465280010b0e3412000c00d194a031464880cd19660004034801b009e01140698fbb1a060db46838fc118d2029c7d880ad8c221a6c1d14045808a003465280c5192202f40ac80e0813b38347d8404f801a329406780d1000201a400d81231a06013c68583370335013e00d800d194a034406781231a06011c02280c519220334659800100c202f400a81e903de07d46748cd919de091c04e8d0501a6038c30f860f0c7e3e3c17d8fb1066a31a40278cfe813b00342c9404f86fe0242022c00d194a03146488c03180e046408b8d05047233ba006cc03180e003408681110226324467780b31a09003604e8d05001a1604686400d81aa33bc000809d1a0a03b402280bd1806301c00681e903de164472b8cd91b36324412382a10cea1982006c00d07b20004034801b1a16049406481e319b204bc00683d9013a341406a8d0b024a000400d80690192078c0278047015a32cc66c8327090233bc0228c03180e128c369861d01de366c10a8c90815b300c60380e5015906767ba84a2809f006c00080691a16013c19d83371a06066e7988cfe809f000400d8069001a0f6409280c903c6336401383270902342c01a8045009e1aec251812f88ca119c1848cfe824b003468083e51a1103be04e8d0501cb163468640d5813a11ca064cf9d064d02b606a8f12813b0cbc006404d80da02b2006c00d198201347da8c90809b02746828113009a02f406980e10c36188c06440d3800201a400d83c91f7609ac67f40c9813a341408980bd01e102b604f808a813b00346608447009b340c026810d0222044c6488cef1a0a301c60180b2809b0134648800d1f6a3302026c025006a0004022801b013a18fc02680031be633fc19d8d0b03d207bc0fa8ce919b233bc0ce8247035e1194246404d814e31a40068f6b1981003601a80450036043c0068cb301aa034c0638c91004a013468180a90246167204ec6290dd901360068cb3018e324406980d5017a3e0c08786290d12009401a800100d2011400d8c03180e013463f80a1037237cc67f8335066e34142c28d0a809b0e44680804d19fe0cac056400d817a3e0c3148689187a31fc0068d03013a011c056804d19fd02b61888d08813b00346818035021e02f47c18629187a31fc022804d19fe00a46f9832b1f850136683800100d2006c785400d806a043c05e8f830c521894706800100d2011400d80a91a0e000c67f8fa118d20a04182400380520ccc6f940018002340c0018d05002600347cf4003815a33040268c7f014200046818003018a329408780c7196600d4022801b1a0e3bb467f8029066a1832026c0011a06000c058804d18d205d4683404d8006031465280ad1982) (ReplayFast.packedGroup 6 0x16fc384869f076a11bc387867f0e061ac438586c30d2217ac2c882e305ce131408d81950c6618dc3168687000a358428881b90a2a13dc17e82f903c2128a6b0c39f0c060a6450b469781460e8c03a86969a1300dc019821c9923003426f854b0b7e1c2c36184fb0a220da419d870f0cfe324417182e71a07046c31d4c91801a137c2a585bf0e161b0c27d851106d20cec384869f076a11bc387867f0e061ac42c883a105c60b9c08d81e1032a18cc31b862d000a180a63fc2211a25319e17182e706760784054811b08e1312e14a82e2981737f4731404d9dc2046c0264bfd8ad63532126c2950499125e01f8041092d235e0d281a286f30d5c1bc48d5898612f41ac89c71e8e1444045833b1c2519f60cf81ce8cb30b2c30845f79c62398a2f1c429029a04ea262c3a1014a144425e837888f30254708819484df01bc052826e8093030408a804888df009401483d4877f13cc23d436b8442341a185c55f0b11013619d8e96801b00342f58d750bda0dac54783bf0616234446a836d13f2361c02686f086d717ac1df830b0bda00346ba836b170627e40fe85ed11a223541b68a5f009a0adc09a8f64885f06fc217436b8bd60efc18585ed001a35d44fc81fd11a223541b68a5f04420134159851d06d5013627d81fd09c619bc6c286471b521b0c33b820d138e3b54288850d05c60b9c0ee809f009a0cec08d8e1286d70dac4fc81fd0b62389c34982b315be2614293822908de11e2249c11b067618ea23cc43113f2065c683813509f6138c23c817d010a2ff42f14479886205cc648446f8ae6156421884c7099613cc2378d8f04ca05cc1d2838f06720e4a237cb8713f2069418b8d030932126c2498b8c877f17b45c7430b8bda0c2c00685eb1aea2a3c1df8b4c88cb0d9420f43ef8d4619621dfc4e111a2235452f84fb05021bc414e829f0cde36146d486c30cee3b5428882e701460e7c238436b85260a94625822f15bd0c2e00685eb1aea0c2c21e8443085210cc5c18b4d13f2361c0fe84e10ab20d5c2d884fb077e2e1c1b58573054a169424c84a718ce19821dfc4fb09c20d5c2d884570a9e0bf42fd83bf0db619bc33e81770d7e0acc171846f04520a4c68443bf89c20d5c1da84570a9e0bf42fd85f70db61a8409a868b07aa385c06c808502f50c2e2f685eb169a1314006830a86d707f42708adf1ac2389c25e866f0c8e1b0c23c430b8b6e156446b88d304420c2c5c38d950ae60fbc1df836b05be344a1b5c14306d606c420f84cb06950c2e2db8559169a119417e8d950ae608d418582df181631fc687430b828610741858d1a9b2b0b7468944c58bd62e0c00684c51ae935860fe85b115be389c3378647041a06940ce8b8d08b238022fdc2fd0a9e115c1ab84e10d8a1a4436c8d690a120dda262c9f903fa0d5c27085b114be088427d8c130db2178c26286db0cde1a842fd86e505663b54288851d073a3eac6b04d8f8ab23ac26c3c5ed14bd35d62f68b228d27080415b41338d26385a07dc2a301d203ec0994d61876a0f346b0898487730ee42a24d6187fa065c2274d4b852636d211fc23f003d34be09a82b89a17105c26182b69a130694132419b89ea066a682c1431281340e271846b0d921a0c32486e9041a12fc2864d018c8e084267bc1431ec933d627d8da90d861b546778f4699e736a436182190a1a33be0df8e989897080462582b28aeb140c2ba849299d3031c075430586920c12660c6031e4d17de1ab85f681ab0e4c1c7833f01a932961a986d888f3271c1ccc3710a210d2e1cc847906960c12648c3a506b60e2a633c459171917de2fb8590801b17ac00643018abe0c02377c085138d1bae22c8569038609422c8c3b506ae105a006c5ed0dd62a3c2ac86ef0b2227e45c7800d170e13742a7845711ae234c52f84fb03f218442188e5117062d341da82fd06ae1b6436d86a10d7e0f5423780d9034a35fa375c5910bda27e45c7800d170e13742a786ea8ddf16442f68b8f001a2e1c16584dd0a9e27e454786eb886206ac3758ca48b2300342f68b8f18ce08845c389f90dde2a3c2ac823709ba153c52f84fb03f216442b98eb9054a039c0748261034a0c5c1c3828d05aa041420485a5093211ac3608f468b23297c2ac8237170e2b7c2c88b8d08be15bc0d78c91198205044c24cc19e520b1c26684d31ce20ce46fb4c91970e2d34185867a98cf17b44fc8b8f001a2e1c37782cb151d2ff62088d2e8ddf13742a78c9103562e342b786eb08de154417982fd09322d3452f84fb0c3e190c324864b0dde1b5428881bf073a124c26384d107091bae36486490c3e297a33dc2fd1a35037627d850c801b03746028b8f044200322c1c4a7078f15bc249400d801a2612180c4f31afa1bac23c405f8362007a006c9f909c6155c46b88d308ba18440a081971ca22e0c7948de3076a2b7c33d8a8f046e0b1c52f81f709a613ec68384cd041210f421f8431169a0d5c02f800d052609846608259834a083202fc141046e0b1c1048de30b7205d40488eeb04c6017c0c685831e5a1624083400d8aae235c469817b01ce007c006859904b211e2006cb4d17fa33dc1e38cf30602003233dc5530cf52ff61318c6717fa33d406c83750db21a841ea40dd85960372660c4fb0c86192432586ef0daa3d1c0e18499171a15bc2d2467b95be0a5411582e30cf6)))) (q (q (ReplayFast.packedGroup 6 0x36da56cc4f909be166a539cf3b0e0514ae11482b28983371c244446988d214ac37a8dff0e2e3d22234c4c108d1299614986fc84db09b4378421f89da166a072c14101c907960f2821e93e7053416148cf829a353a1a4cc130de50a8e73080f084c708d407482a304c50c361a4830c919b0e741ca46bb89f614421a5c031005e11fa02fc05f0695199624c8ebc8cbb014400f461189da398c0fc8d010e15022607f83bd01ad021e2bf84a4801b05041614005801a00142f580890c22021a31ec5ab045e38ea308cb210a9617043818d85085227dc370813508c917ee117854b0cb9022604385eb000a022400642f9867a03ca09dc1531ec9022646588cf0a9616ac308814d08520b2c6a7813b13ee2a345bd8e6307661c242fd86891305021e002800d0bd6152c0448a8d0b821c0c6c2863d001a152c2f5800501121704387867f0e16191c0438b4b08620be2211c3a5089d0be64fb84ed151a29741108de703f208441718423053e09bc65d4089800a17ac043800d17020224590854b0b821c0c387867f1b0a1ac43858647076a342c4fb81fd13ee13b46f3821119220b8a044c5eb000a021c5a582cb05f1021e00685eb000a152c27585bf0e0636140438a8d011218f659086f114b9182630f8b848bf7195456e822b1de23a6c0d281ab171608160ce8b848113003400285eb010e2a345c089830a9613ac2df87030d62164409a870b0c8e232c467808905aa1a246f181f70d7627dc7298b848113152c27585bf0e1e19fc6258adc810f00142f5800d1702152c27585bf0e16191c387867f0ab202245908245119a081413489f714ba152c27585bf0e061ac42c8870f0cfe1c2434f870b0c8e0ed41008211041a379c17180870092077408d83d507a20a847c68664840b00142f5800d0a9613ac2df870b0c8e1c3c33f87030ab202245908d8515ba36c41008a5c811313ac11b89f714ba07e410681a50596382c130407b8ae2156411b84a50e0d001600289a10c11012e2148464800b003426f80050a9616fc3858da90d861c3c33f8089040a1c0c6c284c3056e01ec025863d0bf5012e25e84c304360b9c28880a100960252102c089001a152c00285eb040a137c2df87031b0a304c38585ab056e1b6427d89990c7b137c2df870f0cfe1c2c3238ca50bed17ee2f58998840b07f42fd4089800a00342f58089040913162828490840b152c26f85bf0e063614385863d040a07f4262463d89860d5c159822d150913162a584df0b7e1c0c38585fb040b361460984df0b560acc36c822d09f62812044c089048a09a4006854b000a17ac262820506ae27a2262c4df0b7e1c3c33f870b0d86191c34881fd0bee083417384c5023607746f84205800a00342a584df0b7e1c0c38585eb0b5608142fdc201133108166c28c130db213ec4cc40898bd60014006854b09be16fc3818d85011229944d9854b09be16fc3818d851b6208042a584df0b7e1c3c33f8c4b140902262f58005001a152c26f85bf0e063614682870b0c8e16ac1228089159626cc0fe85fb041a038c56981a5033a2b62044c54b09be16fc3818d851a0a1c2c34886c50e1216ac1178db11c4e02244f48a7313de0ed474d89f3035b129c75e4089840a3ab46b482fd094206b41bd83770c7a0e840444d0589860d5c6d88aca994b08441738c91823609ba609c4c10a4e0aca5fec49911a92996713858b14c929ce2a585ab136627841178db1076615ac26086f48cbb0ecc5fe46098cba003426f80050bd6241c2c9891a8bdf17bc304465d94e600342a584df000a16fc3858da9056217ac16f8907070e080427d865c94e700342f580050a96137c2df8703125e36146d88201120d268621488d782861192056c33b015923562b98559054a16923f5c40f0812041a056c0a7015a022a3f4c5570d591f1e2998f368e0f08dc73341478676180a002c5eb000a051c58983650852341420f4147800a00342a585eb028e1c1c3e2c429029a1192383c23b09be16fc3858da9149e27a42fb86d5052606fc77782d512e5051e006854b0bd6051a211cd13057a341a0a3c4df0b7e1c3c33f870b1b52191c26f85ab04421f141718147052a2b2c4d98a17029a10a40fc84fb083e304c6524147934228143f38a850fd61b540fc814d08521c1c0df820d0846235c0a347c589be156411b82cb05c6341c149842904c2293c4f481a50d0f07e4106463782a61a22002c5eb192228940028c91001a152c26f85bf0bd616ac31b81350d0e28c42188c7f05aa241a343c7c30f8e1c2c48382d51bc61a2435d81f70bf6294a31bc54b09be16fc384869f076a11bc38186b10b2218dc20b43a386760e8a31bc4c30e1e19fc38586c30c8e137c3e289990bee084410682e7023602940ee88d486d70cd4079431b852a17da002cc910bd628940028c91076a00342a584df0b7e1c3c33f87030d621c2c36186470bd60b8c173811b06360a5455789b3086218dc0c9854b09be16fc384869f076a0e7422783fd079a0ccc31d431b8a96137c2df870f0cfe0b8c173811b076a1c0c358870b0d86191c4cc831b059629cc3f48a6508620a641b586378a2212fc25e821104de105a1b5c1930a96137c2df87090d3e0ed423787030d621c2c3618647073a02a422788d507fa105c02483d0863728c417cc43106d5055e0ab831a800b3244006854b09be) (q (ReplayFast.packedGroup 6 0xc8c16048178282003c1fc82d51bd6079c11d81010592073c26c818f064a3a0422383f2901f37cc2df45cd84ae0aba2bbc577008200ec2f68555072a10ec2e684c71f5915de01d80410aee0e941ca45779066010401d880f1d6620ec1ca84450876352401d8041072a111c21d8445007a15dc4108437190a32c46698c3d163a205a2bbc041007a35cc40e857719613ace020803b072a11146ae4eb18bea3902756c1f909da14042d683570dbe1c2c38186d91aae3a8628f8c129cfb07e410d4d398ace388223cc425074a0e3a036c06d08f1327e0628ea08bfb34dc64f83c91a71087637885fd0c3d085e10e84bf042d094614a82508cd313fc756461583fa106628086688683159430a430989fa07f4277830883130a240c4828c857310dc1db861508320ae438a84bf0bad0c9e1a0832688d30ecc2b284689a9b072c12d4527876a39f211fc457047d149629285190a3e149c6a64c0b8de2302c06e437989d60de2741ce830e053abe0fe86698cd23abc28e8ef49d5f36dc28b86689d5b38d40e18e1f04310ca62ac8329039a079c1304ea583de06da120c241040e0b2274fc50105ce379433b8e9b8a2e3cea74cc1f90db9359e1db84370aca359a74bc07f003d0ee62db83b89be314a4290851b04d7097c6f8826b0b7d3a362ac802f005a09921d3c3a71ef93a160a0870699df13ec26f85bf0e1636a436a8cef1de537966f28e62890b13fc2424dc19d0a1712112c4fb1b8200cc1124e8983ee1a22743cd1f08ce338a245c2fd1baa1c342454e859c323752741cd571bbd254e4aa843712a539ee3588e7a884310a40a684210e0d39e627c85011471116e22d88fa9cef194c2ee4e759bb211321c1c307064a3a041c180ff06c539c62b28c129cd717742ed84bf1dc904ce17e81330ba539862918e74992315946484e1589f21772709c1f901dd08961008e41044a086a3e3c7c71c05374624d8e149b8313ec26e8e410e161c0c3878da90d86361433f8daf1daa1aec06e869305c60b9c0ed80a3093e3b8408d8e9697fb088468646078ace181a2e3c4df0b8d2c762c88dad1ba9122601c803709112c6e012802907ad2c666db8b0d8ca63ada581c70b0d860da249dc5551ce51136226893a95d30e4c1a1832694d315c42d24a1f89d6148428b8dd11b391f1e6e086ba88a30d3c783444d88a211340928ae8889b11442268b030bda29a458683570f8e287c58e4af78bda396a54cc4f90ce929a620e8450943f384c33a47c79cca11422bcc5651bd9114658d84511cd611446ae8b1c8aef0f946a242db85b615e2228c44d1606159457b845119222c32228caf719ee2ba46ea87031aae113458185650f8d080e2ee82030e2911360cb844d0aee17b42284577963215dc58d444d95d22c64270844c8aef137c2bb444d8aee10cc2b885ed0aaa1024256844d0b3e168c1a78e688f8f304c50f4577943e2c642bb8b1d163639845fe8a690a9a16fc177870b15321b0c06e82fb0812126414987c70df12ff650f8b190aee2c7458d8e611ce216fc177870b15321b0c06e840917f939c658d854b15ed39be2fa85c29cd7001457b45778bd615da733c29505f539962f38d5c9cc32c6427d8a1e9c27140450f4d8d8aaa17326b4cd2d19360f2468f48cf87fa0f2470946318a7210b4467400b801618c409b4c0b8d8619ba302c0bf0c091bee6058e268bd30d5c36c45e18cd617d47598db08ba7153c76344898ac612222e2c54f1ad1106e2f4841a8a7310b4167814d058e14d42e986fa89a33634035803b0729106e213841b0b9a171429684d10bc1106e26384cb0bc214e420d441d8866050c20e4e5d873a0e2a72cc2d11cb1396e21984ac9cb310cc2ae4e57807200d41f54e4b876a0ecc5b64e3b89e20d2a2e9c4cb0ba5385627b850a9c270ddc708c39d08a515ee3358e2c87f739742e043078af60fea176c2ed060d106633586b3083102ee04b80ba9c1313e428545b389c22722201c113080509de01b803504ed106675d84188b6316c428082010db115762ae85b2919b16c40fe84e30db118566ff871d0ce217e41db84370bae12f420c43fb864a0fea20fc11506ea09ba20ec41d083e14cc72d4607845e18522afc4590c0e3912064c5010191116e75e890086c30c3c46685108463116c118860086bb02341b0838a860713cc1ae8303003d0486090810686070c0c1c2405f8abe017a6f8c25f0b351bce1da84b4841f07e410745c59be21732185c237061512ee2e282b2896b1bcc25a84bb0b35380626f85be9bfb13d47414df39d9a1c226f8c5330835379e0fe83109b7b13e41774d839ef60ae25fdc1fd1d9237f415946f5859e2fea379c5ab0de61bd438a87091b791b8e3718d831c65374e27c8e329b970c5c146455189ba15447118e52898b15f42624dc78a02080477b453b85a214ea6e2c5011e7536f677385be856f12fc15b448989fa1222388c1fd09da1c42603c6b30bea3a3460342c18582073a11fc4dd0db108f611e823e9b6b3e5c321405f8696017a6d2c1f91d3d108626c842084cf00bc01682668c73048431c4d9f864a15ec2828e709b2b13f41844d879cca176a6bac5011a0935862bd85888dbb116427f81c30db934166e58d5288d316b4234461584be1852680c2cf1bd132962718510869316c43358348992310dc73b4c4b886e3a143714c138a02) (ReplayFast.packedGroup 6 0x1c7c02b805b0446137c016802b004200bc7ad814b0e2212640ff81fb077e1ecc0d58d6b18ca323c17b8fb301b617ba19fc73308f60cfc1658266867f11ec399819d0a8e224c27c84791de6126439c85d106be0efc19f889d0e9e324444543bf805e00c41df435f88f2224c39c85d109be13e40ce85470e6611ec700870b0d8614441ce802b00620d7c1c484cd09e618dc3a747399126137c27c819d0a8e1ccc23d8e010e161b0c288839d005600c439c87d706be0e2426686370e511ce63e7847b0e6632443e988170e5111e60ce873908f21df239cc47b0ee61ccc6488777102e1c9223dc19d0a8e224c26f847b0e72391c3b647398ec611ee44984df09f211ec75787a48e2300bc018850d1ca612641df87b288f71ccc0ce85471126137c27c802f00621c4470e87cb0b7e174438588250d8613cc327847a8e6706742a387330e721da22a3c5470a9615245e0886e8e67224c39981f9033a137c27c802b00621ce4731814b043e376c385839d0ac21ffc7958cf28e7336f44494733912613e43d487a10ec6152c2b3821e867f1f3c2e8886e85df1d8c6ef8768833b204c449833f033a08dc746829305de152c5e387f285df224c27c82ef0bee1da20cec33f0e6630f42a6889309be00bc6ed8dbd0ffe1fcc0ce87fa8e670cfc44984f9107e1fbc2a582ee867f204c4498e1d067e1f3439c87151b72159442188170e651ce644985f51e390cfe70e8893067e1c542fa8dd51e3a1f3a19fc5730f4e204c44984df09f216b470a8db91bb2145c28f85650e72218c4488741110e1d4c19f47418f5618dc3a047ab89a633bc3bb47539baa1c2c1ab8b1d0db204d474447399026205c39c87531d7a12642538dc10e9d1e9e409889309f21e9c3d4854b1baa1c0c6ab82ef1b721e842b287aa9027204c3d387a90f4a37543818d57181e1e6c3d48dd50e0636146064c3d91261f243e7881b8a9636f2409c89309be106461e8893102637543818d570e161b0c2a584df1bb636e42268565103631163328368987b224c26f8419101930863618510981f224c2038ba59c3a1e8220cc2010831224e44988748ff71fec3b48ba50f9130362c5876297cb08042ec47ab8e4e205c3d5489397ca1ee44008c0d0e06355c6c28c130aca224c70e87e10de220a440b8758981b2f944008e1d0fc235c43c64be58f7214042b3854b043e1e325f1c1c31a712e9617e8ba497b7155c23e4bd18f22100c3c14bcb852616525e3ce05080d2f06017803109e611fa5d8c4f90a192e9e27c8f46974b35c470c8d6a8c0b00d43024b9589f23d1c6df840696df0b3c3e5488b902e222a5a8c4371b552cd61ab867489cb136c27284df069622c23a4c4df0b851abe16981828d4f0b3471e468982363272342c7e7046a30f2339c825080620ba2b4c7fb0806201225dc4ed0975157e22b86db0c86394a1dcc57f0ab208d41dc4479805600c423c444989be376a201c55b1c750ffe339858a84cf156411a8266867f1d2421b874085db0cfc17643158ad2157a021c04307020c541ff817917ad0ffe1c08be0862b010c0b7816d184d013e1e4804e80872e541c08043062a111c21d8be0862b029c1c08bdd08923122021c5370a7e0fd41c0840316a20c541ff8043177211045e243ff97be11046264315868e0bcc26a84c9071a110421f8be480870e040218047068e117422f8ba517aa2f6c357868905d60f7c5e88315166a2dbc34282fd0d4e0ffa5d2c44b088231525a8cbe308072e5404f80a70702011c1a382f309aa132422f8461064e0a141c48bdd17822e9c6208c47188a0f740cb84031796031c5d883c916a1100e1ee834708ba030c201896305fa25125cacb9d07022e440b88b96870308841c046af869e1aba1c0c0a9174a2e546078c1507023baa5a9c1d508ba118c0db8be6813b02742ff427f978e09fc7c044b188ba117c2584b5188ba117c5a98b5109362d525cac0a517292fd608e810f17852f1e01c803717e9026e00a80fd013518ae3158c3a80eb065403a86328d6f075435b8be6868f0d1c6064bbf8a6e14c42d24605821a1812357c45d08be35da13fc27f184118ae62683df17890f561d983d4880b2f1c20283db07ba2efa202cc3907ca2f0a066c03d019a334a078c0f10c561abc2024d49814a11d21fbc5370a7e00f402083f6818f00ec063432788be11841934cd388c611840158e96981b08846064c859af637625d2c0a1174930f674687e6818f00b423184610102031c00f44bb83fa12ea619c0611e29074622f846303d207421a3c45d1eee0ce41a38be3899e13541c94bd197b62f442418be28b9b04a42e64c2188be118c7b441f183e202e25eccbd91751161e26b85410b0d2fa621a838c90772e5c610837518451976231846100ae1972419c1dd17d11a2622f84631ee516567188e408b0f0564163406383d21ada030c45d08be018c03084b08aa300145b043f9800a2d9a0f5c45d08c607aa1a6c00516c90c8e22e84631d490b065f784671865096e282832504b50afe0fc855082a308240a88688829f0d347034089829e205c16a8deb020208ec1fc81e70afe0a440a0824105920afc04382090a66163c2ca83f70646088404481771a61053e40b857f04760b541488deb0202378c6d98587029e14cc2ca83f6857f09040e7414f829e054440b83f905aa37ac0f382bf040e))) (q (ReplayFast.packedGroup 6 0x7e007801e80d7003c035433f801e161c0d7432f9cee38020e7c503039d0c7e27587c685df16bc29342b98aca0ae216cc34f09610b5e1ad83a68267139c099410d8a96301a06fc10d01bd0b362b68f5c84c71564131426d8ab20c7a0d7c559035d09ae2ac8f3884c3156413042538a5e14c4299852d04a509962a586f284531534136422589c6083206fc0bf01bd00b61ba802c84473a0c701421d8aca09aa0ffc00f0ae6156415282cb001a098c79c8f351d4e0412008c17d00a2004404840db874a390c1ca807d0be102762ac826480bb0d1c5cc83751855016e007845080b30f9423a403180460272017c5730b4900b60528fb080570f5c28d83ce804319c46ff85f90e1e105c25b85c2801f01740108559005e00c400787a503fe1e8401587b308fa1d8c3dc8e27094e19bc3db86c309ee0cfa015c05d001e1e940ff87a1005a152437d8762801f003c01682010042156427282231c8216fc28e854b1c5a19bc361887510de13ec19f400f801e01743b6400f81b600b4015805d0042003c02d821d104a15242ca82931d1a08d40e6882909f63d6c24c857500b1088e01087030e1e361433f82b305c608a41498e8c843b07e401684ed004208742fb85bf05261c0c7468d850a55087606d802d0a96152443740db81b600842ac802d09da017441484fb067e39bc37340db804200b427680db043a1bec2df88010e1e08d433f8e0b1d19087601780310042156423e84990a3a38b43378e1d094e1b444008e45117d036e01780310042156423e8499043a00b2015c05d005a00842ac802b005e00c43e188370f2e036c45c847d1196126410ec4fb067e3d6c373851d0af5036e015802d0042091406d8bcb0d09036e016805d005620dc3e1861b1011017671f802080af1c2c2e1402d80421564016802f1c52017441781ff100a016c00781cd0f7e00ac46980db118615d42538057119107fe70e802080af015c02d822700ba008470e88b509ba07fc24c805d0f7e00ac46980dd0dce19ac10e85991ab9087602e87bf004238bc74641ff80ba201402d800f039a1efc01588d30aea230c24d81c319d507ee5818f1c80b3209c24d88248043016401588cb00ba234c3e180211e3a1c2c3618369093200bc01881fb17b622e20fdc02b0f8601744698f1d0e16191c30f879680b3008402e805900ae016c11381fb0f7e07fc19782af100a0a5467882d9050220ba0ffc05d0eba07ee28380210ada07ec26f8f1d0e1e19fc171829503fe141c19785e50f42164c3f641ff89be1c9c395859305ae1cba0fdc56d00421ee40fd828110523d743ac41fb80420a54400832f0eb106762b685eb1ab500863cd872900561f9c19787c900b6003c0e685070fc201743f280210ada3d743e5822501b61f6c2c187de81b70804334405d8866399402e812501b6015c018805b0446346a02ec5ed080600ac02c805700b601746ae88ba81b700ac42e82fd10fd00ae0fd819d043a015c02d8227059a036c017803105de38740158bd10eca137460585ed1d0d00ae0fd819d04020ac410e82cd080614042718f971e8a190c3728353138e1aec1b8839d005607fc427402b805600c427a838885df067415881fb043a015c02d8227059a100c28080db0baa00bc01882dd19b6343c17786e506e61e0c6f3856886e7137423380dc85df06740fd85011aae3e5c177419d83f6087402b805b044e0b3428080db0baa00bc018819d0d4e3874339876d05ba1fb466d8d0f1bbe119c6e4419d833a07ec02b805b044e0b3428087650eda3e543b482cf19fa0b54392434b8aaa17b472f419d843a138c0fd81f900ae016c11382cd0a0216b4015802f0062067466c8c6919fe30041a581ab08ce19841a983730f9a13d45f4434b859a015c02d8227043a067467e840301b619cc3ed86210ad20b543a7419d859a036c1a5819d059e19ca1a5cb6f059906760fd805700b6089c166802f006238940d5819d1d0d087602b805b044e0b3420181fb0a0216b4015802f006222c410e88290d4e1f843c681f909d238940d58e8718ca337466c855f0b9617241b98353071a215210ec2cd080622c40fd834b0fc208743c6434b83f6140470e878d1bce200217bc4dd0a0237e46df8dd8859b0b3402b802b005e016c1138ce305ee3192166c2cd01b60efc3f2834b0f210efe02b805b044e34542ea8e1d1c7e0b721a5c2cd01b623240fd85010b5a015c015803100b607e427181ab044622d468f8c751832155c19f8bc10dce215c1b986b4859b0bdc166433f805e00c41a5847d09b6193a17bc0db00ae016c11382f7006200b464a8c99087e325c1ba843110ad0bde06d88c900ae016c11380db006221e417b833f0792046468d8443086210a421f8cc510ae229468b8d1d014a0e7c21b835f8d56065219fc0311a3234ac218843f10ae0dd469242f7805600bc0188597087a1634222847d071e22d433d8856859b036c02b802d005600c402d822718b631b443c83c918e210f46394267845a371a0ffc1fb03f214043e6880d1ca6176432141fb83f6036c3df87b909f21d8c0ff82cd0f4a379c5d241ff83f61d8c3dc84f90ab200b401782671afe1e846f387a483f71e6c06d87bf08061ecc02b802f00b6089c3b181ab19c633640cec5cb19bd036e44984f9033a151c399833f0f5238743cd87631ae21c2c36186470d8a) (q (ReplayFast.packedGroup 6 0x26ec4f982c313c604d408689ce87a70f4c2f043ef87aa27bc4d585671b721c5c38c84f9024a271427088e9024a27142f68c2f0f0e0fbc4dd845113c604cc0fb86f487df17b46178e59139e08bc1ea89ef0ace267417789a113c50f861108d1487b7156415285a087af08b415943d58ada0f5c1ea89ba87af27ac6ae85e713da264c3c0878500990f567ae88e887a7152c4e743999ace276404488e8870706fc6eb4367846a0a9404e41e7834a0a4c13041cd839a079c0f485a0869f13e40fe8f9705123bec372839884bf159c117848704be1c0c2e142ff8aa608b4234424f9d361b920fac1ef03ea02720e2c4fd09f235920d4c4e10d860e6436c40f1822603c20d3cfb306ea0bfa0a7c45d0aae151206dc5650ac6036c044814f1a022dd20c4c293037e06220a7c5630aca036c04482d50476158428b89db1cc61c2c3878da90cfe069c5208de50326053c0c841a78282036e2b1824f12fa036c48085010aca25943ab85670a3e145c2d6807b11d60d3c2768e6303f23794308870b0e061b6c05280730c8e36a41068d5f1cfa06a40d381c50c823e1a127c56301b615944b28757047615842aa82cf07ad036e2b1814d12da036c4be8157859e0d2a06dc563026a15944b285170a42093c4a585c10e061ac42048431082e0d4c1d2842302ae036a1a7ca63122a022453f4345846a098219fc2dd031d0c1e2b784a70aae168215ac52905690afe2808a5a851307f427c8db5138d096e0428610849f0d5c7af8e028493147470040ff83c619f2007c57d0a0a125c12d83251d7a072c0f4800f07760d9c740839b069e02c42d4806a801f3af412d81e903960c942be8505092e0e0c1f8830701fe049c1b1800f0735013610084df09f6170c38587030e1e36a43618d850cfe03bc10c86bb01ba1a4c17382e30146076c026414f81260b8c10b8293037e0a340c58288826716bc2f440b58b020f4a02bc4e3029d00ae05a802b00ae21cc099878a8417008c013820a80af137c01180270492082c323805684931dc4070c54b09ca1c3470040d39b6e1c5433585f50b821474389402b816a0384015819d10fa158c27e887309be29cc2e1402b816a093c2a58029004a092475b87090e061a7c6c2802b08de0f541fe83b101a637c40028d810faa3ad43fb8e350f5909262a58029004a0afc1ea869f04910afe2a58eb70e121a7c23783b1057e1c8444287d50ae20b2c19f42bf8bc610843e8424f8a96092401380250961034e40f88190852102415f860f1f6e034a124c7091d6d084e2a584e48267152c272870d1d91034e01484e71a6d02d607083db016a034c0928023004e00a40128213099613c43c5876f0f02153c09985d309361dec35f86c7084e106c6b68d570d7a1a8c3ca87751bf6093c1a242138bda24ea0cdc4771cfd034e3b880b5833602d4092821310a617b40928023004e00a410586450d06034c72d884c8427008c013802909de084c70b83e10d29084e0118027042609242e986c907c3192410542498bda10cc6c684cd095a226c29c8822842713bc2f68023004e07f410986450c861a0c6c285d31c4e396c2f6889b0ff2109c75a8248833721cc2f6819b1cb621b205ac12515ee0c342f680291a3e008c013802919ca02d463c43db8f1e0384011802707b61c64323820a8337066c3608f4e833713740cd40d38a9e034a1edc19d1bb223421e9cd9b02550dee14985a6857f15c47ab424f87b60f841e942498fb208b469784648337009c014849b08d90386391819b113e1344460847b089a009c07088c70f1222f40fe822509f236d2070c19b113e1344460842d04921f7407082bf0f11092626888c10336227c216824f0bce1572070c4d11182066c44f842d049e0384457872308f611340138029004a08b412486570d8a35ac3c4424f8e46066c44f84d1118211ec226842d004e009416887dd0f1208b40fe824f118e0afc12486570c8e089445e42bf89a2230414982950ffa15cc2aa85e70b4222f42568499115e0afc3da424f83fa08b40118027004a162c337866d0c8e1954109824f0a2e097a0cdc37b089a066c3ee822d004e009443883b50aa611bc1f7824e89cf008c014802518ee05cc650419b89a22304168819b180a22ba0cdc4d11182066c4288023004e139a1bdc4d111820b3c01180290f1213a43ee8871076a154c23786a10d8a1a446b588af0ab637f4428835709de0dea274c78909a223040cd885109de21c426888c1059e13a40118029033621441ab837b0d161ac4347869f0e4613942c88519026a1c1c2f3807b03ee22f44638d51111d13a626888c10336214401180270b9e22bc273c13310e113961da846e89a321c426887dd0f1213b401180271d921c2c323821303ee07f42268e850ea113463c484ed0046009c6b8870b0c8e084c0fc87b489631a7c32a846f0a52093a107c54b076a11bc3508691004600a42758e16829f008c013820e801f003c0a74159801e0562252c00f1d150e0e007838288fb003c32c447b801e18c223cc00f09a10c0e00783028617003c185423d801e08f2233c00f1ac1021e007808680f7003c03d4301801e0c02228c00f1ec50eb600783ac8807003c3134103801e040a1ebc00f0b110eee00783ba879f003c2524083801e020a1dfc00f1af10e9e0078e0e86e7003c6a74371801e373a1b1c00f06c5) (ReplayFast.packedGroup 6 0x2fc4088838102fa174c1a384c705790abe165815900aa014c15745d3854a0a4416942bd985a2ebc615800717310a4629b854102b20af4148438182220dee0b0834e82230a142cc85ed04420442147cf8b186909f61a3838106f62f7c5ee8119800e2e42088c179068e0bcc5f8802908be118c213827d1ed22fcc22a8037051e2f7c5d4811102310a3e22f84631ed2115401b834700520a3a22ac34717262fe45fb8007175500b61a380290bfe0dac7068c41179a00b45cd427d82f2109c0b2834705e62fc401484d70a82117c23182a5027e2f541698f8b05921adc659827d006a11c21e5c347189a310c5da80071739046608c8da286ff0d1c014837f17aa2e8c147cf8b08e10a1622a817708aa05e41a38c51066a0d1c6288c49176e001c5cf4111868e0bcc5ec40c380860d1c22f8461189a2f3c5f78c1f178a0cd40ee828f018618a408883cb07b20a1461d45d185b22efa296c83317fd0be65f3803505f1044e5ef811317710be6021834705e62fc4014869918823b7417c4035806e00d45dd432b86560cd461c4109820a042400c80cf1ea1130608c811d190d0e16280821a805f0e1401743f58a5a14cc1fa41c5838a37642b184c0869f0d1c5da8bcf1f0a313208fc10101f20aba08bc34f023e333c08b811b19190be607982f9066a350a254c387078d106e253841a870f12a41c345cf800a29f22e5c2e71ab2304a2d0c4990b4117266308cb706ea32e22dec00516b916ce6098da71abd16be0df858284a3116411581c304a116a60028a3c898b2db451f8ddf1579072e2be84c51f3a0c840e545a589fe3692004c5570011165e36f874913c916560028b2e8b27029c34c458989f211e2108c4e303f208422c3c7190d861aea1a9cf450a2202141a98e5c831304d4349866f1b0a36a433b8daf03120b8a2c0c2011df511e62b284371a090e3e2ac8478863b17c41c78d551c85091e282831d0952091a2bdc565158512ae2b784ab038e3e720e4c56f09560722267c4e1099d15d610080ee88f313442d142b5812e11e2010cdf100421bfc6d682b48ad3158c06945618aae167a2afc54b0a922bd215ac2b51a15157619d86968ab714141e3454f852a1bf20ffc1ff0dd5151e2df84ed021914e62b785571e850d262a983488a5f15346de44519bfe1c3c3a44417982635bc34941c983923e72143c23b1ec1051e228814719f108f6143823c83e71d2475b895a83430d1c1798416817302e40f881f30b49002600481a08a5715cc29343df894e0c02039cd4719620f7c6a2407180e601c436c45278ab23d0215dc3c905750dc62a585490a9a29da0a9c15306e10d2611683488a37078c0864515846a0a946c785731b95144e26f84f91d5d141e2768eae89a30ab42684337992226da151c347066e0cac61f4111868e00a40218bc5006a044406182a284cb159c11582648a0700ec02083948397072c00f430986ae0c22278c10105b913be2778e9889d313ac20c44e798262872272cd851c591346155806a89130454137442d89be370c3a4412f89be04bc3a4414783be07840a38da119ad0a2e3b084890ea908f611e828a865f13e4197406d822a01b21a7c1150859078e270834e833f078c0cf44cf89f633ca018c0a50061132e2a6880e80db029403644c7857a0b72258cdb91b7e2ec2256c46108be13542678ae8892f332c0548d26891f182c170448789ba138c08640b1816239b2241c0e3089911fe26f812f1c0111de319847705a511ee70f8ed487870bc41e14477856238e2236cd3519da120c6914469821e11c21c3c4ab00d50e16247828c812301fc0484331870e0b4a0e7c4c909aa0e12090c0c50241067e0cf81ce804b137c27185b280470094014802318b906d60da8f1108d1000e0548035021e000c198446988c61512228c1dd03c23382216c11f0d1100fe01f806a884f109c05280a918dd109e63180a7198d027e2138c7d013e318a1edc57307b502ae01d80ab00d50dfe1bf8edf1901109e05280a118ad108628a84b30a25107620081048837155c6be4417899213541c441a78b6a0b7a0a3c14719ce076c67c414783b20784675408783c2051a00ec23b010d002600e86ac800f1aa41e480070012069a1f7c1711a1904b60e28db6816f1024229405b825a02dc02d43e989da18521eace9d1bbd047e08c811d023e32221e9c0bf1f050aee1ef80bf05750876116854d04390b962de82e5021e04741f441a188ba11fc3f4801903423ba21cdc1ab1ca6388c2e94399886e354a1bdc37b18be02a462c437b814e02946454287807a00fc143431584560c521b9c3ab075201aa161c4cb098e00ec020839a84e3159c13841ff89320dea086c1ff137604340ab89ec82773b4c2df410d87aa27bc08689e303fe26ec4e7854b073226ac6de89ea821b07fc4dd878706e6273c474854b03fe26ec08683d513de0b5409d82c313550dce23d89ec83ff0f544f783ef13d623a42f68125138a138420e89e306ae3d141008992821b0dcc20b89bb07a627b408687870a9a07fc4ce437387a627b43c384171376043411d837313c60e661ea839913dd0dce214814d06e60b2220bc3d307df27b44e7854b07aa27bc2e0870313260f862808be4870f0e1c18b836687a717b41f042c39326088c4e2410d93d626ac1f789ed07aa27bc2b38db90e2a17d478e899d07a6))))) (q (q (q (ReplayFast.packedGroup 6 0x74627581eb19223754385870308a61a443618d57073a06e417e81d11256097c49e41eb9242097c49941d7819a10c4219898512a2257c1078941130606d63b0804d120d06be27d812e819b10c421981af019a06d44a781cf928625342a58c9109f211244a28ef30cca252a0dac42908660d5c0da81cf08a625744c08063120a0e7427086bb0dce1b943468d5706ee304c17e80db035a25da0e7c95d1302354c2fc871b1c2906d62758453073a06d46ea870b0d86073c4818ead11d9073e27c8510836b13ac4ad8e7911f21aec127831e819b06bc2188433019a253c0c4c94303122532066c1af085210cc0da8453073a073c06689810e3213e42708c20839f114c275839d086e0d5c0e78b1d1baa04d438587031d561a443618d5706ee0bf40e8892b04ca245a0e8ce090932101c49189270aae30da0e7c95b12a624842b883ab07520e3c6de81b78a9a24320dac1af086606d46a985f90e36033421981af1d1e06d64ae802912b506be218895112be10cc229839d130a13ac6ea870b0d86260c35d89068343152c1a885be8313152c6de891e830713e41014173965e28f455d8b6106ae1b720b7cd4918e905b627d818882d728346cf8a1082d339e433a4007800e14aa0b0c0070a4d05760038fa482b7001c7974159800e107205ac007016904fe00383b88253001c0d74119800e1002059c0070165044e0038f328223001c6cd4105800e1512081c4df1c1103ce28083b50bba1c6438a8da90d861acc0778415082612dc06e855d0d7503364c084f9018f377449640c381521a62057c6531c29027e27c842c813b02743818d570af2258204ece011e3a152c53a4091812615d2041cc1311b101fe6ec8a1080cb304c6ee8a1480c725a421b897080b7254448589311286016c4a2405d96420174510406190962124572804d1455017654d822315d5016e1168d88809f00144af40438a02160201ac5010b6500b627d8dae805336ec50f8dec800f00b40038447005200b601a8041007a001c1a3802d0086013c0b38c4d18762f1415d8bb4809f010c1a382f3006a1354264838d009d010e01a805500b6010c2e8405b806a010401e800707ee05bc0d0840500fd013e01e804107ee0242021c00702e205ac2a0803500aa118c22e81b700a600f41a38d8b04d230945d6804f177900d601a8221180500d60038035088e00a401ac007006a010c2258e548087001c01a85370a62016c22585a2806b001c0b480350086001c0b8834705e6073c0f5845d02da31346298c43173a2ed4160837507922ca2021cc33006b001c0b88c14800f088460a80070876001c014c4090959001e2a0800700ba00a45df82d900ca07bc01a8ce902ba098201ac029177e001c16c80550a6214dc2d1843f0bda01742a081f502b200d406686ae806b00a45df800705b214c429b85a3087e07a40ea80431efe00d4193802d010500a600385370a6202e400380290252017467482a502be040c7bf8327005a018c063845f08c63da45d18c1702b6027c04e859917ce0182048c62b00fd00a600381f10051020e14780608053020c003809d0b3217b4147805d08be118c0488183015e0b4c15682a504aa3da45ea8be702060d1c01480431efe0c9c13f82a308e1024604e8599000e020c147805d068e00a429b853f0a7a117422f84630a6203340218f7f064e09fc1518405012207b40da813f048a3da45a985ff01e618745d980df1785024602e80cd000e3dfc19382a302c20242057c291055d020e003853708ba117c29880ae80ff0d1c22e884710ce0bf4446405d800e14dc29f84d70a82118c230853100ba01fc2d18bbf05b217ac21f805503d207bc6138173020a039c383801f010602641c882df07e23bbc09080c2820b0b640f78d99018501fe003809d087e0174082818104ae36647bf83270b320a8c13f8063008617b4169807f03aa018203fc4d70a820b2404e8599000e10fc02e81050302095c6cc8f7f064e0a8c13f8c170b9a09ec5f3807e820b0274003843f00ba05cc613409d800e14dc22e845f0a620272033c18d0e89017600385370a62017403385a280bb001c29b845d08be14c402e817d015f10fc04ec59f189e39a2033c43f069d01761a7817900cd00b61958346800f001c5df802d1866300a003c00700ba057c227405d805a001c60b809d09ae150422f8463058e114c2f58599020a0a9415580e71ed202bc031805c815f00f404180af1805017616e805d05f104166cc8063068e0bcc5eb883b172e09bc5e4409d805a001c0ba8c2680ff010c0318060800f00b403f8335068e30946118b97000e2eb203fc105068e0bcc0168163039e01fa048c043068e0bcc6148bad17da2ef42fe81df0c0901fe03f80910cba02f404e4105805a019a04ec347184a1aa45d64067868e30945d68f85179100b60168177089d018e5fa811280c30d1c014847117c100b619a82bd005a05941e5402d857a01840888bbf06460cd413e8285051e17b401681d108aa00dc0318335068e00a42384061866a0d1c5ef8bdd02322ea2016cbbf00c2019c78a802c80c707640eb8bea805b15045df8323013a0b4c19a827d177e0a3c1a3802909ae0b2c3768f7900c614b477e8455006e0dec04d810507b20dac0168bde86f70dfc19ac34706660cd462042bd82f20dea088c34705e60a142f585ed0b32) (q (ReplayFast.packedGroup 6 0x13e459a8a1b1d5a26e20f8c5b10a3e36e20e8c4f9166a137c0dc810107e6099406984190ac60c9451b41b995e22194430804d146504ce01c8431026609f20d7caef009a28c2099c123007209bc0028dd50ae61c2c361869109be114c1ce81b905fa07c42d385a30932155c28584fb14a500e6091804f086205040448de302ee0d4401c8e950266170c38186b1035e2cac6488b36835f367421b818394863ab44ee413384422d945a5834d1baa1c2c3488453073a06e41798d688073048c02786ed044210c41a881411bc605e40bb81f705aa022401c84f90e921c2c3818da91aae374c04f812f073a0cec21381910126060c099821b1451060e6088bd309820d7a01cc123009e1bb4110843106a205046f1817902ee081c26c84d303ee054416a8429086639440c7819101fa03dc00f8183073a10fc1c8837303aa06bc2a585bf0e161c24361869f042631d46968ccd0842348c052833d098200e423841af835e28f20c1c4530b2a3b0c1ab870301c60e4c1908550824710a4219804f0862048c0e8818305160d320c1c433086210a40278123087e0744127828500ff152c70087031b0a355c358870b0d8632441da84df05ba060c6de8db90892147c291828f1b0604d4208818f032216c403f8a0d02d6091c75e84ab01f20ad2147ca07152a113433280dc850b08143f887f515260134505426594323ab44db424f886610c4214804f02460744002826e83a305040e8834d045a06860d08aab14263ab44d741a1992209940d087031aae377c521807b140108b60a0828483a339440e8822d0a9638043818d570e161b0c64884f909be37741278a09154603746ed84991d7a2aa2127c54b1c021c0c6ab870b0d86324412784f91bba137c1478ead01ba0a4624c89a71d7a26b2147ca0d14223af424c8ba7131108b61028aa114163ab44d24205880e1c542fa874883a300140b9cabb09be28f42f98e6714fa07447428237059607dc269820706520f1c0b94123886208b409182050517083c02e8aab14262a6c119c35709d6010a02ec54b04be0172107cab704be2be2102cb2116ca2b742a5822f097627da091c22d085210cc728804f086208140a0828502462aac6488265166e01ec53741238a960ed415884eb041e32446ea8b1d1bb61c2c38184530d220e741bc81b900de0bf417a812315822b3c0d68ad48247159c11184b504621eec119800a823f0fcc08f8122850b2adc5958a391cf22cd41118b550a9a01ec53c4205969613ac1ab8b650a960ed456e8a5d050a2a3414a822b018e132c2df8b8b0e161c24348869f0caa233c77883cd034a0bf4102428585962ff213fcaa104be2b82116c04f045a0b740cc8f231a2909f6518885f10b601345774271809a285a137cafd10fa095e440804d147908b60278431045a095c2a58e010e161b0c27c84df0ca2114a12bc431009e08b42a58257146213ec77984990b4e0a4c2fb89ca84af10c4027822d0a960664229839d03de095c18f8a1684af114c1ce81991e46152c18f835709be281478e829504561c2c2658691119e34b20f7c3a9046e0b2c2688d9104c2169c07481ef06e508b611684df0332114c791839d04ae2a841378a2684af095c1388a0b14c2153418f427189be36f42a689fd04df161c203425785963432116ca3d0be6114c0ffc39d025d07ae75085b083b721ac4348af3009a28d2027c19d009d0626570883d1082013451340cd8532076c138404f886610a40278971009e10a44b78189087e03340278429086225543a589470e8e152c6ea87031aae101c492857303d6101c49288fd1826159406d81d703fd080e444804d147d07fe51f850519de275a0c4c04f085225bc066804f031107ae49b804d11f9073e28b854b01a62bca0c4c4f9085210c44aa874b128e1d1c2a58dd50e161c0c38786c31aae19fc6ee89251d6a23f4488831f06d20bec173833b0742078414f8470819b013c2148972818f08ac0ff8314809f10a42198431019a10fc02780c70312253c4c0893f03c623ba0c4c1cf192207ac0c4894d128a13e40eb8203129507ae0e78c910a9613ac0f5893d12ce097c4958ddb03ae25ea0f5cdd50e06355c10781eb045a075c1078c9104ab1d0c49a804d11f508b66ea870b0da2083c145822d089a0134480422d89f2080e2b18b1883d7101c48e872d009a23ca0e7c94303d624cc4ad84f90052034c4a9856303ae2562063c4310866073c4a784330852033421f804f039e25747288357130213e4270858912d2031c48281d701b625f422c8d6311dd031e1da80c7125a1c5c38a865f0d66164409a807b1232154c7658d39070625f20e7c04f019a10fc2188203039e324458e8dd5026a1c0c6ab822d12ce01ec48b82651256075c12b8902845b37543818d571922152c27c824f045a3bcc24c845b04aa075c12bc0db1825095675688e4845b37543818d570e161b14116840712523af424c84a70b8a249a127cd571bb108b620389228407250c47c8ead11c507b622681d78a0a3a047aa83251a9a0ef41b1404f809e03320e8c499085903362188433019a075c0e8894f06ae2604270893f008624120e8c1d1129a1cc439a8931009a23da0e8c35709d6074449e8043120507460e881ed1baa1c2c229839d0d8613ac27c850b0932169c0f8c2a9054e0dca0f6c93312b61cec39b804d11f1) (ReplayFast.packedGroup 6 0x3ce4a9894300522552066c5730ab2057428a40c98ae615640ae8f34813f05dc1984091993e1c146c8404f833a008a01cc1db16b100ce02680330ae9008e21484310866008c04f803917062c445bf8b3f03c6279a01cc09f0046013c218843300722e3c5b18b1f01222d240648b7902020fcc5a4832517120c244fa40c9857e11e2048c433004600e404f8b8f15b62c7c52d850104020c4201cc0390122027c0118433009e10c406483b5019a2bb451780f316721be408085330a860fcc1878573023e2d140178293054a0a04538411f8ac6376476c871509320d2446a8a70819b10cc218804f0046027c0488039019203342c4812303c63d2c192811f0ac627c208fc589024604040f18db90e321c546d486b30b2204d40c680930aea265a066c58909c20d5c5118b0702020fcc192844d08b2158c6b189bc81932cb451d8afb06ae138402140398122027c011843308622c8c5b38b4d07f2297c27d83570ae63ad454786f11b0a384401c40918866027c0118431009e10a472880cd05ba047c5568aed145e101c0648719026a36a40488190823f10cc011809f0862013c2148e51019a047c2708357025e010c0f18996825f04cc2708831105a288c54e8ddf0ace12c438c87170e2a1c7424c8da90d86197c359867f1d7a1aec2c8844d073e0e8409741338b122c1c091c1e313bd047e5968afb03c6274a066c2dd16462d9c5a683f915be297c100835709c21b745c6856f14be13ec270819908a63c8c1ce8c090db600e204fc023085210cc728804f0862050404f8b8316fe2cfc27c80cd15921bb404482d51bc607dc5268b6b02f208842b28c0918d6304c0d48718819b2dfc203871d0cfe1c5c32f87190d8636a42b384e1114e228c52680dd0d760e7419d83a1022e3a14541822b052a09cc066846905d1045e0fb84d309b23784077409f809e008c21484331ca210c404f8b8f16922d8c08b808914b62de42808478822f0d5c5c7814115b6159c52d850108f22de46ee87170cbe045c5458e2117c606fc6eb8b88822f156411b82cb08ce27d42778b88813f013c0a085b9004610a42198e510862027c376823b01ca022416a8de303ee1334103817702f2045c27c811f024628bc0798b38824713e4012822106ae19d45228cc318d63024649806d0d6a19341c2411f965a2cd45ab411796ce2d341fc8a8f13f20e6c5c380c78ae61fa40cd814e813f10cc218804f004610a4728809f018e050408b8a2f01e62ce4556807b0c4229c2079c4f9086e19d426180f2822f10cc218804f004610a4728809f018e047c2198141024613841ab807b026604e456b81171b3e0c9421f824107e6062c1ca413988b2158c6b189b082670f6427084f90ace101c25887190e2e1c5438e84991b521b0c32f86b30cfe342435d859106760e8409987e31d7a04bc5444133852a09cc23a82e8825f070c24e82750c1a085a091ca1500f61884501411f89c20d5c2c48ac3148a159c20387190e2e12c432f8499023e2dd42b785051f3a133c0df81f71a723a14540411f97c61b7454081f71d09031e27c8141165a2ae41ab867516ae28ec20387170cbe1c6436184e101ba126475e8b5f00f62f8c53d409f96ce0fe45a6809f16fa297c1da8adf028201ec5478553018e2e3408bcd9f064a12ac08f409f95be114c0cc809f03de154c547409f873a15ac52f84fb06ae0ed40cc81ef1e462a3c1158251171a15bc01c86b10cb618046a9827307ba304201cc4e10d161b941bb850f05fa12642b08b868047013c21484310072008c5c08b3d09d601845878419149501862148b590a9610c459e8dd50e06355c0308ac70112292c7388b6880c3088c5254023807210a4027843109be04cc011809f09f2073c05d810107e6018410d841903c6264205dc1db09f2073c05d8e010e121a7c08b85210aca11bc101411789f2034a05dc4f9039e38043818d5715fe1594273409f962622ac04dc8ad009a293a011c1330072013c214843102821bb407280891bc6133426984d9040e048c0bb81790b2e1c0c6ab8023166239c451540238b2e1c0c6ab809f09f204bc19d839d09320884213815105aa02242dc82b101760e5c1c9818f01363edc00f81cb004617242b980090632036c09c81bb077e304c3178147022e1ebc30141ed946a39c45a74133807204ca0f5cab304be2bca0ebcb1316ba2b2c1178bfb13d104ce2148431024604cc2a581d71b7a2a920ebc54b1baa1c2c38186c31aae07446de8449158a311450741d189f213142b28db682672acc20387150bea1b7c4e6412396822d742de8dd50e161b0c52784df1c221aea01cc04f0862048c01c813303a2075c595854b19222cdc2e081010e060fcc6ab83251bb22d0a0ebc35709d609942a5827d02020fcc6ea8b1d0e161c0c09a8d57031a0e446ed81ed03d6075c52a427d89d6324458284191485099657c824f883228e20e8cb2116ca2d2c2a584eb069a16fc3818d8514ba1bc475a8a8c826700e4091804f086204cc0e881890a963244070821302020fcc10d832509f2137c20c85691459086e19284490899084e4228a29009a2b8a0e8c04f024600e4099835709f2074458e81351baa1c0c6ab870b0a96137c109810107e606341c8844903da07c4283810107e60c944ca42139baa1c0c6ab870b09f22cd41ab84df042607c4283898e8427))) (q (ReplayFast.packedGroup 6 0x124319847500b23e442c2861307c60f9c691822b0aa60d0c300869d079a000c0ea829719f604c405580b2817b02f469840c581760e741fe8452817b058c65e40bb87de34c2059cee11905027e60e811d0236043c08a8d2d19f632ac64d8c9f018a18e4141827904a60fb4082409d881229a204dce4d02b90266027844e812f13b4731859d0419024601e8e4e80ff11ec716406184b20982018c1e3006101760c884f10319016e24782c4806711ac0d28d8e806313e427181fd05121b8411282e30a220b9c0ee833b023600c200fc01f167217b40198b3b1452140402e8a6d00c22b8c7ca805b1545018600f81571671017600f8e591671007e4a2801f033a2cec0308aa301ca01745364061833a2cec2b38a2913861404030821e8047008c22740798216033c04840618a962c9202ec945138635c43818d570e1636a432386ed145207dc2698c130a02187c06d82190b5e2cca019c56d1cca00cc7ae894480b70ac40198a29166e016c0ce8b3a80b715cc2aa85ed00b6136c739405b8aaa13ec10086790bb20b8c37282930b420372019cb39003f2b8c00f8a28805319ac2fa82491c59007e0ce8b3b07d2270a00dc70f0cfe1c2c323820d03ce0b8a00ac57d1f39002e26984cd086237dc19c8e428003013c21e843b0002002c2188429002a16e411d814101ca1bb46f484cd040e05dc0bc8221018e0c3464d8d29197a333468f841f18e9005616d840907fa005400d826f0a96392c70087090d3e2c6c1e6801f0052217c0d7402987fa152c70087090d3e2c6c17e80291c021c2c6d4831f06ea184401989be8053152c70087031b0a1c2c5128a530a4a00a425f84f707ae296450282a5060d00a61ab88cd1331007e04d8b12803713e405d801b09be152c64880e11c02084c385870306ae355c00f8ead03e226e200fcc911436078c4c7401b83122cd40dc401585b616ac00d8a5d17022d945bd8b4b164213ac6ea835709160804114870b170a149454686d9054a13fc00a401b8036007c6488169096e099200fcb05166e08cc521401b961e2cf42748a4a802b0c1c5c5400b809e10ec21e800b17fa0ac40bb816502f208842138c9b18ea32f4666811500de03046fa400b88620004027840f081210ec21e801f001605d40ce812b00360c1400a8d990ae60b7c11e80b31742016a005c3fd087a10242078429003e067400584df005209bc2a585bf0e121a7c58d81b5128100a60148d3b12a601742e3402982ca05e43a4805d013a33546518cbf18f600a4244405d8e06355c384869f12a6152c58d813904a9002e16f89830016350200fc5bb00ba05dc31c8d8f1e6a069c00f405d87b60a9411a857306ce3ae40fa801f0b6a0b7c79a809f060e042200fc2a5046a15642b980c902ba0b7c146819f1c35002e03f89668003013c204843b0b560174000819d085201842188097013205cc02783fd08120174000819d0852018421e840d081e10c404b843b0132035c2dc854b1c96002c59d8dd50e121a7c1e683d105fa2dcc2ab801f0fd6056c00d8019022615bc12e8b7703a60884236401f967637543858da9113205040c68093148e085c0e0801e8017013c2048001033a0ff4207805d0852018421e840d0862025c725854b0876026406b814109be16e415885ab0ad60384700870b0e121c0c34f86a504620f341e88e57003e03b43f583eb1bde02f408982eb044234d465e8d2918321424208800b00f21b6200fc54b1c021c2c6d481410562063404980e31462007c10b81c3168d038e049854b1c021c2c6d4870301c2137c2d58357163a0bd4060800b00f2038c077801f14b1035e55d8aaf0a96392c6ea87090d3e0f3450b831f06ea18444d94099833a2b2c5ae854b1c021c2c6d48a4f1cce045c7428a84812f081427c81330a9638043818d5703a2374c5518a0d1d5a269a030c429009e1024000819d00ba0ff42d580610862025c4b9895112d6257c58e848b1baa0ed42a5813512f21c24755865512360a541158ecb04961b4c4bf4097903603ca030c431125e13e408f813280030174027842902460b34218800116b208b45b2400180ba013c214812308120b340a0843100022da40d08b7a8003013c214805d02460b3421885b9081e103421e85ab025e01845c08b4b09d60d5c04b87eb0486034452e822113ee051c5c58dd5000215bc38582cb029e191c3048a8c812f0d5c0a0818d14ba051c5c5801f8ade025c04c806b0a0a0e1c25584a9092207940e683210a6614d4686801f02ee035a0a3ce9913ed01866488060825f2b746488ac6824710240ce895b12de048c4c1407f886e25ba02ec19d025e10a4218804f081210ec02e807f028e09bc204814703ae137c1fe85ab0a96392c0a8883915de2c2441a83570ad6380458e848b0e121c0c09a8b17067e1a7c352823101da1fac1e683eb017a0bd4187800b092a01e42414151845e152c25d85fb13c1051e27c881b03d609fc59a825f15e101fe03f8a9f1016201c138407f881213e4099854b1c021c0c6ab813900fe2af209cc5651b7104ce5508ab3166a2ac202ec409026601745908b650bf62dea02ec13300ba083a099cadd156e2b045558ac70a962d42097c19d009e10242148431025e04cc4af854b1c9624bc4a0863d12d504ce079854b1b7a047a097c983041e25bc091cc9112cd047e4928c911245) (q (ReplayFast.packedGroup 6 0x3340fc81f7059627fc31080cb0dda23fa02fc5d5059e043449c805f1292078c4bc4013893617143608012825f16b46ab8e910c0104ae60980cc824b126405041239d2615cc0ae411f800a17ac4af40c389f21c6438e86c30cfe32946338ba680b313e433c85d905ce0b8c372805902361434288849f018504760508f9703c619e437282e705c6124c65241199d0a0b8208bcc131205045670285da800701540014113885235ca087c0050045032609f80c881972b3c01f819d15a5017e27a805e807f2ad40658ad10a9600fc3818546819704940ab8aa70a362a5a01fcd57124e13e46ec8db7159a159455f80e1075600fa00bc00f064a10246cf839507e6005c04c40c78b72031c11b82c71b26032c0d18149008101f615680e904d901161b2842509e637dc1d2838b00fa0112085c38908820e32084c1410301018e031898480f3032403c4105893612c207fc565076e39ec38185c3096612dc33a40f5864a08e2017c56f005d03ce24081c4816b163405a40f181520cb466040ed824e046408340e3893210ba070c3250c7e00fa06fc40901310366002804e81af159c2a740cd819a288c067c5ed009d033647a819701ae286c510819d144a13e42048099073a033c38586c30199035e0ce8a2511ea065c00088d7143a324450c40cf9432152c731898a819b32944c540cb84f60d12064c2350ab218e40ae82831b21031e2bf81608183304c525405f886a017a011c2210006008c2f68b2c8047289c59580c114d63c74387867f0e06355c38586c309be067459786bb18260b9c1ce85650326007c20480228183067459780c115c2031c55080e51285031e4a18b2b033a2cbc20387190c8e067459780c115c22cac0cb8e850596050400089c103ee1bbc0c0409185960242062c559046e00f474240a189f20282060cb2b09be1064513403983fa025a00ec4af03663c3200dc03900362bcc0ce8b5d139a2d640f18b2709ea06745ae801b15e6017c00d8af303c6007201ccb5b003600e200ec435164d006e00d80c10695006e5ad8a35139a2d6427681f90182031c2f58b5d018a29d411b801b1c02145c00e8c12818b18840628ab2818f2ff4060ca35033a2d7428082cf05962d6c53a89cd1f2a2acc0608954818b25544e680c19ae21c0c6ab8d850b162bcc04481ec817f043c38080f4817b1024093815880ab10fc221843d0131007637e871905260152008c0110039026600880988047004401140018022000205dc01107bd02de00881528167004426840ab80221bda04fc01106e5024600884a480f7004423e407380220c0a035c01100f5019e008830080a700441d640498022100a020c011077500f600883ce807700441d34021802201aa009c4dd1ba100460088021002600ec0cb8744807700ec01e80668027140c0248445012100460598021013e140c0088441086602da008c503074a0084029801300e6010407580110a06112c05540738a0602cc04f8021016e111c2258072816f00ec01e818d0ebe1cf4648874c8167008402540b183263212020c2c30a750086010809f0baa02c43a6814d08520b7c020803d1a7e32bc69e83e51ae61d12058c021026a010401e80b104721d12058c09f0dc613e43ad4021826a027c020803d02860504010857710420fcc40e86e309f220aa010c143026a02cc219809f0a06010401e80b708760fcc0588020816f22a43d884170a2e148c1fd40b3816602dc6ff870f013e010401e80bd047202ea05ec8a90e92228205dc341004102de2f680aa816702cc370877e8167012404f8503008200f422283f301621b843bc40b18aca312a010c021112d027e04f804881570b0c6c64073808200f4039409f8bd6027a052c0db089902867cb86e5174d027e002888281170e9418e408187ae36c4150403f9b3e375c1928247038e00fc07c840a80eb0c9424a406f83fa1144159406d8aca2a02030c66f0e3239aa02fc4f909c607f47cb82890dca0d4a00ec5590e0e0074165826301ca16e406682a505963ae42dc80070196363c2b982630ab208ec383830b099a08240ae805f051a0bc420d80fe80b3078428640558c8e0182018c4f900623d1a028c29d053e0612027c221000501260288055044e000a023c0a90329000e698800307de3332001c049197a058c0af8c751936000c0368c828007011c0248cbd0326000c65580811db63b0405880b6809301240278c9a809310c40378047013e10cc02c804880df02940508c751dd6320a02cc05918ea05e46864059832a18cc31680c1048a036409a8193010a01bc02c817a808f10cc0018cab008e061c65e804f193604540608d0d02f231d4052806f00920654122847680b304dc15882d2808f011c027c1771a19011e6418047197a028464d811500e9011e0b28d0c800702ec69880031a5210ec6968d3307ba3334087804f193602fc1e986230c66065402380f0809f057c0ba816f1979000e0018d3102ea31d400180bb199a02a40878d31032a18d470680ab1f66022c68f836d1f6e348c6998059009d02ae698806f009f057c65e4003817633340548d31021e306c60c8c9b017e000c63a81950b0a18cc31a86130c4618747c18c3101be0ecc2b5822b0aa6180434e8fa7190600ec02783fd079a0ccc1ba863a8007326c05f80bb199a02a460d8c19018a34b469980bd08e6) (ReplayFast.packedGroup 6 0x1ec46f8465008a04d41e0810c83bb239410e87c511bd034e47288e30aca32446ea88e70e0636143e2842911be11940698135056d059e64888e282ab23ac2b184fd1632238a0a2c0650ace01d4476810d0a922b62085c00513a902ae0a2862480230ebc04780aa800f16e400382a51d7209ac0aa81670e0e004403584cd09b20f0c08540af815e171a0edc19700d103262db82630191075e1ce80de806713ec01940ff886e03fa0eac50107c2034c38185170b81015e2ab8056815b1b0c32384c3097a0d644e38ca5015a3d1a098caeb00460674577813103aa007c6488ae5134224c20eac1310a96067457784df03aa2a440078ddb089907560ea8ae7033a2bbc09881d71d621c520ebcddf019907560ea89b50a0a160c0df819d15de159c01a80cc83ab0674577844d09fa26d40ce8aef0262159c10f81d38a96008a0e8c5bd009d0466115824c819f0464754405f819e017a031c0cf00c5073e06783f8804b033c01241cd819e39220e5c0cf0fc5072606787bc838f033c3e041c5819e200a0e0c0cf10b106f6067887a8377033c56b41b9819e2b220dac0cf158506be0678a4c8357033c52b41a9819e25a20d3c0cf1489069606788948347033c48241a1819e24b20cfc0cf160d066e06788308333033c4164193819e25c20c7c0cf1621062e0678a8a8313033c5b34187819e25720c2c0cf147506060678a1482f7033c49f4179819e25f20bbc0cf14bd05d60678b7882e7033c56d416f819e296a0b4c0cf171d059606789f882c7033c3c94161819e1e3a0afc0cf163d05760678b7e82b7033c5c44159819e0b4a0abc0cf1231054e067899e82a3033c5a44147819e28ba09fc0cf129d04e60678b3e826f033c5564133819e29c2098c0cf15d9049e0678b448247033c4e44111819e265a082c0cf13cd03e606789de81eb033c47740ef819e26f2071c0cf13e1038606789f48197033c52840a7819e2ae2052c0cf16c5028e0678b5e8143033c5ab409b819e29ea04bc0cf13a502560678afa810f033c43b407f85be365a03bc0cf130101a607a84091bae3af407c809903d2027a032c9af1312013c0678077134626c42f589b300ca26a408989a70aca304c38a85f51e3a01ec4cd4065819e26c426f80691336153403281fb1bb610dc148406980ee268c03488dc80ef033c4d887670ed60132034c0cf136217ac4d9814100d6269464889a680cb15341974059819e261202bc5390429008628281c9048e0b5c010403f807e043201bc5730b6e156409f809b1e6900ae2b18104802b00fc0348015019e00ac03b4015819e00fc0348037002a01da01bc4f91b6e00d438c80370c8e015c0434015807e0bdc27c85230aca005402f8289078a01fa00ac015007e15cc2ea8221001e07242828cf50e32019470a402b83f20bdc271802b118a021c02c80a4810f138c27c8db70962172c37e87190942127c08d86470d8608442c98ca480ef005401f82f709f201dc56b86211bce2a24165844c80ef13e42b7806d0a0a33d438c8ddd0af636e2034c03f05ee115c27c85ad00661c646ee8db90aca033c0348ad7158601b66eb80e31d7901a601f82f703c616b427c845700661c646dc8565019e017c06d803f05ee078c2d684f908ae005401987191b72159470a80cf0baa017c110800f0392019616587c5150206f403181ab05aa336a02fc44d001e2c1a019c1f90c8e06a41084015819e00fc17b84e309f200cc00a805f0d761b946ab864b1bba019436a8ad70aca06fc6eb8ac280bf00fc019801505ee138c1ce805f0962159c034405f807e00cc00a839d009e015401f822105ee13e402f87191bba0194034c92d15ae15940708ac280bf127c0fc84f90b5a36a411f80ef014601dc04a86170c321a0434d83a306da0d541b783131a420bb468d403383f213e40508f9703c619e424f86e505ce0b8c6818ca4802b00fc17b8015001e1134044897c802b088401f82f709c613e4034801509322ec471284b10dd2145c2b2868300662a0200ac01500bd01a60df8317006a363c034806c80bf113472485b91b6e1c64323861f1512156428a88d5024e37a4091403f807e0126110804f00aa341a01fc4f9009200fc02f80cb0c42379c54382cf14cd017e067803f009213e445988b705a625dc06180891b6e15945b8403f85a2017c01f8087080d017e2ac8049026213e402f8097162a028433c8499026e0b8a02fc05f0112025e02484f9010e36dc2b282d116e1021e38e867f0e2a19ac38c86c30c8e012416882cb116e00c458a405f8092017c4bb40498262138c27c8111048a01c4024847f1eb6025c19d81df0bee376c6f284a302361b5c33382a0809301242a5895680e3138c27c85ad172a2f1c203856705361c6438b859b0c8e1b0c32f85190a3a082c4e38ca504ee029c0d48071010e3c82088c0491226153408882930bed044608884f90092244c2a68f5b09323c743818d57013a23fc7388962822313e402489130a9a11fc1ce804f11fe163474f80eb83260262024c5bb0262012416985b902820814065823b05aa013c02a81970ae638ac1b88e010e16191c4e3808502fa366407582870b1e0442024c5590266012401f8b95178e126409bc293013904ce165851316022bd464889a11615012628984f901122bd42af8ec908fe1c0c1ce8d57009239d2098c1f903fa)))) (q (q (ReplayFast.packedGroup 6 0xbec173833b00a100ee27c800f09be001c2cd854b121900d60078007007624242a68035033a10244a08059126900d600780070076242478e870f0cfe1c2c36184df006a1aec173839d01d500d601d80cc800f00ec0038035033a250201ac03b000e003c01a8017126900d601a87031aae00ec2b2812a806b003c01d8eb71265001e00782cb17fa047c01a800300da001c00d89610a9601662b28ad8800f003c1658bfd0006047c01a84df00da01642e185b900ee01e427c800f09be1c2c38186c31aae38cc2038923000e32b447d8cd1017e02a435d406d8122016602c817108862ff202cc001001d012e00b800e808b003c2a581b68077011400780030a2600de08f804e806b003c00b811e801f00ec158806d02b200ec00785b7006a016407a804b006e3cd405e88d5024a000a036c03b0562003c01a8573033a01b40ab82a5019201fa036c03b001e016408981a905fe061a025c03b0562067416f403b82f6003c0a6804b001f000c0c9806d027e0d5c07a84e300b200ec01a81a303f23654007817880db00ec02c80f5034601b41d281790162037a01dc081030e067401d408181ea01640c981a906da000c6e98a99015a1c6201ac00301ea01640d085671b721c646d4803502f216940d14035800603d402c81a10ace138c25884990ab601640d0856701ea06fc01a81a280d701ac110804f00aa344a038c081009d01ae047819d05aa000c05982cb00d62ff402a80b70282033c79481f7015601c46de854b131901ae0ce808f00060b540c084070e2a1acc38c86c301660b2c11b804f022201545d380b7093206bc0a080cf032e01ac03e8f29030a134c10481a706520e641e381470356019c7a780ca8167023c16a8003032e02cc0e381c9030204440618406816713e405980c10f461e7c4fd80c30a9a36e40a58565073a037c50640c1880e18843cc879d018502ce4c3852f00c902ae3d1879f00ca283c0618dd31bb205aa047c19d05aa023c165808117f9023e0bb8a171332023c50240a5814a02ac00b81a28157067448340a5833a0294483843711f502963e288fc811f153418d402b89ba00aa045c5eb0b9d02062f585a880fb0b2c055407b8bd6073a03bc2cb00f901ce27c8dd90e321b0c6d482190972085c049836101e5000e03b8073156e02940408089011e01dc00180e514f22d5473c89d10a9a159410f4073833a01dc03d8b64801710c41d28073001501ee052807b00930b2c024407b80ee29e40018567011601dc2a6822b0166030438b86550cbe01ea060c0771cf236da059c5ab076e10dc6e6812f0e2e1c0c09d40a580ee2be403b819d16ca02940408003032e10240008423165613ac12740a5833a022c03b800316ca03fc5aa408b811601dc00d408f80ee06745b2408b934202064ad807780ee067404080d9011e2684001854b0b7e1c0c6ab80c10116029405940c1800616fc3818089001e376c22683e114a902ce0018b690306007a052c0b30005022e00181970a9610c41d2844f01be103c010808b010a0294059cc910aca0302052c00313ba1844521408f81b201dc0cb800309da268404783a513ca324406f89dc811f0d4400140819342000c0408197011e2b746488eb715821c0c0348d571bb22b52047c0030102065c0478a5d1d6e32442b387031486355c034812c811f000c06c8567161a304a040c0030a962e0456389e50006159c10f8501149501de0ce80031306005c75b89670e0615946ab8116800706740b48077000610240408089001e3d2c37c80a502be056c18783b10ac6376476c871509320d2446a818a8103000c040815d033a05a403b81730ace023c0c5822b032e01a40ad84591bb21c5c17780a4811f06740b48173000601dc2ac819701be01a41d483ab02b602cc04e849907aa05ba001c08f0206057406d815f000604d40ba83410dc20382081c003028601da06dc0770282000e0478175000610dc0ae8081934201da001c04b02ea1594001817302ba036c03b82d502de057c0cb8ecf0e2a1acc040815107320292040c16f0a0205d41d280e10442125c04040db82ea159403b81970322024c0b78c130a021c646d48e7d01c1020610085650bae1c5433582b30a52177c38e867f0e2e1a94173811505ca06540ec86630101000e001808f833a05a2001c1750ad6023c06d815d086e01dc0b781030a02175c38c8da90282065c13480e1044239f4001809302fe04840c641038596035c0c540db8f8a023e0478151033a05d403b816901b615ac4d0815d1b0e029206dc43713420572047c19d02be05a403b81750ad633dc0ae84370bb61c543358e2701c101660ce8058808b011407a406389da00e4343851d09ca190a01dc059027e06a40d1819300c615946ba4017802e036c047401780763af4751801709320e740f9870b0d8a1b0c03a810312b625d42e2894c811f00ec49489590ace152c56c897a8077003c06d89591d6e1c0c6ab808f03aa00ec226408f811e036e6ec87150bea07ca047c00f120100ee06d8dd91b7225ea008c197036206cc01d84f3011e004409e817c81a70674041c10b009d0116022819d11e101ee1398f050231011606988e109d601142e1807b0e0623ac6ab85630105011608680451c6e23ac007814481a70114751815480f706b4022c8e5008a059c473404581a6238421581dd11b6) (q (ReplayFast.packedGroup 5 0x4c401685d5032e00cc00f81010046152c00180df047213e426f839100ba04d4730859a80670094098802d004632440ea8a2a805f04c4016802f00ca074c303402f826200bc016822f17f6008a017c02d09da04c420c8a08805b048c0128139028e00bc098802d003e10dc2b281c11d9e1c6438a871d0c8e1b0c335867f0062000a017c02d003e159401981370476001c01282d50272051c09184370bbe06fc5328eee805b051c0168133006604dc0038101011204c414082670526158c2048239024e3b5c1fa802e805b00cc09b8235000600d40a3802d0262080433c82e3000e00446a5402d828e08d42ac857f0baa02241658129007a031c01680410362005409140338066007c003819700d2049c0018147038601ca01ac4f9000500ce0038025027200d40a08033045e04c201ac007004a04e421b86cb0e3236a40cb8123028e140473e80d7012604cc0c88011000500ce09a8141057204c2016c1490412016a015c5f101a900964d0800680430aa4153809e802315640ce80110016012416e80cd009e0a94015801d102226dc40a80210a2e0092015c01d0a960a942ac802189be16ac56c8e010a3e1594385870f1b521b0c33f8bb1093202744dc82e70c2200cc2468e12803b001457e400b800e0674008804f00aa00840cb801d05aa3a14165807700fa04240838209040e05040cb818d00163baa00ec007033a004400e802101de06640cd80cd033e1594012c0c3182500860278055003a10242b88197018a113c07782dd019a005446a80fb095e027a008c00f0022007603d804e8023004400cc4f9002f07f408e4011801e001c00889a10209004600b8065001e001c15281110402067411a816500320044243810d0056038c00e81bf005a19346d4804300c219ac2088692803b15cc14680f7004100460ce800f0222059400886cd0d9e19ac38b8e2d0a4636e200cc4f9004a048c1ab8efa8023001c0cb800f009e15cc0888201033a015411a816509f213cc00e83e10cf205b437282e705c6004401a808d06ba05f40748052802313cc1528573046a006407e80e7051a0d9c0088056806b046c0b1816100ce02ec24c80e30842158c1be80f10909005e0ce82b104d20b72007c19d001e020c0ce800f009e01bc28e8039004e001412b400f89f2141c26f8007032e003c2a584f90a0e137c20c859b0aca11fc0eb898e801f10644c64007800600dc0038045001e005c01d84df1c021c2c38186c31aae037401a857911f500d601d800f09be380438586c301ba029401a403b800e012c028803b0aca243a028c00f09be153478e8ad90e161c3c2b286c30cfe1d0c39f88fb0d76) (ReplayFast.packedGroup 4 0x1c5c38a8ecb0692019404480ee803700940828589074a007a00bc19b0332030c077400f8002003c04d819d0312065c00b80a100d2028c04b862107fe029c0448094802f009400d8001033a062427c81bd010e38cc0618096801f00040068095033a062427c8017012d0006012819d0002074400e84df001e376c011808903b6292420c844c80473804387867f0e161b0c27c84df0b360cbc2b28439147e1ae435d82e70c660b8c08d8046801f38043818d57080e065c5078c13001e159403484c4803b152c00d400f89be36f46ed8ac48003065c00785b9028201ac0278055000200b41ce80df044203fc6898cbb19920b540548475013203b46544001801e01ac0008197013213ec0ff4001832e00040a085b9001a034c05a808b02fa153412d400f801e01c400784fb009e034c00e802900c619340138d09009900760ce801c801f003c016839d09f2137c20c819701be00bc00f800106b600ac042803304221844011864280670cdc4dc402f9d5a2cd44dc400f801e0042016c4f909be1aec23f86e50047145c6e2401180d60332006c0110019007e00f810f009d007e00180230066001c016854b003e009401a401f805a152c0178437003e36f4224808903b62aa201ac02f005a36f456c8aa50aca022400f4033815e00b2017c007005e))) (q (q (ReplayFast.packedGroup 3 0x13c0078005004a065c00980df00361c7433f87190d86191c38a866b006200743108017001a072c061401d838a030a00dc4f9080e0082009c04f004a003c00284f900020e740098ca50dca355c203801b003a00860dc8e3303690076007800509f20e7465286e51f2e0074008401f831e38cc0cf401d873a003c00284f9194a1b946ab84450002005460981cd004214e200dc39d09f232943728d57080e3e5c1ec8dd90022005400d808900bd006e03a81ba8027013c222839d032e0094007800509f201540008105076a006c07c8571074a01a400f80e3002600fc2ab80b9003a054c0058d12803b154c2b185ad1b6e) (ReplayFast.packedGroup 2 0x6c13485730032005c2dc8141001a0b5411d86ed002208846618cb5099a005468880a91f2200240a78ca701a20f0a00bc00f009e001427c8001004a065c00980df002e007a00dc001032e004c06f801b034a007200dc04f0026065c04c83fd0002003c002802501be006c38b86a50766159472b801d8002)) (q (ReplayFast.packedGroup 1 0x3407782ff02a6002c02a8c7e801b013c000800f000a0024008800d02a618840324011809e015416a8c7e8013013c0cb801301be009400780050002) (ReplayFast.packedGroup 0 0x180070002002402781970026037c07c800f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22110 : (runProg 6 (evenMask 217) (s22110,get4 s22110 0) p22110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h24 h30 h31 h32 h46 h64 h78 h86 h87 h96 h103 h106 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s22110 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4354 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1038 53),(R (R Z5204 u87 87) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2265 u48 48) u60 60),(R (R Z6453 u24 24) u30 30),(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,Z3352⟩,⟨⟨(R u65 Z212 65),(R Z4587 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1376,Z5388,Z1376,Z1376⟩,⟨Z2613,(R Z6976 u24 24),Z2613,Z2613⟩,Z3620⟩,⟨⟨Z538,(R (R Z4932 u15 15) u87 87),Z538,Z538⟩,⟨Z1741,Z5553,Z1741,Z1741⟩,⟨(R u53 Z2821 53),(R (R Z7645 u24 24) u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3868⟩,⟨⟨(R u78 Z702 78),(R (R Z5052 u15 15) u120 120),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1965,(R Z5834 u120 120),Z1965,Z1965⟩,(R u124 Z3084 124),(R Z4165 u86 86)⟩⟩,⟨⟨⟨Z35,Z4392,Z35,Z35⟩,⟨(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R (R Z5231 u87 87) u120 120),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120)⟩,⟨Z2346,(R Z6538 u30 30),Z2346,Z2346⟩,Z3420⟩,⟨⟨(R u4 Z339 4),(R Z4636 u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1418 u60 60),(R Z5444 u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2679,(R Z7148 u46 46),Z2679,Z2679⟩,Z3712⟩,⟨⟨(R u68 Z574 68),(R (R Z4956 u15 15) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u103 Z1803 103),(R Z5583 u120 120),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u57 Z2921 57),(R (R Z7669 u24 24) u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3942⟩,⟨⟨(R u65 Z845 65),(R Z5087 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2046,(R Z6028 u64 64),Z2046,Z2046⟩,(R u124 Z3100 124),(R Z4194 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4475 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1279 121),(R Z5280 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2495 112),Z6654,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3501⟩,⟨⟨(R u1 Z392 1),Z4701,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1495,(R Z5477 u120 120),Z1495,Z1495⟩,⟨(R u53 Z2732 53),(R (R Z7424 u24 24) u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3776⟩,⟨⟨(R u78 Z628 78),(R Z4978 u15 15),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u68 Z1851 68),Z5686,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2943 121),(R (R (R Z7795 u31 31) u64 64) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4086 u15 15)⟩,⟨⟨Z928,(R (R Z5128 u86 86) u106 106),Z928,Z928⟩,⟨(R u121 Z2128 121),Z6210,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z4247 u87 87)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4553 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1336,(R Z5317 u106 106),Z1336,Z1336⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6767 u24 24),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3581⟩,⟨⟨(R Z462 u14 14),(R (R Z4909 u15 15) u86 86),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5522 u106 106),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u53 Z2756 53),(R Z7510 u24 24),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3809⟩,⟨⟨(R u78 Z686 78),(R Z5021 u15 15),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u117 Z1907 117),(R Z5782 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2999,(R Z4119 u15 15)⟩,⟨⟨(R u4 Z990 4),(R Z5164 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2200,(R Z6334 u46 46),Z2200,Z2200⟩,(R Z3258 u111 111),(R Z4298 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4366,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1069 117),(R Z5210 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u124 (R u112 Z2274 112) 124),(R (R Z6457 u24 24) u31 31),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,Z3372⟩,⟨⟨(R Z249 u14 14),Z4591,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1389,Z5410,Z1389,Z1389⟩,⟨Z2639,Z7071,Z2639,Z2639⟩,Z3647⟩,⟨⟨Z544,(R Z4938 u15 15),Z544,Z544⟩,⟨(R Z1762 u106 106),Z5558,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2865,(R (R (R Z7649 u24 24) u30 30) u111 111),Z2865,Z2865⟩,Z3876⟩,⟨⟨Z743,(R (R Z5058 u86 86) u87 87),Z743,Z743⟩,⟨Z1973,(R Z5864 u120 120),Z1973,Z1973⟩,(R u124 Z3088 124),(R Z4169 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4406 u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1235,(R Z5249 u87 87),Z1235,Z1235⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z6562 u30 30),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3427⟩,⟨⟨(R u4 Z352 4),Z4644,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u124 Z1430 124),Z5449,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u124 Z2700 124),(R (R Z7234 u24 24) u46 46),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3726⟩,⟨⟨(R u68 Z586 68),(R Z4961 u15 15),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1818,(R Z5666 u106 106),Z1818,Z1818⟩,⟨(R u57 Z2928 57),(R (R Z7677 u24 24) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4058 u15 15)⟩,⟨⟨Z875,(R Z5094 u86 86),Z875,Z875⟩,⟨(R u112 (R u103 Z2061 103) 112),Z6110,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,(R u124 Z3104 124),(R (R Z4214 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4481,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1309 u30 30),(R Z5287 u87 87),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u112 Z2499 112),(R Z6670 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3534⟩,⟨⟨(R u65 Z421 65),(R Z4714 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1499,Z5486,Z1499,Z1499⟩,⟨(R u117 Z2738 117),(R (R Z7430 u24 24) u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3783⟩,⟨⟨(R u78 Z633 78),(R Z4996 u15 15),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u68 Z1859 68),(R Z5703 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2951 57),(R (R (R Z7850 u46 46) u64 64) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4090 u15 15)⟩,⟨⟨Z952,(R Z5136 u86 86),Z952,Z952⟩,⟨Z2151,(R Z6254 u30 30),Z2151,Z2151⟩,Z3199,Z4254⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4557 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1341,Z5335,Z1341,Z1341⟩,⟨Z2581,(R (R Z6819 u24 24) u30 30),Z2581,Z2581⟩,Z3589⟩,⟨⟨(R u78 Z478 78),(R (R Z4915 u15 15) u86 86),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),Z5527,(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64)⟩,⟨(R u53 Z2760 53),(R (R Z7568 u24 24) u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3828⟩,⟨⟨(R u78 Z690 78),(R Z5027 u15 15),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u117 Z1914 117),(R Z5792 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z3014 57),(R Z4130 u86 86)⟩,⟨⟨(R u68 Z1006 68),(R Z5171 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2212,(R Z6354 u24 24),Z2212,Z2212⟩,(R u112 Z3293 112),Z4311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4381 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5217 u87 87),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2310,(R Z6473 u24 24),Z2310,Z2310⟩,Z3380⟩,⟨⟨(R Z277 u86 86),Z4602,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1393,Z5419,Z1393,Z1393⟩,⟨Z2660,(R (R Z7108 u24 24) u30 30),Z2660,Z2660⟩,Z3675⟩,⟨⟨(R u4 Z554 4),(R Z4944 u15 15),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1787 u39 39),Z5564,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2883 u24 24) u64 64),(R (R Z7654 u24 24) u31 31),(R (R Z2883 u24 24) u64 64),(R (R Z2883 u24 24) u64 64)⟩,Z3880⟩,⟨⟨(R Z755 u111 111),(R (R Z5065 u86 86) u87 87),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u103 Z2010 103),Z5970,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u124 Z3092 124),(R Z4182 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4415,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u57 Z1250 57),(R Z5257 u87 87),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6606,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3446⟩,⟨⟨(R u68 Z367 68),(R Z4678 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1447,(R Z5464 u106 106),Z1447,Z1447⟩,⟨(R Z2715 u120 120),(R (R Z7289 u46 46) u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3733⟩,⟨⟨(R u68 Z592 68),(R Z4967 u15 15),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1828 4),Z5672,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 Z2932 121),(R (R (R Z7684 u24 24) u46 46) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4073 u15 15)⟩,⟨⟨Z899,(R Z5100 u86 86),Z899,Z899⟩,⟨Z2083,Z6146,Z2083,Z2083⟩,(R u57 (R u53 Z3123 53) 57),(R Z4224 u87 87)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4493,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1316,(R Z5301 u87 87),Z1316,Z1316⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z6686 u64 64),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,Z3540⟩,⟨⟨(R u65 Z428 65),Z4729,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u78 Z1545 78),Z5497,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u117 Z2744 117),(R (R Z7449 u30 30) u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3789⟩,⟨⟨Z639,(R Z5001 u15 15),Z639,Z639⟩,⟨(R u68 Z1864 68),(R Z5755 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2955 57),(R Z4101 u15 15)⟩,⟨⟨Z967,(R (R (R Z5153 u86 86) u106 106) u120 120),Z967,Z967⟩,⟨(R Z2159 u46 46),Z6298,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3207,Z4277⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4569 u106 106),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1363 u31 31),Z5361,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2600,(R Z6824 u24 24),Z2600,Z2600⟩,Z3595⟩,⟨⟨(R Z515 u15 15),(R (R Z4920 u15 15) u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u65 Z1694 65),(R Z5542 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2784 117),(R (R Z7634 u24 24) u31 31),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3833⟩,⟨⟨(R u78 Z694 78),(R Z5034 u15 15),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1928,Z5805,Z1928,Z1928⟩,(R u124 (R u121 Z3028 121) 124),(R (R Z4149 u86 86) u106 106)⟩,⟨⟨(R u68 Z1013 68),(R Z5185 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2236 u111 111),Z6394,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3318,(R Z4329 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4385,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1151 u24 24) u31 31),(R (R Z5225 u87 87) u106 106),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2321,(R (R Z6489 u24 24) u64 64),Z2321,Z2321⟩,Z3390⟩,⟨⟨(R u103 Z322 103),Z4619,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨(R u32 Z1399 32),Z5426,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2666,(R (R Z7114 u24 24) u46 46),Z2666,Z2666⟩,Z3691⟩,⟨⟨(R u4 Z561 4),(R Z4950 u15 15),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u103 Z1792 103),(R Z5577 u120 120),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u57 Z2916 57),(R Z7662 u24 24),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3884⟩,⟨⟨(R u112 Z793 112),(R (R Z5072 u86 86) u87 87),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z5994 u31 31),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R u124 Z3096 124),(R Z4189 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4419,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5273 u87 87) u106 106) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2423 u15 15) u39 39) u48 48),Z6634,(R (R (R Z2423 u15 15) u39 39) u48 48),(R (R (R Z2423 u15 15) u39 39) u48 48)⟩,Z3472⟩,⟨⟨(R u68 Z379 68),Z4690,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1472 u30 30),(R Z5471 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u53 Z2725 53),(R Z7337 u24 24),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3750⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4973 u15 15),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u4 Z1836 4),Z5678,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2937 121),(R (R Z7759 u30 30) u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4082 u15 15) u106 106)⟩,⟨⟨Z914,(R Z5106 u86 86),Z914,Z914⟩,⟨(R u121 Z2121 121),Z6174,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z4238 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4507,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1328,(R Z5306 u87 87),Z1328,Z1328⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6733,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3569⟩,⟨⟨Z440,(R (R (R Z4904 u15 15) u86 86) u87 87),Z440,Z440⟩,⟨Z1595,Z5502,Z1595,Z1595⟩,⟨(R u117 Z2751 117),(R (R Z7502 u24 24) u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3800⟩,⟨⟨(R u78 Z682 78),(R (R Z5016 u15 15) u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u53 Z1891 53),(R (R Z5764 u106 106) u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u124 (R u121 Z2976 121) 124),(R (R Z4106 u15 15) u120 120)⟩,⟨⟨(R u4 Z978 4),(R Z5159 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2189,Z6318,Z2189,Z2189⟩,(R (R Z3233 u31 31) u64 64),Z4289⟩⟩,⟨⟨⟨(R u1 Z192 1),(R Z4582 u106 106),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1370,(R (R Z5378 u106 106) u120 120),Z1370,Z1370⟩,⟨Z2608,(R Z6862 u64 64),Z2608,Z2608⟩,Z3615⟩,⟨⟨Z526,(R (R (R Z4927 u15 15) u87 87) u106 106),Z526,Z526⟩,⟨Z1723,(R (R Z5547 u106 106) u120 120),Z1723,Z1723⟩,⟨(R u53 Z2808 53),(R Z7641 u24 24),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3841⟩,⟨⟨(R u78 Z698 78),(R Z5046 u15 15),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1948 u46 46),(R Z5812 u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z3038 121),(R Z4156 u86 86)⟩,⟨⟨(R u53 Z1027 53),(R Z5192 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2240 u111 111),Z6430,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3337,Z4345⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4361,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1041 53),(R Z5206 u87 87),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2266 u60 60),(R (R Z6454 u24 24) u30 30),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3353⟩,⟨⟨Z225,(R Z4588 u106 106),Z225,Z225⟩,⟨Z1377,Z5395,Z1377,Z1377⟩,⟨Z2623,(R (R Z6981 u24 24) u64 64),Z2623,Z2623⟩,Z3641⟩,⟨⟨Z540,(R (R (R Z4933 u15 15) u87 87) u120 120),Z540,Z540⟩,⟨Z1744,Z5554,Z1744,Z1744⟩,⟨(R u117 Z2843 117),(R (R Z7646 u24 24) u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3873⟩,⟨⟨(R u78 Z704 78),(R (R Z5053 u15 15) u120 120),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1968,Z5837,Z1968,Z1968⟩,(R u124 Z3085 124),(R Z4166 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4397,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R (R Z1231 u86 86) u87 87) u120 120),(R Z5233 u87 87),(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R (R Z1231 u86 86) u87 87) u120 120)⟩,⟨(R Z2347 u111 111),(R Z6546 u30 30),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3422⟩,⟨⟨(R u4 Z341 4),Z4641,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1423,Z5445,Z1423,Z1423⟩,⟨(R Z2690 u60 60),(R (R Z7171 u64 64) u111 111),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3713⟩,⟨⟨(R u68 Z577 68),(R Z4957 u15 15),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1805,Z5586,Z1805,Z1805⟩,⟨(R u57 Z2922 57),(R (R Z7672 u24 24) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3954⟩,⟨⟨Z859,(R Z5088 u86 86),Z859,Z859⟩,⟨(R (R Z2052 u39 39) u48 48),Z6050,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,(R u124 Z3101 124),(R Z4195 u87 87)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4478,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1280 121),(R (R Z5281 u87 87) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2496 112),(R Z6658 u46 46),(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3527⟩,⟨⟨(R u1 Z398 1),Z4702,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1496,Z5479,Z1496,Z1496⟩,⟨(R u53 Z2735 53),(R (R Z7425 u24 24) u31 31),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3778⟩,⟨⟨(R u78 Z629 78),(R (R Z4992 u15 15) u106 106),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u68 Z1853 68),(R Z5698 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2944 121),Z7806,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4087 u15 15)⟩,⟨⟨Z935,(R Z5129 u86 86),Z935,Z935⟩,⟨(R Z2131 u106 106),Z6214,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z4250 u87 87)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4554 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1337,Z5322,Z1337,Z1337⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6781 u24 24),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3583⟩,⟨⟨Z464,(R (R (R Z4911 u15 15) u86 86) u106 106),Z464,Z464⟩,⟨(R (R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32) u64 64),Z5523,(R (R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32) u64 64)⟩,⟨(R u53 Z2757 53),(R (R Z7511 u24 24) u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3823⟩,⟨⟨(R u78 Z687 78),(R Z5023 u15 15),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5784 u106 106) u120 120),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u57 Z3010 57),(R (R Z4122 u86 86) u87 87)⟩,⟨⟨(R u68 Z999 68),(R Z5166 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2202,Z6342,Z2202,Z2202⟩,(R Z3260 u111 111),Z4305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4367,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z5212 u87 87) u106 106),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u124 Z2278 124),(R (R Z6458 u24 24) u31 31),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3373⟩,⟨⟨(R Z250 u14 14),Z4598,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1390,(R Z5413 u120 120),Z1390,Z1390⟩,⟨Z2647,Z7076,Z2647,Z2647⟩,Z3671⟩,⟨⟨Z545,(R Z4940 u15 15),Z545,Z545⟩,⟨(R Z1763 u106 106),Z5560,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2880 u64 64),(R (R Z7650 u24 24) u30 30),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3877⟩,⟨⟨Z748,(R (R Z5059 u86 86) u87 87),Z748,Z748⟩,⟨Z1974,(R Z5865 u120 120),Z1974,Z1974⟩,(R u124 Z3089 124),(R (R Z4173 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4408 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u57 Z1239 57),(R Z5250 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u78 Z2383 78),(R Z6578 u31 31),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3430⟩,⟨⟨(R u68 Z361 68),Z4645,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u124 Z1435 124),(R Z5450 u120 120),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u124 Z2701 124),(R (R Z7237 u24 24) u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3727⟩,⟨⟨(R u68 Z587 68),(R (R Z4962 u15 15) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1822 4),(R (R Z5668 u106 106) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2929 57),(R (R Z7678 u24 24) u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4062 u15 15)⟩,⟨⟨Z882,(R Z5096 u86 86),Z882,Z882⟩,⟨(R u112 (R u103 Z2065 103) 112),Z6118,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4218 u87 87)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4483,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1310 u30 30),(R (R Z5288 u87 87) u120 120),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u112 Z2500 112),(R Z6672 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3536⟩,⟨⟨(R u65 Z422 65),(R Z4718 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u78 Z1532 78),Z5487,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u117 Z2740 117),(R (R Z7431 u24 24) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3784⟩,⟨⟨(R u78 Z634 78),(R Z4997 u15 15),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u68 Z1860 68),(R Z5704 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2952 57),(R Z4091 u15 15)⟩,⟨⟨Z958,(R Z5137 u86 86),Z958,Z958⟩,⟨Z2152,Z6270,Z2152,Z2152⟩,Z3200,Z4258⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4559 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1344,(R Z5353 u106 106),Z1344,Z1344⟩,⟨Z2582,(R (R Z6820 u24 24) u31 31),Z2582,Z2582⟩,Z3591⟩,⟨⟨(R Z490 u106 106),(R (R Z4916 u15 15) u86 86),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u1 Z1663 1),(R Z5528 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2761 53),(R Z7576 u24 24),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3829⟩,⟨⟨(R u78 Z691 78),(R Z5028 u15 15),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u117 Z1917 117),Z5794,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z3015 57),(R Z4131 u86 86)⟩,⟨⟨(R u68 Z1008 68),(R (R Z5179 u86 86) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2213,Z6358,Z2213,Z2213⟩,(R u124 (R u112 Z3296 112) 124),Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4382 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1101 u30 30),(R (R Z5218 u87 87) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2316 u46 46),(R (R Z6477 u24 24) u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3382⟩,⟨⟨Z281,(R Z4606 u120 120),Z281,Z281⟩,⟨Z1394,(R Z5421 u106 106),Z1394,Z1394⟩,⟨Z2661,(R (R Z7109 u24 24) u31 31),Z2661,Z2661⟩,Z3677⟩,⟨⟨(R u4 Z555 4),(R Z4946 u15 15),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1788 u39 39),Z5565,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2884 u24 24) u64 64),(R (R (R Z7656 u24 24) u31 31) u46 46),(R (R Z2884 u24 24) u64 64),(R (R Z2884 u24 24) u64 64)⟩,Z3881⟩,⟨⟨Z758,(R (R Z5067 u86 86) u87 87),Z758,Z758⟩,⟨(R (R u103 Z2024 103) u111 111),Z5978,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R u124 Z3093 124),(R Z4183 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4416,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 Z1251 57),(R (R Z5268 u87 87) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z6614 u46 46),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,Z3469⟩,⟨⟨(R u68 Z371 68),Z4685,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5465 u106 106),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u53 Z2721 53),(R (R Z7333 u24 24) u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3735⟩,⟨⟨Z595,(R (R Z4969 u15 15) u106 106),Z595,Z595⟩,⟨(R u4 Z1831 4),Z5674,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2933 121),(R (R (R Z7686 u24 24) u64 64) u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4074 u15 15)⟩,⟨⟨Z905,(R Z5101 u86 86),Z905,Z905⟩,⟨(R u57 Z2086 57),Z6150,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 (R u117 Z3136 117) 121),(R Z4230 u87 87)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4497 u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1317,(R Z5302 u87 87),Z1317,Z1317⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z6694 u46 46),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,Z3543⟩,⟨⟨(R u65 Z430 65),Z4730,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5498,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u117 Z2745 117),(R (R Z7485 u46 46) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3794⟩,⟨⟨Z641,(R (R Z5012 u15 15) u106 106),Z641,Z641⟩,⟨Z1871,(R Z5756 u106 106),Z1871,Z1871⟩,(R u57 Z2956 57),(R Z4102 u15 15)⟩,⟨⟨(R Z969 u87 87),(R (R Z5155 u86 86) u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2160,(R Z6301 u24 24),Z2160,Z2160⟩,Z3209,Z4278⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4573 u106 106) u120 120),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1364 u31 31),Z5362,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2601,(R (R Z6825 u24 24) u46 46),Z2601,Z2601⟩,Z3596⟩,⟨⟨Z517,(R (R Z4922 u15 15) u87 87),Z517,Z517⟩,⟨Z1712,(R Z5543 u106 106),Z1712,Z1712⟩,⟨(R u117 Z2785 117),(R Z7635 u24 24),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3835⟩,⟨⟨(R u78 Z695 78),(R Z5035 u15 15),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1931,Z5806,Z1931,Z1931⟩,(R u124 (R u121 Z3029 121) 124),(R (R Z4150 u86 86) u106 106)⟩,⟨⟨(R u68 Z1015 68),(R Z5186 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2237 u111 111),(R Z6402 u24 24),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3323,(R Z4330 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4386,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5226 u87 87),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R Z2342 u111 111),(R (R Z6491 u24 24) u64 64),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3412⟩,⟨⟨(R Z328 u87 87),Z4625,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u32 Z1400 32),(R Z5427 u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2667,(R (R Z7117 u24 24) u64 64),Z2667,Z2667⟩,Z3696⟩,⟨⟨(R u4 Z563 4),(R Z4951 u15 15),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u103 Z1796 103),Z5579,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u57 Z2917 57),(R (R Z7663 u24 24) u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3885⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z5073 u86 86),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6010,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u124 Z3097 124),(R Z4190 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4420,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1274 121),(R (R Z5275 u87 87) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u112 Z2491 112),(R Z6638 u46 46),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3475⟩,⟨⟨Z384,Z4692,Z384,Z384⟩,⟨(R Z1473 u31 31),(R Z5472 u106 106),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u53 Z2726 53),(R (R Z7339 u24 24) u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3756⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4974 u15 15),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u4 Z1837 4),Z5679,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 Z2938 121),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4083 u15 15) u106 106)⟩,⟨⟨(R Z915 u86 86),(R Z5109 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u121 Z2123 121),Z6182,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3158,(R (R Z4239 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4509,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1329,(R (R Z5308 u87 87) u120 120),Z1329,Z1329⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6736 u24 24),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3572⟩,⟨⟨Z450,(R (R Z4905 u15 15) u86 86),Z450,Z450⟩,⟨Z1598,(R Z5504 u120 120),Z1598,Z1598⟩,⟨Z2753,(R (R Z7503 u24 24) u31 31),Z2753,Z2753⟩,Z3801⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5017 u15 15) u106 106) u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5766 u106 106),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u121 Z2977 121),(R (R Z4108 u15 15) u120 120)⟩,⟨⟨(R u4 Z980 4),(R Z5160 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2194,Z6322,Z2194,Z2194⟩,(R (R Z3234 u31 31) u64 64),Z4290⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z4583 u106 106),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1372,(R Z5380 u106 106),Z1372,Z1372⟩,⟨Z2609,(R (R Z6882 u64 64) u111 111),Z2609,Z2609⟩,Z3616⟩,⟨⟨Z529,(R (R Z4928 u15 15) u87 87),Z529,Z529⟩,⟨Z1724,(R Z5549 u106 106),Z1724,Z1724⟩,⟨(R u53 Z2810 53),(R (R Z7642 u24 24) u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3854⟩,⟨⟨(R u78 Z699 78),(R (R Z5047 u15 15) u120 120),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1949 u46 46),(R Z5813 u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z3039 121),(R Z4157 u86 86)⟩,⟨⟨(R u53 Z1030 53),(R Z5193 u87 87),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z2241 u111 111),Z6442,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3339,Z4346⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4362,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1043 53),(R Z5207 u87 87),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R Z2267 u48 48) u60 60),(R (R Z6455 u24 24) u30 30),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3355⟩,⟨⟨Z228,Z4589,Z228,Z228⟩,⟨Z1387,Z5396,Z1387,Z1387⟩,⟨Z2634,(R (R Z7033 u46 46) u64 64),Z2634,Z2634⟩,Z3642⟩,⟨⟨Z541,(R (R Z4935 u15 15) u87 87),Z541,Z541⟩,⟨(R Z1760 u106 106),(R Z5555 u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7647 u24 24) u30 30),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3874⟩,⟨⟨Z736,(R Z5056 u15 15),Z736,Z736⟩,⟨Z1971,(R Z5859 u120 120),Z1971,Z1971⟩,(R u124 Z3086 124),(R Z4167 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4398,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R Z5234 u87 87),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120)⟩,⟨(R u112 Z2376 112),(R Z6550 u30 30),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3424⟩,⟨⟨(R u4 Z345 4),Z4642,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u124 Z1424 124),Z5446,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2692 u60 60),(R (R Z7228 u24 24) u30 30),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3719⟩,⟨⟨(R u68 Z580 68),(R Z4958 u15 15),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u103 Z1808 103),(R Z5663 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u57 Z2926 57),(R Z7673 u24 24),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4050 u15 15) u86 86)⟩,⟨⟨Z864,(R (R Z5092 u86 86) u106 106),Z864,Z864⟩,⟨(R u112 (R u103 Z2058 103) 112),(R Z6054 u24 24),(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,(R u124 Z3102 124),(R Z4198 u87 87)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4479,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1288,(R Z5283 u87 87),Z1288,Z1288⟩,⟨(R u112 Z2497 112),(R Z6662 u111 111),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3530⟩,⟨⟨(R u65 Z415 65),Z4703,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1497,Z5483,Z1497,Z1497⟩,⟨(R u53 Z2736 53),(R Z7426 u24 24),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3780⟩,⟨⟨(R u78 Z631 78),(R Z4993 u15 15),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u68 Z1854 68),Z5700,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2945 121),(R (R Z7829 u46 46) u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4088 u15 15)⟩,⟨⟨Z941,(R Z5132 u86 86),Z941,Z941⟩,⟨Z2140,(R Z6218 u46 46),Z2140,Z2140⟩,(R (R Z3183 u30 30) u46 46),(R Z4251 u87 87)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4555 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1338,Z5326,Z1338,Z1338⟩,⟨Z2560,(R Z6794 u24 24),Z2560,Z2560⟩,Z3585⟩,⟨⟨(R u78 Z467 78),(R (R Z4912 u15 15) u86 86),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5524,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨(R u53 Z2758 53),(R Z7545 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3826⟩,⟨⟨(R u78 Z688 78),(R Z5024 u15 15),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z5785 u106 106) u120 120),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u57 Z3011 57),(R Z4126 u86 86)⟩,⟨⟨(R u68 Z1002 68),(R (R Z5168 u86 86) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2207,(R Z6346 u64 64),Z2207,Z2207⟩,(R Z3263 u111 111),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4374,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5213 u87 87),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z6462 u24 24),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,Z3375⟩,⟨⟨(R u78 Z263 78),Z4600,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1391,(R Z5414 u120 120),Z1391,Z1391⟩,⟨Z2648,Z7077,Z2648,Z2648⟩,Z3672⟩,⟨⟨(R u4 Z548 4),(R (R Z4942 u15 15) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1764 u106 106),Z5561,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2881 u24 24) u64 64),(R (R (R Z7651 u24 24) u30 30) u64 64),(R (R Z2881 u24 24) u64 64),(R (R Z2881 u24 24) u64 64)⟩,Z3878⟩,⟨⟨(R Z753 u111 111),(R (R (R Z5063 u86 86) u87 87) u106 106),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1975,Z5868,Z1975,Z1975⟩,(R u124 Z3090 124),(R (R Z4174 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4413,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u57 Z1242 57),(R Z5253 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u78 Z2384 78),(R Z6582 u31 31),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3441⟩,⟨⟨(R u68 Z365 68),Z4647,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u124 Z1436 124),Z5452,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 Z2706 124),(R (R Z7253 u30 30) u46 46),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3729⟩,⟨⟨(R u68 Z589 68),(R Z4964 u15 15),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1825 4),(R Z5670 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 Z2930 121),(R (R Z7681 u24 24) u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4063 u15 15)⟩,⟨⟨Z885,(R Z5097 u86 86),Z885,Z885⟩,⟨(R u112 Z2067 112),(R Z6130 u30 30),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4221 u87 87)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4489,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1311 u30 30),(R Z5290 u87 87),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u112 (R Z2501 u111 111) 112),(R Z6674 u46 46),(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,Z3538⟩,⟨⟨(R u65 Z424 65),(R Z4719 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1533,Z5494,Z1533,Z1533⟩,⟨(R u117 Z2741 117),(R (R Z7433 u24 24) u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3786⟩,⟨⟨(R u78 Z635 78),(R (R Z4998 u15 15) u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u68 Z1862 68),Z5707,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2953 57),(R Z4092 u15 15)⟩,⟨⟨(R Z964 u87 87),(R (R Z5149 u86 86) u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z2157 u46 46),Z6274,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3205,Z4266⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4565 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1349,Z5354,Z1349,Z1349⟩,⟨Z2583,(R Z6821 u24 24),Z2583,Z2583⟩,Z3593⟩,⟨⟨Z493,(R (R (R Z4917 u15 15) u86 86) u120 120),Z493,Z493⟩,⟨(R u65 Z1689 65),Z5530,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2762 53),(R (R Z7577 u24 24) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3830⟩,⟨⟨(R u78 Z692 78),(R Z5031 u15 15),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1924,Z5795,Z1924,Z1924⟩,(R u124 (R u121 Z3026 121) 124),(R Z4134 u86 86)⟩,⟨⟨(R u68 Z1010 68),(R Z5181 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2219,(R Z6362 u30 30),Z2219,Z2219⟩,(R u124 (R u112 Z3302 112) 124),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4383 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5220 u87 87),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z2318 u46 46),(R (R Z6478 u24 24) u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3384⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4615,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u32 Z1395 32),Z5422,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2663,(R Z7110 u24 24),Z2663,Z2663⟩,Z3679⟩,⟨⟨(R u4 Z557 4),(R Z4947 u15 15),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1789,Z5575,Z1789,Z1789⟩,⟨(R (R Z2885 u24 24) u64 64),(R (R (R Z7659 u24 24) u31 31) u64 64),(R (R Z2885 u24 24) u64 64),(R (R Z2885 u24 24) u64 64)⟩,Z3882⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z5068 u86 86) u87 87),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z5982 u24 24),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u124 Z3094 124),(R Z4185 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4417,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 Z1265 121),(R (R Z5269 u87 87) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u78 Z2394 78),Z6622,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3470⟩,⟨⟨(R u68 Z372 68),Z4686,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5467 u106 106),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u53 Z2722 53),(R (R Z7334 u24 24) u31 31),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3738⟩,⟨⟨Z599,(R Z4970 u15 15),Z599,Z599⟩,⟨(R u4 Z1833 4),Z5675,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 Z2934 121),(R (R Z7687 u24 24) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4075 u15 15)⟩,⟨⟨(R Z911 u86 86),(R Z5103 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u57 Z2089 57),(R Z6154 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 (R u117 Z3142 117) 121),(R Z4233 u87 87)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4498 u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1325,(R (R Z5303 u87 87) u120 120),Z1325,Z1325⟩,⟨(R u112 Z2506 112),(R (R Z6698 u46 46) u64 64),(R u112 Z2506 112),(R u112 Z2506 112)⟩,Z3566⟩,⟨⟨(R u65 Z431 65),Z4731,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1591,(R Z5499 u120 120),Z1591,Z1591⟩,⟨(R u117 Z2747 117),(R (R Z7487 u64 64) u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3795⟩,⟨⟨(R u78 Z679 78),(R (R Z5013 u15 15) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u53 Z1877 53),(R (R Z5757 u106 106) u120 120),(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u124 (R u121 Z2973 121) 124),(R Z4103 u15 15)⟩,⟨⟨Z970,(R (R Z5156 u86 86) u106 106),Z970,Z970⟩,⟨(R Z2161 u46 46),(R Z6302 u24 24),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3211,Z4281⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4574 u106 106) u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1366 u31 31),(R Z5374 u106 106),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2602,(R (R Z6828 u24 24) u64 64),Z2602,Z2602⟩,Z3613⟩,⟨⟨(R Z518 u15 15),(R (R Z4923 u15 15) u87 87),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1717,(R Z5545 u106 106),Z1717,Z1717⟩,⟨(R u117 Z2787 117),(R Z7637 u24 24),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3837⟩,⟨⟨(R u78 Z696 78),(R (R Z5043 u15 15) u120 120),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1937,Z5809,Z1937,Z1937⟩,(R u121 Z3036 121),(R Z4153 u86 86)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5188 u86 86) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2238 u111 111),Z6422,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3331,(R Z4331 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4388,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z5227 u87 87),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R Z2344 u111 111),(R (R Z6492 u24 24) u64 64),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3413⟩,⟨⟨Z334,Z4626,Z334,Z334⟩,⟨(R u32 Z1405 32),Z5429,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2673,Z7123,Z2673,Z2673⟩,Z3707⟩,⟨⟨(R u4 Z564 4),(R Z4952 u15 15),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u103 Z1797 103),Z5580,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u57 Z2918 57),(R (R Z7664 u24 24) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3886⟩,⟨⟨(R u1 Z814 1),(R Z5082 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2030,(R Z6014 u46 46),Z2030,Z2030⟩,(R u124 Z3098 124),(R Z4191 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4473 u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1276 121),(R (R Z5276 u87 87) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 Z2492 112),(R Z6642 u111 111),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3491⟩,⟨⟨Z387,(R Z4693 u120 120),Z387,Z387⟩,⟨Z1476,Z5473,Z1476,Z1476⟩,⟨(R u53 Z2728 53),(R (R Z7342 u24 24) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3763⟩,⟨⟨(R u78 Z626 78),(R (R Z4975 u15 15) u120 120),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u4 Z1838 4),(R Z5683 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z2939 121),(R (R Z7778 u31 31) u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4084 u15 15) u106 106)⟩,⟨⟨(R Z916 u86 86),(R Z5113 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u121 Z2125 121),(R Z6194 u30 30),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3179 u46 46) u64 64),(R Z4245 u87 87)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4510,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1330,(R (R Z5309 u87 87) u120 120),Z1330,Z1330⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6740,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3574⟩,⟨⟨Z456,(R (R Z4906 u15 15) u86 86),Z456,Z456⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5505 u120 120),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u53 Z2754 53),(R Z7504 u24 24),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3803⟩,⟨⟨(R u78 Z684 78),(R (R Z5019 u15 15) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u117 Z1903 117),(R Z5767 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2979 121),(R Z4114 u15 15)⟩,⟨⟨(R u4 Z984 4),(R (R Z5161 u86 86) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2196,Z6326,Z2196,Z2196⟩,(R (R Z3235 u31 31) u64 64),Z4293⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4585 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1373,(R Z5381 u106 106),Z1373,Z1373⟩,⟨Z2610,(R Z6934 u24 24),Z2610,Z2610⟩,Z3617⟩,⟨⟨Z531,(R (R Z4929 u15 15) u87 87),Z531,Z531⟩,⟨Z1729,(R Z5550 u106 106),Z1729,Z1729⟩,⟨(R u53 Z2817 53),(R (R (R Z7643 u24 24) u30 30) u31 31),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3861⟩,⟨⟨(R u78 Z700 78),(R Z5049 u15 15),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1961,Z5816,Z1961,Z1961⟩,(R u121 Z3040 121),(R Z4158 u86 86)⟩,⟨⟨(R u53 Z1032 53),(R (R Z5198 u87 87) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2242,(R Z6449 u24 24),Z2242,Z2242⟩,Z3341,Z4349⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4365,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1067 117),(R Z5208 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2268 u48 48) u60 60),(R (R Z6456 u24 24) u30 30),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3357⟩,⟨⟨Z244,Z4590,Z244,Z244⟩,⟨Z1388,Z5406,Z1388,Z1388⟩,⟨Z2635,(R Z7070 u24 24),Z2635,Z2635⟩,Z3645⟩,⟨⟨Z543,(R (R Z4936 u15 15) u87 87),Z543,Z543⟩,⟨Z1761,Z5557,Z1761,Z1761⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R (R Z7648 u24 24) u30 30) u46 46),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3875⟩,⟨⟨Z742,(R (R Z5057 u86 86) u87 87),Z742,Z742⟩,⟨Z1972,Z5862,Z1972,Z1972⟩,(R u124 Z3087 124),(R Z4168 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4402,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R Z5248 u87 87) u106 106),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨(R u112 Z2377 112),(R (R Z6554 u30 30) u46 46),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3425⟩,⟨⟨(R u4 Z347 4),Z4643,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u124 Z1429 124),Z5448,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u124 Z2694 124),(R (R Z7229 u24 24) u31 31),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3725⟩,⟨⟨(R u68 Z581 68),(R Z4960 u15 15),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1815,(R Z5664 u106 106),Z1815,Z1815⟩,⟨(R u57 Z2927 57),(R (R Z7675 u24 24) u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4054 u15 15) u87 87)⟩,⟨⟨Z869,(R Z5093 u86 86),Z869,Z869⟩,⟨(R u103 Z2060 103),Z6078,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u124 Z3103 124),(R Z4206 u87 87)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4480,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1302,(R Z5284 u87 87),Z1302,Z1302⟩,⟨(R u112 Z2498 112),Z6666,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3531⟩,⟨⟨(R u65 Z418 65),Z4705,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1498,(R Z5484 u120 120),Z1498,Z1498⟩,⟨(R u117 Z2737 117),(R Z7428 u24 24),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3782⟩,⟨⟨(R u78 Z632 78),(R Z4994 u15 15),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u68 Z1857 68),Z5701,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2946,(R (R Z7845 u46 46) u64 64),Z2946,Z2946⟩,(R Z4089 u15 15)⟩,⟨⟨Z947,(R (R Z5134 u86 86) u120 120),Z947,Z947⟩,⟨Z2150,(R Z6222 u111 111),Z2150,Z2150⟩,(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z4252 u87 87)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4556 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1339,Z5334,Z1339,Z1339⟩,⟨Z2576,(R Z6818 u24 24),Z2576,Z2576⟩,Z3587⟩,⟨⟨(R u78 Z472 78),(R (R Z4913 u15 15) u86 86),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32) u64 64),Z5526,(R (R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32) u64 64)⟩,⟨(R u53 Z2759 53),(R Z7567 u24 24),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3827⟩,⟨⟨(R u78 Z689 78),(R (R Z5025 u15 15) u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5788 u106 106),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u57 Z3012 57),(R Z4129 u86 86)⟩,⟨⟨(R u68 Z1004 68),(R Z5170 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2208,Z6350,Z2208,Z2208⟩,(R u124 Z3291 124),Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4376,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1099 u24 24),(R Z5214 u87 87),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z6470 u24 24),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,Z3376⟩,⟨⟨(R u78 Z269 78),Z4601,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1392,Z5417,Z1392,Z1392⟩,⟨Z2649,(R Z7083 u24 24),Z2649,Z2649⟩,Z3674⟩,⟨⟨(R u4 Z551 4),(R Z4943 u15 15),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1765,(R Z5562 u120 120),Z1765,Z1765⟩,⟨(R Z2882 u24 24),(R (R Z7652 u24 24) u31 31),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3879⟩,⟨⟨(R Z754 u111 111),(R (R Z5064 u86 86) u87 87),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1976,(R Z5871 u120 120),Z1976,Z1976⟩,(R u124 Z3091 124),(R Z4181 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4414,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u57 Z1248 57),(R Z5256 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2388 112),(R (R Z6597 u31 31) u64 64),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3445⟩,⟨⟨(R u68 Z366 68),Z4673,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1441 u96 96),Z5453,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u124 Z2707 124),(R (R Z7261 u31 31) u46 46),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3732⟩,⟨⟨(R u68 Z590 68),(R Z4965 u15 15),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1827 4),(R Z5671 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 Z2931 121),(R (R (R Z7682 u24 24) u46 46) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4066 u15 15)⟩,⟨⟨Z888,(R (R Z5098 u86 86) u120 120),Z888,Z888⟩,⟨(R u112 Z2071 112),(R Z6134 u31 31),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u57 (R u53 Z3122 53) 57),(R Z4223 u87 87)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4490,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1313 u30 30),(R Z5291 u87 87),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z6678 u111 111),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,Z3539⟩,⟨⟨(R u65 Z427 65),(R Z4720 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u78 Z1536 78),(R Z5495 u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u117 Z2742 117),Z7439,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3787⟩,⟨⟨Z637,(R Z5000 u15 15),Z637,Z637⟩,⟨(R u68 Z1863 68),(R Z5753 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2954 57),(R Z4098 u15 15)⟩,⟨⟨(R Z966 u87 87),(R (R Z5151 u86 86) u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z2158 u46 46),(R Z6278 u46 46),(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3206,(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4566 u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1351,(R Z5359 u120 120),Z1351,Z1351⟩,⟨Z2585,(R Z6823 u24 24),Z2585,Z2585⟩,Z3594⟩,⟨⟨(R Z514 u15 15),(R (R Z4919 u15 15) u86 86),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u65 Z1692 65),Z5531,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2763 53),(R (R Z7633 u24 24) u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3832⟩,⟨⟨(R u78 Z693 78),(R (R Z5032 u15 15) u120 120),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1925,Z5802,Z1925,Z1925⟩,(R u124 (R u121 Z3027 121) 124),(R Z4141 u86 86)⟩,⟨⟨(R u68 Z1012 68),(R Z5182 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2223,(R Z6386 u46 46),Z2223,Z2223⟩,Z3317,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4384 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z5221 u87 87),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R Z2320 u46 46),(R Z6486 u24 24),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3385⟩,⟨⟨(R u103 Z316 103),Z4616,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1396,Z5425,Z1396,Z1396⟩,⟨Z2665,(R Z7112 u24 24),Z2665,Z2665⟩,Z3689⟩,⟨⟨(R u4 Z560 4),(R (R Z4948 u15 15) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1790 u39 39),Z5576,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u57 Z2914 57),(R Z7661 u24 24),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3883⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R (R Z5071 u86 86) u87 87),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z5990 u30 30),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R u124 Z3095 124),(R Z4186 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4418,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 Z1268 121),(R (R Z5272 u87 87) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2413,(R Z6628 u64 64),Z2413,Z2413⟩,Z3471⟩,⟨⟨(R u68 Z378 68),Z4687,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R Z5469 u106 106) u120 120),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u53 Z2724 53),(R Z7335 u24 24),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3739⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4971 u15 15),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u4 Z1834 4),(R Z5676 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 Z2936 121),(R (R Z7744 u30 30) u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4081 u15 15) u106 106)⟩,⟨⟨(R Z913 u86 86),(R (R Z5105 u86 86) u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u57 Z2095 57),(R Z6166 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u117 Z3148 117) 121),(R Z4234 u87 87)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4506,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1326,(R Z5305 u87 87),Z1326,Z1326⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6719 u24 24),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3568⟩,⟨⟨Z436,Z4732,Z436,Z436⟩,⟨Z1592,Z5501,Z1592,Z1592⟩,⟨(R u117 Z2748 117),(R Z7501 u24 24),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3799⟩,⟨⟨(R u78 Z680 78),(R (R Z5015 u15 15) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u53 Z1879 53),(R Z5759 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u124 (R u121 Z2974 121) 124),(R Z4104 u15 15)⟩,⟨⟨(R u4 Z973 4),(R Z5157 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2162 u46 46),(R Z6310 u30 30),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R Z3232 u64 64),Z4282⟩⟩,⟨⟨⟨(R u1 Z188 1),(R Z4581 u106 106),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R Z1367 u31 31),(R Z5376 u106 106),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2607,(R Z6859 u46 46),Z2607,Z2607⟩,Z3614⟩,⟨⟨Z525,(R (R Z4925 u15 15) u87 87),Z525,Z525⟩,⟨Z1720,(R Z5546 u106 106),Z1720,Z1720⟩,⟨(R u53 Z2807 53),(R Z7638 u24 24),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3839⟩,⟨⟨(R u78 Z697 78),(R Z5045 u15 15),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R Z1945 u46 46),Z5810,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z3037 121),(R Z4154 u86 86)⟩,⟨⟨Z1023,(R (R Z5189 u86 86) u120 120),Z1023,Z1023⟩,⟨Z2239,Z6426,Z2239,Z2239⟩,Z3335,Z4337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4389,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R Z5230 u87 87),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R Z2345 u111 111),(R Z6518 u46 46),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3417⟩,⟨⟨(R u4 Z335 4),Z4629,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1406 32),Z5430,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2678,(R (R Z7133 u30 30) u46 46),Z2678,Z2678⟩,Z3710⟩,⟨⟨(R u4 Z566 4),(R Z4954 u15 15),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u103 Z1802 103),(R Z5582 u120 120),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u57 Z2920 57),(R (R Z7666 u24 24) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z3907 u87 87)⟩,⟨⟨(R u65 Z840 65),(R Z5086 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2042,(R Z6026 u64 64),Z2042,Z2042⟩,(R u124 Z3099 124),(R Z4193 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4474 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1277 121),(R Z5277 u87 87),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2494 112),Z6646,(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3493⟩,⟨⟨(R u1 Z389 1),(R Z4694 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1481,Z5475,Z1481,Z1481⟩,⟨(R u53 Z2729 53),(R (R Z7396 u64 64) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3775⟩,⟨⟨(R u78 Z627 78),(R Z4977 u15 15),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u68 Z1848 68),Z5685,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2942 121),(R (R (R Z7791 u31 31) u46 46) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4085 u15 15)⟩,⟨⟨Z917,(R Z5114 u86 86),Z917,Z917⟩,⟨(R u121 Z2126 121),Z6206,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3180 u30 30) u64 64),(R Z4246 u87 87)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4511,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1334,(R Z5312 u87 87),Z1334,Z1334⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6742,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3575⟩,⟨⟨(R Z461 u14 14),(R (R Z4907 u15 15) u86 86),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1603 u87 87) u96 96),Z5508,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u53 Z2755 53),(R (R Z7508 u24 24) u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3806⟩,⟨⟨(R u78 Z685 78),(R (R Z5020 u15 15) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u117 Z1905 117),(R Z5781 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2981 121),(R Z4116 u15 15)⟩,⟨⟨(R u4 Z986 4),(R Z5163 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2198,Z6330,Z2198,Z2198⟩,(R Z3237 u31 31),Z4294⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4586 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1375,Z5385,Z1375,Z1375⟩,⟨Z2611,(R (R Z6972 u24 24) u30 30),Z2611,Z2611⟩,Z3619⟩,⟨⟨Z535,(R (R Z4931 u15 15) u87 87),Z535,Z535⟩,⟨Z1734,Z5551,Z1734,Z1734⟩,⟨(R u53 Z2819 53),(R (R Z7644 u24 24) u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3866⟩,⟨⟨(R u78 Z701 78),(R Z5050 u15 15),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1963,(R Z5833 u120 120),Z1963,Z1963⟩,(R u121 Z3041 121),(R Z4160 u86 86)⟩,⟨⟨(R u53 Z1033 53),(R Z5202 u87 87),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z2264 u48 48),(R Z6450 u24 24),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3351,Z4350⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22110 ok22110)
