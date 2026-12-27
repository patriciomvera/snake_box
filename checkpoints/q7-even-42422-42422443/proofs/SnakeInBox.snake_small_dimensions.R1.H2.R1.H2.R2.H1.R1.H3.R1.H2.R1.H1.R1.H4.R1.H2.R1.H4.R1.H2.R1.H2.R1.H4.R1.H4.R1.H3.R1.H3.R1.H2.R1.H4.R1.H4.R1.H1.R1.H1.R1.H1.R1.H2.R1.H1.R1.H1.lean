import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s31921 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060139013) (lf 90117) (lf 90117)) (node (lf 3959775243) (lf 1135001672419475500) (lf 3959775243) (lf 3959775243)) (node (lf 1728659) (lf 9298276032309361573990) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587504) (lf 972881983183716374) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1384593) (lf 126455917895782) (lf 1384593) (lf 1384593)) (node (lf 1450033) (lf 8855464071760653877294) (lf 1450033) (lf 1450033)) (node (lf 136904298930377) (lf 2056248) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543863466164312) (lf 8560262115688654241824) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 945853788618670227) (lf 1144016568994218042) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9224227823600260169882) (lf 1026922976333217846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8707908163813707907236) (lf 9395732492) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227925) (lf 13959299128) (lf 3227925) (lf 3227925))) (node (node (lf 11208532131) (lf 1080990363466727526) (lf 11208532131) (lf 11208532131)) (node (lf 15638012101) (lf 9371981919621785370682) (lf 15638012101) (lf 15638012101)) (node (lf 2056429) (lf 82467130359828) (lf 2056429) (lf 2056429)) (lf 3490135))) (node (node (node (lf 1204359) (lf 1026915281966759980) (lf 1204359) (lf 1204359)) (node (lf 33538393350181) (lf 9371972904725949218860) (lf 33538393350181) (lf 33538393350181)) (node (lf 1761367) (lf 1022431474152505358) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 7674566195271317061658) (lf 2007267) (lf 2007267))) (node (node (lf 13624270987) (lf 102263641554998) (lf 13624270987) (lf 13624270987)) (node (lf 11879686313) (lf 138550545711158) (lf 11879686313) (lf 11879686313)) (node (lf 16980386013) (lf 16846028880) (lf 16980386013) (lf 16980386013)) (node (lf 1711436585663037532) (lf 114360215797796) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 3825410071) (lf 138547525812300) (lf 3825410071) (lf 3825410071)) (node (lf 12752126112) (lf 1080981565829988406) (lf 12752126112) (lf 12752126112)) (node (lf 9076870067985174806694) (lf 7305586271203111387150) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309861) (lf 13960200272) (lf 3309861) (lf 3309861))) (node (node (lf 125906229502117) (lf 1144046255673950320) (lf 125906229502117) (lf 125906229502117)) (node (lf 51132727140365) (lf 1080987063388209228) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194637) (lf 11811553300) (lf 7584194637) (lf 7584194637)) (lf 3490145))) (node (node (node (lf 1613957) (lf 95661135872007) (lf 1613957) (lf 1613957)) (node (lf 1062944631225090188) (lf 1135006073821823022) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122609976533143) (lf 16845553686) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566565) (lf 10335256602) (lf 8389566565) (lf 8389566565))) (node (node (lf 783705509597364358) (lf 136347495350277) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148162724) (lf 136351522422860) (lf 12148162724) (lf 12148162724)) (node (lf 1585320401323032608) (lf 855762003921321996) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 140204310257855) (lf 12752044070) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12550627467) (lf 1135024762163740679) (lf 12550627467) (lf 12550627467)) (node (lf 1026930679425286276) (lf 1117024657037197366) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835916005) (lf 855775198195269646) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227961) (lf 118760544075846) (lf 3227961) (lf 3227961))) (node (node (lf 127004935774371) (lf 9297942734051098345516) (lf 127004935774371) (lf 127004935774371)) (node (lf 16040845511) (lf 8855446079352376918102) (lf 16040845511) (lf 16040845511)) (node (lf 7584211047) (lf 7674539171474529533974) (lf 7584211047) (lf 7584211047)) (lf 3285391))) (node (node (node (lf 335889) (lf 12080685110) (lf 335889) (lf 335889)) (node (lf 105015240155303) (lf 8855274920576303972398) (lf 105015240155303) (lf 105015240155303)) (node (lf 12691792317210438467608) (lf 16845668388) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800679) (lf 8560081971703559094304) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715085) (lf 1008908577555300357) (lf 10805715085) (lf 10805715085)) (node (lf 11511308765289750265880) (lf 1117018063994028132) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1892579) (lf 720652909951582220) (lf 1892579) (lf 1892579)) (node (lf 3514795) (lf 107763951239216) (lf 3514795) (lf 3514795))) (node (node (lf 157232310468622) (lf 1144037459110920197) (lf 157232310468622) (lf 157232310468622)) (node (lf 4899528773) (lf 8486466146488078221370) (lf 4899528773) (lf 4899528773)) (node (lf 8855486620552901755048) (lf 972881982646845454) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3260741)) (node (node (lf 7046832169) (lf 1026915279751790636) (lf 7046832169) (lf 7046832169)) (node (lf 62128917192777) (lf 9371972933313251541088) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 7969741119849947774998) (lf 1974385) (lf 1974385)) (lf 3187075)))) (node (node (node (node (lf 548871) (lf 783720902222528556) (lf 548871) (lf 548871)) (node (lf 11611234443) (lf 8855401020266358947884) (lf 11611234443) (lf 11611234443)) (node (lf 14564352197) (lf 1022395190134030348) (lf 14564352197) (lf 14564352197)) (node (lf 1085497268139327664) (lf 999906879482658838) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1646761) (lf 136351522422791) (lf 1646761) (lf 1646761)) (node (lf 62125695688745) (lf 9150620984139798331438) (lf 62125695688745) (lf 62125695688745)) (node (lf 6241804315) (lf 1556579) (lf 6241804315) (lf 6241804315)) (node (lf 136905641238745) (lf 1044957170078908448) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1237015) (lf 123154362794060) (lf 1237015) (lf 1237015)) (node (lf 1423205656064114732) (lf 1135009369000722486) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 57731273252903) (lf 8560226075896518934540) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162391) (lf 15570108472) (lf 3162391) (lf 3162391))) (node (node (lf 12013854883) (lf 1135033558256893957) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 9298276008120105762874) (lf 1663051) (lf 1663051)) (node (lf 2056431) (lf 10066509844) (lf 2056431) (lf 2056431)) (lf 3293529))) (node (node (node (lf 1335435) (lf 1116987274514333740) (lf 1335435) (lf 1335435)) (node (lf 59927477723173) (lf 9372026947921477763116) (lf 59927477723173) (lf 59927477723173)) (node (lf 12618104419557713788998) (lf 124808529051668) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023635) (lf 90170288537626) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 117656804573238) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 1008908583192756282) (lf 16174686353) (lf 16174686353)) (node (lf 15101321431) (lf 16846094424) (lf 15101321431) (lf 15101321431)) (node (lf 14020088509751603462204) (lf 127554355527716) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 5972893717) (lf 1008923973335646294) (lf 5972893717) (lf 5972893717)) (node (lf 13624713411) (lf 1080987063388209206) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 6493947546356924235790) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408175) (lf 15570813032) (lf 3408175) (lf 3408175))) (node (node (lf 8412526040113556504708) (lf 1144050653720461432) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939107644646129676) (lf 1080989262411497548) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693613) (lf 458772) (lf 7315693613) (lf 7315693613)) (lf 3424613))) (node (node (node (lf 319495) (lf 963865986695086126) (lf 319495) (lf 319495)) (node (lf 26941189349391) (lf 963865983540707374) (lf 26941189349391) (lf 26941189349391)) (node (lf 8191327264458147414166) (lf 1022435873004388378) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114357) (lf 122058542628890) (lf 16712114357) (lf 16712114357))) (node (node (lf 3288473615) (lf 138547391594550) (lf 3288473615) (lf 3288473615)) (node (lf 134152566751396) (lf 1080981570393604182) (lf 134152566751396) (lf 134152566751396)) (node (lf 123710025179345) (lf 720652908340871180) (lf 123710025179345) (lf 123710025179345)) (node (lf 1148555360443547838) (lf 118758396592166) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14832328845) (lf 1026943869269082208) (lf 14832328845) (lf 14832328845)) (node (lf 12027664485213765386246) (lf 1144050653250650166) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 132506789404841) (lf 855780695753490446) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391803) (lf 8560262142076933308496) (lf 3391803) (lf 3391803))) (node (node (lf 1035920284480454790) (lf 963869287847215148) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1071978771065159878) (lf 9150611998930776129622) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7449927727) (lf 855771900197208086) (lf 7449927727) (lf 7449927727)) (lf 3457393))) (node (node (node (lf 598057) (lf 12080218117) (lf 598057) (lf 598057)) (node (lf 131404458762415) (lf 963865983540887598) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101272279) (lf 1044959919260631078) (lf 15101272279) (lf 15101272279)) (node (lf 7986798647) (lf 10737877024) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027071633) (lf 1026922978682372154) (lf 14027071633) (lf 14027071633)) (node (lf 1414163272303001642) (lf 1117019163505655910) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 57731139018789) (lf 7305649320498383061004) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227913) (lf 118759067680816) (lf 3227913) (lf 3227913))) (node (node (lf 6509830169) (lf 1035953265466703877) (lf 6509830169) (lf 6509830169)) (node (lf 5436416069) (lf 8412724206189379584058) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 107761669537806) (lf 909421) (lf 909421)) (lf 3293511)) (node (node (lf 15637749927) (lf 1144008871808253996) (lf 15637749927) (lf 15637749927)) (node (lf 12396716473473078722576) (lf 9298240000213807661152) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13577312605488510992464) (lf 855780696290361366) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 94567060127788) (lf 286739) (lf 286739)) (node (lf 12550758539) (lf 8855446056262632734764) (lf 12550758539) (lf 12550758539)) (node (lf 16443449541) (lf 124809469067276) (lf 16443449541) (lf 16443449541)) (node (lf 974931) (lf 999917874599100438) (lf 974931) (lf 974931))) (node (node (lf 1812045835) (lf 138550545711111) (lf 1812045835) (lf 1812045835)) (node (lf 11215841098488869093392) (lf 9298276001523035996206) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 190221686226970) (lf 1022435875957178438) (lf 190221686226970) (lf 190221686226970)) (node (lf 1121531563521933528) (lf 91270471270436) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 84023517546404981246148614) (lf 126452763508812) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 17114325167) (lf 125351037075510) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777063) (lf 14899314700) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522847) (lf 13959299132) (lf 3522847) (lf 3522847))) (node (node (lf 10773348921001831055364) (lf 1117024657037197317) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 614411) (lf 1026938369496236108) (lf 614411) (lf 614411)) (node (lf 1859755) (lf 972865486348091412) (lf 1859755) (lf 1859755)) (lf 3440987))) (node (node (node (lf 1597603) (lf 1135001672419213319) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 98967723884590) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110881991) (lf 2056212) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056371) (lf 999895884634652698) (lf 2056371) (lf 2056371))) (node (node (lf 11610988683) (lf 125353386082358) (lf 11610988683) (lf 11610988683)) (node (lf 3691405331) (lf 1116994974249844794) (lf 3691405331) (lf 3691405331)) (node (lf 139653010940118) (lf 1859806) (lf 139653010940118) (lf 139653010940118)) (node (lf 139105000063196) (lf 96768163708966) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 10805780631) (lf 1035945568885194757) (lf 10805780631) (lf 10805780631)) (node (lf 8338874188302428700867) (lf 1035953265466703926) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755017) (lf 84671925010446) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244337) (lf 114362363281476) (lf 3244337) (lf 3244337))) (node (node (lf 56628003282983) (lf 1144052852877934716) (lf 56628003282983) (lf 56628003282983)) (node (lf 14966988999) (lf 1080990361923141708) (lf 14966988999) (lf 14966988999)) (node (lf 16175177957) (lf 13153894420) (lf 16175177957) (lf 16175177957)) (lf 3424615))) (node (node (node (lf 1368199) (lf 1026916381478387758) (lf 1368199) (lf 1368199)) (node (lf 11142328842871013457958) (lf 1116988373153005614) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 9076798001593970114710) (lf 1044959918857977888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007269) (lf 120956614574106) (lf 2007269) (lf 2007269))) (node (node (lf 5435957261) (lf 102259682131973) (lf 5435957261) (lf 5435957261)) (node (lf 11437512781245968695334) (lf 1026943872423198816) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 123709622460577) (lf 936825693675880460) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195139) (lf 972874282441310256) (lf 3195139) (lf 3195139))) (node (node (lf 120957017735308) (lf 1035951068658057312) (lf 120957017735308) (lf 120957017735308)) (node (lf 15503794375) (lf 1026922976333365306) (lf 15503794375) (lf 15503794375)) (node (lf 132506789388489) (lf 78069352562702) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522875) (lf 127557308317776) (lf 3522875) (lf 3522875))) (node (node (lf 2751782949) (lf 1080962878159061036) (lf 2751782949) (lf 2751782949)) (node (lf 1071978771065127054) (lf 9298239994716249522262) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1974511) (lf 87970996813846) (lf 1974511) (lf 1974511)) (lf 3424627))) (node (node (node (lf 1253511) (lf 117659824857174) (lf 1253511) (lf 1253511)) (node (lf 105015105872015) (lf 8855401021365870575662) (lf 105015105872015) (lf 105015105872015)) (node (lf 136904298930391) (lf 124809469362224) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 7674728328156437577760) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 1116994971229945914) (lf 1812111379) (lf 1812111379)) (node (lf 1414162721943142426) (lf 1135039059573309552) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 130307766132933) (lf 91268860657676) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195149) (lf 114354578489400) (lf 3195149) (lf 3195149))) (node (node (lf 15100813465) (lf 1080989263955099748) (lf 15100813465) (lf 15100813465)) (node (lf 7047094345) (lf 9298167921729048674362) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 118756785979406) (lf 909387) (lf 909387)) (lf 3457357)) (node (node (lf 1044931881915957412) (lf 8412553061706957799468) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 132506252353681) (lf 9372081019704308629600) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074449) (lf 96767089967126) (lf 132507192074449) (lf 132507192074449)) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 963864887183458348) (lf 1204357) (lf 1204357)) (node (lf 33538393350187) (lf 8486529189186280128556) (lf 33538393350187) (lf 33538393350187)) (node (lf 134155184308434) (lf 1022401787338113038) (lf 134155184308434) (lf 134155184308434)) (node (lf 679987) (lf 1044957169407819798) (lf 679987) (lf 679987))) (node (node (lf 11476770955) (lf 139650057429118) (lf 11476770955) (lf 11476770955)) (node (lf 132503030849709) (lf 123157382692918) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510321741) (lf 124809469624400) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 11006312484) (lf 2089211) (lf 2089211))) (node (node (lf 117657878806662) (lf 136347495530501) (lf 117657878806662) (lf 117657878806662)) (node (lf 12752126112) (lf 139646433067062) (lf 12752126112) (lf 12752126112)) (node (lf 135805189808295) (lf 78069352267790) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277089) (lf 1818684) (lf 3277089) (lf 3277089))) (node (node (lf 125905692565667) (lf 1135039055815114757) (lf 125905692565667) (lf 125905692565667)) (node (lf 51132458688581) (lf 1135024762163740748) (lf 51132458688581) (lf 51132458688581)) (node (lf 9224444023323630321834) (lf 936845484885409812) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3318163))) (node (node (node (lf 303109) (lf 98967724531758) (lf 303109) (lf 303109)) (node (lf 792728653582860428) (lf 1008905284255219758) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804250415255) (lf 1022431474689376278) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056518695862450) (lf 936833390257569818) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3154255887) (lf 131948911968261) (lf 3154255887) (lf 3154255887)) (node (lf 12148170899) (lf 123157382692940) (lf 12148170899) (lf 12148170899)) (node (lf 53332555735073) (lf 16846225512) (lf 53332555735073) (lf 53332555735073)) (node (lf 210015244697710) (lf 1044926379994841126) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1269787) (lf 1117010364258517078) (lf 1269787) (lf 1269787)) (node (lf 11953940559313576148996) (lf 1144039658134208566) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642313) (lf 8117288046444081840142) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424567) (lf 14899773508) (lf 3424567) (lf 3424567))) (node (node (lf 88858040197222780681601030) (lf 7895990184446622285868) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040730767) (lf 1144046255204073548) (lf 16040730767) (lf 16040730767)) (node (lf 15906676909) (lf 14764703764) (lf 15906676909) (lf 15906676909)) (lf 3359083))) (node (node (node (lf 335879) (lf 1080959577141149742) (lf 335879) (lf 335879)) (node (lf 11142328842320922066958) (lf 7896044228741662457902) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 53332287348761) (lf 124805576065060) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523817079) (lf 90170691190816) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731956877) (lf 963872580610506757) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136281) (lf 1135030263480287328) (lf 66524279136281) (lf 66524279136281)) (node (lf 1013430876934635680) (lf 999881590043754508) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3318163) (lf 11811618864) (lf 3318163) (lf 3318163))) (node (node (lf 2214813711) (lf 1117015861950873696) (lf 2214813711) (lf 2214813711)) (node (lf 127008023044291) (lf 1135009369000869946) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803273) (lf 990869989521555470) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309885) (lf 14899970140) (lf 3309885) (lf 3309885))) (node (node (lf 3288670245) (lf 837764092583657516) (lf 3288670245) (lf 3288670245)) (node (lf 62127843418185) (lf 8486529217773582450784) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911023) (lf 747680005542428694) (lf 16040911023) (lf 16040911023)) (lf 3408249))) (node (node (node (lf 1253509) (lf 125356405981191) (lf 1253509) (lf 1253509)) (node (lf 8781442908838841073806) (lf 9150593962542034059310) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16711950553) (lf 124808529051704) (lf 16711950553) (lf 16711950553)) (node (lf 1144050661371723990) (lf 108862389141536) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 12013723795) (lf 1135009369739460666) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998078634) (lf 1144052855897833596) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 128108474179749) (lf 936825693676175372) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326221) (lf 990899676335603768) (lf 3326221) (lf 3326221))) (node (node (lf 15100813465) (lf 1135032459349426276) (lf 15100813465) (lf 15100813465)) (node (lf 14564270279) (lf 9371972912422530613306) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 14899331086) (lf 614443) (lf 614443)) (lf 3342673)) (node (node (lf 3154468899) (lf 1008900880974053420) (lf 3154468899) (lf 3154468899)) (node (lf 680003) (lf 9372063007504822370404) (lf 680003) (lf 680003)) (node (lf 132507057856689) (lf 990874387568066582) (lf 132507057856689) (lf 132507057856689)) (lf 3441023))))) (node (node (node (node (node (lf 548869) (lf 9060319237) (lf 548869) (lf 548869)) (node (lf 11745468587) (lf 1144008871808434220) (lf 11745468587) (lf 11745468587)) (node (lf 14430134467) (lf 9298276037806919712880) (lf 14430134467) (lf 14430134467)) (node (lf 8892402629997261095088) (lf 990896381693231126) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1646737) (lf 131953476018288) (lf 1646737) (lf 1646737)) (node (lf 26941189365801) (lf 9150611976940543574062) (lf 26941189365801) (lf 26941189365801)) (node (lf 136904298930329) (lf 1859644) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872496543863466164280) (lf 118757993938976) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1243006692703223812) (lf 117656670355532) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 68723570860077) (lf 1035930175722176566) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003056068993060733092) (lf 936853185493598220) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277077) (lf 14496235576) (lf 3277077) (lf 3277077))) (node (node (lf 11476967587) (lf 1117019159478976517) (lf 11476967587) (lf 11476967587)) (node (lf 14564335817) (lf 9150666026733141884986) (lf 14564335817) (lf 14564335817)) (node (lf 1941707) (lf 82467398795284) (lf 1941707) (lf 1941707)) (lf 3211609))) (node (node (node (lf 1335431) (lf 1035922479140667397) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 8855473077860397006892) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106587207) (lf 15234875406) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007251) (lf 8117288053041151606810) (lf 2007251) (lf 2007251))) (node (node (lf 11476885643) (lf 8926101558) (lf 11476885643) (lf 11476885643)) (node (lf 11879686289) (lf 139650057355318) (lf 11879686289) (lf 11879686289)) (node (lf 1843421) (lf 124809469689944) (lf 1843421) (lf 1843421)) (node (lf 1711436585663037500) (lf 118758262374436) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 5972893719) (lf 139646903238732) (lf 5972893719) (lf 5972893719)) (node (lf 1441952) (lf 1117010363385823286) (lf 1441952) (lf 1441952)) (node (lf 1908841) (lf 7674521152677973508110) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 14497071192) (lf 3162407) (lf 3162407))) (node (node (lf 6641602578041397330052) (lf 1144046255808168048) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 51132458639373) (lf 1117015860944044108) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194605) (lf 114354578456596) (lf 7584194605) (lf 7584194605)) (lf 3514795))) (node (node (node (lf 1105927) (lf 837765197262700590) (lf 1105927) (lf 1105927)) (node (lf 1062946280693858444) (lf 1144013273076580398) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135804653068439) (lf 1022405086678351898) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980582645) (lf 936853186433122330) (lf 16980582645) (lf 16980582645))) (node (node (lf 1187857) (lf 136348368306230) (lf 1187857) (lf 1187857)) (node (lf 134152566751396) (lf 138550545711180) (lf 134152566751396) (lf 134152566751396)) (node (lf 1585320401054597152) (lf 7674485122781442850828) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 140203773386943) (lf 108862791794726) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 102264984453258) (lf 1135024762902249558) (lf 102264984453258) (lf 102264984453258)) (node (lf 1630279) (lf 1135039055815114806) (lf 1630279) (lf 1630279)) (node (lf 128108608659657) (lf 999890386271125518) (lf 128108608659657) (lf 128108608659657)) (node (lf 3277113) (lf 120959567364166) (lf 3277113) (lf 3277113))) (node (node (lf 127005338443943) (lf 98967589666860) (lf 127005338443943) (lf 127005338443943)) (node (lf 14966907023) (lf 9150593984532266614870) (lf 14966907023) (lf 14966907023)) (node (lf 8523751535) (lf 999883789738131478) (lf 8523751535) (lf 8523751535)) (lf 3375473))) (node (node (node (lf 598033) (lf 12080701494) (lf 598033) (lf 598033)) (node (lf 97318524477583) (lf 9150422825756193669166) (lf 97318524477583) (lf 97318524477583)) (node (lf 12691900407449987498008) (lf 124805710282790) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8523800663) (lf 96767761055776) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456909) (lf 1008908580038639674) (lf 11879456909) (lf 11879456909)) (node (lf 1405189058262794264) (lf 1135032462503542884) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1859779) (lf 7674566187574735667212) (lf 1859779) (lf 1859779)) (node (lf 3383707) (lf 108863462883376) (lf 3383707) (lf 3383707))) (node (node (lf 157232310435854) (lf 1144037459580928096) (lf 157232310435854) (lf 157232310435854)) (node (lf 5436416071) (lf 8855401027962940342330) (lf 5436416071) (lf 5436416071)) (node (lf 9150634525732254580904) (lf 990896381156360206) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342661)) (node (node (lf 7046897705) (lf 1080958476085542956) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192721) (lf 8855473106447699329120) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913457) (lf 999890386807996438) (lf 62129856913457) (lf 62129856913457)) (lf 3219847)))) (node (node (node (node (lf 155659) (lf 98967590314028) (lf 155659) (lf 155659)) (node (lf 11745452195) (lf 9150548925446248644652) (lf 11745452195) (lf 11745452195)) (node (lf 14832787653) (lf 124803965452300) (lf 14832787653) (lf 14832787653)) (node (lf 974965) (lf 107762206408726) (lf 974965) (lf 974965))) (node (node (lf 7379454317793767374980) (lf 136351522545784) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 62125695688721) (lf 9298194936729743179822) (lf 62125695688721) (lf 62125695688721)) (node (lf 6241738779) (lf 2056382) (lf 6241738779) (lf 6241738779)) (node (lf 1121531563521933528) (lf 14899478560) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5838675991) (lf 125353251864652) (lf 5838675991) (lf 5838675991)) (node (lf 173731159187500) (lf 1144016568389681206) (lf 173731159187500) (lf 173731159187500)) (node (lf 108203214782563847118798918) (lf 114358605185036) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211543) (lf 1556540) (lf 3211543) (lf 3211543))) (node (node (lf 8338730055520019054755) (lf 1135033558861054054) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5167996995) (lf 9372062984415078187066) (lf 5167996995) (lf 5167996995)) (node (lf 1958091) (lf 84666422083604) (lf 1958091) (lf 1958091)) (lf 3342681))) (node (node (node (lf 1597579) (lf 1116987274648551468) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 9298276000423524368428) (lf 97318390292645) (lf 97318390292645)) (node (lf 12618104419557713788950) (lf 124809065988116) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023603) (lf 999890387076431898) (lf 2023603) (lf 2023603))) (node (node (lf 9887652990688889487364) (lf 123154228576310) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8855234388183685070992) (lf 1026922981702271034) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 140202833862871) (lf 14764761180) (lf 140202833862871) (lf 140202833862871)) (node (lf 1139548161054703836) (lf 792724797640802342) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3825475609) (lf 1026938369496236037) (lf 3825475609) (lf 3825475609)) (node (lf 14161584323) (lf 1117015860944044086) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642343) (lf 855768601125404686) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440943) (lf 108864805060676) (lf 3440943) (lf 3440943))) (node (node (lf 8412526040113757855876) (lf 1144050653250650119) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027415751) (lf 1117018059967332428) (lf 14027415751) (lf 14027415751)) (node (lf 8389501005) (lf 491540) (lf 8389501005) (lf 8389501005)) (lf 3457381))) (node (node (node (lf 581639) (lf 963865986829303854) (lf 581639) (lf 581639)) (node (lf 26941189316623) (lf 1008901980485500974) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798002144061571222) (lf 1044959918455324698) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549861) (lf 12751945754) (lf 16980549861) (lf 16980549861))) (node (node (lf 5435957263) (lf 138547525812278) (lf 5435957263) (lf 5435957263)) (node (lf 16376045732) (lf 1117010367412633686) (lf 16376045732) (lf 16376045732)) (node (lf 123710025179297) (lf 738667307118788620) (lf 123710025179297) (lf 123710025179297)) (node (lf 1148555359906676926) (lf 120957419880486) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14832377997) (lf 1026943869403299936) (lf 14832377997) (lf 14832377997)) (node (lf 12027736542807803314182) (lf 1144052852273938486) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136904835915977) (lf 7674638246268285353998) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440955) (lf 118761215164496) (lf 3440955) (lf 3440955))) (node (node (lf 1035923583082487942) (lf 1008905284121002028) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 999913480043151502) (lf 8855473100950141190230) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 8523735087) (lf 7674566193072293806102) (lf 8523735087) (lf 8523735087)) (lf 3482023))) (node (node (node (lf 79791760605869320014184452) (lf 12080685132) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131403519221903) (lf 1008901980485681198) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564384969) (lf 16845684774) (lf 14564384969) (lf 14564384969)) (node (lf 7986667575) (lf 10737909792) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027202705) (lf 1080966174076698682) (lf 14027202705) (lf 14027202705)) (node (lf 1414163272303001626) (lf 1135033562015170662) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 107598678076773038304280644) (lf 999889286625263628) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260681) (lf 120958090969136) (lf 3260681) (lf 3260681))) (node (node (lf 6509830161) (lf 1035953267547095140) (lf 6509830161) (lf 6509830161)) (node (lf 5973286981) (lf 8486511182484352008250) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 108861181181966) (lf 893003) (lf 893003)) (lf 3342663)) (node (node (lf 11879653541) (lf 837764093791649836) (lf 11879653541) (lf 11879653541)) (node (lf 16175079633) (lf 9372026976508780085344) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510992432) (lf 7969786155846221561878) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3441021)))) (node (node (node (node (lf 548899) (lf 837764097616855084) (lf 548899) (lf 548899)) (node (lf 6862972516324592599178) (lf 9150593961442522431532) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16443482309) (lf 1044959917515800588) (lf 16443482309) (lf 16443482309)) (node (lf 974899) (lf 118757322850326) (lf 974899) (lf 974899))) (node (node (lf 5033287691) (lf 138550545801340) (lf 5033287691) (lf 5033287691)) (node (lf 11216124826914795094032) (lf 102266661453878) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1558296054108602394) (lf 1044959921408114758) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 136905708339416) (lf 7969786163542802956324) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 83573018345606) (lf 126452897726540) (lf 83573018345606) (lf 83573018345606)) (node (lf 140200551866543) (lf 131948912148534) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805324288167) (lf 127552744914956) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178785) (lf 14496235580) (lf 3178785) (lf 3178785))) (node (node (lf 10773348923201055662084) (lf 1117024657909678192) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1663171) (lf 1035945568885194828) (lf 1663171) (lf 1663171)) (node (lf 2056395) (lf 10737680404) (lf 2056395) (lf 2056395)) (lf 3473755))) (node (node (node (lf 7158066364012550996100) (lf 1135001673158066220) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 837768498414829614) (lf 130304007577765) (lf 130304007577765)) (node (lf 135804653084887) (lf 1022401787874983958) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859795) (lf 8560081968405024210970) (lf 1859795) (lf 1859795))) (node (node (lf 11611021453) (lf 126450682740741) (lf 11611021453) (lf 11611021453)) (node (lf 3959840803) (lf 1135009372759359546) (lf 3959840803) (lf 3959840803)) (node (lf 1843297) (lf 2056414) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703836) (lf 891803990382542886) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14563877015) (lf 1035945571099918422) (lf 14563877015) (lf 14563877015)) (node (lf 1613893) (lf 1080989262411497526) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 6125039686479826386958) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260721) (lf 8560262135479863541828) (lf 3260721) (lf 3260721))) (node (node (lf 30239724199971) (lf 810743601981407276) (lf 30239724199971) (lf 30239724199971)) (node (lf 16040730823) (lf 1135033558256894028) (lf 16040730823) (lf 16040730823)) (node (lf 16980517101) (lf 13288128532) (lf 16980517101) (lf 16980517101)) (lf 3457383))) (node (node (node (lf 1630343) (lf 1026916381612605486) (lf 1630343) (lf 1630343)) (node (lf 91277957880799342247591950) (lf 1135002771930923054) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1777753) (lf 10738229280) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 1044957169676255258) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288604689) (lf 102263507484730) (lf 3288604689) (lf 3288604689)) (node (lf 11437512781245968695318) (lf 1035951071677956192) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1013431976714764448) (lf 9395404812) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227907) (lf 990888681219227696) (lf 3227907) (lf 3227907))) (node (node (lf 14765211788) (lf 1080987064797626464) (lf 14765211788) (lf 14765211788)) (node (lf 127008023060679) (lf 1035930175722324026) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388457) (lf 104463134556174) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195197) (lf 120960775323736) (lf 3195197) (lf 3195197))) (node (node (lf 3288670247) (lf 1116991675178090540) (lf 3288670247) (lf 3288670247)) (node (lf 1071978770662473870) (lf 9298276023513268551766) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194287) (lf 90170020102166) (lf 16175194287) (lf 16175194287)) (lf 3506547))) (node (node (node (lf 1384583) (lf 123157382996064) (lf 1384583) (lf 1384583)) (node (lf 131404458746023) (lf 9150548926545760272430) (lf 131404458746023) (lf 131404458746023)) (node (lf 136903762043081) (lf 15235153968) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783975) (lf 8560172043696106668064) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812127763) (lf 1135009369000722437) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276715) (lf 1144046258828066928) (lf 105015911276715) (lf 105015911276715)) (node (lf 130307766132901) (lf 999895883695128588) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244301) (lf 491576) (lf 3244301) (lf 3244301))) (node (node (lf 1319057) (lf 1117018060839911524) (lf 1319057) (lf 1319057)) (node (lf 7047159881) (lf 9371954898024021098554) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 999920073085517838) (lf 909355) (lf 909355)) (lf 3490125)) (node (node (lf 1400875) (lf 9150422824656682041388) (lf 1400875) (lf 1400875)) (node (lf 1080987069898621072) (lf 8855473108646722584676) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507192074417) (lf 82467399073814) (lf 132507192074417) (lf 132507192074417)) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 963864887317676076) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 8855464070661142249516) (lf 26941055131661) (lf 26941055131661)) (node (lf 134154915823812) (lf 1022405085873045518) (lf 134154915823812) (lf 134154915823812)) (node (lf 13651122103079349665842) (lf 14899396630) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 13624254603) (lf 102258474139653) (lf 13624254603) (lf 13624254603)) (node (lf 11879702697) (lf 125356405981238) (lf 11879702697) (lf 11879702697)) (node (lf 8389402717) (lf 1044959922079203408) (lf 8389402717) (lf 8389402717)) (node (lf 2056379) (lf 122056797028388) (lf 2056379) (lf 2056379))) (node (node (lf 1253401) (lf 136348368306252) (lf 1253401) (lf 1253401)) (node (lf 1556656) (lf 1008923970718318646) (lf 1556656) (lf 1556656)) (node (lf 9076870068535266394310) (lf 9529622542) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195173) (lf 15570108476) (lf 3195173) (lf 3195173))) (node (node (lf 99517413531813) (lf 1135039056419192944) (lf 99517413531813) (lf 99517413531813)) (node (lf 42336231399437) (lf 1144031961552699468) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 972874282441244692) (lf 1941613) (lf 1941613)) (lf 3375457))) (node (node (node (lf 565253) (lf 98967723819015) (lf 565253) (lf 565253)) (node (lf 1062946280693907620) (lf 1035926882019491886) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122609976631447) (lf 1022435872735952918) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 972862187813404698) (lf 2007157) (lf 2007157))) (node (node (lf 9961448974183116652550) (lf 131950321729590) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550824099) (lf 125356405981260) (lf 12550824099) (lf 12550824099)) (node (lf 53332287299617) (lf 5682236762817187397644) (lf 53332287299617) (lf 53332287299617)) (node (lf 25636626550) (lf 11140530214) (lf 25636626550) (lf 25636626550))) (node (node (lf 221195) (lf 1117010364392734806) (lf 221195) (lf 221195)) (node (lf 11953940561512800755716) (lf 1080990361923141686) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66528037642281) (lf 999887087736193038) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522871) (lf 127556503011396) (lf 3522871) (lf 3522871))) (node (node (lf 88859811084653856798556166) (lf 8412499018511429255212) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966939847) (lf 1135043453861691468) (lf 14966939847) (lf 14966939847)) (node (lf 16980484269) (lf 1818644) (lf 16980484269) (lf 16980484269)) (lf 3391851))) (node (node (node (lf 598023) (lf 1116988374160179246) (lf 598023) (lf 598023)) (node (lf 97318524510375) (lf 8264979110216524578862) (lf 97318524510375) (lf 97318524510375)) (node (lf 66526426882073) (lf 1022431475628900388) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147495) (lf 747685502832132128) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715087) (lf 963872583764852794) (lf 10805715087) (lf 10805715087)) (node (lf 1405154423445192728) (lf 1144037462735044704) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 827491) (lf 82472767504396) (lf 827491) (lf 827491)) (node (lf 3416479) (lf 122057602334768) (lf 3416479) (lf 3416479))) (node (node (lf 2214780943) (lf 1135030259721961477) (lf 2214780943) (lf 2214780943)) (node (lf 15503909063) (lf 1144016568389828666) (lf 15503909063) (lf 15503909063)) (node (lf 136905372803241) (lf 9529917454) (lf 136905372803241) (lf 136905372803241)) (node (lf 3350935) (lf 127558113624156) (lf 3350935) (lf 3350935))) (node (node (lf 3825541157) (lf 94563100704812) (lf 3825541157) (lf 3825541157)) (node (lf 62128917192781) (lf 8855464099248444571744) (lf 62128917192781) (lf 62128917192781)) (node (lf 2089199) (lf 7231871356900223533078) (lf 2089199) (lf 2089199)) (lf 3424633))) (node (node (node (lf 1384581) (lf 125356406268004) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715651726) (lf 9298167915131978907694) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101272217) (lf 124809065988152) (lf 15101272217) (lf 15101272217)) (node (lf 2039929) (lf 7969930276531855818784) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 1144016568389681157) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078618) (lf 102259682132022) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 130307497435301) (lf 990868890009927692) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162383) (lf 13153894456) (lf 3162383) (lf 3162383))) (node (node (lf 15100813457) (lf 1135032459483644004) (lf 15100813457) (lf 15100813457)) (node (lf 15638012103) (lf 8855473085556978401338) (lf 15638012103) (lf 15638012103)) (node (lf 13355938164704931299370) (lf 127552879132686) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3408215)) (node (node (lf 3959808043) (lf 1026915279751970860) (lf 3959808043) (lf 3959808043)) (node (lf 679955) (lf 9150666050922397696102) (lf 679955) (lf 679955)) (node (lf 132507057660081) (lf 10066788374) (lf 132507057660081) (lf 132507057660081)) (lf 3473791))))) (node (node (node (node (node (lf 90119) (lf 126452897726469) (lf 90119) (lf 90119)) (node (lf 11611234467) (lf 8265105209906579554348) (lf 11611234467) (lf 11611234467)) (node (lf 14430134419) (lf 9372063014101892137072) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919390896) (lf 122058542596118) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1384601) (lf 136351522422789) (lf 1384601) (lf 1384601)) (node (lf 26941189365777) (lf 9298185929530488422446) (lf 26941189365777) (lf 26941189365777)) (node (lf 9150593986187843141784) (lf 2056252) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872496543863466033208) (lf 999920074293477408) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 151734014066692) (lf 117656804573260) (lf 151734014066692) (lf 151734014066692)) (node (lf 173726931304492) (lf 1080966172666970166) (lf 173726931304492) (lf 173726931304492)) (node (lf 9003074083391570215076) (lf 12751831052) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293461) (lf 14764703800) (lf 3293461) (lf 3293461))) (node (node (lf 12013838499) (lf 1117019159478976519) (lf 12013838499) (lf 12013838499)) (node (lf 15638077641) (lf 9298239979323086733370) (lf 15638077641) (lf 15638077641)) (node (lf 1941675) (lf 104463671148564) (lf 1941675) (lf 1941675)) (lf 3227993))) (node (node (node (lf 1597575) (lf 1035922481355735084) (lf 1597575) (lf 1597575)) (node (lf 33538393350157) (lf 9150666019036560490540) (lf 33538393350157) (lf 33538393350157)) (node (lf 48934106488855) (lf 16845488142) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 999887088541499418) (lf 2007219) (lf 2007219))) (node (node (lf 13624369291) (lf 9060319286) (lf 13624369291) (lf 13624369291)) (node (lf 16174686381) (lf 102266661601338) (lf 16174686381) (lf 16174686381)) (node (lf 16980386013) (lf 1044959922616074328) (lf 16980386013) (lf 16980386013)) (node (lf 1711436585662906428) (lf 120957285662756) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 2214797333) (lf 139647037456460) (lf 2214797333) (lf 2214797333)) (node (lf 4765294659) (lf 1135024762163740726) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 999881590177972238) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260711) (lf 14765506652) (lf 3260711) (lf 3260711))) (node (node (lf 8412490009117514285188) (lf 1135043454465704056) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939109294114947140) (lf 1135030259721961548) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501029) (lf 118753161838612) (lf 8389501029) (lf 8389501029)) (lf 3375461))) (node (node (node (lf 122887) (lf 95666437718062) (lf 122887) (lf 122887)) (node (lf 1433647) (lf 837765192095285294) (lf 1433647) (lf 1433647)) (node (lf 135804116066455) (lf 124804904976410) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114405) (lf 972881983452151834) (lf 16712114405) (lf 16712114405))) (node (node (lf 1140973581) (lf 136347495350279) (lf 1140973581) (lf 1140973581)) (node (lf 16376045746) (lf 139650057355340) (lf 16376045746) (lf 16376045746)) (node (lf 123710025212121) (lf 78074720927756) (lf 123710025212121) (lf 123710025212121)) (node (lf 1148555360443678942) (lf 8117504232420335550502) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10805797005) (lf 1144031962022789206) (lf 10805797005) (lf 10805797005)) (node (lf 56630687899719) (lf 1144046255204073526) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803303) (lf 91268994875406) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309881) (lf 14899789894) (lf 3309881) (lf 3309881))) (node (node (lf 783718705347707014) (lf 837768498280611884) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 16040648847) (lf 9298167937122211463254) (lf 16040648847) (lf 16040648847)) (node (lf 7584210991) (lf 84672461881366) (lf 7584210991) (lf 7584210991)) (lf 3408241))) (node (node (node (lf 335897) (lf 102266662068282) (lf 335897) (lf 335897)) (node (lf 131403519221927) (lf 9297996778346138517550) (lf 131403519221927) (lf 131403519221927)) (node (lf 12691900403601495359512) (lf 1022425978204897318) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523800631) (lf 972865486348288032) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940557) (lf 1008908580172857402) (lf 14026940557) (lf 14026940557)) (node (lf 1531963) (lf 1144039661758300260) (lf 1531963) (lf 1531963)) (node (lf 1859747) (lf 87970325725196) (lf 1859747) (lf 1859747)) (node (lf 3178761) (lf 114361021104176) (lf 3178761) (lf 3178761))) (node (node (lf 157231907782670) (lf 1144037459110920199) (lf 157231907782670) (lf 157231907782670)) (node (lf 5973286983) (lf 9150548933142830039098) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579047833768) (lf 122058542530574) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3162439)) (node (node (lf 11342766245) (lf 1116987273641377836) (lf 11342766245) (lf 11342766245)) (node (lf 12396644407632368042000) (lf 9298194964217533874272) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129856716849) (lf 91269531746326) (lf 62129856716849) (lf 62129856716849)) (lf 3375485)))) (node (node (node (node (lf 286731) (lf 98967590330412) (lf 286731) (lf 286731)) (node (lf 12550791339) (lf 9298122878036193493036) (lf 12550791339) (lf 12550791339)) (node (lf 14832836805) (lf 1022431474018287628) (lf 14832836805) (lf 14832836805)) (node (lf 958547) (lf 108861718052886) (lf 958547) (lf 958547))) (node (node (lf 1138699) (lf 138550545711109) (lf 1138699) (lf 1138699)) (node (lf 62125695672361) (lf 9150666020136072118318) (lf 62125695672361) (lf 62125695672361)) (node (lf 190221686292554) (lf 15235317828) (lf 190221686292554) (lf 190221686292554)) (node (lf 136905708437736) (lf 127554087092256) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 5838659603) (lf 125353386082380) (lf 5838659603) (lf 5838659603)) (node (lf 12819325103) (lf 117653516156982) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798886) (lf 118756651761676) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408159) (lf 13153894460) (lf 3408159) (lf 3408159))) (node (node (lf 1351717) (lf 1135033558995271782) (lf 1351717) (lf 1351717)) (node (lf 630859) (lf 9372080998813587701818) (lf 630859) (lf 630859)) (node (lf 1958059) (lf 10334978068) (lf 1958059) (lf 1958059)) (lf 3359067))) (node (node (node (lf 1335443) (lf 1135001672419213317) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 9372062976718496792620) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104419557713690646) (lf 127558583386132) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2056419) (lf 91269800181786) (lf 2056419) (lf 2056419))) (node (node (lf 9887797105876965343236) (lf 123154362794038) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 1035930180957028410) (lf 1466419) (lf 1466419)) (node (lf 17114603743) (lf 15235514460) (lf 17114603743) (lf 17114603743)) (node (lf 139105000128748) (lf 999895885439959078) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 5972959257) (lf 1026938371710943318) (lf 5972959257) (lf 5972959257)) (node (lf 13624729795) (lf 1135030259721961526) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243913) (lf 7674539167076483022862) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457327) (lf 7969930296323065118788) (lf 3457327) (lf 3457327))) (node (node (lf 1368103) (lf 1144050653854679160) (lf 1368103) (lf 1368103)) (node (lf 14966989003) (lf 1135032458745249868) (lf 14966989003) (lf 14966989003)) (node (lf 8389500973) (lf 114361960628244) (lf 8389500973) (lf 8389500973)) (lf 3359079))) (node (node (node (lf 1171591) (lf 1008901982968873006) (lf 1171591) (lf 1171591)) (node (lf 25841409253391) (lf 1035923578652377134) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076770979996205891734) (lf 15234973722) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072821) (lf 114359544709146) (lf 2072821) (lf 2072821))) (node (node (lf 2214731789) (lf 139646903238710) (lf 2214731789) (lf 2214731789)) (node (lf 31339772796967) (lf 1135024765922148438) (lf 31339772796967) (lf 31339772796967)) (node (lf 123710025113761) (lf 792710503452540940) (lf 123710025113761) (lf 123710025113761)) (node (lf 9408965512754617893054) (lf 14899527718) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10738679948) (lf 1035951066443415557) (lf 10738679948) (lf 10738679948)) (node (lf 98531217821732469624815622) (lf 963872580610654266) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915945) (lf 8560081961807954444302) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473723) (lf 120960238452816) (lf 3473723) (lf 3473723))) (node (node (lf 1035923583015338118) (lf 1026919682630516780) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071971074081079438) (lf 9298194958719975735382) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175194343) (lf 8117288050842128351254) (lf 16175194343) (lf 16175194343)) (lf 3359091))) (node (node (node (lf 1106053) (lf 12080218119) (lf 1106053) (lf 1106053)) (node (lf 96218744414351) (lf 1080959575597350958) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711885015) (lf 1022431476434206768) (lf 16711885015) (lf 16711885015)) (node (lf 17114800375) (lf 122058542678048) (lf 17114800375) (lf 17114800375))) (node (node (lf 1204243) (lf 1080966174210916410) (lf 1204243) (lf 1204243)) (node (lf 1414163272302936090) (lf 1144040761269928038) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 107598678076773038304280612) (lf 90169349013516) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293449) (lf 14899609648) (lf 3293449) (lf 3293449))) (node (node (lf 1297089471455625232) (lf 1035953267681312868) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047028805) (lf 8855446063959214129210) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 8117504219226196017166) (lf 892971) (lf 892971)) (lf 3375437)) (node (node (lf 15637749925) (lf 7896044227642150830124) (lf 15637749925) (lf 15637749925)) (node (lf 16174948497) (lf 9298276029010826690656) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510795824) (lf 999895884366217238) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94566926090284) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 9298167914032467279916) (lf 1417261) (lf 1417261)) (node (lf 1098999269854691524) (lf 15234859020) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 811091) (lf 999920073622388758) (lf 811091) (lf 811091))) (node (node (lf 9597722763) (lf 139650057355269) (lf 9597722763) (lf 9597722763)) (node (lf 11216124826914660876304) (lf 12080218166) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 190221015138330) (lf 15235334214) (lf 190221015138330) (lf 190221015138330)) (node (lf 136905574121688) (lf 999895885305741348) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 963853893275631750) (lf 131950321729612) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 139650796044462) (lf 136347495530550) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108608413863) (lf 675618010907705358) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211553) (lf 122060555386940) (lf 3211553) (lf 3211553))) (node (node (lf 95119098552483) (lf 1117024657037197319) (lf 95119098552483) (lf 95119098552483)) (node (lf 1663115) (lf 1080981565829988428) (lf 1663115) (lf 1663115)) (node (lf 2056363) (lf 11006148628) (lf 2056363) (lf 2056363)) (lf 3490139))) (node (node (node (lf 106501) (lf 1144008872278605868) (lf 106501) (lf 106501)) (node (lf 130304007577741) (lf 98967724064814) (lf 130304007577741) (lf 130304007577741)) (node (lf 122610110881943) (lf 1022405086409916438) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 96767358402586) (lf 1859763) (lf 1859763))) (node (node (lf 774698310208405636) (lf 126452763508790) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550840499) (lf 1144016572014116922) (lf 12550840499) (lf 12550840499)) (node (lf 53332555800657) (lf 15570108515) (lf 53332555800657) (lf 53332555800657)) (node (lf 2089087) (lf 936839987327336486) (lf 2089087) (lf 2089087))) (node (node (lf 14563942553) (lf 1080981567239487574) (lf 14563942553) (lf 14563942553)) (node (lf 55530505183301) (lf 1117018059967332406) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642341) (lf 855771899660337166) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309873) (lf 118760409858116) (lf 3309873) (lf 3309873))) (node (node (lf 56628003266595) (lf 783720896786710572) (lf 56628003266595) (lf 56628003266595)) (node (lf 16040845521) (lf 1117024657037197388) (lf 16040845521) (lf 16040845521)) (node (lf 16175177901) (lf 13959299092) (lf 16175177901) (lf 16175177901)) (lf 3539303))) (node (node (node (lf 139271) (lf 1035923580867362862) (lf 139271) (lf 139271)) (node (lf 11142328842871013457934) (lf 1144009971319881774) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 53332287348809) (lf 15235022880) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007221) (lf 14899429402) (lf 2007221) (lf 2007221))) (node (node (lf 5436088337) (lf 102259682131975) (lf 5436088337) (lf 5436088337)) (node (lf 11437512780695877238806) (lf 1080987067951743072) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1013431976714698912) (lf 6051207673089068548108) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3285391) (lf 122057602302000) (lf 3285391) (lf 3285391))) (node (node (lf 14765260940) (lf 1080987064931844192) (lf 14765260940) (lf 14765260940)) (node (lf 14430036163) (lf 1080966172667117626) (lf 14430036163) (lf 14430036163)) (node (lf 136904835899593) (lf 936826793187803150) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244349) (lf 14899937368) (lf 3244349) (lf 3244349))) (node (node (lf 3825541159) (lf 1135006073687605292) (lf 3825541159) (lf 3825541159)) (node (lf 1712209) (lf 9372062999808240975958) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 6494001593950499291158) (lf 17114718439) (lf 17114718439)) (lf 3252619))) (node (node (node (lf 1646727) (lf 125356405981189) (lf 1646727) (lf 1646727)) (node (lf 7010555477762724118670) (lf 9298122879135705120814) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 136903762043033) (lf 16845766704) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114783959) (lf 107762877497376) (lf 17114783959) (lf 17114783959))) (node (node (lf 3422740499) (lf 1135009369605242938) (lf 3422740499) (lf 3422740499)) (node (lf 105015911276699) (lf 1135043457619820664) (lf 105015911276699) (lf 105015911276699)) (node (lf 134705812644037) (lf 96766418878476) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260685) (lf 1556536) (lf 3260685) (lf 3260685))) (node (node (lf 15100813457) (lf 1117018060974129252) (lf 15100813457) (lf 15100813457)) (node (lf 13490512069) (lf 8855464078357723643962) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 120955809267726) (lf 811083) (lf 811083)) (lf 3244369)) (node (node (lf 3154485291) (lf 9297996777246626889772) (lf 3154485291) (lf 3154485291)) (node (lf 1728595) (lf 9150666049822886068324) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 936831191234314262) (lf 132507191877809) (lf 132507191877809)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 1008900883457245228) (lf 1597573) (lf 1597573)) (node (lf 33538124898341) (lf 9150611975841031946284) (lf 33538124898341) (lf 33538124898341)) (node (lf 134155184259268) (lf 1022413881966198798) (lf 134155184259268) (lf 134155184259268)) (node (lf 2023669) (lf 127553416003606) (lf 2023669) (lf 2023669))) (node (node (lf 10403045515) (lf 102263507337270) (lf 10403045515) (lf 10403045515)) (node (lf 11879702673) (lf 131953475846198) (lf 11879702673) (lf 11879702673)) (node (lf 8389369933) (lf 13959454800) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 11006345252) (lf 2072701) (lf 2072701))) (node (node (lf 1677910037) (lf 136348502523980) (lf 1677910037) (lf 1677910037)) (node (lf 1556640) (lf 1026938369496236086) (lf 1556640) (lf 1556640)) (node (lf 9076870068535266394278) (lf 6124994650483552600078) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227941) (lf 13154893892) (lf 3227941) (lf 3227941))) (node (node (lf 125905692598437) (lf 1135039055815114759) (lf 125905692598437) (lf 125905692598437)) (node (lf 51132727140421) (lf 1026943867054456908) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194661) (lf 990888681219162132) (lf 7584194661) (lf 7584194661)) (lf 3408225))) (node (node (node (lf 1155205) (lf 98967724548142) (lf 1155205) (lf 1155205)) (node (lf 8707655931444491223180) (lf 1080962878293278766) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 118211661586583) (lf 1044959918186889238) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389599349) (lf 122056125906970) (lf 8389599349) (lf 8389599349))) (node (node (lf 11745239183) (lf 131948911968263) (lf 11745239183) (lf 11745239183)) (node (lf 12550824083) (lf 126455917625420) (lf 12550824083) (lf 12550824083)) (node (lf 1585320401323098192) (lf 5903597691702104670220) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 25636626542) (lf 11140562982) (lf 25636626542) (lf 25636626542))) (node (node (lf 483355) (lf 1135024762163740677) (lf 483355) (lf 483355)) (node (lf 15369543875) (lf 1117019159478976566) (lf 15369543875) (lf 15369543875)) (node (lf 108807751456828358694338600) (lf 87970459942926) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178809) (lf 8117504250012521594950) (lf 3178809) (lf 3178809))) (node (node (lf 88859811120685952419553286) (lf 8855220876281263800364) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13624729743) (lf 1144050653250650188) (lf 13624729743) (lf 13624729743)) (node (lf 1135039063399366828) (lf 15570108436) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3457387))) (node (node (node (lf 335877) (lf 1135002772669693998) (lf 335877) (lf 335877)) (node (lf 105015240155307) (lf 8412553062806469427246) (lf 105015240155307) (lf 105015240155307)) (node (lf 66526963769417) (lf 1044959919126413348) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147479) (lf 8560036935707285307424) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456911) (lf 963872580610506759) (lf 11879456911) (lf 11879456911)) (node (lf 1405189058262908952) (lf 1035953270701211748) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 843875) (lf 6493947545257412608012) (lf 843875) (lf 843875)) (node (lf 3449251) (lf 11811651632) (lf 3449251) (lf 3449251))) (node (node (lf 1812127759) (lf 1135030260326170720) (lf 1812127759) (lf 1812127759)) (node (lf 8486466154191170060422) (lf 8265105217603160948794) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063176) (lf 9529950222) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3547567) (lf 15571075176) (lf 3547567) (lf 3547567))) (node (node (lf 7046766629) (lf 963864884029079596) (lf 7046766629) (lf 7046766629)) (node (lf 53331750395921) (lf 9150612004428334268512) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718383) (lf 7305658333195195957270) (lf 17114718383) (lf 17114718383)) (lf 3449251))) (node (node (node (lf 1646725) (lf 126455917625349) (lf 1646725) (lf 1646725)) (node (lf 8781505959783715618958) (lf 9371954891426951331886) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711885001) (lf 127558583386168) (lf 16711885001) (lf 16711885001)) (node (lf 66528305946681) (lf 8560226086891635212320) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013756563) (lf 1144016568860000314) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998013082) (lf 963872580610506806) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9003074085041039229124) (lf 9395699724) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178773) (lf 13288128568) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 1144039658604183652) (lf 1335331) (lf 1335331)) (node (lf 14027399365) (lf 9150620990736868098106) (lf 14027399365) (lf 14027399365)) (node (lf 1958125) (lf 747680004065902612) (lf 1958125) (lf 1958125)) (lf 3424599)) (node (node (lf 3154468875) (lf 1080958476085723180) (lf 3154468875) (lf 3154468875)) (node (lf 1761491) (lf 9298240003512342544486) (lf 1761491) (lf 1761491)) (node (lf 132506789224625) (lf 10066821142) (lf 132506789224625) (lf 132506789224625)) (lf 3506559))))) (node (node (node (node (node (lf 155655) (lf 139647037456389) (lf 155655) (lf 155655)) (node (lf 12550774955) (lf 8412679162496524402732) (lf 12550774955) (lf 12550774955)) (node (lf 14832836819) (lf 9372081028500401651824) (lf 14832836819) (lf 14832836819)) (node (lf 1085498367650955440) (lf 12751912982) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1646745) (lf 136351522529400) (lf 1646745) (lf 1646745)) (node (lf 62125695688749) (lf 8855473078959908634670) (lf 62125695688749) (lf 62125695688749)) (node (lf 6241804363) (lf 15235530942) (lf 6241804363) (lf 6241804363)) (node (lf 136905775456473) (lf 120957017227296) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 151734215417860) (lf 123154228576332) (lf 151734215417860) (lf 151734215417860)) (node (lf 173731159187514) (lf 1116994970222805046) (lf 173731159187514) (lf 173731159187514)) (node (lf 1892455) (lf 107761535320076) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 1818680) (lf 3326229) (lf 3326229))) (node (node (lf 11476983971) (lf 1117019160485757030) (lf 11476983971) (lf 11476983971)) (node (lf 15638143177) (lf 9372026955618059157562) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 122055857192980) (lf 1958115) (lf 1958115)) (lf 3277145))) (node (node (node (lf 1204363) (lf 1080958477495304236) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 9298239971626505338924) (lf 33538124849165) (lf 33538124849165)) (node (lf 47834326425623) (lf 15234170900) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023651) (lf 87971265249306) (lf 2023651) (lf 2023651))) (node (node (lf 7453250302387237781643) (lf 117656670355510) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686377) (lf 963872586918969402) (lf 16174686377) (lf 16174686377)) (node (lf 2072797) (lf 15235481688) (lf 2072797) (lf 2072797)) (node (lf 1711436585126035516) (lf 14899511332) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 3825410069) (lf 1008923973201428566) (lf 3825410069) (lf 3825410069)) (node (lf 13356277955) (lf 1026943867054456886) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 82472901722126) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359023) (lf 1818814) (lf 3359023) (lf 3359023))) (node (node (lf 8412526037914533249156) (lf 1135043454599921784) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939109294114947084) (lf 1144037459110920268) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693645) (lf 120952453529620) (lf 7315693645) (lf 7315693645)) (lf 3391845))) (node (node (node (lf 188423) (lf 95666571935790) (lf 188423) (lf 188423)) (node (lf 26941189349415) (lf 95662612332590) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798002144061571270) (lf 1022431474957811738) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2040053) (lf 990896381961666586) (lf 2040053) (lf 2040053))) (node (node (lf 2214731791) (lf 136348502523958) (lf 2214731791) (lf 2214731791)) (node (lf 134152566751396) (lf 1008923976355545174) (lf 134152566751396) (lf 134152566751396)) (node (lf 123710025212113) (lf 675616911396077580) (lf 123710025212113) (lf 123710025212113)) (node (lf 1148555360443678910) (lf 114360350015526) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14832378011) (lf 1144031962157006934) (lf 14832378011) (lf 14832378011)) (node (lf 56630687883331) (lf 1135043453861691446) (lf 56630687883331) (lf 56630687883331)) (node (lf 132506789404873) (lf 792711603501269006) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359035) (lf 127556637229126) (lf 3359035) (lf 3359035))) (node (node (lf 8486285992611741450374) (lf 98967589847084) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040845455) (lf 9371954913417183887446) (lf 16040845455) (lf 16040845455)) (node (lf 8523735143) (lf 720658407509721110) (lf 8523735143) (lf 8523735143)) (lf 3441009))) (node (node (node (lf 598041) (lf 102266661453831) (lf 598041) (lf 598041)) (node (lf 105015240155279) (lf 9371783754641110941742) (lf 105015240155279) (lf 105015240155279)) (node (lf 12691900407449987383320) (lf 1022431475763118118) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 7986798679) (lf 1044923081459957792) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879587985) (lf 1026922978548154426) (lf 11879587985) (lf 11879587985)) (node (lf 33539064487979) (lf 1080990366486626406) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 7231862344203410636812) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 8560262124484747264048) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 1144037459715145824) (lf 1318945) (lf 1318945)) (node (lf 7047028807) (lf 9298122885732774887482) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052578913616040) (lf 12751847438) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3260743)) (node (node (lf 11879653543) (lf 1135001672419295276) (lf 11879653543) (lf 11879653543)) (node (lf 12396716465226405969936) (lf 9150666047623862812768) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129454063665) (lf 792716001547780118) (lf 62129454063665) (lf 62129454063665)) (lf 3391869)))) (node (node (node (node (lf 548875) (lf 94566925910060) (lf 548875) (lf 548875)) (node (lf 12550758563) (lf 8412724198492798189612) (lf 12550758563) (lf 12550758563)) (node (lf 16443482329) (lf 1022435872064864268) (lf 16443482329) (lf 16443482329)) (node (lf 958515) (lf 114359276273686) (lf 958515) (lf 958515))) (node (node (lf 1006739467) (lf 138550545784956) (lf 1006739467) (lf 1006739467)) (node (lf 62125695672337) (lf 9298239972726016966702) (lf 62125695672337) (lf 62125695672337)) (node (lf 190221686292506) (lf 1022431477910601798) (lf 190221686292506) (lf 190221686292506)) (node (lf 136905708437720) (lf 855775199671664676) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5838921751) (lf 126450682920965) (lf 5838921751) (lf 5838921751)) (node (lf 17114325179) (lf 123151745384502) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563297027211302) (lf 120955675049996) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3490079) (lf 13288128572) (lf 3490079) (lf 3490079))) (node (node (lf 10773096719422698307588) (lf 1144040758250029158) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 614467) (lf 1008923970718318668) (lf 614467) (lf 614467)) (node (lf 1859787) (lf 87964688580628) (lf 1859787) (lf 1859787)) (lf 3391835))) (node (node (node (lf 1597587) (lf 1135001673023848492) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 9372080991117006307372) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104419007622332438) (lf 1859604) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056403) (lf 855780696558796826) (lf 2056403) (lf 2056403))) (node (node (lf 9887797121270329483268) (lf 125353251864630) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3959873587) (lf 1080966177230815290) (lf 3959873587) (lf 3959873587)) (node (lf 17114587351) (lf 1818723) (lf 17114587351) (lf 17114587351)) (node (lf 139105000128732) (lf 8560081975002093977638) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 5973155865) (lf 1026938371845161046) (lf 5973155865) (lf 5973155865)) (node (lf 14161600707) (lf 1144037459110920246) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243881) (lf 999883789201260558) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211569) (lf 8560226106682844512324) (lf 3211569) (lf 3211569))) (node (node (lf 30239724216359) (lf 1144052852743716988) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027415695) (lf 1144039658134208588) (lf 14027415695) (lf 14027415695)) (node (lf 7315497005) (lf 1556500) (lf 7315497005) (lf 7315497005)) (lf 3408231))) (node (node (node (lf 1237127) (lf 1008901983103090734) (lf 1237127) (lf 1237127)) (node (lf 61026049777679) (lf 1080959575597170734) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061472918) (lf 16845586458) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549813) (lf 118757591285786) (lf 16980549813) (lf 16980549813))) (node (node (lf 3288473613) (lf 139647037456438) (lf 3288473613) (lf 3288473613)) (node (lf 31339772698647) (lf 1144031965176905814) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709890961617) (lf 882782497342128140) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162371) (lf 127554489745446) (lf 3162371) (lf 3162371))) (node (node (lf 14765260954) (lf 1035951068523839584) (lf 14765260954) (lf 14765260954)) (node (lf 14430052551) (lf 1008908577555447866) (lf 14430052551) (lf 14430052551)) (node (lf 136905372803301) (lf 96766553096206) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506491) (lf 14899871824) (lf 3506491) (lf 3506491))) (node (node (lf 1384489) (lf 1035926881885274156) (lf 1384489) (lf 1384489)) (node (lf 1071978771065159822) (lf 9150666042126304673878) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114734831) (lf 999887088273063958) (lf 17114734831) (lf 17114734831)) (lf 3391859))) (node (node (node (lf 1187975) (lf 12080701516) (lf 1187975) (lf 1187975)) (node (lf 105015105904783) (lf 1135002771931103278) (lf 105015105904783) (lf 105015105904783)) (node (lf 14564384921) (lf 122057602654256) (lf 14564384921) (lf 14564384921)) (node (lf 16712130791) (lf 12751994912) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 1116994971095728186) (lf 1543675923) (lf 1543675923)) (node (lf 11584825526706189451290) (lf 1117024661063794800) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 107598678076771388835266596) (lf 855775198061051916) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326217) (lf 127555160834096) (lf 3326217) (lf 3326217))) (node (node (lf 1319065) (lf 1080989263820882020) (lf 1319065) (lf 1319065)) (node (lf 5973352521) (lf 9150593969139103825978) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 114358739402766) (lf 909411) (lf 909411)) (lf 3440973)) (node (node (lf 15637815465) (lf 8264979109117012951084) (lf 15637815465) (lf 15637815465)) (node (lf 132506252353737) (lf 9372063005305799114848) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312604388730732592) (lf 8560081966206000955414) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3506557)))) (node (node (node (node (lf 1138821) (lf 94567060308012) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 9371954890327439704108) (lf 26941055131685) (lf 26941055131685)) (node (lf 120960776290500) (lf 1022399588314824718) (lf 120960776290500) (lf 120960776290500)) (node (lf 811059) (lf 120956346138646) (lf 811059) (lf 811059))) (node (node (lf 10403029131) (lf 139650057412734) (lf 10403029131) (lf 10403029131)) (node (lf 11879702701) (lf 117659824472118) (lf 11879702701) (lf 11879702701)) (node (lf 1810525) (lf 1022435876628267088) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 96768029491236) (lf 2072827) (lf 2072827))) (node (node (lf 117657945956486) (lf 131950455947340) (lf 117657945956486) (lf 117657945956486)) (node (lf 12819243169) (lf 138546787221558) (lf 12819243169) (lf 12819243169)) (node (lf 131407143297191) (lf 792711602964168718) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244321) (lf 14764703804) (lf 3244321) (lf 3244321))) (node (node (lf 99517413499043) (lf 1117024658043895920) (lf 99517413499043) (lf 99517413499043)) (node (lf 51132727140427) (lf 1117010363385823308) (lf 51132727140427) (lf 51132727140427)) (node (lf 1663147) (lf 11140382740) (lf 1663147) (lf 1663147)) (lf 3539291))) (node (node (node (lf 172037) (lf 1144008871808172039) (lf 172037) (lf 172037)) (node (lf 130303739076749) (lf 963869287981432878) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441649815) (lf 124804636540950) (lf 119311441649815) (lf 119311441649815)) (node (lf 1728691) (lf 84666422329370) (lf 1728691) (lf 1728691))) (node (node (lf 1171471) (lf 126452897726518) (lf 1171471) (lf 1171471)) (node (lf 12148170915) (lf 117659824472140) (lf 12148170915) (lf 12148170915)) (node (lf 53332555800609) (lf 15571116136) (lf 53332555800609) (lf 53332555800609)) (node (lf 210015244697710) (lf 990883183661088806) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 118757994471574) (lf 1080981567373705302) (lf 118757994471574) (lf 118757994471574)) (node (lf 11953832472922519257092) (lf 1135032458745249846) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500738633) (lf 7674566188674247294990) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408183) (lf 120959433146436) (lf 3408183) (lf 3408183))) (node (node (lf 56628540203047) (lf 6862972516317008347180) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966988943) (lf 1135039055815114828) (lf 14966988943) (lf 14966988943)) (node (lf 16980484325) (lf 14496235540) (lf 16980484325) (lf 16980484325)) (lf 3178857))) (node (node (node (lf 204807) (lf 1080959577006932014) (lf 204807) (lf 204807)) (node (lf 11142328842871013425166) (lf 837765193303277614) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 66526963769431) (lf 16845635616) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023543) (lf 127553684439066) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 102263641702458) (lf 5436219409) (lf 5436219409)) (node (lf 66524279136297) (lf 1117015864970772576) (lf 66524279136297) (lf 66524279136297)) (node (lf 1013431976446263456) (lf 6124994649384040972300) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293443) (lf 1044931877552980016) (lf 3293443) (lf 3293443))) (node (node (lf 2214813719) (lf 1117015861816655968) (lf 2214813719) (lf 2214813719)) (node (lf 15503777987) (lf 1116994970222952506) (lf 15503777987) (lf 15503777987)) (node (lf 136904835899561) (lf 972855590743638030) (lf 136904835899561) (lf 136904835899561)) (node (lf 3277117) (lf 127557845188696) (lf 3277117) (lf 3277117))) (node (node (lf 7046766631) (lf 1144013272942362668) (lf 7046766631) (lf 7046766631)) (node (lf 53331750395977) (lf 9372081014206750490710) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958119) (lf 747680005273993238) (lf 1958119) (lf 1958119)) (lf 3375481))) (node (node (node (lf 1187973) (lf 125356406251620) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715651750) (lf 8855446057362144362542) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101272265) (lf 124807857881144) (lf 15101272265) (lf 15101272265)) (node (lf 16577781975) (lf 7674737335355692335136) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403111059) (lf 1135009369000722439) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 1144050656874578040) (lf 105015911211163) (lf 105015911211163)) (node (lf 134705812644005) (lf 882782497342423052) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293453) (lf 936856480001851448) (lf 3293453) (lf 3293453))) (node (node (lf 1843361) (lf 1135032458745249797) (lf 1843361) (lf 1843361)) (node (lf 14027399367) (lf 9150611983537613340730) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 1044957168870948878) (lf 811051) (lf 811051)) (lf 3260753)) (node (node (lf 3959791659) (lf 963864884029259820) (lf 3959791659) (lf 3959791659)) (node (lf 712787) (lf 9372026978707803340900) (lf 712787) (lf 712787)) (node (lf 132507057856721) (lf 972859988790149142) (lf 132507057856721) (lf 132507057856721)) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 1008900883591462956) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 9298185928430976794668) (lf 24741897609229) (lf 24741897609229)) (node (lf 134155184308420) (lf 1022425976594284558) (lf 134155184308420) (lf 134155184308420)) (node (lf 2056437) (lf 855771900465643546) (lf 2056437) (lf 2056437))) (node (node (lf 11476787339) (lf 102258474139655) (lf 11476787339) (lf 11476787339)) (node (lf 16174686383) (lf 136351522422838) (lf 16174686383) (lf 16174686383)) (node (lf 68725987057741) (lf 15235416144) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329235005) (lf 12752027684) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 2214797335) (lf 138547391594572) (lf 2214797335) (lf 2214797335)) (node (lf 12752126112) (lf 1035945568885194806) (lf 12752126112) (lf 12752126112)) (node (lf 8781695141208057757862) (lf 855766402102116366) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260709) (lf 13289111622) (lf 3260709) (lf 3260709))) (node (node (lf 125906229469349) (lf 1135039056553410672) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535388872717) (lf 1035951066443415628) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389533805) (lf 122057602236436) (lf 8389533805) (lf 8389533805)) (lf 3473761))) (node (node (node (lf 1351813) (lf 95661135872005) (lf 1351813) (lf 1351813)) (node (lf 1062946280693907596) (lf 1116991675312308270) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135804653068487) (lf 15234940950) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121131109) (lf 10335223834) (lf 8121131109) (lf 8121131109))) (node (node (lf 11745222795) (lf 131950455947318) (lf 11745222795) (lf 11745222795)) (node (lf 837768498751226002) (lf 131953475846220) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1585320401323098144) (lf 639588116658765836) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 210015244697710) (lf 990896382766972966) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 12550627475) (lf 1135024762768031830) (lf 12550627475) (lf 12550627475)) (node (lf 15369576645) (lf 1135033558256894006) (lf 15369576645) (lf 15369576645)) (node (lf 132506789404901) (lf 90169483231246) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211577) (lf 114362497499206) (lf 3211577) (lf 3211577))) (node (node (lf 96218610196643) (lf 9150368781461153497132) (lf 96218610196643) (lf 96218610196643)) (node (lf 14966939791) (lf 1144052852273938508) (lf 14966939791) (lf 14966939791)) (node (lf 1957999) (lf 855768601662275606) (lf 1957999) (lf 1957999)) (lf 3506539))) (node (node (node (lf 204817) (lf 1144009971924451374) (lf 204817) (lf 204817)) (node (lf 97318524510351) (lf 8486340039101441851438) (lf 97318524510351) (lf 97318524510351)) (node (lf 66526963769369) (lf 15235055652) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147447) (lf 91270202834976) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940559) (lf 963872583899070522) (lf 14026940559) (lf 14026940559)) (node (lf 11511308765289750265880) (lf 1080989266974998628) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1876195) (lf 84671790792716) (lf 1876195) (lf 1876195)) (node (lf 3482023) (lf 12752126000) (lf 3482023) (lf 3482023))) (node (node (lf 157232310468630) (lf 1135030260460388448) (lf 157232310468630) (lf 157232310468630)) (node (lf 1646665) (lf 8412679170193105797178) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063144) (lf 936853185627815950) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3227973)) (node (node (lf 3825606697) (lf 1008900880973873196) (lf 3825606697) (lf 3825606697)) (node (lf 62127843418129) (lf 9298185957018279116896) (lf 62127843418129) (lf 62127843418129)) (node (lf 1958063) (lf 7674593214670058078230) (lf 1958063) (lf 1958063)) (lf 3473785))) (node (node (node (lf 1253521) (lf 126455917879398) (lf 1253521) (lf 1253521)) (node (lf 8781505959233624260750) (lf 8486529190285791756334) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711884953) (lf 1859640) (lf 16711884953) (lf 16711884953)) (node (lf 66527500640313) (lf 114359947362336) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161240211) (lf 1144016568389681159) (lf 14161240211) (lf 14161240211)) (node (lf 1126002723126591642) (lf 1008908577555300406) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9003074085041039229092) (lf 122055186415628) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195157) (lf 990906273405468728) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 1144039658738401380) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 9298194943326812946490) (lf 14564270277) (lf 14564270277)) (node (lf 1941731) (lf 792716001010696212) (lf 1941731) (lf 1941731)) (lf 3473751)) (node (node (lf 3959775267) (lf 1116987273641558060) (lf 3959775267) (lf 3959775267)) (node (lf 1728707) (lf 9372026979807314968678) (lf 1728707) (lf 1728707)) (node (lf 1085498367919587536) (lf 936853186164686870) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p31921 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9e1ad810f15951b7e2f587e70fd21f12129cffb04a51b667b187c28d67168c7fe85eb0e4e1fd43e14253817e2ba41298ae10db22b042ce84db0d363a4c3fd86df0e5a1fdc36d87bb09c2170c0df81ad071a15ec0f985990f122bd42dd86b313a53f2e1fb810f085d1e261c68f668db3094c570859d1d260e242c18ac10db23d9c57a46d98c9a1a6c35646b39ffa1e22129c69b1d261fcc37187c3017e2ba42e182530712160c56085a10db2148c2f483db15ae19447b38af509421aca7b3c7f70db61e3c3f986e30fca1274350860d09191b6627086d884a73a4c3fc86dd0efa1ce40d6825306860d6c5658a9f021e0b5430c842e817f170c0d684dd0cc23a4c3fc86dd0f62143405f852509be2b82749c5c30d7102fe05f866109ba170c0d6850d0a1e148c292834315c21b64129c1bf0432274c2d185c30d721fcc3fd86e30dbe1f0c39682530f130c3451f46d98b063fba05fc6610a0e170c0df81ad1116221c36c86350c6e3d9c0c482bd08c6079c106827b017e00cc3c486dd0ff21ae23c4c39309ba1ec4286850f0a4a0d0c570833d06611b66330869b035a0be4243c5c303e6081c10689d3147e0a1c7ee446383120732168c49502720c02129c1bf035a08644e981f5050e17b412983d5016e0f3210cc4df0b723f2a0dfc1bf15ea08642d58ac084e73f8c3f942198afa161c7f881e903ca06fc57a8fe90bb62bdc7fd81e7039e16fc2c681ad0d721fcc3fb87f90dc61b6c36e87e50f761f3c39c86a30d4208ec4e98fef15c2136c13982ad0c362a7c16882d502420b8c3a286d90f12121c24d83f70af62b5c5658463043208742348e9284e715f42c385890b1a3fc40f481e5037e2bd47f485bf0bb62bdc7fd86b90fe61b8c3f286a303ce08ec4e9830315621fec36f872d035a0be41398a3f1ffa3faa7f4c63b0c8213fc57041bf837e222c2eb85df039906fe7f58ff1037e28fc54f81c115d219a40f281e91fd22b8426d85bf035a4004802900b8a1a402639590078fba1ec2802cff10b7e16342be81ad1ffa39cc4e9500383f609427fec1f5050e09427f8cffd1fe1400629185251fd22b827ffc58d0b120be27b4cf690af51dfe3d987cb0efd3ff6122888b0bae072a7fdc665153d3f7635f8fdd04a13fe62bd87930f961ef27fbc2af05d13fd60fd8ff3855e0bc27f8c5df147d3fbe32884fe9fdb176c57b4fe98b0e15f47f44feb8ba22bba7afc4a11ebd3fa632584fe9fcf12341d3878d0fea1db27f2c78d1fc71fd43f24fe18d7e3f7412b4fdf8f961cb27eec72d0f961fea7edc1c50bb207227ecc051038a17647de4fd785c201ac7eac7430a231f04375426580a2144413281c6859700fc0f28181034d0b06160862505953f4e02881e704c2071202ec06100ba02440554e81856a0be273ec62b0c6e111a73dce7d1d020dc473d4e7d86e60dbc73e4fd18a2a0dec7e2451789c2145c2cc4fcf830206927e6c655058939ce0f381e5047539c67388e7306d239f2738c37106da39c27e5c69b040e16627e2c0511f893f260ef82da8003003400081db031d3f1e3f1872e9f8b0724018835c9f87014c1bd808a9f833a342f38e7e9f7f138434c86730c711c6e3f1871a9f7301447dc4fbd83ca01440c081c89f7709847db4fb98392006c0454fb780a2079c0e547658fc21d927dac6990cda3ec27d9c7470e9e1b8c37087e50f2a123c248860d0ad61aa27d8c5dd06221b1a7d7c6970b6e192c3564fad8d2e129432186ae9f57199435f4fa9870a022a7d3c7d10fba1d2a7d2c7f50e8d3e8e157866505e23e867c886b89f3f3e2c25e4f9d8db61fda7bdc69b1ef53e6e15a82c89eef137c27e4bff8272053a3a4cf7717f61d245ff4f99894e1aba3a4c74917fa2dee2538b7a9f173d8c3cd4f61856a0b125f9c10f02bd2dee3218a238d2e1aba3a4cf6116f63e6437187e51f361fdc36d87491f3e183c31d864115ce2fcc5118f8b0d4e15b41744a2386063e745114f9f9f161a9435083030b4a288c5738bf30c923e760d082ca9f371aec35e860b0ad23e2c3504f998e8e1fcc7cbc6bb0d7a184c2b98f75827a0bc27b0cf610fca1b8c3f986bb0cca2cea7b0cf751ec23e2c09c8f970c16183435d87f70db61e3c2474f618d360bfc1038a231f163d827cbc1391f161a842b4856b0d7a3e563fb86db0f1e12427c9c6bb0d7a182c2b486a29f231fdc7c6c7e90e913e0e25386b29eef3e345bd8f8317fa1a5c57382b50c9e3e442c28f7705f13e467c18bfd1f1f1a5c3564f8d827a2ffc32c86bb1f1a1fdc36d878f1ee62ec27c6cbff0cb21aec3fb86db0e923e0c5fe8697092e193435985bb144607dc17882af16753e0e7c18f8b893e2ec27c1cbff0cb23e0c7c4c7e51f0f1b8c3f986ba9f0b1a6c17c4f838c7a1a842d58bb09f030e042b24f7f8f1a1e3c37186db0fca1fdc7bec6a10ad21ada7bdc20705f93dde7bb8bb09ef304f40fd848f0c320bc27bbcbff0cb21aec3fb86db0f1e12641c68491027a2dec1868bff0cb21aec3fb86db0f1e0e34248813d16f61a6c09c8a871ee2288c10382ff1eeb0ad45734f73871a12427b8c6bb0fee1b6c3c7838d0b5e3dbc30a848c9edf172c0fa8f6d8d723dae2bd87f71ed31fa43dd4f67857607227b2c13d05d93d8e3fa87f29ec316b4350863b058a2b9a7afc64d0d65157e0fd81f7137d15762ae80890abd) (ReplayFast.packedGroup 6 0x1f54374806aa12f0fa4832d06500d541a60359069031d42563d487dd0fd51c263f087088f9f1fa43e7861aa12731041678c6aa0cf419c03550918f063f1e3f186fe8de31bc47e38294a11f01ac055908da0f21b9a3c2c7850faa422e38b816ca113127424d8908a10f04cc08943f189060fc40455085855e2a82841c7f90e731f7439c50818fba1f463e8861aa0ff1f543c246fb8fc21bea83ec6610b8e0f341a186bf1fd2142a83dc9d30e991dfe33384290efe142a83cc7e30de141de09a80e7011541d60268053079941ce181880aa0e3153c346506f82ce0c8a836c47f0d1d41ae4a4894b011541a638d86e6a0cf1bac08187c10e05144603585110f0d419637487d50ee91c763ea871ca0c725f44bf808aa0c3037c045505f85520a9c045505983ee0c0c17650578532414e2e9827aa08f0bb43a88494883f07640c74417882e188c20f503d855e04f47ba848f0ea31d443ae87969f071a6433985d50d8d0be633582f89ebf1a5c7af46e38d2e19347c140bf8dc62ac405f8af70b0a16042be830f2073414c36350338fba1df2371c6e315ea16047cc4ffb81d6022a7f6c75d0ea11b8e560849d0dc61f943fa878d0e813e7614b8276995f0a5c13d49d38f961eca3ddc35b0a351d1e3f987470d721dc630982e88e8b3e943f24741871a1b6a371c59b0d421a9c320830315c216e44e946e187ee123236dc13d09211b563cd84c08d3f1fa43ce40bf817e1e3c36d87f7110902fe36a80bf15ea04e410b80bf207a2bd217cc10f05a9085e8148770837f177c2cc40bf8d3e28fc34d820d1f3a02fc34d86251f0502fe34f8a3f041a06fc34d857d0afe166c2d985bb0b6e2b0457789d315c2170c05f838d0daa085c17c827f04ee18ac1408a9f1f560f0c3f985210dc62ba43e185250bd5085e09c84db017e170c34f8a3f041a0bd454f8fab0fee085c36d85230a4a1e3c81c46d58d3e410451f46ad8b661ab2357c38101151a7e2e586bd208e1a7c2e586bd0fee1b6c3dd869b0d62166c2dd85b71582274c570838d03ea136c2bd469f8d3e129c57a469f8b96411435e44a58a2201aa225c71704a71f543a041bf88963fb422585bf04a61abc7ac81bf1caa1224657844b0b1a129457a869b0fee1b6c3e78f1905fe1a7c1568ffb0c3506fe22585db15ee1abc09f8139089606fc76685bf0daa094c3fe86e10e1e2a7c4458745059e3c1a3a2ce1b02be044c0b3847b09a5112e225830d1e4d112e793905715ee416422546dd8f321d12225c6af0daa40cc54f87f90cca1b743be844b02ee134c229905d08d22b2a82ec3f70855112e084810f159611a422550598d5e1b5482c8acb02ee416e23484d2a0b32bdc51f85cb0cae1afc3fc86dd0efa1abc36a83f7153e043c215845302ee134a82bc69b0d8a412c82b8acb147e222c3398ae9153e043c0db8e1b1d9a046401681cca0af1a6c18986caa0ab170c81b50538c560be2357c4a30da9129636a84a50d5d41463de857aa09f173c36246af8d361934357504d821e386a825c6750d8940ce187903315ed412636d87e6a08f2bd4822cac120870e342d58f66a0831a6c106830d05f940fe1068598a06f40a481b8770a07b1274560501ba0361df2225c3fd089540ee3128637083140e624a8ae907ee147433b8acaa06f1e3435b86e30c161f9435050358fea1e323b8c491091e15c43b850278f1e1f9c8135033861a28fc80f8a9ea05b1e7426046d58daa40ae34d8f98a04b17442ff4f998c9a3e62442d02f153d1b5656b8af5204a3c9c81586d515ae221479350178b9e1b2a442c889110a0c3c57b8a9f205e3a2c3f983170dc63bb4783879b20591b5656b82e5111622140b59035061e0c3457b8a3f2066395478c89d302b20c146bc8757202e1b5404680b10dea02ac68850358d36392417e8159041a084480b8d64a0672a7c3328f71158140c60878e04a05f199435d47a18dc21e82816c1df098212fc06b836f025e3f560358fd505c540ae09c8af5061e2bdc1868a3f0b961af4814c7f30fee1b8c36d87e50f1e409e248848f0ad618343505025893e2b02811c0f7023140863268418889f0ffc20080328893113c3148448a03f172c7d5501d8ba2166280dc7dd0ff140661ca83930065405e06080dd202b036c19150138d4209cc808c6610b8e1ae2807c4dd0a1d403627085d706b619dc290500583d2079427f500189c213940e34fef9fde15ea3dcc78d0f72123430a857a9ffb1b8c3dc857a9fe315ec12887bb0fd21ca27f7c7bf091a1e5637087949fd711ec04542198fd21e3a05fc0bf0596060444381e5034606fc10c82071116071434d8395072600cc15e8f9d861a0be2168cf9d0f1d085e3fb86db0f76168c2bd81f5147e1e3c3f986e30f861e9434d85eb042e13b4186860d05a13fa680387f88ee3184435b472789c6139401944878fda0c663e5877084a73fec35b40bf84a602fc57484e1037e0c64103820d13a61c9c24386570cc6146c1ad8aca890f06b42434727947e0a1c2e181ad0a461aca18cc4e10b861a6c0df81ad1fd20c6417c82ad0c562a7c33286b90fe61fe437186dd0f861ce42f582d50a463faa18cc5c305021a6c17c8a9f0cca0bf409c81890c560ab427081bf035a222c35c87f90ffa1b7437087390e1e0b54393851b063207a40b381c504f602dc0b04feb8e4e146a7f4c5a11581)) (q (ReplayFast.packedGroup 6 0x230227ecd4d0a462c8459d88bb117a22e408b8b410a5a149c2998b3309be3ad427e86511d653ad659d85271666137c75a867f1bae3b2275ac4df1d76375e328900489fb137c2428651096613f48028dd7067a3b1c6f2812106ba035c4608ec29d6740143744dd789be194427e9005067a3ad46eb835d01ae042c4608eb29a9b3534871c5230d26114c59d85091642199c5279015168a1afc3fc87dd0efa43861fb8428a02b19b47a5c6470d19353659d81ad0a4622ec5a0852d0a4e07c45998cb5833e2a72526cd27187e310445945e5818200ac1ae452d8aca353429681cb022e022c2f28cb5149a3bba65acbfb16822a348708bce949b045c0e5856521f61ba659d85271666137c7588509149a3b8a2f2c117039617945fd8b41151a43d45e745e58dfe078406181170396179445c88bd16762c845278531194237947638ebb021619fc0358ec90dd212143ea84b30eea0fa2650cb3b0a622c840f080c30a12092c58f867f194232d4095810b1ba132d645e88b90dd701ac37587c10e860b6a650c0db1ae21214265832c963f356c77e83c31e0d179637f81170396159452a8b1f150e17942938509187e2a04706835d147a0c9c32984fc963f06dc1258bcb021e40546934a559d7619fc8788ec8949b19441ae832709f91bfe0e585650dfe293c87f8ece91830d8c84b46ff8396159487245e5821e29c2296c1cb0bca293403f811b0dfe294459e88c1118a2c7c777852d0a5e072c7588ee50a123b8c1ae802b005e030408c8d4f0196295258fce3305160a241258b1f0bce14b47eb8f00963f3d447848d7b1fae03041b1802b06ba3d1a37fc07f0dfe408c0988119005e009c1ae80c1163e398c71a81591a9d2c7e7198fc121fa179c79f8d6f0a12092c5444a4d8bca072c08b808b01861bfc5288b3d118223145268eef0a5a14bc52aced914aa37c2526c1170dfe23144608b3d01860a2452685e70a5a3c047078a5582423f5a526c117118a23040618f511e1238740908fd707b22c5237fc6ff21ee43e237fce3321ee3c241678e1c8bcb072c37f807f0bca437c09a81331cc637c40ad81571a9e43a471a45e580fe3d2c7198a4d0bca408c09890e30231293629585e7149a328464f824b1ade22ce060809f014216622f2c1d30092046c03f8cb51ea238742f280d71166114c09a8e8d1b7a03bc52a8a4d0496055c6bd90e91cad295601b863d0cb61a043ef87cb0f66142c1b19066916701fc4598287049635ec87680c113ba027c04a823e91673d5c70e8a4921da115c0ad8a4b02f23f0237fc1cb1e96045c04580c314aa3ac47778ed91be2012429d85390a5604844598b1f00d6043437387e30dfe040c6d04a559e9638cc52a852b0bce293412590151add295608b8a55149a43cc58f4a5594aa43fe12590151af5295632d81170c7a43fc22984850d021f5c3fa87f31eba3a4c2568a54a1ff292470e90ed1eae056c22b8fc102f6292a7a5d0e521ee045c09990df0bce3c0433f8f4aa1ef43dc87dceb11db20b3c6f850f79c66179c78082cf1c1d43967678f09059e387481181170262046403f90e3a1fe3a326a6c1cb0aca438c03f8d4d17fa2a3c5a190f7036e408c0988119004e0304730ce2d1cbe05646a24d4d9a9a2a445a38c01036e3ac4719cecf0bce3b1a6a6c07f21ca437c09a813321f62cfc2958def1cc2055c0ad8e331a9a43a604e80c0a1cb43945298b3f0a563b3c1259101167e14ac59290ed026a0c8a872d0e5179a043c874910182620c8a874c32302f204d487450e580fe14ac8729023026204647e090ff804e030487ecd7b02b2395a875c1b70a563b3a871c1cb0aca045c04590f721d6438c87d8b3f0a563bba87dd0f90a562f340878df0a1f33abc76b82cf1bdd43de5fe8a8f168643d45e850eb822e43ac5488bd3168e300487ac1b7021e3792875c11721d6294c59f8b250a563b3c879c24b21da43c624290ef82f60c8a876ce1d1eae35ec2128f5d07863d1a875d0e5179a043c191817b090a43a65f290e788ae384a872c52b1d9e06dc53a810f1c39438e5488bd3168e3004870c10f036e375286fceef1dd219fc76c432d87a20f3c196835ca1bb0d74271832f0c71436e31c8101014d43667358f1109763c4a053c5910b1e029c39350d782aa053c04b80b4a1ab171c28650d38c42189c34550d1809a014413c50cf8c8a43362a7868a8f7719c42e884e10a8a1eea865c05308911afe2e486610d7d41b6323906ca13b19c4323846d0d1d388e2e585c715151a56323909c8d271a4c30e86949b9b04cc3474d399c4637340ae8d388fcf13742e4866921951a7e34f87e6a19706dc28650c980823f8a863d00904a143162e58665218343043f250c38c82169435150c18fea1fcc35f50bd89c242f285fc66d21553f8e23c84169f3719247cd47b99fc61ee285ec5450cde429285dc28104a142e62e883eb0c0942de1fb848e8e8f1a8c7f18746858f00fc16350b5857e18e2859c1fb05d142c61528242a15f00fc16050ad807a00fc14c820304791f463ee83f50fa13e9e7d3861aa017172433481b72016095a846d08d00d542ae2e786c6a15317441f585fea14f174430050a58b9a14723c6c38d07ee1264246878d0fea1e6c25e50a38ba60a7c30050a189be19142a784fca13f126436d47ab8f961eaa84ec4790835426e2e3850aa133) (ReplayFast.packedGroup 6 0x3ad634c90be9d031a648554dd78c920b1a65cc4e1214932d6101905699431a6480b46ad8d2e1ab258fc699209d295634c904a88c70144231426583ce09923f9c1e51fb11ef60288fda8f731a5c7cc47b389be40123d8c04f20451ebe34d8e808f4b07947e7472d83d23f42366c6991f61071602881c4838f01440e341c980a207220e6c05103990d76029835c8d931a6436446c78d321b1a365c6990d951b1634c86c48d631a6436641cb80a2072a0d2c03f03490c0634d8300831713940c5433189c60cc2290c4e10a41045602781148233013c08c4117809e045a060c04d018102d601e80b48227013c08944ff89be13fa281c4df0a05147e270851e8a3b138428e451b89c2146a0d1c03f034506ae01f81aa834f00fc0d341a9807e06a21a0c04106810bee34d82fa85fb1a6c17e42ff8d360bfa280c4df0a01141626f85048d571a5c35845818d2e1aaa299c5b12141143e2da90ac89fb0144800445b96862cec52784fd0afa160c2cd845b0a1e148c80a8b410a4e2ccc2dc8b1313c607d45a0863d149e2cec2e48533095a2ca424f838d0f721a82299cb41149e045c19683c906ba00ac01880c1039a3b346508eec8a1f116c2c0850f1682160c2be8a4f164214cc2428b2908ae3d5437f8f228a1f020428785651ddd16062c0857d149e2c8433686c50d8e1bfe2568b2909361bfc4f181f50bca0c3c58245e58606179237fc49b0b3616e45998b130c821ba61c686a11fca1b822f2c13d1f663d92299c4ad065a17941e4450f81021bfa22dc59b0afa2cec590866709ba293c45d8117168a1afc3f987f50fca116c291850f035a438c5a0863d0a4e1a8459985b90a5a2c4c4f1808b1ede32841cb8ee48a1f1fec3e587b30e5a166c2c1857d0cce172426e850f06860f3405b82590af23d9c589445b9676293c5a286bf0ff61f2c3d987f30fea1f5c33385c909ba22f445c850b21aa06c43748b410c7a1a0422d842508ae14ca374c583167613745278b450afa199c2e486bf0ff61f2c3d9907d016e43540da81b10a160d1c39688bd117219ec3748ed91be20954085810d03fa005436b86dd05c11ba645c88bd1676199c52785c9168a1afc3fd87cb0f661374285834521aa06c433d87af0b0615f483e87bd0fe61fd43f287a50b36091c2bd86e9010232e406c8561162616e4279849f13c61a9c3bec225044233b2374c8bb0116155c599864109d61ec435044fd96762c843338b43022e13f437485db168a40443fc87dd0efa2c7c291869308a6438408b8b3b16421ba42ed8b1f149e2d1480887fb0f961cb433d85c9117a22e41b3850914aa3b646f8825703c6042c65a4a55822e2cec59086e90bb62c7c28483670cf622f445c81e114aa02040e590e91d75295608b8b3b16421ba42ed8b1f03c214241b38343149e2d1480887fb0f961cb433d858b0b9222ec0458a55016e0f2c29186930962132c1914a55949e09640fa89e30b1a22f445c8a551ce6035c7634b1f949e2d1480887fb0f961ecc33d86670b92137445e88b90a1643541a281b1163e3b646f88eed02160f1c6a78cb581723f5a58fc8b9117a19ec5278b4509ba40443fd87cb0f66199c86a81b10b92142c1a287af1176092c1238a4d1666155c04580c314ab409c1e38d5b1d6a349a374c58716762c843338a4f0b92137445e88b9022e2d0431e85db168a40443f987fb0fea1f2c3eb87b30dd2142c340868321aa04bc2128457036214ce70785331be11ba659d8a4f168a40443fc87dd0efa2d0445d86e9163e072c52a808a963f2d0459d85271666148c6eb852c8dd32d0459d85231642199c0d685090dd2092c58f867f21c114b665a81f089fb2cec5908667149e172426e8b43117a22e408b84fd0a5a19ec0b08b4520221fec3e587b321aa142c0d8834521ca3b647728c751be231cc0858fd70186032c4598d4ea1cb045c45c88bd164219ec5278b4509ba199c80887fb0f961ecc86a81b10b92142c1a287af1176091c5268b330aae022c65c84b3018612c4813ce1b1d6a3c1a65cd0ef1651293680887fb0f961ef43f987f50f4a13742d2864109d6404c2bd87b187322c4a3d7cf511e123bbc8728e1c82c32c8408b86990cda1b1425687af165237c424d8eeb02c2056c0ae8e63028e38d20b0c49b0d3219b40b047af8d3219b43628b3b0cce293c2e484dd095a2ca41fb849b0f62092c28687af0fd21e3c813848d02ba0e246f28c3f0b32061c0e647b18d3219b436284ad1652126c0b0c6c7061e2c1409e90270fd21c3483781608a5b13f459d8b210cce293c2e484dd168622ec08b8b410a5a18f404081cf1972157426f90f5149a14343d687b10fea1f743eb87f90d02404422b8b451d662ca287acb3b09ba293c59088bd1172045c7728c751be222cc0858d4f065a02e487984b31d6623045a28ee3077641f2879cb411642121459484571dd129365a08b3b1642199c52785c909ba045c1258a4d21e22d1435f87f30ff61fd43e587d70f661a04212850aa1e32d0459086991d6622cc2428b2908ae35c265cc6670b92137465c8cb71dde38744598d7b04963b3c28681cd0f5a00c43fa835d0fae3d1c21286809d671a6425686c5065a189c45944fd968613f42918eb2a1db410c58950e99d8e3794872c0d71d6b042c7eb4eb3949e2cec80a8b451a9b2c4c82186be8d9f1b3c00a453381ae))) (q (q (ReplayFast.packedGroup 6 0x148c37f816101d607bc045445b87ee1274216c38d0919101633681638bb612b436240938126058c1ccc675095e22ca1cbc1eb0355091e0f7856083f30a8c150808a836303dc0894163949e2d140498b3b0d7e1fec0fc81631f6e1f840d887dd168506c65a08a4f168a1afc3fc878b0ff6274c31e81b1048e2d142548396848f293c5a286bf0ff63f7c2e483471ece3b3421b85091e8906c65a28661149e172445c8f091ea214342858f290d0206c418b812f1d1a035425d87c882c707e45a08a4f168a2cec35f87f720921fec3d581630b361f545a1863d0d46404c12385b90ca2278c1818a9d1ec22c12123cb4116761574599852709d63d441ce8b1282c7058c3718b4282c707e45a08b45167618f41cb8b3b03f22d045278b450d7e1fec4e9809302c6091c59983990ca62a721f8c6e70e6a0a521ccc8bf117613fc7de852d21de022a123c6610b92149c526850d048e3bba0b1cb410c7a2cec35f87fd0e1e1fe43c587fb13a619842e485230a1a142c340834308a6058c1cbcb2916260e2e2d5849f2025058e25484491dda135c084824b02ce058a196c449088e101408941f9a13a024a0dac6450ac1024e59d8a4f0b92045c19681f91686024c3fa8b410fc206d42db8b330c7e149c75941b5865a07e45a180930fea1f845a08fb71642045c59d8a4f0b9214047678f091d6606c4306867d07320fc2049c32d03f22d0c7db8b3b1642045c52785c9168a1afc3fd87f913a61e2c0498b410fc21f547c7863b0c961f6c6a64093949e2d1435f87f920661fec7ef82811642199c08b85c909ba22e445e86430f823e3c0da81b10afa160c2cd85b70b762ccc58989e303ea3dbc22d825501260e2c05c83cd20fa0d0c29185290d261f34229842c83f30cb40fc87e1168218f459081171676293c2e484dd072e3acc2938b330a0215f42cd85b913c62c4c0fa87e90d960c3c78c83031609140659d8b410a4e2ccc3f08fb71f623f3c3f08b411642176c2568b29090a115c7a0835d0776230401885009f9f2d041a185091d7619fc25684851f313ec67db8b3b11663b3430e85091eee23047a24eb396822c847ae8e1d1d6610947ab84ad09093ace59d8b210cce142c4e984ad0fbe2ca430fc4570d010e6659081171c3a042c7a88399084a12cc2428f56878307ec1784399965222fc45c87c90bb6030c75943978c7a3edc59d8b210cce045c52785c909ba2d1435f87fb0ff21f047ef89d30f160d1c6a685270a122ccc7d883c106ba0eec46080310a0216e42cd89e31626404c7b7839707323cc2280c4df1eee140430f865303d6166411581a29f63293c78f8e0d08b60c5c6b5815b1cf13536333850b0d02109470e47e183de15921a3ca4f1e4e386c22d83171af2056c74541fd8cda22ca0fcc32d16762c843338a4f0b92137445f88b9117a22ec3f0866d1166176c80a84ad0a4607bc2b08b29011619141fb849b01860374347845307e20d0c1a28347079a0e243708b130f261e443ca85ab13a640cc2bd850d20ba07f40fc81b10f991f061408ec10f82379418b815b1cbd1f865278b451a9a2cea3e5c0b90f950f2e2c583ca88b70a0445f88bb016e037412a808b03ea0a844f1432d917e116c3f087f516822c8459d8a4f0b921374196859b0b6e16ec2ae8b331626278c29381f50fd23d72196c8bf08b61f843fa8b4116422cec19685230a4e2ccc3258f770b0213fc7de840d11823d9c7cc84ad08ae2ca27cccec90a123d027b3cf070cfe3d52460c32706b90cb645f845b0fc2176c3fa8b410d2e2c84527832d095a43cc594848508ae329c7ab8565010207a4878824b1d910cb67ae832d19621594040877e8feb19b43fa48b38bb61b123facb211676293c2e484dd0dc615f42cd85bb0d8a2c4c4f181f50fd312b459483f7071a12647f747e3849a1e623f0c8bf08b62cec5278b450d7e1fec3eec7d50dc51f6e2938b328fab2cec2e484dd0b3616ec58989e303ea1f4e1c687988f9b042c08687cb8d9e1b5a3e4c04b118117960fb85e48eff013445943f189ba1dfa1f7c3ef07e11ace14386b28f83172c7f047bf89ba402a3d6c69920711e262cf87888f53137484d47a78b6a42c220fc039083d13ae26d84ea8a1713742854191807206420c7c039031d0cde01d8336867300ec19c40ab806a02aa056c035015902be01a80ae8223011c08840bb808a02ea0ddc049037506e602481b8820f00dc083433b80760cea0c9c039032506f602481bc820b00dc0824103806e040a1a5c04b06950d36025834c8693012c1a4450d89ba14323d1c7e90f4d1bb63fa86ec8eef1fd43d647618f821d82392c7c10e491c7e3e0871e8deb1f0437a47338f821cca3b3c7c10eed1d7e3e087668da71f54369475d8faa1d7a380c7d50e011cee3ae873a8e231d7438847818f461e023b9c7a30ee51c3e3d1870e8f331f2c828478f8f961f223c5c7dd0fb51d8e3ee87a88eb71d6c3b147798eb61e2a3b5c75b0ef11d663ad876a8ea71e643ac47358f321cd2390c7990e411b463f186d08e471f8c3a946cf8fc21b3a377c7e10e45186e3e9861a8ddb1f3430d457b8f7e15ea035c6ef00d51b9e376806a8dcb1b9c03546d78dca01aa00ac6d700291b4e36980148da31b4400a42ed827a0bac30c82ed0af2184c2b986b70fee1fa43c7849489db136c27644ef89b613ba7b2c04f210d) (ReplayFast.packedGroup 6 0x105c3288340a1df0ff420c50ed9fca1242874c20f1f0943960bb814ea1c701fc1f950e18262044a85fc3110d6141967e386e4a09706847dfc5b90a0935361038f8496530ad431c4b21897e12f4342868102d205ac1b881e320ca0f9a589c7950ffa1aea527c6590c7a14a245ec7f720921a82362c5a50c821a82136c2070f5d0586108844e8127058445e809304da0584311861d0d8a293c590835b165105863628161012609b458986c520962c845a2c67706b60ff4594c469088d2c4e049866f0d8a11e434746ff86b60f22362cb29012609b434b8b450d8a2d0437f8b43162612642538f588d8b024c1368b290d2e2d1484e8b210cc6353435d46978ce61754362426d84da1a5c2548b21117a293e31d86e916251a5e1368697117b19345a146979652024c136864716821a5c37f8b448d2f18ec30e85d7095e2c841fb865d08ae126c45e877b0fb242fa179c30d153909b613684a916420bcc825816182c22d0a294cf7f091a15ac2b890c10d410bce13684ad168a12a459086630a521aea136cb290126175c27088bf11760bcc5a284b106b619dc1fe851b0a4207a484e8b410dfe2d0c34b863904da11342358faf0acd09b60f48189038a1a5c07c90190226021c03f856707e616dc1e6826d0b311bfe32c90ed0d750bce7ec84af16420fdc7c1849b05e6412c2578b211f0619cc34c85d709c23ed452786ff0b320eec28d8b130a821ba43208b3285e722fc45d81f305e62c1409e85e5091e278c3cb8209040a3fb42278f75055a3efa179c2f3041e08442278fbea037406c2154f7d8f3a1e6c8248f631ef943567b1848d0ae21ada85fc6810852148c1a1851aa16309cc35150ad8bb2146a855c185034542960ab842aa1431a8c3a282eaa10f19042d287930f5613b40c682c0a09f17543398379070e146a81cc5d50ce6148428d81e90acd408e0ab8e069fa307643f44b3b82261132526cd5b1af619fc6b848bda0921a842d2865116651fd60f481c48fbb1fbc3504093917a40e459d8093164229345a087dd1fa21fd2526c1fd1499024e45e903901262cec3e69087209e2d12802c219091922f681c8b3b200a22f48088b450f9a408a45ec8bd0fb9401659490392009421e043867108e60d3c196507d866e1d6c03545818b6e192c2c050399fb240e48438b3aa07341f481c9022a1371dfc1e6507d967612bc83e50399652024c59d847d20722d1480887f720922c4c7d686411666415e2aa8692a07319b47b35027a0921dea3e7c7cf0fed186e3ca861aa00302740604f678c8e11f43474eb3a0921f626a6c7f704324002526d039168922f68768eb2917318fc293868284f7081c17f420b84f609f410581c88cf340cc3c844838e6a1b9a08dd0510921024e33c8093023601fc0428b3b117222f47838483168215947ae8f6703c614c409a81331d16386c0ab815b1caa35e4793809d0182099c1228eed01a61fa637387350525120e59d8093149a19e4042848303fa1a4c5a28561204e404233cca4d0126021459d84ad09522d1459085c720221fec3fc89d30f16415c5a085650cf2421c5a186970fd22ccc6a68527023232dc07c80fb0c9a18e2843c4ad20fb2d148769010a0af293459d84ad168a4044049808509061a4c8138560a0a33f943544a9d841a3e12526c093149a2a74811cb2116823f447ecc7b916852a76323906d0c560b1454e4fb182221c2436b4a4d96522cec0498085036a2d042b28399168a40448768b431f5e2c4c59984990a4e129c7ad47c98ca23dda0dac671010a11d434981b50d1d024e59d80930f923ec48118b4520a2045c5908a4d1c3640441fb8fd9084a11e47aa505181261f247d8909d20462d1459d904fa0221f74813c7e921da2d0a811cfe1204629363ee8a4d16253ec63e48b3b204e2d142e390110ff61fe44e9878b1f62045c590903920962d0c3f48d4d96822cec599855d0c7e149c6a6504b9fa22d0281cc5292021409e25687c8a047177480bc66d0d893f6633387fb1fb21fe2805c29d0536022a7ecc9d320661ea4214852308a61a4a7d8c4a90f93024c59d8b291f62402c5a087c90fba3f845a290110fee41247d78fd91685402e7d88b29200b2cec0fe8b4520221fdc10c909d164240065898fef89320e343704fe18bba29527edc49908593f5e1888fcf8bba1b2a7d8c0931f623f3c7eb4fd98c7a3eb45894fd7890a2c845948b4108ae12c41888f229fa31f6c5894fcf9f62024c7da84b09f632ca459d84af168a40443fb821921da2d0c5898499071a1b6c8158b049f5b127c1a3c5ab0d41043633a86cc8127293c59d810d01262c4c1a387dd149a1f345a286bf20863ace7d78b42949b2d0459087db0feb2d0c3f4c5b71ebd1f765a08b3b166615742938f5c8fb718f4374c5ab093a1ba23eacfe50d410d1e2e484dd095a2d1435f87fb20862d0c1c68f5f0b3616ec3cc81f513c5024e1a380928f9b176c52a47c996522d04590848508ae3d523e0c159098114b62188484821b293c59d810d080a2d1435f85299626410c7d68b4282c31284511410d96760584086434787e603a40758322821b07f45278b450d7e1fec7ef8f070cf6172484e81171642386c085810d068e3bb40ef82e10e7e3f1c0818dba82c305845a1909d0fea12c2280c7a10979058684e84b11642024c1da8a4f117e22ec33690150d8e)) (q (ReplayFast.packedGroup 6 0x6ea8f1c19923c316e427f51df800a02b28eec0cd006a011c07790668be317dc2f88598a3b701a403280610f0b1e1423043d1864a0cda1e5c3cb07a11ac62ea86b0a3b312ec7aa51d7866e1d6e3ad86f8a3ab021424251d381d60fca8e8c07f09093e667cc8f56a39f00440dc51cd8c3a18a420c51cb8eb61c1a8e4c1350909471e2f38f5c8dbf167c36f51c5821e460c70951c38b06165c11d51c183b600e40238121094946fe24286470cde18e28dec409082218e2278c4f10681466e06c919aa37713e41a051b981fa18e28dbc0ef020546d627b81a6a36713e42b3472180ce018c034818f0e421c1437b800b8206002c05551b1886e04528d7c08107da15828d6d17d020546ae0788102a35303ec08c51a79f8e040a8d2c7210e09468e15c80328177023c05d51a18d723e467c882e8a33f07ac0d346df8dbe1a828cec49b22591abe02086aea12f0dbc25d80d5212d466e04a80b4a3331e2c34151978cba115c214519586de326a8c9c1fb04a923061ba88c0a3231e2c3fc518f82fe063a8c6c2310349462e3209012a3131af47c584c0a30f16b435351858c4a0bfa8c1c131022d1c2e0818fc70e1534d60ae8d34a3030c3c8bfc2fb05fa18ac2c686c6a2fb1bd43814787894a1e1a8bdc6590d7545e609c82fea2ef1ff481747ad86261eb23c3c78708c945d633186baa2e703dc08a51718c2215c4246516f8ffa1fbc8b6c6bd0d7615a48b5c60b0d4145a608782d2a2cf0ccc229912aa2cb19645c34741894e1d02309c7970f2a3fb43fe8612a2c716ec7c74fdd8b963f728b0c5d70cee0d6c28d515f870e159a8aec57905e1184e35e86bb0ae6184c178515b8b961af200ac30b0ea600528aac65b2101454e3278f8ea28b07ec7ba514383f61e5c7f68f74a26f080c11f50bf827a0bba818c4790d153ffe0d082c88f9b17542904741892e024c3e68fff170a0abc09e8741180e3f9424885790ae23dd47c88faa9fcb0abc8a147418f9a3ffc5c2813d01263f943a08311217e392433a87b120622f423a0cb85027a125c5478ff50e9e2edc3ca87409fff024c3e68fe51ffe301c33284970d763c9c3fb830d04322a3c5db838d1ee21244513813922891b2e2ed86caa24706dc17c4f89a03216625f5c73104a60b8a5c3cf890d411f3604987cd170e199424b912d0d7604f48218b54970f024c3e68665092e2e1c89686bb02721fdc8219049226e2ed25c3c0930cca44c435d9043157d1f3624b80930f9a2fac5c385e514522bcc5dc9123071a1b6c3ca87ef05820684350864117ed2fae2518bea8dff175c37f51358ca63dda5f5c7cd22a6125c89a8beaa2a71f348988af2a29715d42465147836e378a3e6cfe50126451c8aa81fd0d2e3f5c8a987cd15920fdc251914aa2ab3f947ffc30f0d921b2c3158ffea28f3f948aa9146a2b3025401950bf8bba42fa8abc5ad0d41451e2519146a2a719a432f8bfaa28f3f5c8ab8697092e024c3e6914722b6452e8a9849722b21e5c7f6914b22ba04f47fa910b0c7a2a328aecb6d08ae2e0a8a9c49722a645648adc60d07ee2d8c8a591231fda1fc43505159892e1234247838d027a2d528abc30f22921b2a8aacfe503f9454e3c8879720663fb4886914aa2a319bc2904fe589463f92890c30d2241453e0d082c0a29b19b4324514b96c629c409e8ff4a0a316ac82846498c921a3a8a4c58d0f5d451e334866b17953dfe7bf8216a2730ad417f4fe59fca125c0499139180e199481787f704323e348938b85176e0e34248813920822a3c7b88a27228b081c17f82b515e1450e3cb87951fda1ff47ba85731f5545060d084fea27f427425851399fca12c424b809322722fac5d0913da08640ba89dc6bf1fd21f9a89cc093213a44d4332902f225a1fdc8218139027a41245da8b55226f18f435085ad13fa081c17f82b5157d44d66028bb90c7a0e347d687e5206a1b6c899cb8715e63d8632a8f60a26319247b0512f856a0bea896d0290d7544ae32a841aa253197c08783f708ae19e67f786790855449e1579125827a0bc42bc86daa24715ac2b682af027a0bc43a886daa24308343d7511f83ee0c0c7fb510b827a0abc885511384060a5c11f511182321ec407c82fa8ddb1bb43f25103855e0be27f2d1111f06125c04991192206444c7f28bb717d22ff46018a8f071a19a436686db0cea1e445e89033021e115c82e4fe5827a125c2f28fe50d9a19d40498e4b028e1ec418f8e07052e043c5044fe594ee2a34536863d071a3eb47f286daa23b0e342e48798a207440c88e8b84a20744745aa9103170544762ed86c70c560bec0a3831ca23706dc76051198cda44562ed86c6a2230c3c1888497012644445b68a77174204f41c68ff50ea21242888c311061e024c8888a8f22262e12888c3110d82024c88885e5222626f4536838d0db61e543f78a3d222a2a3488bc63d1f59445632382c10d1a068429190871501444e09e81fb1fea40f43a783f70f2a1b6c1c684af172944461878b55220644445c151038fb6440a888c30f16aa1b040498647095e2d8c087866b08b61e44819905d221f114c347510d821e4172885d03d091e15dc30d51098c920b12883c597047d4416087866b20b9440e2578b62a20304cc08b50ff87ee43ee0fd903c8f5b177410687aca1f3020c1a050f78caa106287ac65121e70dd41a050f18832) (q (ReplayFast.packedGroup 6 0x18a434751d18b663d7a13ec08323a109d613e858d04e909562e28254a58313742e08ffca57f12b4596464394461aac321864f017d4af65f987110ffe3eaa829c29f20a53e8e0fd8fa2a36f04748db52bb8882045295cc5b109fd46e693f835c81ff03fc8dc52b787424ad604780c501594ace1bc808aa563012c84546f98df21dae3b583e4a55f03dc0a651d7873e475c94f52ad870a16e42fb8566a5571c14121c6dd05c508e611c858504854aa60259066a54f052c20b51bb870246ea8d3c2b91f9911968d38464a54b13e42b152a38a2a07221a4c32506914a860d1843d034d4a7e068839f01594a7604880aca53719d425786c8a5330d8c1a4529780820dfc04552958a9e16c430052938e2a05b2948c39d066d4a3e0f68fc2a51b1c04083528b870613442425289803200840455287802e007c045400ba0f2002a7e4c1271f92479e8f38106a50b0e8c056432986520d02941c6710cde0d72940c04b064a41f25cecb9d093a2f7a93fc5d70a3949f609291aa8133026404d8598a4f710d49394007806e05b438a87171f8e42640038102a48b07949225279810a045a833c03720cd49de01b812906de419a93ac4a10c9a288a939c13322e50f161fe8450877b0ebc1dc859884d70ef41e2859884bf097c1358598a4e303c48f2526f81ca026c05a526d810a021c28a8564a3670e048d9526b826610d408a526981e24246094810321221182933c0f71ec949960e380290181498e0e8817f03211d7e1fe846d0c8e106a001c75f094a000c1a440f581e603d430d84929f5303ac7d4526180760dac2524c3d884a30f292fc09d0e4d311e62484bb188d49762c8925c9843031c610525d8482467c11f40af873e0344057525b824e040a92cc38323a5495e26f84e115ba2b842958ade802300440c74e739ce6072292ac0d9012a0302929c03f007a0902928c4a50cfe493e3a182e2a49b0244055519f89be13948cf5083a1062ba2834c17f20d1492e90186e4a493033406a8c0ca48f426437286f300173f1c00552039f8e041a7e2cc9b09763292651c3791f89326664c84bb194546c661584bb185145062ce9202a10714945774be395be149c5734bd9a1062f6429a8be2a107149c2958bda9fc3034c1f84fc589c2138c218835c93570df41a0498586fa231607283f29113120c148487985321802396c087010a158228cc5c30a23196435c44458ca6450202bc04700ae349a084c51108c1015e02580491ad6351408485150a3221e43468057009235146ad804b1ad6042428a8d7b088a1cb46b84445809235146118c25009635ac084851910f203ec2224879809635ac0248d45021214546bd851900ae309461186250ca20b2c6ad8d3f111235c48de88791ad110f62dc8f76821301246a2804b1ad630946118109039200b40c488c5087a3f1408a48c5809635ac0248d450212072401684451ae2015c32386511ab622246bd837b0ac52226323872d8cfe2222222c133236104260258d6b011202140848d71086e0d740178114821301246a28d5b03d235ec02b84530cfe1a4c4444057809235140258d6b0212309461186550e5a015c2208437087a35c41568189088a07240e681e91fc235ec6ad867f118a26ac4c2866505aa420c8084445809635ac1ad8057809235140258d6b00ae11140998fc51ab635c428a867f1af5015e0038057088a491c68d91a7a34e1e0a222d2490caa01246a2804b1ad630946118444a48f015c02d8131026634f46b8924708cd1cb69248655009235140258d6b000e015c6128c230cf6346c08187070ef2492c396844502661a4a925c04b1ad6015c02d8421086e11946b85249809635ac1bc8375010e195420d83fd0802045243cc4e910f1111608a802f01f614641ae443d887a111431c4fc5810e02147e25247809635ac25d8d6f076235e2922c1810345465e1fb9196a1d30aec87452338a421fd428d51fd8a0a07b47bb4edb8c7e47f274dc66d246533fe67f8e9b04463b6a921c0db200149062fd85f50b3148fe1fb8494a47b0c3c650523b8116156c3495239854a180291bc66307ee48d2828c45b093a4142858d0b10d6d48d624d85288c13417c303c6090afa181a919c30f0d8d48c632e849b08ae3ace3508eb30d0148a61ad9161245211442908f6503d200b40e2522f821e373a916c7770fc948ae3f6878f0bd148a61ad8677088d489e33186b6a117426484552258b7208fa911c3d52443148c2f4521f8a6a1a0290ec7f90f161a028d1c2050412468a3d1c7a309d91cbe0678291015641e4397521b8d7215cc17452198a7e17342ff52178b9e295290ac4ad0d2d484e0f681aaa4230e041a0520f8f2a1fbc353520d827a043c6e2510f8c16183431d9033221e10aa905c5c30b420f6c2f4520983ee0ba2903c523050217aa902c1810389480e2e186590a6a1ed435c41618c6e47ac0b082fe85871fec3d584ed031a0b0a8fcd1f90ff548060d085b9047546668cc87f8a3ff0ff424251fd8a6a13aa3d1c7a30fb147ee2e187890d6d47e63c785eaa3ef1b6435b51f58a123d6a8a0c5b922811ed636c85e88e931d245f1473b8fce06dc3da873b05a947ce1f980df07a547c634486870c7147be08a80fb81f603e431c51ed8ac245442b351eb8576083c17f51e982060b6c8f3c6dd0e0947961b083250206472c19b41bb8a12) (ReplayFast.packedGroup 6 0x4dc45ef900915b14dc65d284db0c7e4f0c84085230a4e0fdc9b88be494471ee49d282af144628529eac13d1f454e9635a82e527494f4e2d5849d170d4f461f584d68e8b0c0c3a2509f871a427a9e6c7f71f1a4f323e8c78b0fa14f3e15793cd83ee3dd29e4c499224d288e0fb8f751fda1ffc817464f8c9e288a3e8c4db0c7e1f449e445a383ee168c3cc53cb87b20f7c08453c99db6487c19984530829487e31f921ea78f0dfc20e4bff83ee2ffc17853c5a7063ef29d2c1772749416e251905aa78718fc2d384eca2a716ec8a953c18c9a1ab29dfc20304754ef622b84bca08f0dcc84c42eda08e0bb29ddc4a32775411e7f687ff208d4eee1fe846921ed4ee67f687ff0e9e1e541fb86b7276f15c424a456f9fda1ffc3a583f70ade42029dac5d304f14ece2cb82788e8b197c31e874492ef00e444684ef088a25da9d0c35b08a1428e2d990a28e8b0abc8d086a30e8a4e829d8c3bf0b314ebe0bb831ca75b08ac1198598a75705dc19153a986463f4c18e53a7854a4e9a28fc5cd0a3d4e9e2da90b8a74b0c8c18e93a3853e0c527d1c5cb1f4548961039224a743468485847458fca15cc7d28ff68d6714ac0db86b281f303e408c42e98e8a0ba29cfc303223e1d163a286a8a70717349c1539d86b21482657c5dd195d4e6e2cf86a09ff313742e48ff8a73301fc15546ed89b61bb4362539786aa0cc29afc67726bd4e5614b90089f4307dc7d0514b8fd61f948409035229541ee7fa907b0fcd4e0e2d89382917b170c45e53939f7a09da804c203240115be2b786b684b3402412c539183d2072a7d3c1b7269915d62bc85751f4e3dd29c7c2af027a4d029c6d0b705a30b44913538b8b86489a9c4c4e10aba32da9c3c2870bd54e162d986aa98df0a1c6375347827a45149a0874b268e12529c1c53f0c014e062dc82caa6ff163411f537d8b623dda9bdc5b5047d403e2e3900ea6f316743cc537781e247a29bac14f02aa025c0a1532784064c9a9b9cf131e3619fc7795371a2c22f129b7c5d724654db62e38f6aa6d71fbc1a34ff189ba17240db8ff0a6d314fc8b04613827a184c24753678b961ae29b2cf630a314d8e7418e1302ae393a9b0c5c30b3e42c298ac5d3262940fe34c85dd207d4d7e1ac9232a6bb175428d535b87aa0f2a9acc041007e14121d2c3190749455626e9154a6af1c043ba51698cd645a29aac66f0a35095e024804504ad4d4e02880530a414ce62e09338a6a30e341d3534f8302071a9a6c5c10a56196c286534b8a56196c3414a5f94b2458452f50b5805e00c485a52c1a5821f0a67bccf9073a33da9a4c087010a159a9a3c57521014d1612890090a194d0e2ea86730a394d063c8879721023fb42bb82f082a302c40a8533f807e00f411c533d805e050a7ffc0ff0285194e3298ffe9dff3bfc1cf8cfaa677038c05a53398a5617aa99bc78f0bd94cd6337851ca667055407190d698df168c2e281f518de1e6284dc36f0ed71dac035435980a60d6401947778eee1f0a73ec58d0b22165c84d47b39cfa3d9422844ff8f6613fc7c08504a3fb14148fe81a2a00b489c1fb90050fed3ff67fe87c2a6630a94997c5b50c094cb674f82271a094cae04f82fea65305646ae53278ba60a642da86010476148c0c693258b4a190427650ed871a127487686c4a64700cc02992d2a6430ad413d531f8b3a14d43d5878f1db60e742f4531d827a1274896531b8d461d147fb53198b6a081c11d53118a6a46668cc8518a18f06dc8639310a3f3170c2ce85190a6a47e298bc5270fcd4c5610185b50b31411e09e86bd0d7615cc2b88611208d4c4e3518273205d046e1c6849d02354c4629287e6800f049400340f587f603d28dfc4e1237d02962c980a4917b167c45e50f587fa43d2232c12908c94a061b092808007012c00151e9824e47a284bc12d212d437602990dc9fcf0e347f34fa18cca3e828eec11f23b91cee334873a836b021c0da46b38b8a1aca969c5d525a54c3e2e18faaa5f707bc97d475d86e61d72973c37d25cd4c3609391aa87a30d941e841bb83ae06ea0c7c1db031d22e632d88b8a54b07b495244f1870a13c296ac38525a94b461be92d0a36b07b48da528b826a4a2a8d9c1ed23654a8e0f492a2a31f07448c74edb8b3a3b6a92ec57f24b94c2e07c8f64a43316c490c40bb818a02ea8c6c1eb23191ea633087a8a40b07949024057808a015a358c6730d61412e329904a8fe706043f947a5807e1e927d0cfa11fed4b4e33992329ed713747b59010814b03fc0528142917b22f47d542b985724b4a984c299226d4c1e3368b1ea60b0b4435b51a18ad215b48d05303868200ac05a530183d6068a97fc1ef0acd4bf63288502a54b0e049525135834644d40d252fb8bf208cc15552f98b060f3a97bc5df07994bd6078812902054bce09790988ebb04bc33f8466866f00ec3ae909900120cda978c0dd20014bbe2c6859707a54bb62fe91d2a5d70d7c1f952e9a0721572973c04101ca022c972c02506814b8e09a80e90d5d4b8638091aaa5bf039405a4fa983de3ea296ec0a50146166296dc3ab0b314b6607581ef0bfa0aaa96bc0e907e54b562fe87e0a5a70adc01952d189f60d02967c031034943d68e68419082e43d422652cd8b560e3424e83a4a59719d47404b298d362ca2964c2b705724062963c25f258b03743bf52c38c46))))) (q (q (q (ReplayFast.packedGroup 6 0x16948c553df8caa0b1a28ec52127be14729fdc30f25354fe66ad8dfb02b639a20e8c04903a142fe09e90bf0c32123a992c7ab26494fde1fb93f5827a12529f9c4950f2e1c440b2461f8cba187a984c5b526114fc60c18212a47316d491c47a98686149c3d453ef9e9e134474550d5a06a43529f6cb43002a2e1298fd31f20094f7614f93dc889704ac0b6844b05b54fae3998290a323196428c9191243d1dc635e86bb0ae61dc2740c30f1d011c2e077811d0e154fa614583df0bd94f9e2e186bca7cb07dc181931aa7c740d47d28f78a7c30c4474053df86f607b42b352298bae48a22fcc5f90b314f761f58606a69b196c2cf852b1d6548b62cf934d245a1a829edc0db01814c1698290b6a33319648cc53d788f24efe323868ea0e319143369070a2df1464894c3db1f3d2e062ed83c896ff0f245b5c37906b92d4e152937a955b2d4c5568b810f722daa5bec7e903be07843414b6b96fe410c9eb47d58b561264308860b0faa3f6a5b0c4991607410c8b786bb0f2a18447ed4aad955a2df45a993bf07322dac5b0912916054f3634f84c0955b2d4c3dc8b7f16064f3422d866b0f2240cc8868453229a2ab27ffd2dd1ffd4f668be91b68fbb40a410b919d0d7a1e5430585690fb94f5e8178b02a7ab02740a153bfa7aa2e049df8b610cc64f5c35d53bf89524efa9ebc7b916fe410c5a953d5895a4efa9e6c39916c14efe25193bea79335e40ad8e1aa77f1ee45bf8f59093a2d4a9d2c4bd06864d6a9d0c47909b14336328867108da43329cfc49b0d894dae0f3818704b60712834d191244d07460e890688c373fbc1fb861a8593195416441bf841a06fa9a0c79526d5425699290950d891cd639a8290a347412c9a08653067a468a9c4c0ef20cd4dc6101829924014d7626f9388968b12a45a2500f8cc2403a161c63f05854d6614b8322a68316e482581a10482194c19e80b105714cf614b93bea62f0e3424c83a6a42f129c7d15207824a419a859c311053e0c6a804c57d0b0a09fa7d1c5bb0d553e26339935c9db707b41604bdf8b5a4e7a5d6c35724652e760f58322950b14ac2938ade8dc308643704a23855e055c17845b78b6e4d624cec199238526663ce84bc92ef17042f44259836e096498b495b8d8a48b498b492b855e42ca43cc4ab242d21d633b93a090634254350482d864e0d023e8cf8d0432288a21ec65108791e0e38091b68eb316d42e98878802b005481742eb8ba20f3200ac2af279a00520ffc6151fb500560ff82eb0f7200543fb8f8d04324f24500474587b616842f646d18b8617a2244c2250e5d07fe17580150f7207fc306863f205e1fdc10c8f8d1fb61224368914f055e451452046d1855e4514542448984060a5c5d69201158507fe0ff902f0fee08647c6912683ff07fc17580150f720abc24c902f0fee3e34244914514dd12269ca8ac283ff1ee400a849705d6197c15782e5093240bc5d6891f12421fe426d81ff21022edc24482a50b6a3e8c53786d115851b4e015933c8da3080c11f823b016602c40cd8197089e26722bbc5d11f110bae00a865f05d515be09c81528617126c5c342eb827a46720ffc5190ff21e2c8a084b5243d00563dc801505d615bc28c87f71f1a07fc9e78a1485d707fc2b780150c7a1d1445e849d13f107fe3dc801503fe2b644ad82af0cbe15bc28c87f90e721d643fb8f8d13322f7c9ca914514f507fe09e82af0cbe18f49e9856f117a125c2cf80150a321fdc7c687fb0f1e1eac3fc85c30f720bc40f98ab920122e7432a87d0802b04f42b785190fee3e3410c82af05e215e441686d1002a0abc2b785190fee3e3417881f703fe08042bb856d05d6197c3fc87390eb21ee484083fb07f20fdc28c87fb0f560c2c3aa907f0da620c401d852312ed1b46157856f0a321fe43fb8f8d05e215dc32f863d21020fdc1fc83fb27a615b400a81ff040207cc3fd878f0f56170c368803b1db61e0c80488688f0721d49dd892a8da30abc32f85190ff21ce43ac87fb0f1e170c4cc86d10f0620c4291852b240e2aec9dd8b90a40f402455e9161156d0056157856f0a321fdc7c682f103ee15dc3fc865f002a18f49e9908107ee271c9dd89f6906314643fc878b0ff61e3c2e1865f0bd21a048cc836f05b2118200ac2af0a321fdc7c682f10af2086400a882d8c1a125200ac2af0a321fdc7c682f103ee1ee40ff82010aee0bac32f87f921020fec1fc882d00291d66024804705a90056418801486971d641a54feb8ca2107420c833f1fd5402622292072401266628c87f90f161fec3d5865f055e136c31f91f92622450476d921f2102035c16c82d706d60fdc084456f8cbe266431e90090ade4f4c5d0456fa012266431e865f055e05dc25193d3157e4eec0a78b95027215ba8aec419083a11dc1a05009933218f432f82e527a64e9480482a50b6a4cfc8ae82031572242411d823f2402066c0cb80b30162113c4ce813d092e44b28aec999274a197c31e93d3027a3e8c535500993324e9432f863d27a61d144fc4bff854a0c8a2b7c3f70ade4d04511d15d0929267632a90f7083a0dfc045834102de00bc9ba49998f720abc5118999133a2fa40bb84a3205e1fdc10c8f8d17fe2edc1c682ed027a3dd424a820103fe0fec1fc801494471ee432f82af274a288c15285b527aa29ec81782030ff61fe411d87ab031a) (ReplayFast.packedGroup 6 0x161c2c790f307994c1e37a80aaa1e7137c27190f2a60b04c40d852f9823a4e22979c5870b1e0f3295ec4df09c24af296dc36525e54af62fe8246a567137c27192108d530c0c3544c058c66137c2718621180a0d02053d10d0082161c2c786330c6a138402988c1014e0f3c220810089d719042d284eaa2e704c48b94a01809e03dc95949f99402126c4fc47258e4a24aa8acc04d22b12f661c184848e4b137c2708bd88373048416781b905c21c943a152b389ca138c01e93fe89fb079c13184fca51f024406780aa8377099c800401383761424009834ca4bf01240eb86e4a33f18d431082c5233d06e60ea82cf0371307606380d31839306e293852500d5305e60d815702b2305a904c04d00a209fa601c62709be13843108c030d1930d69ef8896983730d40ae8c1a85d307dc17451af98862be28cac315063544a6894837306e2325a894d1951949443626f84e3135543f6467898f036e217a861ccb7191a13a462f50758b0e163c83a5061894613623ffc38703de1ffa621c9d706062ad2619c50f106930666198c1902b6310a807c1e9038d3fde1b190669fd317f41914fe1a3ce0b6a7e7c6350c420b127c9c03903b6422a418c1ed144a0e1c8f644eb906213aa7c8cc5f18e6088c60a4f6b810602042b04d3983d60692602c37f0831300e3478387048d2fee07b925e97eb0e1c2b04bef89be13848d74bed8b0a16343004be7870641825c1d0111fd2403a577c57d25f12666814901091e30fdc52748e58b5618f4295922b068d109e2ac855b011501b621388e500da014c026804f07960f549e493ee88a318f49a64427896601b4213890108a212cc0378053009a01d4577442780da114c4cc88df11ae014c0278e1b1e8a109c7ed8499206a1e6c4784aef87e60f2a4ccc8d70932235c036804f08a623c43ce879b04323d8c7ed901107ea21d455648f180a601349ad84bc88a301c403a9307090a19d41fe84508f1b126c5da899880db114c57788e50f1a23e424d88d70faa01b42ed8b83120101b62298aef11ca1e3447c88d70936014c0288021003e01b4011804d20862ed43ce84bd07aa0f6c1e688ed11e21f9481a845b11be12bc219939d12022f3e8088aac91e3126c88b86c511e223a42a78ad6976b08648248fdb0c1a2caa5c1c5bf0ba21adc89488ec8f1b4f044768aef11ca114c5c188df11ae0f6c3c64b83a78223b47d788e908a612bc480919108da23c25a0c5d50ce64d4a577caef09961324010801f028611e45c18aad009a01cc03a88f11682174447685650a562e8e87e8e8c9683014c0268b409707014c02685d716830f342c188d71ebe127447c4aef899613142648053009a114c25484ad11be24041fb8aef155a175c9a983cd0cde160c4788f5f149e23e2577c6670042007c026804f095a050c4808d390b8e1adc98287f92066429256bc5d10b060eb42ff43c986f20e0c1e44a8d862212b47e74a798a8a4d52512c03f251d1146027805308a11ece31587b2932f0e645b1425f84be1dfa1c7c38f092926561d992da9327014c959434b83be3f82035c7b915de01ac7b08b8280d7300c1a58a2500d6264624d85e486970d2c09c9321027a2e0a1a5cc03176a265c4c991a321da2fd2035cb41125601ac5d18bce80d701ac546834b027204f48208b8286970fdc5f3834b092a1e543fe8a7886970e345da406b821e0fdc5f38665132a26442e586bb0ff21fdc3fe903304321c3c886842f06ca2fb40db81af15ae4af424a8165018e04b41c7834b00d52b5e5f3866507ee043c35d87f9206610bc1a18bed036e2fec2eb81ad0a4218ac3fb8219125604f45c1813905fe16147af8ad718052fb65f386650d761fe439c810f05aa0ab47e68aee97cf24ac6028be7170604f45a082af095a0e6490a8fd7179e2fec54683f7036e1f4439b910297cf30144958bdd861e2f0e25686ca97474eec5774b6f8b8e07dc2d78f6a965712741a34ad788b62ed253cd02f1681284e1fb93b90fa20bc43fb85730d6d255e2d693e49257255c5f6864d12562fbca008b6f0d5a2e8c5f3838d0b86485c2538a130b0207dc5ee8a790ff64c3c595492b97460e341cc892a94f3136c9bc492b97860fdc495879528024fd45b749598fca1a9a4abc92b0f2a50045b7813d17460e3424e84908fff138426f85628e8f16ac24e93508d731ae42d58ba28d7350045b786b906062b5c509895717ba19045f78b2b0cca4f4c5d146b997de50045b786b90ae62cac7fb8fed0fe21ffc7c946b992b22f9c5f7940116de1ae43a387e51ec650223a3d40116de07dc50981fb282229e235cc7470d72183c7c846b98d72182c3a3495997de430c595495792b2255c8d150c3a8022dbc2e186650d721fdc7c6911f1426412456b895912ae430c5d1492b97461ee45f6940116de24ac1818a1315ae1fbc4ac89572187127436291a317b924ae4958a792412284c3dc8bed0fde430ca078bdc92571d3ca008b6f12562caa904c74f282650049048b6ea82750045b782af1655486e332921aa8232b5c9b890c317b9503e9ca8ad6a81b183c1774f9d84063e72a05c1ed03490c0615d820f060150267d58b2aa80f37f40ad8d5ca40704940b692030e29501619e841ca76f3d8c81a83f7276e489aa01c6630a5150067b08ad69f3b17747ce47e3849e1f8a9ffc09700654ff65898490a317)) (q (ReplayFast.packedGroup 6 0x16ee2dd899a85db005c10f881d0c7e196427386b500f601f4374904323f643b4808813905da204c28785670e91204e40e8017101e0054820881285db087c00b90ed0272410c820883506060bb241ac017205e227240ec21f002e24ac48d811b134a127c36287e51ec640bc46147df8c223a4a10fc835002e01dc01e803f008201f43ef892b12e6246c328850518c6166c2dc806b07e6087c41447df802e00fc02087df129216dc328850518c625742f785b912a618f424b894510391f7e00b883500ee00fc020807d0fbe16dc328850518c617bc2cd85b907e6125c491891f102a245431e8945a2ae4d943f24923807a00fc0208923128a266c10fc5c307b6342c7508f31193a17a41cd821f1ff9251632c80410c7a445c3f587e50f1640d4340845308360fd47ed4923905e209c88b85c311fb0f6c91548cd86b62cea41ac523008200fc97e894912e61f7e48587df12f2046e326811a8fbf445c3f28f63002e40bc4574749926a15e68b08748802f005c2bc89228bdf01e4020807d11f915e603d894500fa15e44d785b70ace233400b89a912fa18fc4d085a1186601dc01e8c350fbe1eac3c793c324ea258c1f985bb07b6342441a82230bdd233600b8945119a26a24d7c0170af226844a289a9135e18f46198b2b0fd61e2c61a88cd8cbe233261ac8970caa01043408453083618dc61a4c3380f201dc01f804100f601f4291853525fa418a2bcc0170af2195444b4579802e15e449148fd882e47fc20e4579802e23f44d791d1128a046e03c804100fa15e41fe811a8af301042bc48fd802e318c4be849d112e30cc4a289a90c7e23348908bdf11f9318e01f80410ca216c428249459826005c020875f128a006403c8115096241344664c47844a3a52615c50f12dd15e6253841c823712142538416802f005c62386cc802f00f400c80170082128c08d814d02860c4c54e86250c6e106c03c807d1f6a15e2477c3db0f1915e608684848237129c24b81471822410408d88f5105e247c09e81f7071a12443cb8fed111e195416382ad05e1046e24b84a3094e3ed460881472082046c31e857911c620745ef88aa8af3125c2538fb51822051c820811b18561fbc3d087e51f4a40d40b384bf08ae23bc2bc91270606203a477c10d11b515e636d8579217d046e47789a51052246c09e81f70b5a0c0c7d9940d023530ae31e8c2a98b705746e74c59808219549ef8c498c6e1072623c041188b1874314841c987b18dc20d4c3b9c3e34d46e44c39a21e1e4261bc12b1b4930ae88b9157102930a645785b71191308631e9230983b05dc0aa42e98b5a0ba2609c4a32191304614b933e8c97010423484168b6f192c2db45bb840616ec929458b80a201342cb858b04fd20b61ba882c981f063c8d2930c9813092c14847e98bce0dc43f44bfb814e0ccc319862108392b8601e84e509c6456202fc05f019a031c6049249076e304202fcae101aa030c5fd8c21012a13f4633805f09ca137c8c68c5b231e085405a405f81aa2fec610804d007a025439380ed00be1c7c38181031851303605383330c66188420d4bfb818e2fec6114c0b8cca0abc5094bfb812a0edc57080c317f530161c292bc97f703041338c8695c3034c60e80d518da0edc63840a7991a30140534a01a2fa4a72392c36309491a461b384a483bb099c06040a7991a4acc05341bb81ba06ea053cc8d221a44a439284df09c6327c0ee80a70d22329464d8c131f8a03546168341006e0dd4649804b02121b9461e8fc7140249f46254691991a07740538725193e443489484df09c61a4463d8c791816309c25d80d5006e0d041ba8c770096042437284251f8e30dc93e8a0118891a4664a8c8d03ba029c31386210d221c9464f910d2252137c27184a306820dd45fd8ae1192e30ac60780d50292419c0788c4895c3125c31a84df0c4219fc49584bb236230346478149188e0b140788ac115c211942d384231fcd2fee64684df09c6188464a834106ea443431386910e4a012c6488c8f097630e20eec59109be15fc27084e5039e2fec0f181dd03ae31646318e7303492fee0e784e109ca31f40ea81c918d1029e0538725019a3234886912917f6001c6164bfb991a44345fd80a70e4a033401a8c9f225243cc9588c7697f7029c31386210d2232545fd8c3918552fee05387250c4e18843488c9f191a3254886912921e62fec61cc67f094624aa5fdcbfb1921029e3928c9f191a443489484e119323f148d880a718f6078c5fd8c91118211048ee8c3a97f7078c39280cd006a012c92540a78e4a32348868fc5236232640668035193e44a402084bb18f2078c0538ca7191e012c3728fc70b0e163c8db8c39009e2fec1e64ca78e4a323427088c10882477461c40a78e4a32348868c99019a02a46238ca7191e0f0c0534ca781e24aa2632c04b0092319264fc12d025631ea610c0d5184130f66528c3d1925027604a809d02a531362709257189a306c29a8ae6992b18cc31084188e4b4d3462a8c8d0e4a30162068c048e4b32349599389184632c40bb8724989b138484192568e4b0f0c39281470296325464f8ca7196e30546268c2f00960344078927703c631fa392c57f0b0e17fc8698ca7193e32dc65684b50e494e268868c8ca6f3074c112824b0e5d4d6e0779351859e47a29a6cc8d09be138c4d58c8d016e) (ReplayFast.packedGroup 6 0xb1e2b78017109a087c24b828d0cb218f49cd85050fc9087e2b7828d0bc201e403b807b00fa0b1c1f985b70bde19442b3821f0c9615e4495464b893e0f6c7a645b7858e010420b84530ade0a343af9043271623bc49342c7808216dc323841d0c6e0b1c43545b78ade17bc32a886a8af314d4835456f8082128c20b84530ade432414685c3007e246c31e85792322148c97e890a8adf0a342b785b70c764e6c24b88aa8b6f15bc14685c30b52230c0208b2b0c7a24e443885b7058d15be609856f0ca2128c14685c30b52010420b864b08a624e48c8892c8adf304c3f28f63051a170c46185a90a3224e2146c28d1106005c14688570b9615bc32a877111861a523b8c28d0ee201ac31e8659002e215c2e5856f12a643047d64771802e0a3442b85cb0ade01043af86958b5224d22dbc6370d290a368578017107216dc85787710ade0a343d487b58fee412459547a9a03e203a146d0af051a07d42e5856f0b56136c1c68f690fee407c43047718c820a322dbc03d007e1e9a2b7d0af10d5143e2e68a788a0b3d8c9b344a18cb24d9a147c63d110d0a36631887684e73a4c139939a82373e947b18770803b170c2f54017823601042b7875f051a00742db892d1216005c4a484a12191005e1c685b70236005c24c90050b86171c4b788e712d50a3608d80410ebe005c4578c29114e14cc45187b51175007603c80190082046c3af81150c8e15bc00b8077003a00fc03d807d051e24fc4bc92fd0a6614142918541133615f42c2859b0b723ee41ae85c3105e0a3447a830d04ee0a042f587c31ec6489a146c5c3261e3e843fd878f051a17aa147c11b0c8e15bc147850f106a005c2e1811b0c8e01043af803f0a0a16e440c85a91029143e08d803f0082143c29985050b72209a147c56f051e227408d80411f1a447c47585330f510a3e2d680790032010408d875f022a15bc00b801d007e01f42e1881d06061ea497e85410a460d7414688130bd50a3601e803f00820a341478221044a339c66a8ccb19d20d8445ac04725f1207600b85c30b5a046c323807900ee00fc020807b00fa3e843d492fd0a8214142918fb90afa161440985e90bd60a0413b830d11a621941ed8dd711c618ac9eb4813919a1f0a2b7c81d102615ba455c03d1839204e08d801700821d7c8648695092e128431486c5127e247c1c690050b86171c4cd898b0a8a204a2b7c81d0236005c020875f0c8e15bc45388ab1192105c20e845307ea22d445d8911271522d600b88a70cc6046c2e9891514f222d4808891192221fda48ac8a7068610a43bd89119146241e10c8fda919315bc24b86c5094e23222b7c04102361d7c00b8911124e15bc24b86c512ba241c1c690050b86171c4a988e7129d15be488856f113b1fdc44e456f8432010408d8647083a0fd401e8907071a15ba488c11b113a1fdc9cf8b7b0082046c3af893f04323fbc48f48eb91d6448444148e78a8a428a46dc6411f59207640e87e5119b3d8c44ed02f002d207608d80410ebe1f947b19035002e229c9c588bb1146489c2e388b50cde15144098fef1155204e32390308f5321dc89088e68a1f30ac410411b802e1ea4409811b103a227208dc11b0946046c325850e903b207431282f28a1f207400b87a90a1e1274478865510e1207640987a9103a223c00b9121113b23d400a88c8903b227408d87a90a1e005c31e865900822cac3f5878b103a1a0244ec11b1186143c3d4803f0082148c97e889d0a46005c24e88f1125a14d49ee8934913b010401f852325fa046c40987a927ba2272461c04107fa11a420d489d92f214d44cd48359822208240ec4530946105a409d27502351ea608d84a30a1e046c00b864b12721ea44b985b718c6269403587b58b8616a23d4c11b0c9624e42878017007a01043d489a50c9a474420e806b07ea170c1c692270fee08642b7c56f09291ea6287811b0c9624e42ddc6410dd116a61c6849d2009143e48d811b002e00fc020807b00fa143c48585b725fa318c48f85230aca245431e85c30af2125c4788b45120515e632c8041082e192c229890320d21a02287c11b0c7e005c32c857908a616ec3eb87e5243e245428791d1102a247c2d486a1092e316443545bb9f0e005a2bcc63f0082105c24b84a1123e23c42d286a112061fb41fe89d308362d14254861d12221ea4223411b8236207400b88a3002a234c890886a85db011c7d8421f807a01046898f3b073e3d4208dc07900fa087c40e811b05da12141fe84530c7e005c32c85790d021f643eb90491ec62cac4ae864d0b76253c2708677115600544718b2910e516ee80880168af3148c2939161129d0bb631f80170082105c24b82ed068e23c43f289271ec60ff420d861d0af240444a7457980f2006446642ed802e010420b8497071a19644ae864d08360fd4589848c8237046c18682ec8237046c176c5bb002e087c40e87b505da0e3432c84e70d761fe43fb878b04323f6c7f783f50af222742918527106a204a44ec63f00821a04229841b0caa19344474835802e458446d8015114d15e635a807b00fa159c475893516de15e208dc017043e20743da82ed106a046c4cd483585da2a7431282b50d5a223a409c07b00fa158c851898a8b77005c10f881d0f6a0bb42dd850f023620ba2ddc5bb104d1ed62d385c30a6a0f6c3a4c7b50a31))) (q (q (ReplayFast.packedGroup 6 0x1eea48dc7fd0e9e3e5a48ac7fd22b515a635587fd22f615a48bb8b468ad31ff48bd87ef093615a2355c5b30d56244625387fd22f6244424b87ef0ad31aec35e902f0c1615a43508b469223125c3fe93e70fde24448bb89150d761af430585690d421eec5a149158ffa45d2214c66f0a1e15141a1868b08a610a2488c7fd205e1ff435e84970ffa1fbc2b4891122d61aea488c7fd20222cfa3ddc7bb1649243e0f2934e8133026405a490b870a0fca481c2b50ca523d618791491d3523be0b9816f084d23ae2a785fe875316ac1d448e78cda1a3a43ec2bd10fd208e087901b1f55201607182aa8edf4ecc97b476d861e0c721d4c03500760e3424e83a889df13bc3dc898889df00d401d84ef121e16ac47344ef806a00ec475890f0b560e341d4876d063240d43f684ef10460c0c556887d2262260c22d89312776445c4a644ef921e16ac01a88eb00760e341d4876f0ec613bc4b48805119a21f2277c0390076190427748eb893a243a473c49d071a1a9c24383a891c7463c38f8703236d005e00b8be6884f005c21348d3802e264a304c0170c11233600b91a29193005c7f54577802e15da461c01727390d6600b83589177005c99948af802e4c8a455c01725910ae600b82b8914f005c7d448a3802e48ea0b0c01702c1227600b900a912f005c86b488f802e436a0fcc01703f1221e00b907687df005c1f74883802e417a43fc0172031113e00b844e8e4f005c3934877802e3f0a019c0170065022e00b808a90e7172c9c64871844a0fc2435cd0104463a72432c01702c204e48964861802e0e0c7fd42598b920962392c04b0e49215e02592da837307540dc482f8cc6284a3d9c6370f65074601c81d08ddb190437645958b2a20ba03cc49900f106fe34d81be8d5316b435448558c7a48b22c7c63f0b1d0d261b0834883bb03740ee485181062fba1c7c3f9071d100e2019396909b0c447ce48138622204a424c0471c35211632a91b490730a9498c42c38caa0b0a41ac663214920be2c28e7c90531704863482788424712410c6772451163e32c9310814b163c052481d870a4bb240cc03b2501204e1018cae8f53005c1c381ef20ed006e1cf83370de602b4002800f00351c9606a8724868f43141a346b7809a014c1e586b709611e262eb93528d7f404481788b68d6f1adc3d4804d00a61d7c3c486bf0f2a1ff4808902f22b6204c2ef85d710a9204e40988b6902b385c6ba815b1d0d1afe3d4804d00a61d7c40a821709220e3435f4815809a013c407ce1702ba35d23c4c49909361afe35589208d6f1ea4026805312121adc4aa85d1079a204c4a88789109e1afc9c2904312bd1e262cb829f21a11ade02680530ebe170c40785df1026254433086b70f121aac4af48138cee4d4a407c0170042007c011884f101e25442eb935e901f16842e1838d09ba1afc3fd87890f32257c0fa8fa3103d202e1fe846d038d1ea649287a90ba2268c2d0896707b6175c4c785df10be16fc026805300a212641c68ec51e7a35b4284824d258217a23d4c967009a014c3af83cb079a0e242cb89250962126435589b10f4e26b488b87e5206a1b6c2488901027244e444c47a780a6013c338846d0ee30ff4226475f8afa160c1e646b981de04748f2448383a6120c604417f82fe303a34ac3c72761192e21a91008bdf0f1c96245b7844a4a3a2bcccfd1a2619fc686456f864a0d8419c450586d200ec06a812b0dc9124e1929290858b00d406286d6851f033406a8d0a851b020c0408564838f191c20c407d806e00d4664407b8cba115c90f407987b63fbc81a879b277901de3a78fed0f2a1fc4249856b0d4d010600b808b03de1a3201fc65505820b140f581850349006e01d839f06d241f200bd0af002d00669a3910f0e95005e01f8871003621cc00c801710721ee44478041112e176c363830f09360fdc43090fb10c900fe0208399112d006e00c804102c6225a00cc0191106005c41c8041112e006c03d807d0ce619b40e3887f110e15948758860807b0ec434b4019807a00fc3d3886110161ee44478041112e00f401f801920e62194187932c803301ec00b801b038a01e400c8ef31d7a0b3c0898dfc8083010490b828d051e42bc282828f215e01dc00b807b055600f401f880b058f3a5c1638cf48a0b220c143880a808300fc1608041111d0b1e1138edc851f4f04020828d051e0b1c0bb895d22b61fdc10c891f09323f6c3088f70858f0a3402085cb007a05540a6849702721af43fb821909220e3448f428f80824f0401e803f0f4e20ba146d0af002e20e210fc5230dbd0106146801700820a3c10f87e51ec621149c589030ebe128448d421f851e087c24b828d0b3e170c36282c70ff61e3c00b803f00822114485886b25fa412c291938710290b1e020828f051a087c24b939b0c7a246c3af938b12050a3e10f84970ade0a342cf85e100ee00f401f804100fa0fcc16383db0af23a8468585050fda445c7d688db0d4e0a3c4b98227209620a2282c07700fa15bc14685e107e60b1c1ed857900823cc401f8ea10b8614142cf878f0bd2148c27492fd0a3225ca2bcc2c7051a170c282938b002e01043af8849203e229a282c3db0b3e005c01f80410ff61fdc3c790490bd217b446d852305024bf499f8851050e2082163c56f051a170c35a8041058e1ae43af85a9124d) (ReplayFast.packedGroup 6 0x5e0268016940f0df48e949fb825204b40978d8e93e300dc92349e189f24b3c8dd40138dde1d940094265830209941c084f90f4a0ca49d649cd884a03bc23249bba40a07a449849af82b2316a4d4c085273126960168027042525ae014896a934306240e447dda1ba1f741ae499b855e2a8a4c9d2c30835262e25d8e4c931312ec6da498381ba022a4bec97d19a2033c6cc497d81a2035c6664979a23212c24bbce691e0612ec780497389f2484a4b7c3332422029c85a496b804e0afa4b4c05103d2022a4b2cf9f27cd06160c281a892c707dc7f9496199fe2584110822719e525866238cea92bb47647a744e9844e13a428540838106022415549539c6a39342f38e56929b16142be920884ef49140d5829b04ed1f760178031057d09be13783af0b311d6e251894c8a171d6c50f89fb0a162884821902f13c11d6e3ad9275141d1d6e3ad850b14421ee450f8b0313f510b621685688c1304f43ee411b82361f92240c2b7034905ee3d88e0682f305ec0bc8953084e1204268860892a705ec0bc84270d25253e34985fd0641253623c8789a58643da3adc49913f5142e3ad86750a161b344dd475b940e1e243ad84ad141d1d6e4f0850b13763ed450e8457220a1dec10c8fef13f5142e4f0875b143206dc1cc8a0707ee142c4f88865855e440c09e88648a17142c4f0475b9f060c3c4f8875b0686278415781fb1eea1d2c8198399140e19ac7e5475b93c227c415781fb0baa19cc29081ad0eb63dd23c4c9e10f1207f450e47898d2e28644a6923d0f1227c24a6c67b1fae26ec34b8a19036e286c2ae852b1d9e07343d28189059227324a4c4ab14a921963e887369093077c845483589821a7c35347899fae26ec4f081b7055e45143adc74b0e72440c1cc8a068ddb051c731450b940e043c18791111c0d108e32e90070f16455428584230d011b3e5ce81a48ca724944d183db12cd18be0e281e90d19188e1c684990921186e99b87fa8b7f11e4294c4a302ee0fac26c4429810e438a1face0f073e336a1e8c1ed05910be63af8604800f0be421484a307a22b6c21484a3000e2dcc59785290c6e0fd424b9109125618f488543d185f2001c29484290c6e0fd424b83d116322d6c1578ac522122ef431e86ed22962ebc354865314050f4617c85ab000e20d42948429081618dc24b83d10c3616fc88486ce8b7f16ac00388350a5210a420586330c5218bc1fa8623092e2a8c55a8af31fde0abc1ed8793206a05943768fe70f1e1e6c6218ae5015213042dc81671eee05342918fff0b7e17a230dc75b221214cc5518ab515ca0abc30d475b8b562bdc367cb8b1fde1e543f786ce8c37136c320861a8d9f1b143538bf90606194c51643d1a22e1f9481a8fee85f310a431b84a71f9a2be2158c5a107b625da003c83508520ff425184a7000e2d2c25891a9209905962d5920f1fdd001e41a842907fa18a431b84a3000e013c02888cf09620bcc0878de30f1243f2003c007106a14a4214840708160ff41fa84a3092e12c48d481610272051c0a482b1091e2c643c88797021e40cc3888e1119b23824217816507a21d6c95a42b19fde1e543f791170f2240cc39c884905621b3c087922f220a0be46c38e0905a604940b581d524c2493a367cb4922622a8a158cfef0f2a1fbc3078b2a800f20d42948429080e102c1fe863707ea128c2538bf112ca25844b38ba7165e0e3425891a902c20bcc22d810f0272051c0a4814114fa1e446c38e1127e6373c66c8e09089e1ce4819812d06d6023c05c800702fa10bc0b681af064a1c4c16a82b10d9d20d621483fd159e0ff42148b9b094e2f5c2518bc707ea20d43f290351fb520d61fe8637222e44245ea452988520ff425184a70a522e6c5e387d517ad14a63358429094e2d2c3058429094614a43748ba68a5310a433587d5163110a61fe84290a5220d443286630faa2ada437c5230d152196214852912920fd424b886f10ca184c55249498852410c35d48358a5210a441a840b07fa0fd4251892b092e2b1c55c94030b5219042e18ad10a662b52294c8350c6e128c2949109125525162e385a88a5310a441a86372212102c4a2806b092e0fd41fe8529246a19044a4904b0b86167c81b90d523f604e43f2891d13fe0584353830316ad14a63058528929347ec5d545298a5248dc3ea8b96928b0ff41fa8497128a24745cb866310ca184c5ab49458816125c1fa86230faa14a48218641202240bc59a8945167924469a989868853129c31b883508522eec8848ac28853129c251862307ea0ff441a8911085110b63ca8fda8853125c4958bc5174a198c1c6842d0f221e5481987fd200a40442e18be508522fa24a2c53f26f924fe152831a906b129c251893f07ea0ff44a2849722f61fe43fb87fd206608643d0842d08ae12fc41a90b6885b10b45d2494597322f14488cfdb0f2a244249fc49707ea293a49cd3c7083124d62368469125524c616482b7038924b6077925a924f034494e492385fe47ac31a82bd0aed247e1c685c3244e4c7c3fd491b89be191431c49158ad21aec35e879522e11fa60f087e88f770c6c0f582c88ad31ff42b486ba8d5719bc2a086450d1915a63fe93e70d5615a433280928d571ff43f7849b22d915a648a85690d561ff43dd4915922a246c35587fd20222a2c556912115d51eee35d902f0cc6)) (q (ReplayFast.packedGroup 6 0x33ce0a9800524ce33ac6708da099d7001467a4ce982e605dc32a8ce31f9a0aac31586370d9a43dc49c86b7110d1be66748d9b1b32367468b836f096a0e8437c92b699d303140688d4a99c333843798701236e37c2673d1b7020e04a46f54ce383d60b02670cd4f1dca4adc7754cc380c205bc0708cc30caa3f3431b893919ab4a1c05a4cc38caa02247e68637058210740cf9302997b330c66a80d1019632f266acce3018a34da661c0cd01aa031c661406199aa0182009c367002533667138d3d02ba374266ac081112d01860308154995b35bc0ad8e0e993704ac08f8d8080c3053c04b80609827031c6b747899826364a030c65505823f3431b82b7083a069419e8061112d121e24392cc82eb178464d8175195a05543c4838708fe453c16081ed0ac205cc4b48877197f175c8f64cad8caa02cc656838708fe453c1608fcd03da18dc045841d004a4842656d0f7082e18dc1ff91bb059105d66568c9a82e305c40ba808a995b195488482c10c6e0adc20e84f92815327e1c384849937178464d4c9d9a9e398c0ad8df0993719547e682c10c6e3272002cc47000925f616786ea80c301bc15c4005800a32fc656909d234e326c23f81150cf617841608c9f03da0e1c7b087b9050219541918ca5195e01340368561229e13e420e84970296051c63b8cd5050201844be8c9918f1335633d804d14423354143828919af32646684cd590ba17944044c5b9b4633e46aa8c5b1be933466d48dfb19fa316c6ad4ccd82423622665c1df193132fe656909d1f9a326c2f080050582327c0f6862b070e0a0432a83231f6a32940268053197e158427c841d029612c463b8b9c99930b3c7e44b9d9e723d146bc8f4f1a220c945ce4cbf8bb24d4a656c5e1000a326c16081ed070e3d841408565195a32be6528b41232932b616085e1000a07b464d83870aca3f3431582810bb24d4c6524ca79bf638fc0ae8d5a992339346488e7e994b0c8c09a8c0e993f19542518479193b46cc20e4c9b8caa326c347862b1f99326e62385e1000a44ac8d982c0915f1a642ea92dd115d326609391e705c52fae5f58290992f15945a0808a992b16f404c437580a60dd40454c9182ae383a647c15b1b8132360228d20990f03bc088432f865e1072633c6291166001a631ce1d02b635ea62dc08f14f930ee6bb815b1c31304e6c4815b1a3513461c183f2867303a44a78416820b0e0c26883f2800b19542f08c130bce001419c84a31876051c0a58fcd0c6e31dc6d18e3919f23bc407881050b6d30ee0028c130bce3c0400285e10672316c6318f61234e05347348da919fa3bcc0928225020e1c0c37a8c668673304c2f3800506723c02348c04b0d210ce661d85e1067219547e6863718ed31e606480cf197d31a662390f68673178419c8c3b800a304c2f38f01000a30ec2668f0698c7034c0678ce0987730ec0aa4c5b894619546318c478c6e3f3261dc6551f9a0b040a78637012e43dc20e92df08f6066c22292e686733f3431b8c68800b304c0f085e7050219542f08fcd0c6e31e460e800509460024061832318561fcc62d8c3a8013049c08387050dba0b8c29c867f0a6a1c0c3b08fc7006e090c252925f00120ce41918c2b0fe637842068dda800b304c0f08c79183a3f3431b85e7050219542f0841d190e0014061894f064630ac3f98c3b9c1e0b3c76340059826311c63c8fcd0c6e321c32a841d03c2049c08387050dba0b8c29c87030dea3f1c01b85e70bc2090c252925f0096001461d8c69130a30ac3f98cd71bb208940554c3b9f9a30ec61587f31bbd30ee61d8e76990f0a049d54c7b84e2481263ccc130bce0a042f093ab1f9a18dc32a83231b6a31de0b98c5b87e6253c62d4c7186be1baa636c37324a1090e08388b50e0a14e41214c4782ce311a634c65502aa261420e4c67815602340a14c63918a261462dc3830835316605182789877014c61d4c139826311a61dc1551876053a623c2810645310e2208118987718dc32a8149012e107419382b89827304c3f9c05102e605bc7e682c11f7a18ac31b87f303ca146c04588d306ea44aa61ac09114f9304e7848c1318670a045f38dbd183a0b3c7674c2b826230a68d38112820b1bcc3808104983b049c7f04c1382de469c0898e1c982304cc2424c0f82e6022a605c39d24e130261b4832523ad2fe6118933a97df01240228d3297cf2f9c5f781e103a63ae25f7cbe71d56075c76b4be783aa078c0ef8eae97cb3aec0e98ed897af075c0f18e5a978f39740ea8e66977b06047e94b9d86d2023c8eb456fa39615ba5b7c43b23512d260958f92968704cc4694b3d83b60b8a263c4c708512cee30e862908352ca611893009627079c0e248238cc6208a581c45722091ece15e87b290fb3e54288468585b20b4c0918684837f0c3417981bf21d221f254ecdbf1c3e056c6954a8b987605640ab8d1e935f2a2c4d781571a492a2e71289af1a7529f69ec80aa94f3049c8334a5594aa29e4687839d1a0d29e61cf83a11e6d29567988d0b07463d32527c1db03be3a5a435c36900350b1e163877d8efa21aa510cd1b1b1a05746c44a1fa6862ab24a7c37d07e50fbe33583f7093a442a190c94f07de0a9c1904a1d827a302a50dc2031433137c2dc859894273e947b182af2435283e1fe846b083507fe1ed838d0bda1f1410c81ff1ed1) (q (ReplayFast.packedGroup 6 0x487a0c4c4ff0a26062431c4c8d8ca2501401946f9a5121be2639c65123c131b643f83cc957b2af449583db15812af655e8c6795860f6c56c4abd98ce2af4204845098cf0f6c4958add8fb62b1a204cac309362ae2117c409045e0d02542c5e1150a14d456e4c5b8066113c1984b81a3e62e0262cd267029d00ee01b803b006a333a624c04b191902161c3856725d202142964c47839e072c5f34c3786ba2e02007c3a3001d2fbe72981571c312a761e5837915392f5e07f87f28a5b0de42964bc781c61c9c01480b12602020c4d483370a051c9e99d8bf91f7d084e3128c48815b02b410944e388024dd211bc1010e4d08be27190b4832b08dc117819510fe1662030c04700c12a762ed83cf07960e4c1ae496b807603544b5407d808e01f219bc1ef192d003e19b8a9d001d2e760228b9c801f00ec84c86f307464a14007907c973b023c01a9099058a1bcc14380aa953b1bcc8ef49cda5ba00ca4b5c3692115249e0ed8c988fe725ac0a142c5820a0b1203ec04b00923772030c049008a3472004c05103ce022a002c5e10caa0014030801b00fa1fcc0048bc718563ba46d08ee51cc6035436740098fe601f400d80610946001432a85e1178e2e740a581470012001c89589cd1dd236846f88ee519ea38d41b78ce701a2024445a870314fa073c37a8215058e249c4f083db1dde14ec49549cd8cf63ba46d08df11dca0dbc4e68a9c801301f40028da10bc21954030801b0fe62f1c002807d1dca0014030807d0bc2195400d87f3178e2e740a58a8b17ae3f3418d82c10c6e0c448959205236600225ebc0d119e92f1e25180df129e0edc633841a973b1fcc03e801b000a3ba47318da11be23b941b784bb01de42442128a9d9dda27ee1e18ee2801301f45f3801b000a339c7e3800906de04a445a8c471bdd002603e801b00c2001476880091dcd1fce3f98c2b13f52a2e884862b0c9122ae4558e2e93f701843f9814700fa0014457cd4f1c6a05746f848ab82ba37a23f9c07d06451b3e25d920286eb31640a142439ace39bc0ad8e0680fb006c03084a30caa1784121814b01ce338c7e682c10c5618dc8958c7702de0c5c61583750d1e11348d9911500f918c609381291e0513ee06880c51add090e7b0801b00c2128c32a85e11f9e338c7e691a7058218c43158637056e44ac50387f3029a4f5465e868f236613ec6698d93006a090c02b8dbd1b6e1b246d444fba7520c7416086551156480c052895d115e4eb47ff84fb0d9d22be13486c3062922ae4558bef178e39ec44348ab93f6049c7324887806e492a3f9c63101c608c48c682ab09f60264134831c8d93078c636424393f630da00dc5e100c2128c121838307e601bc040801b1949090e3648061028e001400d8243081a1412364c01b0645090e0a583228037018425185e124b2006a057c029015b00b40a1405995162a7200dcce300c2103420384a30bc23f3c7e686310c56006c026805902960c5c61587a9110e11ac046807d896201f47a7408d8d9a1b24363857d0bdd01f62588d051e0e3d7470d8dbb01a2049c0f1824280b303741608fcf19c60c7413381bb11560aac058814c8037338c030840d0bc2006c0b78173062e234c02c83870f5225a404682ab209632fc2b0405980fa006c615831700c2051c0a581731f9a0adc1608ce3081a17843f98059055608546818dad015a316c09381070e061bd492680ab011e34b2056c0c51abd01f600d816f19c605cc469831700c2052c20684a30bc201f41c387a9011a0aac825856708da25e45ce408d8b164bda03ec01b02de338c0b988d318560c5c030814702963f3415b82c1081a17843f9805905560854510807d006e0ce4057407d81a2341202cc297201244d200dcfcd056e18ac31880611ec20b048d38fcf19c6103418e8ce9029a006c02c83870582338c2f08143062a00ac00f807d062a0b0432a906d03f200fc27985db1ffd01f62b3856509e622ba02cc2c11f9e195414b826918e600fa00dcf65197a4ea403e805919a6326c9d48db51b5236f46d88d9703aa006a02ccf65197a2f5c08392030e061bd40a1808d00b202b41ed8cac80fb32f403e8d9317ae041c7e38cd099d30c749d485e1029208c48c680e3055609a47b2809909e633645108c13006e2f5c08392031f8e32b46318e6107c2497a609c0d5182522ae02682b901ba18c41558233045622ac135833099c3075464c4cd19ce22fbc5e386e498e713cc7ff4bd7824e049408e8dc6978f2f5c5e348e398ea31cc31c45059dca3b647708da119ea38d498680d1073e2802057c05719a2049c08387030dea12940f18d13015e3cea19dcd931cb2397c4718dd080b304940838fc7051e141467e8d130676016429a8c98930701344c14c47806e0dc445a925f1ba90cee09281070e061d846838d0b06d2311c19d4cc38bba3ffa282ccfd1a16341c68981e30a09311e1ed920282eb1bf4082c6fb0175006e1b6801a813b0eec7c4406180c2066c0ba84450caa04140b78173188e027237cd287028504160308155020a0c8a0cdc19b0581041611882c0813b107449c92e501150186030810501b6027406091212336054c8d3814285bf0b3c16f433986723d441b38f3e86730dc41b18f46820b01842f081770df20ce40b981048df3018466180050bc233a467990f707fa46a46758ce10df1) (ReplayFast.packedGroup 6 0x69a13ec49d16e106ae8fb85ec834f12040d540859d1639540ab8e1a803702141e4801b0d2e17840fe81a6810b006c45986290c4e18742ed80850792131407183950d2e1a642f0827d09aa4b541e680971a062fe411a822d23c216641c9915c879b0e540a7427d9166189c34b83cd1fae09f2267c14919b113161ca8322834f069c54e8fd724a90e5600d8fd7010a1a5c1ca43c980361a5c0428fd7072a0f242f081a702a90f2600d8697010a3f5c1ca88b30c4e178413e84a309a909f613e83c8872b176c9458a9d01b60304015839516fd103e61d8e8884df09bc3bf440797de3a221e6c3831a550cee06780d11dc90afe78482b98bce3c020d3c383099e34aa07fc1db03aa3a4207eca6b1d850366092812b1b5102964d78e54810b006c0fe4041a80e39aa00dc0fd010a006c92a80d91a0605149ac401b810a03f40a48bfb0bc20214020801b070e03f404b869901fe4cec3f0822d25fe3e0c2ea867314321944052872705ea46f207fc04100360e1c69a83228037021407e81490035027615c82c8803712b407e8085008209f40a28d030bc234c493d8699003602747c493430a2e150200dc5e1008234c420786c30d32021407e80971a6e09f468186c101fe0f3410a801b028a1ee4674927b08a60c3c18880af102a07340d3833b186a32b415f839d173d0f361bf882d06520f3207fcbfb0ca203fc203440f81fa021493d81450485101e63981990bb90ce66318e8c81fb12b43dc804104fa13142f08d31010a1a643b686c10622400465180fd0672101c207863886730ce40aa44fb8ca216e47ff43398eda010400d8ce90bc234c4042927b08a604d469a8317193e14b482783111a26490c0e58be709f62af419c476d863a01040428d35028e0dfc5d944c5898a021402085e11a621db409a8147061e2e02020c4ad008115066838c63193a179c65644c5898a132c0aa40418bc201041c188c50a811a2606380cd198915062f080850cda0104323901507064454361830f0a823ed496c8b7b0d3203f43448bfb01fe3ffc0a188510b7929ae1678e0c90a3007c2ab8ca48fe729ec24e8a6a8d13101c8f88851121515060208383010a178480a91d30c8e19b434c831b0d860c3c11c8c9703da03fc7ff8143003616e465f42bf9ad2056c7054041810a150423f8145202a1a241c3866d0d3217843f98149061e0c8c07181ef0082006c2718b41057d1fce0a2831c81fb03f43f94541a2320c3c60786c3202a19b404286990bc2006c23f8689070e15040aa84070646091c6018bd7237d150634484df0a8203fc9ea8d228fe7006c3f94c0f88fe40541c38d2d168215346074d2d9f6a19b480a8689010a1a6488c814717f61b0c9218e9b1a471b4c7ff8b6b0ebd32b66568e7e99af39a46e882cf1cbd32be2f38f30991f061c0e24c77823a049c6fd4c19821e1cea60bcc1718312f1e08f812b1bf525e670e8df10bce383a48dc2cf1de9141648d850502b2323a282cd2d02ae348a11bce431abe05746ff40858d32114c2f087b90036361c262840f081a25e4698827d19d234dc2ed91010a0a0534191831d1aee0c4411680b1046a49545e382370b32021404e8d988a0b006c6c38979098a44042f08d31081a1ee42298135029634d464f904f0a0a0c5c55e8f20986b2af47a845058a0a344c0678abd186925e64bc814d1f6a49548808cd892f311fc23e866d0cf6361c2068407081e131400d87b90d3217840a58c7723023ed40b9897923061b0c18b868d195e155c0f682390b7a073c2828cd70efe30bc64c8c7e99af355406b8cd7144132be65782be99af073c0f682c719ad30d67888e0f1a1639346da822518690cde07183369b0f053c6c38d3506fe363c18b8bb3988a44525cfcb9f09362eec2958bb2973f24ac2958b9e9b1f361c26585e11a6234d4827801b0f72114c8c1831b0622363c6cccabd1aa9361e6c38fb50c96363c4074d87829e17847da864b02e6361c6c7847909a235526c0cd81093224826c3cfb51b0e363e92a81529b0f1a6423e84790cda4454361847f062e4604323801b0d1a05cc6c3854d0fba07b42ab85e109a21ee46518153192a470c1e64d8780361ee40458d8107b610226c0c909093a257a6bbc311055535b636185989aab35bc726815d1c1d352e1fb9346901f203c728404181c60102689ccf51a26179c6854d3ba046392a69bc07500e2121268ecd1d1b41097e1df825e9a6b132c8e44d3187061324695c429090934766de85e71b6906e612581b89a2f3d3477585e71eb5336666c8d171a62056c6e24d1782b2055c6934d0d81ba010248dcdcb1a6e057471043399c1e36d419c88b4857f022c944856100460afc48d4d098a9a022a683cfc11cc52e06674827d090a234c1bf82131f0a0bcc2ca43c98bb61a6454e877f0182160c01583c916d62e020b2c49b02c9340e04b80b499ff035c093881893433ef44d082c889033f3424082c0846f18d4319823699f30ae47e64cf3954a0f6c5544517845a08d428b4197832e00ca61bc5db079230da624c047189133ae15b82c899d302248ea4ce7a5fe4d0a668c1ef13052e062ed8b809947328c9794ccf82563f5265fc029034d32f62bf85910481326e11682350b31325e2bf8591047d32362c191068f4715f49bf45dd889e3232289c6b10bba4e4a0c1c183035113fe2ce863f0f46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x305a02fcc5118fa31746168c4b00be238c0ed8da489fb0ba42c3857f09f9139617487ff1819138692e80a6847b303425182e90c4e161c31986350c5a15fc3108323028e052c11e8c11111e0edc30244df824e369211ec5910afe052c11f82e909be13842ae823d0c6a137c2728fcd035113f62ff8d9c89d342246c042e997f613a460684fd00db125c2c8863509be15fc3108f8f028e052c17f806d1f9a497443d886311262034157864106060ba227ec4e9181a189c31084fd0f521a32274c3230c4e18843468c0520ea303423f83230c4e18843468c0d070e220c60140a7814e137c6418cb7182a13a462f48e3824a04ac61344fd8cf6189c31986350c42238c6178ccb18fd08f62c8857f047a029c19984df1c31011602284fd18c92fd62208116808b012c0228c1e8edf07b45fa45df8bbe1dba710c07500de0fca70fc92b1296149c4a84e19a1863e442854c118b0e15fc60842239a0a3a7c1118ede9c2b3d8c81743bf877e17441db92c70c0917e679084bb1e4517ce2f985f89c2332441b793629c1304840958dd09bb3173c6ec4e038b6234e2700c2a90b1a161444185510bfe0df49be4c11886a30426d1c44f08312f966d18be49adb1a6c17b8d6c9bff039c1554a4b94a2292422b8a4a9823328c6084df58ba216641d686049317262c727491b9d82246c7034def9e2e3c4c25a8f10991f07a46474d0d9a1a2efa237c46f026d37ae0eb8690999b31dc6664de983b6078c7544d9d989a4d72344c6891b3a3392223c3fd06ee0df4223861d141d37861b2836b1e5511d628a900e86db035c610428d9bc211d47a4836d1e5902b60568515051937861b78de086b319dc1ac4d91824e04ac6c84de186d20dc47994d098a964cd223ac36b06e63cba239c47508e6022a2a5c54b1a11377e4958adb153200545544ddd83da068a53fc52b0a6a29fa610c36f0211120e064848297c72f8c03546e186ee4b5a30fc61f18421f642b586e0856314ac15842738cb218f413948eb8b6223aa168c3f705a1376e26e911c86bb00c41ae4dd98b6218126ebc63d273537560fb81fb13791f3e4ff801513b513fe29a84fe8a9b13743e741c18cde15340e0927e8387070c2a693349b9f18f43404dcb83f20c8a6e4caa1002a2bd26e3cb97002a2c323bbc77726713706328937c88474d2c16684229b7f18ac3474c5b8a4644ea2b0cf6b0ac221dc1c283ca909b06b442642998ba60a649974beb83be2faa107c20f0576062a162c04505892dae32a8fcd15af18ac346487f90fe316a460cad705d50cbe5b588c1065d36c67b389691e9536b604793789b4b00dc832930c9b4707540ef8eb09b3b1a240628d3c94f3077c0648a78815b0dec93689688147028c0564d639ac6380c0ae8e469ac33914700815d1ac1262e4c58e2692bb2574745487183da069a2a9c1df10e115462a98551011534a66948e549b0f0ebc2fd85f5258d361672a8f191a223bb46dd8f451eba16dc01a80cf0252012c1b281e1211934a67768d111b763c646b28f0699bb089437885b6997732ec06480c519b932ee69480cf19753596986917d0b6d34de6b28e4902ba3812696c41706fa43c2660c38112d1325e06780c91981048e09181291b0920b613383148b0317d469b43ff81c6326c04c4115822a3e8c2c083ff2041045608a814e86533594702815b1cd9065e194882c822b065c64b8155096240ec1799255027e340c03f81151679325e0aa8197016640ec17990010f6212c459e4197832e195464b41979a5a065c2588d731b0d065e0cb84b11a5a36726c3cd871e2936766c38f589b370ab47e6400380061c626ccc3851189363e31e93129b0f2b6424e84089aef17449984d7395b22aa418189ca9abf08c41ca411f8256047c6fb4d499ea6385c2128f429a6f17ec1528cf69a6b12644fc4d318c521052696c4b119dd325e2718418905b20b464b485190a247b2364c12f0d9134ae04191d29a47083418690529a433fa43494d0d96b22eec00a8b16935718f48b242798b0a09e2301d2111356180a168c5c305a212521ffc3ff082e43e444b4cef99de3d62683c4270d1533de072809899df3a2c25b8f5499d73fbc3ca8568832f43dc0a7863708020ffc0aa82c9012e065a639cc7316e132fe2da901c97c319647ee4b6997c22da400a8b2698e731cc5f846d98db2330213ec27d169d27367068e1d0a123792369c0af0da603dc4e64caf8932126c5374ca3870e0e0c3014c9d9a4e092c6f24c978ba20f4a649c3870706181a643c0a706da0d846494c73802a2cb2631c04d00a60f2a61dcf4323ea3b2a3e7c6610f9e404261ad0432021303e0268d0c97df09a4130852097af167c82a4bb39d0a38540ad8d72973f359c703815d1c9522ae4558d4886b30d641e24b8182b2055c6904b7f989e055c6204b3da7923a2a55ec63d0dbd21ae068886a94d7049c59e499b93362ad2304c49b0c1128661b084929403047464349e183da2782201c3930805120e02484828fd3035c3f448e58b822392461c677118526be6ba8e8702b239422c9ce5f1bca056c6a245898b12164c1e945578c8a155c346485183da062a3b6cf3b195e3b8236cc24b19dd179e0688a008bbb3d3c8e38eec8a834a0c1938c448a2f3a4c36c801c898b33dc1d083a31ded0f360ce8c728793481467581cc85eb0bd418a439583d6) (ReplayFast.packedGroup 6 0x2aba414cb850732006c5b3810f21ce48545b84825862e0c3c1888729155a1a5c2ea88091023336415286970d3202bc05192d327524d0c1dd85f29013037406083c3005248ca394c311061e0c5c283872914ca298c7d78a5d0a4e4f04530855d067206ec1cc816314b2006c52d845726c51ca60db85071f760c5c140834d016e06ec3df88b30a460f0c72f89cd0a1b055c71642d586220c3c18b804f009a01445a082d5155a210c1a688a085ab0c4418b89f705aa14345bd88cb0606218c408914d17fe0b0c45f450d96820b5445b804d009e01cc03a88c70a1a232c7d785631162149c19c450d918e22dc026804f00ea0c0c4088bff117e1f84295833885ab2d0403a82810a1a0b54181880903f61ca44c3888b10562ffc03587e1105211144ba4729904a0a94394482580a20134027834d10491ca60378051009a013c039807505561f84394834d11011ca60fd8051088a00144c08971036e149c12c8e5d02b241ea16ac06f00e620f416a872910b920f60378073131a1ca632686ad22c60aaa16ac1fb055e19a40db85c9112e1cac39487391f1a0b541e08051009a20f2286c2af168201440268b7b0a1a263442e8669036e17240fd88970e561ca439c8f8d05aa0f0441eca2302ba34ca286c3030a1a202641e880917fe001442c450d860619b40fd8a130cd206dc2e488970e56401c28685231e95284e5a08881104a45345ff82c3130127de0278317009a0102482d06d1ece220a460cdcd1181136632c90a907d6148c26c88f588a6373a44bd0bb06451d6e02790ca8a8b001451c44a18bb63a6a161c39900350a6600d914c8307060c3dc8b988307085c1288b4d03060c0c48289f6830709445a68b0d030612841618b970c7a4c6a0c1c8f5172a060c5cd8251169a1a640fb81fb053227da250c2170b3e16b45ca93a713ed0a66534831105310b0e0c18b9b080a085a128c18317362f7410b418383062d346e382170eb62ada0c1c8f5172a2c343328a1303060a0414f82a914d21aec10b88f5172a2c344fb81f50b9616b43fd8fdf04a206b40db8b93217a2e5c4d5849702ee225a0c1c8f5172a085c1f5818314d223d45ca8a830b622e4450989f70b5a181c2918545172e128455b82b50585151629188f5172a2c342a2913b1725060e47a8b95150616c42be8a1313ee44841868d230306466c1114a83842e23d485c8b949427085c482c8f5274e2e5247ac005156d085e3dc8217156d1cee0e6911a842f241432a82171736284c3368fb5229a23d4534868d00362d342918b950a8a23bc5868b9306460abc83d873b050205743df4a139732085c5cd8699000a2e54509912106220a645a689f706063c2a509cb0d172e18f45c78a6915060c3c5098b4c950729a45868f8317260f2488d4a13855e241424d914517be3fb44fb87f1119a1b145c842179732085c5cb8b8f22622a0a10bcb8f150e29a48ad87f72092086431e8a13169a126c10b915702724c844fb4a87971e4484541cb4d14272c346e38a1313ee2dec5cc911f06063fb43f8849b230d284e5418ab692b346845098958950724147e680050c562e540cd8649054a324c65247818f2a1e843c090b7097e055c82e4a7fa40a24c2351c5ad0d451dfe3bf8c1b150e14d4544477f950629fc54046ff8c7a3aca050c31d03760c8a015ca9d018200ac0508c36877f0efc04245ff8b5616945d444d78b6215442ff43af87d6135a14cc2990efe0ebc65a458386b61bfc19683cb0b0601fc31c4c11a01a2ab2606d00d15d91f3e3e789ea980b1e44336910e8c2f171430b44d7895a135a601c4dd0b9215ea30bc1fb228a185c3e94bfb821e27321dfd0011679011602283be95c301146b645f1808a17c22f9c0450be526560228df487ff01141ff4993808a361a2c0c0450b01248e0228c9a91cb011467b48e3808a32fa369c0450da5230602291ee84df011413744fb808a13ea12fc04504bd0236022808c831301140c44195808a0652447c045192906fe02281be90f701146614265808a099204cc045013117be02285ee8d2b011434a4855808a2652406c0451ffd15de02285768fff011496e47f3808a40fa3bfc045262909ae022826a877b01141de46b9808a490207dc04501f51a1602291bc8c7301143bf4599808a166231ac0450c7118ce03f80df022e2cf2316c0d721350d360db8592864b0c941a646279aa635041678d1e8c434c943fd445183a6076474742e98b6a081c17443df8c7a4e6c3f5878b0fda1e3c2cf845110aa239499c934b0092074c1ef8620884718f49cd87eb0f161704295842310a918860978c208bb32e245e98b4721fe2a422c8c6251b7d161e46083ca8aff41b46d844fd896634d2190c179064103e607c8fcc888f0e0c223423d824208f2272c12f1b21047e096811e838717640e144e1893a410c749860b071a18449a0848c845f0dfc11742778cbe1a120ffc5a103fd060e0c1827685d31a6c49142df995e1fca11ec1d505bd04063238992814f076c9bb406d819e3372022c04517f5017e1ce86b8808b011402f806d1819017e022804f009a315461f815b18450116658823d09ca01140a5919f197a30140534045847a467c7e784e5180a1384602919f1f9e0ec4643804505d2161c0a4810100be313491c933b004e49ac60644e5847a13947e784fc820318cc31a810115c2)) (q (ReplayFast.packedGroup 6 0x4afc1f583af242a00aa19bc07b27820cdc3158fcd15410cde01e831114a601ec59685cf061e1a6401f9085228a1d3c3ca909f162d00fe15482a5062e195401f85b1101a02640a6407b812601ec10fc66d066d01ee049831700f608161cc84ad069901ee03d81898f722cb203dc093062e0c4401e807b0b3a06240498317062200f403d85a1162d01ee049807b0732006c0c48b47164a115c741813d1c9e02843d88d7102b6439a0c4c3991f5e2cd458e8079162101ee04982810312294c5a385c50a6a17ac3e3878b00f60e6459241898126062452885c5050208143a28b14840b29443e282191f1a3de424b86428313139c0498535031220fc42083991492292c00d865d1eae3a0c78184ff25fe04ac0b581db18e1062629a863f050217142f587c70f8a1d8c3c58f8d09da063403d8399228a0ab41648a96807b0c441878317050200f4522818915fe08145848b7b1f5e2c1c58093c1160a17142ce85350bd61f1c3c5807b07322bf2102c18915fe227c44d82050bc20a9415389d90b5a087c24b8377160e18f435087eb0fde1e2c3d0839915fa197422b87db16410dde54990710901087e0c48aff0936053c05085051029081657f8a4505022c142e2821f160e0ddc24d8abd1e0a148c295867f155a3d4c34b82051f110dde31e859f148a171414084970d421fb43c7874515f5087e5828a450b8a0a043368377092e0b0c34786930c76087a1bbcaff0936053c0508815213a1ec20c4c11f031210145834189960a49d45848a450966227c44d82810946062431e85c50dbe3a1c782814f0a7614e4095908b014202e46ba434d803609020c4c49d15f5047e25180fd87d612b426a403d861e00f407e811f07322abc3368188866f0e640c4c01b277d047e01e866d05aa0c5c32a914d0d1a0e1c08f906d1b95047e01e866d0caa1a348a680fd0622148c1878fcd007e0ab43558aad0732006c5308c1916c503f616a803d014719b4482403d86220c3c18b8699007a173c15280fd155a1a5c3398809023e4d0c2908189077617cc0518cd9134a04620c4c6730b9e148434b88090882204208fd3a9073200b434b86730b9e202408c881081fb00f41528311061e0c5c1cc80fd0732141c7dd803d054a0cdc188830f062e047c0db85c91cbe3aec0c481f5112e1cac80387e70cfe3b2488085931bca06ec286418993da271408780f91bc9047e52c87db14ad03f653189f316ca06dc2e481f5112e1cac39c9123055a3f34558403d866e0c441878317050200f47dd8aad01fa062408f42418946134a0c4c6691d9a06dc5318a610c7a14ac2cf85c10dbe17ac24b87c709a61e2c47a411f8502047c1cc818914c206dc76641898b3e170400d895d19de0f5431984970bda0efc3e280f920921a8431e8ab0823f2db44958a5b0b3e0d3207ec399061e0cdc18b8311007a3eec0c48083095a1f844d48117090a335c08f80fd037649541db83c3130632449b18e11051e01f40e784bb11c2422a07ecaad01fa0dda0c4c4ad062e0c3c1888337007a3eec360818905462ab434c8399048206ec06085ef0786009c2dc81190aba335c4e6810f02ae29640db8e2c84832ab41bb864b022e1ec408c8087005e1f848dc82411f310dde2c98cd7195a06dc5318a5b14c2296425c8422848339845d18509036e3bf433f8a6283134b541db80fd03120e642148116831312ac28d40fd955a0ec49fc85930672142407e403d862e0c3c18886970baa19cc404803d1f124d0c9d4802d1886062201ec317061e0c4419b83770ce6175434b8809007a26a496c82410ce6175434b869d0a422fd4256852d00824fe42c98cd7195a35cc16784bb1c2509069d4802d022606260578cd8807b07bc18886730baa1a5c40482a3007a16e4956934910ee1d7a01ec317061e0c441bb86730baa1a5c4048699007a062412083bb1245090634b8241255e310a120c697095a20f465642058862006a0c4c317062219cc2ea869710120c3c9698521005a081490282410312021c08984cf26e906261889205040a090434c8029061e0c5c97f840709ea062420584e2880f1944393403d8baa1a5c34c803d25a608141d6859886ef0b041a893430ce61754290837b25fe07bc0d084f3100a19cc2ea86990caa20340a6435183ce29fa1a6c7771f4d0cde18783510cea1b0430e8311062e0cdc15486ad156603e41df4337861e0d443398aad1f761b041888317066e0d347d7855d080e306c1bb8b74880f101c050840e869b0a045c48a65170a0d3429580b70f7d0cde1a886750c3a0c4418783170f62045c4d49163066d0d463dc835086ef14ac2928b7686a30d4418b830f06220b541bb83370a0b0e643d84337829a0cdc11882c115650cde0718b8514ca2e2404189a913ea0cdc00486b3143d0dde15282a911660ddc282451b89461ec40a74505854a27d45ac85af14ca07d4140838d1fe22ab4282814d267600a40138c4325a514163d880af08824b4a1bbc5cf0d3216cc04c86d302990d46188830f062e1ca4556835117124f0434b85d5101201ac90a892b16ae0f6c65691d3070a0ddc7c44351862e0c3c1888729155a0b54412835110510d4e96993a906a6339a1a8d2150d2e17544048843010e0d4404192330a36454c05788a70a09210e34b8faf25fe40e49a183b103ce4ea490280af12621416282883d99e6) (ReplayFast.packedGroup 6 0x1a5207dc0fb087244021fcc61d1a610f9627383918ade040a11ec23d1ab50d4e8db91a5083d08f6028804f1a4e00fc11e83531a3508f60278d27047a0f94381839087cb014c6b58d6f06c60144027803f1002349c6bc84251ae235140ea812100ae1c942528d3d099622b41ee88a4847b01440278d2700a635ac6bc84251ae210846a2807109922f6433d823d0e7e3f1c1c8d1b71a350d4e3858a0085db075416782ec86770dbc09786e682ff17444c240f3a0de398c0bf8353115e37c471a8edf1db203cc6d0833b19ea49541388eb117ca4d4219dcda120de398c0bf83531be238d476c80f3125a1c0c19d816f07ca47a219dd06f1cc605fc1a988af1be23b7c76c8eed059e3ac413883b7240a3b9419d8e97072247021f2cda120de398c0bf8353115e37c471a8edf1db224b438186f501b601340e78be5149e078c02e808b04e23bbc10a92650a8621c21a9ceed20de398c0bf8df107f23b8c1a9840b1dd6103c6a7804d01b605141db8cf51dca0cec1b183a11b4204741f291e5116a12d477081cf1dd204d494b440f9b4241bc731817f1be23b64090840b1dd60d4c1fc8ee302061c0c0a286f5006e41bc731817f1be2048467a808f018a29f49428405042a0b1c77089e11ddd0d4e83783531cc50fe68378e6308160d4c1fc440ba0de1bb21fcd06f1cc60fe477583c31a9e36848378e6302fe37c408e83fb07623b921bdd2ab12590d761bd84750a2a0d721d7c12d208d0d4e0bf8df101de36820bfc131036236840bf81271db105fe0bf8ed8864b1194293832482ff368471a80f106a63b940bf835f07060e1477490df08ca10848c1417f9c6a102c37e876506a63b940748131009e022c1d78ee102fe49e4210843706923b8a0bfc3af1dc204c402783531dca03a40458e351b4203c4774836b2306108423290df03da25a474b8eb102fe4a9c16343af881e04c402783531dca03a404581cf1b420ebc96b8c990226437c01785510681103e098804f06a63b94074808b24f210e463a930b0d09102e8d58da086a7368476c93051c6a4c348c18eed086a3ba4383877908823b8c1b28421024e118425a8eeb0096013c0988113005e009c67c87030dea05cc0a58cf501a202440558da5253e08541a98ee0880f0ff4696440583c61a421d7c177075d0f961d083e526ae040a1fdd1ad256d0fe60a28cf4875f41bc731439186c627ea1bbc0990b624c0a1a9c35312e6330407f435383aa078c6f492451d9d0d360ea8886866f26246db42d5857a04fc13d42d38cca0c2a161c4710d2612a42ac82c30ab605c423893d0858711c4254875a814319a405042b79f7a06043de935483670e1c76d808a814317240db9344807f35141678d26805712b41204019805600f416a8311062e00fc3368b7b080a4274323906d1ece24144738c0f03f2006c6ea80190142282450883f7093640f2050c303014100661578a2717a22a3c9e7866b021e0fdc00c41af8586453201fc399035e1ee401f803d00560abc188830f03660adc53a833717890ade09e82af0cd6043c1fb87d10e1a1cdc3bd815f05a6441415b892b096e176215bc3f70cfa115c9a38a7a836700ac1888317095a03f4102921504822a3c5e88bfd1f7644040879146835f128c24b87b9007e00f401582af06220c3c0d981af0bb106ce53d8bc5027a450c85b41af892e1ee401f803d00560abc1888281056e115c22f845d14ea250449e81fb228a40f43a6874f07f20fec7ef87950db615c41c89003232606bc0d987ca856f1ee401f803d00560abc18882b714ea0cde8a2874f0f2a427c10b42b78056197c01e82af021e04f482e83f704ab1f443bd418d85a619f4215411f88f611dc44140a382723362050ce6b26520ada01fc0a3007a04f434e802b055e0b5418783170d3206342e7811f125618f401f8e410142095201fc2a51ae63f34315803e823f0c5c08f42b79c821ec40204257860626ca12ad0a11c8201042cd86d2831b028c188830f062e063412a8a77147a128c8d3937484ab08142a2418d807a04f401582af062e0a040fd83c10e9a1d2c7f68fdf0f1e1ce43c587f1031a167c2e2825504ae400c2f585ed017206b40d781b70a460dc49a184ef056e081449542b78c7a09dc595876a831b00f401582af027a0f047f687f100d6197c31e8b2b031a0e646a58bc0831b00ac90a84ad1f763b340db8bb0814700f401582d506220c5c24d85e5014601ec19b865f0c7a442c1fb818d073228da0c6c0051f9a26f453882c1056e23340c6835315021dfc84a433780d6001451f407b89360abc0fd807a81470a9401e849b0bca00ac15783110146157c4df807ba07a183403d40a3854a173c01e802b055e126c2f28311061e1a6432f863d22160fdc03d89b90cea00fc4d9407b893604f49f183c10fca1d3c35087950ad61b6a015c03d05aa0c4401580a300f60cdc152849b027a17944da89e527c618f43f286a1138615ac24887971fda366c8a243378126126c09e85e5069a4f8c19b87e51bae27921a6c49b14a218f49cd87e5073240d485b8a48866f4f8c3f2939b0d8a18f459a88cd153d01ee051802b007a0c5c03d82a5023e24ac4ef813d0c7a41647f687f10d521274587407b812601ec0498317040903ee07d8f6481470b54051821f012501ee0028a98805701ec1548311062e0cdc259887923a2))) (q (q (ReplayFast.packedGroup 6 0x14cc2068a8a85db24942d5800712ce126c00e83d51f5a0bb419a87ed131e148c2a78319135a4b3432d91670dfd0cd600e83d51b82249419984871f590bb60298051004a093629f851e81eb26c44b3849b12fe1b143f290350fd61e2c3f6831909b6201c026823d07aa014c028804f00e601d41c692cd0e8e3fbc19a80c5128e1e9c80689ad131e158c32d85270d06273407a8ecf02420bb20ebc4a70c9e2262021c04d047a00741ea8051009e3b2c70b8f25102a203c0ad8317028a20d40798dad1a1d0096710801d804a007402181770f72267c63184a905f213d40354043804a093400e87410d6d0076126802500a60144026804f003a1adc24b804303ae0e8459e859319b204e41f6875f0dc62f5c1c4c38910b90e86126801d0d6e013411e8051009e051c0a58b9f1aaa0c5c0658be5144203cc63b83a107b20f8448443a1809a08f40278b9d19b6057466f41d78d6e01340298051009e075c0a38b9f062e177a0ebc04d009e090c66c830d09dd010e026804f0086194c6564043809a1adc02781470ca6355200ec24d00e201bc028804d009e01cc03a8177167a090c2c98cd90f7200744d884a90df2251c186885f119e06dc25589250fb626b200ec04d009e05dc66c82430042007c00e830d02850076027804d02ee2cf425480510b261ee466c81390742170c11e801d0496212c2d48846803b013402781770b3e4f9c3fd878f195a01442c984b3003a075c1b884e1009a08f406580510086013c40188a50ed62f1c66b43a18952250c168824f871a2482126c02500a601341e583a1049e0934038806f00a20134027807300ea12bc37c8b9f1aaa006418880f307d20f6c0c188a507ce211a1f4c051009a013c49488ad109e0f9e0878c9c87430934038806f009e01cc03a88ed18c612bc49b86f9241a22fa1c4c98d036e232a175c05300a2013c7a38f99084a2732126c24f061e0bac1d0838907420c3c1268b4112a2318c2ed84af0d8e24cc336891300f2261a126c30f049a014488d43a1861e0bac1268b4100a2260488d8858849b0c3c45f8b4100e601d42ed86c70cda15945a088c7049a22da1c4cc630bb612bc25686c71096213c336884700f2216a175c58b129a1fca127c4ad18c509362958f28804b0094126824f05d61784029804d009e08f47038f211e3e032c1b183e71b5e1e0c3ba42eb9d6a2d0402882eb09da0e2431e898710b6446c46342eb80a601342cb82ea87134b2c5a084ed00a23b0437488a9109606dc499424f849a00940298051009a093c17589250712162c2d5885f074226b431e8b2b047a322476087e30fd90e86026805305d6162c42f89250b56165c1c485d10a1e23ac25584d312fe172432087a7128e199c1fb845b0f261e443cc908103f60ab47c28900849f00946d780251e42014c78f8363009a08f4065804f1c0e09342f091b70e061d9c1f48b6107cd093601293c1009a014c175858b10ba0e2449085d1047a01c40378051009e01cc03a8e071e423224760824f049a4cc44198cd50b5e34142bd83a10f2a0574248431390a60c4c47444d389b613744b642f989464e82173c1f51bb5028e00c8604804b0094029804d0ba20bac17c838905ce134c00c804d009e26b4492863d093a0c5c59587e5206a028c24844d3804a0b9c02680530b0e153c269892512fe1e9c32086e9128d134e02680530ba2006417c42e7809a014c2e882f9278200644d84025809a014c027802518c6174417582f907124f0417389a722f619643fb821909a612a44a1923f027205dc66c44d3809a013c274831701464ff2173c04d00a64f042e882f905ce45ec31e87f72092410c26984e922ae0a9440b44d3809a014c3af917b0ff21e2c251817709b10b9e48e904320221aec32b891082231c2437791cf02210096029850f004a013403a858705d6153c1c4859706822dec3d382e70a0a1fdc10c850d2086134a286c4a31fc5141680886bb0cc624ca173c921122624340c186610b8e404432085a507ee1fdc858854d26da086415682e7247e45e446b44ff92561f6c48444f5922e1f6c49b44ef8042007c0a144ed80a201342e9827e89c70e3443e44d392421e9c4a18fef12bd12ae0298051131e11ee2eb915087db403425843cf88d21d6a105c5cf16820134039829f0622082a0f4c30d062e490c3d18c8d079d02f632c921d0a31005e8b08387201a07a433b85d726a60ff443a81330116005c1e580bd1041005e1fe88750266458423686770bae4d4c1c3900d03d2022c1f6801722be162423bc65101f511d67f7838d03ea3fe2238c4571fde12643c8903520661e6c9d2919688cb1e043f744398c7e0014571417b93860c0c55040bf805610e457a402b88ee2bdc05f8ab1005628fc0868311153e2b2c09e810f02f6392a015c02b017e2ac403d8a9e805702fc55881fb08ee2bdc54f80bf156204f44958ff30e9640cc0bb8475005502fe05f84651ebe2bd42388af708ef4114442447588a624d48828aca88e32f74232c465147e11c43d68af688e340ac4958af508ca28fc8208139093640a44424465848a24ac2328af7061e3e0c8748a9f0e762ba2232c43915ea2d845604439817e1b8a21bc7930ff61f7c24644318d320c444098203052e1a54289823a885704ac0698848884704f484f875112c5107e2fc8e6e881f1d4484f440b813e) (ReplayFast.packedGroup 6 0x21820b0c01d0f51050e00e842681eb007446440a5803a15da045c01d25c501d600e88a680e700744514071803a0582037c01d0d5d014e00e889c80a300740fc404f803a220a026c01d089d00ce00e80328087007404540259c26008e6e884bb1c1d008625990b709220e3410b401f8b8606aa00ec023004a0074038801f11da287445f401f80a6010c0bb804d009e0c340398328803b007400f8023004a03d4168401f80de093a00ec0250b86014c0118663008605dc00e83d500a2008400f804d009e167c74987fb0f1e17b41408275061a0292029c025004600741ea807501ea050c2e1859f09c24edc42387c300a617b20a1c0f500ea010c00e83eb0046009442c8917093a21ca07ac139008605dc17640a58286336203ac043003a01bc1f5899f000a224a029c04d047a008c021801d00a601440278c9d04963b3476184c9084a3b22011c02300de250c0218025003a0fac0c184e1126d01ce00e8051009a0c3410683b504fd01c600e83eb008501be93a8043809a013c01180250d6a12c4021807305ca01c403a806f0df234dc052831702ca03d45bd867b00a2182409e89431a5e20bc7158dc31c6238f415981b88087010c45080f52262218a021c023004a059407a8b7b0086250c46f8b6104a1010e012866500461ad4258816501ea2dec00e804307aa0134027810f1a4a075c4c68569233a126c3d087c083af009480887f70432013c01186b50962043c0288de3036e38140b28fef108e0c3446b4165804624a401280f5008625445bd895f20221fdc10c845b121103d6012802301ea24ec32c824d128618f449486b5003a0f5424d8f7d1efe130409c81670962075a07ac24d004a03d44af892b09d223c207ac2eb049a269c01286630046059491a864112ea00ac002806b01ea24744a2820a85d7115c0128663003a0f5417584bd1f0e1e6a175c01d092e13a49c28e2080471e9c1d483a1049a257c029804f062611242298025003a0f540288021003e008c02683c506b218ac17582f310ba0e2419a8de302b6350a1d4c04f062601340bb8b3c87430c4c1e783a1004a0ea481788ac87530e84821890887431a74029804f06261124229801d07aa014480684e9097a3e2c012801d07aa40443c689128627014401286b5062605dc1f683a1049a059c00e83d509d20ea4260879b1ec61afa1d4c909186a25421d0c31302ee09344af8167003a0f541d087fd0f4213a426043a1804a40bc465433589863e2c8ad431389520bb409c8025003a0144010801f009a3884806824d028613a469187a70626269c4908e2309c50c4e1898999130d0c4e32c863d1efd0bb6026804f19b10bae46588f9002a269a126c01d0c9a1ab471041d7809a013c05240438bae014c0289150804b00940eb804283e73af41678ef283af05dc010801f009a013c2568bc3061e050c052416587ee24ea07ac05300a20932021c025003a0fac4d180051131009607a81651682009400e83990086125c1ea807100e601d49e081d7090a158c18981f312a2387c17541f380ea2d0403985630626013411e805300a2013c10582ed139a0f2c22b891d03e625d2189cb41009a08f40298051009e250c499892f030627340f9c15d21d9075e0268399092e1a6411e83d50cda191c0fe8eb5075a0bb4229868b0a4617f42f880f303e6075c4a18929125e060c5da90ed0f3a1f020ebc04d047a03241cc82ed16820cd422c8313131a25ec49085a71fde0e343ca8c0303ad0c4e5a083a112da24347f7838d0b561ba43cb87951806183c7f68f7506250e86029804d009e1904362909509d61ba43f287ef03b240d43d08819216e2e0426042ed85da0cd425e879d043241247f789210d8a243219ac95f121216ec4a542ed928624a43c6818282cb00740128399008601c40b28bd9081a14ca0b2c0250086013400e85b127822d041cc84970d3208f41ea83a105da4b5429180f307b2265410581f302ca250c494818312761e342d58bb50faa18f422e911708be1f643f686830632376c0ef82c50e8d05960b284ff12bd0596026823d009e059448e8457066a384a0b2c04d047a01440278fef0f2640d418c879b098212f40b3812d079611540b287470752164c112848287b30074021802500a601342d893c105da2d041d092d501e619441cc85db0d322c7c977862907b208ec472877d102e207c40d847110550f66952841a85db0e841cc82ec874319b486742ed892e2d04026823d07aa014c028804f041627347cc83cb05da0e821e5c95f1286115c4d343a18306043c45242ed85da24a40ad8bb520590bb608787db118d082e489898d12661f6c4c34043803a01bc03a83f30732010c00e83d5270a013411e804f1242257c4a184e91fde385c81a815b0da9075e105885c80870e64021801d2112014c02685db12522d044a8807100a2008400f804f03ae30ec5ec801b0d0e3d644aa86c7075a17dc4078ae10285010e1cc82ed0306127c2d5804285db0074844804f1c2e014c7a183d5084a12f43ce8219009a0bb411e4335897a1e7410c82ed82ba42da0ebc053009e352207ac96703ae26c407a801d07aa0cd44a383fd05da114c87b8898866b00740eb89b101ea259c24d80531e86013c70b83d5084a0bb63c6892481eb075c4d8801d124a0bb44bf864101e90bb644c802503ae26c4176863d135a)) (q (ReplayFast.packedGroup 6 0x22e02a8dfd1b56022c06a8e4102ba3574785831704e23bcc75e8be526b5035604581451a02051c78b80551bfa36ac077811d02061c0c3b0804f1e22034409a804707f6357406d83c31e1e0d8c24990671e1a073c1bf80428117013c7888055008201546fe8dab1cd6035412280ef023a011c08187031f8e1ccc38a8f0b02da099c13880f31d7a074c90383e10525013e02783a91c81013e0e08145011634041c180e9026a010c0e7842100aa37f46d580ef023a4b5c2f081030dfa1c0c38487331402013c07980cf052a1df40f281f2838301541ee804081170e0c02a8dfd1b5603bc08e8037008e3c64116813501d205140a380431a0207040e7810307963c3c3818691077a022a0e0c383026a472407480430c8e150419783b30382093c0e1862e875301546fe815d07523c621d5c36f02590cee0a28e40845b0edc020805580aa3c62069c0d51e22034c06680c71dba34041168d5c8263040c37e8765069103860a38f1680ab192c07080550796340202ac0e102620154787413187863574084c0cb0495015619d8f0d02123bcc1e280e1029639046d580f11e263c5c02a8edd025e04c41c88c0b09ce3c446af80751d3a4dcc493433b82123bcc1e280e1029639046d580f11e26015476e92f50e0e1de40618131190a0cec7888def01961d746ae8f1b0702334219dc4cd0b02253a02acdab00aa018c53c80d7075504b61db8f1081c33c4c0968d01078a39046d580f11de604bc0708f0f00960d9483381df03b608d476e8e9d1e1a0f946af40e1878a3904078810901c23bcc097813107860cec02b9067039e078c43b8f1a825b3bcc789812f078a39040848131025a3c3c19d92bb01da36ac1d88f1107120e7c78683d9046a419a096cef31e2604bc1b28035009604b42528703078a39048d58daa825b0f1472080911de6042409881df03c608d476e8f1b025a01d478843c5a60a0422096cc091e19042608487b11cd604b432590d91c8205641d4426587863572096ce6b078a04b46d542359de6076c132412da40639aa084ce6b078a108421a84411e263c3c096804b06ca36ac01b83e71a0208d48ed810884cb099474e42359e260d940258e6b025a12cc86c83e921b20edc11a43e99de636ac01b8f13103a3c6c9b981e30f0d0f9e21a8f1308823c3c73583c507ce436425b83b71e2e35740a481591c810f9e78983651cd604b42108784877b01d478d433b86de092e1d88f10846b35747358ef301e605640208f191c8208d475e824b01ee49ac7898d5d03be39ac0958c431e1e0d94162423581ee49ac7898e6b01e6023c054803503be034c0d88c431e1e215c19d86f3096643640558215058e10a49e287a481173bcc38f8d01006a03a407980cf03be10142528f1b06c20d947868f13026a022c66081ed1d7a3a74163918e845b466c642822d046a0ef21eec3b71e3109967798c8503aa077c0f18ebd1dba099478d43d98096015c1e7c3c31e1d0f2e06880c507550f1606a80c707573c441d4c3b71ab90e860a38e408713179c8d543778bc210a219dc04b06ca10aa0bfc37d01ca05fc1bb8984830f0c9c1d984f12546061c1d58598812b02540ee42e983de01ba006c04703b627c48db87210e060034983424395b60f6c56240f987b6007a022c753067500ae108814105f900867da87b90042108434c82e9160e2e24087849d08b61e543f78a8d00561ec459586c51c36385c31d835916ee051c2d8887b008a1b04121402b80421084583845b125640d43cd87950fde127408783111fae00ac59586c507120d645bb84c1053e0f546ec402b9b8a03e401542e985d21f6c010c10d00420d6e3dc8b6680430d6c010810d16c9008631e8311021a1b347eb8b5d0cae127c88b87eb0fca1fbc3c590350f420e8424f838900410e8646e88d9048a12fc260845f08ba0f6c1ee8b7d16c60a7c07943898272059c0ac8d3b1ace44041db841e86b7127425183111e490d6631e802b065b001403542e9951a2e245b8810d16ce115c7f7879120664414584403d895a1b2c01e90b882f30ba452c817914ae1ee43ed8a6485d30ba43dc8a64802f175434c8677095e0d6c00b832d0852160a174c35905d229842708a5685d30ba452d84a905d2296c0bb905a85d30ba41acc39914cd0ba65198179093618f41748a5d229e26dc8ab87e51ec64da45e742e988424e7c3f28f6320222ab452f89bb201906e619191090c560ba20bcca6307122dec532835914ce11e4522831502f22984987904314ad05e60bc81b920c10e261c48a61000a28ca1c4ca6306b20c545318a5b16f629941ac8a671e4e291481787f720920e2452e88db14ad0e2686684b086b30e64336835914c2006c3248a3286b3296452b907114ba2dec2dd8a64866b175c5d64329950a02fa190c78f063216841d385ed01520a0489b426fa4720e1499840df81be09ba189c6130c32449200bc35b002d0bb6154814285d70cf401941b3893618f430f401d803a06ca174c01d1209047e00e811e85a3007426b42b3803a0ba213fc01d1c0109d600e8c6c84a300746d1424f803a3422126c01d0a9508f600e8472842f007443f420d803a1542105c01d1a0d045600e811483f30074369409d803a02720cac01d032906fe00e81be82e300740b841d7803a32920dcc01d064105e600e8178835700744774165803a) (q (ReplayFast.packedGroup 6 0x48943d1820726f63d84165851d06522f8a13fd30502a909c640a81bb1e4909b623c8497239a4f5a132c0d7019e342a131c65d08ae1e0212fc9150fee3e342b487950625096e157866512b1095e1fb88648497386c9398f54846b0df41fc422f9bc23cd41b08f40845b174431c41f38c820d1a0e1c1c3035640520e1c1010645070609e907a835b03bc8f4410185520a9c08082ed00a21a4a09bc62515ad0406043909d00220aa4153805102021a4c09b854f068200bc08c418782521182046c3c70119035632880d481bf022406f403180620cd20bdc5cf247105962cf85fe82c30c6c008831c81db033c2a940e1882208ba069c0c91739029e3968560811b037412f403f807e356a02ec13f0629014623e847f008501060a08032802301740698041002205dc596816100a1010602e816f01c2029c020801102ee03b424d805180a20c5c792405180ba30ac0288699062e051c7e68b9f0c560232076caff0606277a02ec0a700a201040088177062e03b454c816521d245fc9808145028e126c02e41658d3a04b20b0c499162d03b600880e78f722a82053c16f00a2004418b82971f063edc77a81611d82044c0ea80ed23d236ba028c7b900a101766878ea5044e270a028c05d062e029c6a68f7b0c4a18dc0b7814712720142053c05d1ec20c5c874804100224c044e1932d028a029a02ec05d00220c5c0738165053e0014049416586a2058677a8e071d8204840ea82db0e7e3f1c4968dae81cf0044020805d062e0a040738297025b05ec54940e795463bd47038daf199a03bc4968a93146247a438281fb03aa1b745f082dc81c3195418b90e9224209b43d782b50f760b246ff827f1a71035619f820d26f90176615805d260a004418b80a79c963bd46d780a701e247a492281d51d8101769828011062e017424b81530462029a02ec2151dea3c94725814b1b5e341498693770e061bd402e40a79b5e3bd474f80a71c95034e6718faf22a61202008c12d062e00447b090e900ea010477a8c771c0e246c9b58b1304c6042417e8d671d3e0514682932d018a003203ad30501a9004603a801102de014c14d812d01ce0c5c77a812701c2058405f8c2b1c0e034c49689a10e0a150c36e8f2903c60b8a0b0cef519161554322905701f60dfc46980d3056e140a070c3171dea0104008829b052e01d4070812d02ce0e5424081ad1d3e061c535902f0e7e1ff47e3870f261a24b40af40e19f5e2dec0d64075802205bc029829b025a039c18b807501c20dfc46981651dea3c8478e8f1f024e070203ac16f00220a6c09680e7062e058403a82e910ee3bd43188f211e3a3c7c0e0c2d710d6041c682870302961d8450c8f24835b120405f40118f720c5c77a8055002204b418b81c1038606b455a8f831f6e446c55641ad8cca06b476080d3036e30448c141ad850206b49028b131fba3a7c016817d03ea43840c78e07234a24b20e0c12d024e00440bb8317038207cc116920516263a7c016817d03b64384703892d0e061c1438f86dd031e0b8c10a8015235d08b60938ec101a607540db93052306392c98687050dba0b8c00a8c0c83e73e0c7db8ec1036e2bac03d8ad283830c5c0e14011825a0c5c0e087b900aa00440e1c3511856034a008c12702f205dc18b8a41147220ec12b816f054a014451e835f00220b5c00a8a43110e3e0c1f18a3b1e4214ac03a8f2880230c0c0e18e9f03b629ac39f8fc70e36004492d41c3a40a338476041c1862e3bd20c3c2971f6a46bc17985910c4a18ac0b0868c82630cfc507412d862e36ba084d205052e4912069c0d31c0d038677a8f230cfe3ca206fc651067e4a8497e40db8c4a30f206ac2fb057a4382069c2cf1d8103461dc80de815b0e1c4b44055815a01040698e6a8083010478980551bfa034478c84251e1e09940208f1300aa37f406884251e1e3c6408480ac81a302b402a8dfd01a23574062815d06763402068c0ad01aa051468080d107ba3c4206ac0ad00c601047898dab1c823c6406a814b076e37bc93440d5815a3404068812c815b010405680db1bde436406a8d5d00aa37f40ae83a081b701540208f131bfa036c78784251b560384077811d008e419c11a81311e1903860208f1306ca3c3c06dc3b11e31035678c80411e260eac0568041076e3c4486c8def028e39040a58d0101aa36ac02a8dfd046a22d206ac0551bfa36ac08e8f0d073e0e22056c0ad00823c4c02a8dfd1b5603bc08e8c852122040c1b7836b06e60d9437e8f111e1a3c6c78787091402061c0f940ad80823c4c02a8dfd1b5603bc0238f19084a3c3c0569277049502b602a8dfd1b5603bc08e81030e0e1de40208f13084a3c3c78c8421190a01a4233867b1de64dcc0ef81d51dba3af41dd835d015a096c2f94041809e022c73580d3096601546fe8dab023a00dc023804102ae390478581bb01e60354845808b00aa07047888f1900820d8c1e740d583a6076475e8c7b1d39022e0bb804f9e32013c78880551bfa36ac077811d0116035406d9243028a357468083fb01c1036e06a808b009e3c4402a8dfd1b5603bc08e80371cd6010497880f30786040c78787030e4a074c0ec8ebd240a3a7206ac0551bfa390406a81571cd50356720808b009e3c4402a8dfd1b5603bc08e804702ba35747859255062e34041e180f31de6034478781df1fed) (ReplayFast.packedGroup 6 0x4b204ed04b0342480419e820901390936337824d0d19103e47e8fac87d718543088f6c87971d3c38787950e9640cc88290b7096e2fca1cec40f1ee90d1e0ea839c865b0d1c5b2849306360cb405f43479ec202fa196c32d14160a941a393ab12550d1e22d8a0b16460f2c0c1849307d62f243208fad0fda1eac9938a73068e0e0c5ea445b9aee282a1f5c44506e63fa21e5c493093e060a13dc45b18721ba205ac27b05fe054c10880b487530c3c0b042dd8b5e11d2169c7411d7d0a263208aaa81ab05bc0b980d5041a0f34021426d81662d4a097cafb0a2600f45ad83cb04b22d5c5aa85d1025e2d44136829f05122d3c1f593310c0e03cc4f585230b4a363c81782210c410a2601e8b5b079604bc5a885a50c820b4a136c03d062a058212cc03d16b640bc0978b5107961fdc82486c504da4e7c5a741af82024a52097caa5025e2d5c0d7854f05b906be0978b57000a2d542d885d102021802097caa505ba0f2c09789eb0b5a2a9401e8b5b0c7a19940d785230a7e2ab480890130ff2125c3c5868108a631a20d7c03d16b616c485483cb025e27ac2d6863d0cca00f45ad83cb06162d3a097caa5088a148c01e8b5b079618f433288d111aa06bc9ca8aad02f214fc5aa859f117a02f48cc833f0a2e0a2409784b50c5906be9ca844518b605e205bc64708f205dc345922320c100f628d8afb07522d3c0d78b57007a12b490a8a8d07d616c42da8aef155a05e45a889eb016e07d412c451b96aa0ea41748b4e87530f2c0d78b570732060c28d83a916a9146e0d78b570732060c1e581b30a46126c31e817b15f627ac581902722ad14568e48011192506be0d781c316a906be0d78aa48a270014552406f82de05cc00e816f066a05cc76d806e8a1f395470d815d1af114365d0849b07b9141611c8a55058e27f2034c0691932117490143a19e0e34441d08e1a8147173c051450387e60abc7ec44ff80422d52096c7b9025910e63dc843889fb1ee49f644f58f723432277c7b91b9113b63dc8c7289d31ee427e44e38f7235ca13ec7b904f9136e3dc89f885bf1ee416f44098f72102226cc7b9111d135e3dc8c6689ab1ee48d744d38f722232266c7b9112113163dc8b3e89871ee458444bd8f722c92257c7b9148112ae3dc8a74894f1ee451544a58f722eea249c7b917a512463dc8b88891f1ee45f444878f722aca242c7b911ed120e3dc88f288ff1ee457844738f722b62238c7b917e1119e3dc8a5288cb1ee45a544618f722dc2227c7b9178911263dc8c00886f1ee45a344358f722a42215c7b91749109e3dc8bcc884b1ee45c6441f8f722f42208c7b9151d10163dc8bbe87f71ee460343f98f7228ba1f9c7b917090fa63dc8bfc87cf1ee457c43e58f722b321f1c7b913a90f763dc8bb687b31ee453743d38f722c5a1e7c7b915850f2e3dc8b58878f1ee44e043c58f7228321dec7b914290eee3dc89f487731ee42de43b38f722b8a1d5c0cf211d0e9615e8032818b023c06286f101550cbe3dc82f913ce12744ed42f98f72276c17c89e3065e27a427089e685f30be41d2817713bd0be63dc83a513be0fac19789e913ce128c26a84a913ba23c417c89e4874b0e94197c399065d0e963dc89e913ce18244ec8f6113850cbe1d2832f13c50ea624d863d0cba115c232939a874b27744ed87b913ce1f6c37489e50c8241c428543a182420ada1cfc14104f50e76023812112f90e267f7879305cf16bc55682e706510e1e0258047085d0e0e2e7933102f62ffc1b9c16f1db603a21b1c49b027a4f8c3f2939b0c1a183c8a1848e86bb11b487741c78b42071a1a0cf591e9e0e7479c433f8b861d2219dc4c51dfe3be2177c231100909fe0bb824081eb09fc0a9404d809a03d203bc6a50d4e1834307856d00ee0bba19ad12b000e105a074c38501d2010a197c00513850ca60108178863b0abc1fb857527ee0fdc9c743178b8a4fa2189c73f05c50bce11881eb0b022012176c0130dad0b760028b548597001405f42b7819e08945f541e5942e24ac4ef801513dd069674c8ea30cfe3aa20c0c18103ca243c9c181a483d307a418b8b3683d307a459c82f305d907a60f48b0105ba2ccc1658609164d07a616e8b3303d22ce416582b683d30bcc58e82dd03d22cca15bc2b7164d0bce18b8b3706260bcc15b8b3885e70b7459981c3166a0c5c1798b3686370c0c02a431785ba4f045994313964e0b74599831323a22cda189c2dd16660b2c59c82f303862cd2179c63d0dd22c42176c39916390ba60bb820485bb001454d42cb859616fc59a42cba3a22cdc31e8b110dd2410c58e9011168a2cc215bcb6116210a4e2d78f6e833f067c06a8042814307d4050427987d612c20f4c6751d01050e0a18606838f0e3424c83db074a10da0aac57d04f104de1038239244a1e8c9bd8293038e0adc1658137064604d40a3817305fe093c315876f1e9504de0aa8207047248940e38135056e0b2c9bd87a3026e05cc418413782c2071c14982dd02e6081c9bd84d1026e07a417f42dd838e11e414941c786460a4c103859105fe4b0c0a381c6856f44c414942a783be07547564293840e0a4c3158f8505e60bfc9bd8c8d0f460c8c921817703d21b841e942959b76386c7838cc91d990a4e103937b244a08e43d18f61059614742ae832305aa0a4c8708e1d01e630cc78442938472))))) (q (q (q (ReplayFast.packedGroup 6 0x304c93780c7184a030c05d80ff03b60064085830d030e336417b86b9010626a43c48009007e30720c3c30d24de04a417b81b10d7226a2094c011029e160425180831189042e9d192df004e025c66c8113029e131c6bc40018e3641e41138001015503fe05d801102523a4402480ff053e099c0858d3f02b6064c6e98087026636540c38ea3006e03dc3d886c91d4e3aa42218c4317de06d43f040ff82523a4405d80ff0206066415481c51a7e063c008810b02523a4402480bb025636540c392671d460726034834c830f061c69f41c58bc2012463081bb012a264c0608e2919da3a840138157006a374c84b8f651d4506664d481931a7e03740dd80c11c52009c0ab81131ba5064e0ad8dd30362061e0ac8e288253040c1308b13005a04a48f581bb1a7e061c4d48113031d061e1308b13025247ac0dd8d3f0022042c0168351020202fc0ad8dd31eca365475181a50bfa1b3c750412984c203b2085c0c70216025469f410381760154008821505420a9408182e50252015c06c81870256031c0c58d95060a4a343aa418f82b6374a0c5c0550072076c182875504a61c7484c82e3031e064c8c7835f0cf614dc0be84e70ace4ea4767418780aa34fc18287550e3a063c8c7817d2752351206cc0551cb20c143aa871d01b2063a094c0110376047604a814c821739640668cec82070a5c076c019062903668c7817d2752397a05dc0bb19fa004473480ed1e0e02546ad81591c7e49ec78180111cd2036478380ed017633f40dd8d5b0292031c78284b702da1c5c83f80f70f62310c2108da91dfa0d940c340bb9902004473480bb01da3c1c32589771e0612dc78283b71ab6056471f83ad02060bdc0d881098d72131a081c01112ee3c1c7348f03096e3c1464083b71ab6056471f83b501da07e42fd84c7036102ee00880bb01db37ec73493f902ae06ec71f40bb80aa004473480cd01b205b438a907901da089c74c81eb042a1c4c37d8719006a00640d380bb1ec2042498090ab1d7600b478381191902310c21d84431dfa18d46f584f71e1102ee18a882d048a02ec6ad40eda49a02ac71f808f0376356a070c1eb05dd02c62cb858d0b0a0ffa057c12902061bf43b2839106d60c92045d3911e9501f622d8d3c80db4cac060404b8092012c5568b8311fd017e1e7849908e5014632e866b1629011e7348e830d923a3200ec92b09361264252400f82c2011c23e805f00da1b0c02381c30036024c8c1866d06221a640b9801d001e01440bb8011026a010c32390150afe073c2ab824d0fba07b407084d10b2a01f40a5823907721a54079803f058e0314101407d82a6107410984d9016210040c5821680db011c0fe805f808e19ec0bb801101e6017c2588ccb1b75017e0bb80ae809f03cc6c68d1d00da334a023c00f02ee0044085814b008e12c4694404782ee47241bf810b029600ec0238515002204d45ec8c9f00be01ac1bc835f19d2022c8c1809300fa0b64079804f01da080a085c01102ee04d45ec8c9f00be47241bc837f0a2a33a41098fcd0216413c045918301262b245fd8ae68217011c0bb91c906f20dfc09a8bd9002212c407981df1b763d3c1a08f3919fe3d12023c17719d24724023808b015f12c4783408b8622413c0e5404782ee04d464f8bd90022011c02fc01b0331011e023801102ee04d464f8be7001e3c140a5804f01e633f40368e3e808f05dc8e4837906fe04d45ec91831bf63c0477d8efd00be36a2007c05102e605dc0088135028a051c8b980af008e47245ec8c9f0a2a0d7c1bf8be704263f3404581c50676060c08e8dfb021e024c085800e823b04746fc41c58392071468b8a55157d072652a8a94838b071405f82d9001e2afc24f847e801f344c3b680f304ca003a0e2cddf00362b5208eceb71b4e33ec7698dad019e08946ac9001048a074c14887830e61011e33d80af22e605dc09a814502e600445f280f3009e072410180cf044a07143d1824f008e36246fd8c7700160c4a023c7a3191a03cc0278203006a2f94023823f190236a475d811d1b5a356c80082452612286c3b784d11e121fa4780423f844a033c666837b1b2e36b41678d1b05c240043a1824527d5080e6788cd319b6332467e41c582e600740bb804f00a200440578be50cf645cc0e241c982ee013c00880af17ca05cc00e867b22e605140288239058e07164e4812d021e06766c48c991bf502be0ce8173026a02b40a3805102ee02bc0e291c919d20dfc1bc81c9188a42b20e2c19d062205dc258824522e60514008867b01e60e84027419d82e604d4056817700a202bc0e2405182e605dc0088135061a067405681c523d60514101805102ee0c340ce8173026a02b40e291eb028e0514902830f002247245ec851506fe06642824051838a05f4229867b00a2073c11f8ed51932367a11fd20512c2092c6dd83531d4d07160e281cd19d219bc7a5419da306004410182950339080e18781770961067676a8d9f1bda3ab4153935a803b04d400e8b6a833312c42ee415189d205441de40b3852e080c2dc933d047e0664026c19d094602cc058804c867b05bc0b9804282e309847e991eb0629054624e84da806716e448182d509461f241e680df067a05c4019814102a10be624e840883e7271c4eb82f9136607cc285445b9ae212ec6b7420983aa112a0d0c4d5002a) (ReplayFast.packedGroup 6 0x8b40148e0280c7000402992048013014c0009205017600240ea80110b2602ec00481d500a6078c767800103d6004406e82ab25f6018a004c001072a014c00880bb000207ac00489a90106260c033807d835a1e22033c2cf240a164a004c053002202ec00082a90b620024167920500c731ac1168592801300240298011017606b43c482a90376055c627822c8013014c00880010012004400080bb00c607549028e5e80c7004405d81ad1b25014e00f8011017638240008245053a0a7c12e826104ce014c03180670012339472f8d3d03aa0b6c082873c80cf1a24704815b198a00fc6a2803503aa2cf416d83470e7a1bbc08883b1037a0d146b540638d12015c7048dd11a4e336c6208de5006a075459e82c525d612cc264816d1c261c5c38c885724c238347058855064e4b42029c011003e099c13082450176382400080531a4e336c6f28e0f03aa0b1402ec37106d20ce44f08e0a80a7004400f82670d12098414f8245017638240298ce51a7a05d402dc92d1b25014e02b815b198a00fc6a28d6f006a024c0ea86eb07c2112a00fc053003e000405d80e1012a016c02e9205007e018c84982f280c7056c02b80111c12379470781d500c612e42678e1680c7383c2d8896b1c1613e4812405d812a0004070801f0176016c02e8149012e4b7c0088c132432243c1388cad0b2612e4104405d8022336202dcd3900522fe200fc0110002374400480530002038405d8011003d014e071801104ce340c66c401f9b26357c07791e903c607547468e5f0a7e243a004cbbd19ad000605d80190022040c0048e5903b6007c0318067000233946c9805b00a6374407791e919ae098458980292675016e0088009003202ec081801f00c6019c0008ce500b6396401c8c571d06011c1b7836b06ca39fc73a8e7901620c9c278885480a702ec00880090032040c00f806300ce000467280e306be315c099926700a6010c09481ef1cfe0dc474640019cb2076c02a822700021cfc17180d905ca0b040d0401f858202ec02a80110012040c00c8281003e0f8c4eb89c301b2199417281a1017e04044e8859f0a2e148c349801900220c5414e829b04c208f48808cd6803f02ec00880091cb2076c02a80390032089c1148ce5003e133404a8d3d00ba0b941868307095e1d5405c9099024e364a02ec3e701ce199414093a3062a121c23f826109de145c66b85230d26192c745401f803e01541818011001239641138ce50452315c0818019012a34f40658e7f00ba0c340c380c319ae02e4518405d8502135409693a3155e170c30d930e803f01541818011001239641138ce5045202ec0ed803902060064140805d09aa04b44338665003e4e8c18a8aaf04c2145c66b852318b2011a02ec0110012396402a822719ca02ec0ed801905020c3404a8057003e3a1c02e849d1589017602a8e59043a076c1138ce5003e3a1c114849d00ba30746c9405d9d0e396401c8c53146a40bc3fe870f0cca3f747b783470916057a00fc1491c4e137c6c94009820602ec02a8019025603fc01c81db00120b0403e81390376007c172809b00ae089c02e8b4921321d54183849b110e334c0a48db881370f8c4eb89c3060a1994391919d2525017608180ff00120b0403e801f061a0b9405d805503b604ac00c8281043a017418380e7095e0f9c3aa8723203e1994129871d0e2a1fe47ee82e302da1e2c931845d0c7e14dc340401f837602ec00c801105024e8c18a829b04c2007a02ec0ff00aa08a403e81bb01760b0400481db0256040c00c830d00ba05c40c780a10cbe026c589817d032605b456d87150e36064429b818b023e14a20c9c63d08ba126c35086ff0fde0dc4280418f8c7a2a8c2258659061505c600c805d037602ec0958011017e0b8c080873f13523f1c0898789125a0672050c20f058201f40a08019061a01740dd800902060044140809b1486028457681710316173446187b1159e1e240d99202831700645218011050226a457981130b8a2af43c4849b240505c629185390a6e2bcc5728cb90c3a4ae2050c531014101f600c817100f9026e31e865f061a1a6c07f80550452089c05d80090256040c00c8011061626ac817920302da125c3fb8cd31b761c4c0a78219012a1d9409c805d071e1e240c387b1188636d421092991b65007e02b81db00aa00e409584d5025a199404d8b492132333c3aa81a1060a121c5578229135612e400f409b80ae04e404d8ecd0b26192c07b8ec918860d94761409b80aa04b426a866502560b3404d816d205e1fdc7c6818b12c60bc44e8856d031d062e02a818b155e08a40c7c3e1003d026e26a81db0e2a1c5c38d825324c60b8c8fc81a1155d01f600480bb00aa03fc08180190022026c14f830d04ce015c1608e6119b205340a78497031e0d7c02981330946138c462807d1315063e26a81db007204ac84c8ccf03a21d540d0822913560c1a08ec2b50591026e008814d0136040c99d409b8022053408e80e3013504760088019062a0534013811d19b21a6c00481030022061c7b28d8d1316480a04dc0bb01fe00440048019062a053404d821105fe1894013811d00ae1a6c0818cd9030e044c7b28087135217cc95c9303051a2d2403ec15900f90476008811c801303340048095051e0edc68840c3a4de079c9b586b91009002600886890206)) (q (ReplayFast.packedGroup 6 0x126c03d804100061b143508a811f6a0d6202bc03d012600240018303142227f403d909f137a1e547da87ef06b23eb2029d39f00831f9481a8fa5224d0026001803d060604f40048af31452453c5fb90ed177100f60018009008212745dc8041007a000c24e8bdd0a1900f60018041093a00f2020c057008213fc02b804100ba018c029801716c5018e02e86730126000c031806b0fb600f2031c10f04f6096202ec09302f21a6455681b7132e1084087805d00d619b432388c10116379202ec0030fb604ba020c003094201ac31e93fb0082410409c81bf0b361a8402dc7e5206a004a020c30f27f6444487484a100d6016c35892d30e820f0c1ab80411ac5016e001863d21d2016c374805c80b729c402d8bca80bb29b45d8805b8126141c0db81cd05a5015e004913280a72f744cb400980ae014c0bb84690011010609f804080af024c001902f20862e843a08093000640bc82187f720924e7c332919d02722ea4328849b0ffa1e84029814f02ce12fc22990ee80a7024c001902f2086060c50e812f012640bc00190431ec22afa024c3d101d21652023c45311cd00de00f8322805b2abc18189d0800700dc1f9802d091e0f7484f8003005a123c3ca856907f61e5c7f6803707e604f47ec83111fea1042001c003008e4a6c1fd4047806e011c27e806a808f44641fd803707e600b42478003007f097c01ac497101500b600184a904fe11a4001c0031fb100a69d58001275d000e00183fb075200b424783f3005200d40354003800601ac27e80379ec211fa001c41f143a0fcc1fb86b5021e19ac23f91211f36104490286bb00061fec3fc845313a640cc217834308f60fa43f385230d2500d604982af083e0fdc581813d04a900b6049841f17862f7490a83f307d2095c0db8311082100a620f911907e6024c281848f027a0f2c18883c10821009e0a48416804b0fdc33c401f8002058200cc3e709de121a009cf73216e060a005cf610629000e1fd8003083d002625482408007172c1fb8822800300240008019000606ec0ee8029004e027c41681190d363d8417f93010466102c13587b2800700040048bbd0176006400880570016004c01a8003062a009407d926704564612001c011017600240008bbd00ae002c01a80130032000c18a8f61003e47ac594814c803f00446c9803700ae000400f8053007e1a24023401f801206c403f8019062a1ec40008bbd201a007c1188d02803f02ec0088d931ec200dc741805700022ef40f58689003e011c1cb8bff014d000e00880bb001200045de8057001600d4009812b018e05640018037009200b436481d51cc23b347678053801203dc0008bbd0032004418a81b10f620bd45b78c431ec20bdc04384430c6a211427b839717fe21442eb8246809302ec063812b000200245de80191d92393c7aa80f70f620bd45b78c43088618d401f80f5069a104c117403f80320c540a08bf8800700fc0018db6807f02ec0008bbd03aa365a001c00b02b2031c05d812b002200240008bbd00ae00d40098d8d1b7603dc07681b10f62310c2108db306ca00fc001816c807f0bdc25b83371b720eb4084403598ae31ac09580c702b207546278cb324f632a40168c308027002c02b800100122ef405d8011052e0094272801318ae31ac6188ca9018e0722012c1331eca30a401a4013800207ac14b8009034e139c14f824500162ef405d8011004a364c6cb8db702b207546c68dbb03621ec42208443010e10846d98bef06ca06d42b28dbd0a1219fc00987b70a790096008800901761394005829f052e09a4012800103d6069c186824500ae2ef401b803f1d063b240ac81d51c9e3d540d887b10882110c04384211e822fbc0da85651eae0d9c176403f806e139402b86c9003e00b40ea8e611d9a3b3c3d8844309e613dc406402d80d2221a00fc03709ca397c02381d509f2007c73a4025818e032c3448e7f25be009c45d8113094610a2005c00100122ef40f580bb0032004469e8c250016351409581d5005a0c340d38d1b08ee35c401286890216304a016c0bb000200245de8d4503aa004469e812b001630940f58019007e0c540d38d1b1ec24c04012802d1eca35c201fc68905e6304a01ac02d2601009601b80570d9235ec27c8d69003f0dac443400b8176004469e812b00ae002400081eb042a0a5c15182310d1233149028d4503aa002c6b58b431ae2346c03489f0801702ec0008297240a35140ea8231198a004434482a5042a34f40958d1b00161cfc02b89f105c60d9c1b0867b1af646cc6b44009803e00940ad8009184a06ec5bf4009803e00940ad801100120a8c14b83bf000208cc05d808d240a164c01f81d500f90096008800905460a5c1df801f000208cc11882150176315c672808d0d1234f404780ab0de61c0402d401f8022374400080090462336c0668215046631041518297077e0234693808f01561bdc3a9805500320c541728304801300040f580530012310403380bb0012018c6f281d5009200446e8801f19b6033401a8c4100a638240008d27167a336402e86e5211641e425992b501063744656802507ea12e4705840d1c2d020e69585fb0bea0eb43ff86b905ee4fc202ec05300320c540088cd90012014c00082f701060174656408381d62cf462081eb0556017470783ad0d71019e06e82ab0182) (ReplayFast.packedGroup 6 0x7342ca81f106fa010a017c02b00e200ec08e91eb0062009c000830d075205cc0b79161039a07c4021834f01be1134870802f057a0bfc2ca80f3080e052c24b877d03e60f8a01dc02b23d600c4000830d099604d42968433007607c49b781cc807700ac000846b03ad00c6018803b02e600ac84e800f00c216440264061a306143a02ccd8b1b06057468c403b875205dc89f4031828e4274323800f25861062015c059007600c401590e900d5016600f831e8077007c9d78031004e0c7c0a28d0501e60154112814702a23c92018c03109464394018c3011ef60ea434d904100560bec17e8067057a163402c93db00ea34dc01884b108060d5413a817f02a500c67bd80590022052c89782fb05fa161418086250056019c03f832723fa0614111832f007641049ed80751156325c69b862b0062100c1d88463001e08dc03084511ac20dbc091888907e2189c06986d880ff0bf42cb9041005601649ed80751a6e0bec31b8067066218ac1d4840d089a12c202cc2fd0b1a161417d82bd20823dec34d814d24aa0164089807f013103f668b8082808f19ac023863b0639011e1fb813d055e1f443bd8047220903e609e83f70cba0abc18e810f0fa21cdc3bd818c81b30e6405c82e91256126c196859f0752001403e806d0dd21f9481a90b7027a04ba068c13d07963fca05cc4a501a2112405c843681a312941d484910bb602f44958949040a12b41969183209a10da05ec5c109ba04f42d0838d07b6188c3c983190f1e1f4c2d193170e8a17a40fd82010a5e1cba05cc6730752124415780b9086a058c086892b065a108c12b884d094d02e60fd839d02c624aa059cde702ba351a050c1770165027e050809f008502ce25180fc814b37dc6ab815d1c75028e674856280db01f4350404d861a01b2022c419082e0cac96840418d3203440514033a39a105c3b8832721e9009e7b083a9040e00cc082801f011e0b5434d8041012a040c09980a50726009c4ce8100808300a416a8f650d36081c019817d011e01040af810501b2007c04a8133032a03e40a28149008611bc258805d1765010604781be806701141d4803308e602fc1f385c3079e0134288860d120e1fda019c3a9008a0f9c2e183cf017e081c026838d0c7601040599005094616e401983e507fa11a45a28415017213e40f7823a808b02fc1d48107017a01141398ac4820f02fc1d482e5042a015418287550eae1c0437a81070b3e0be46eb87ed0fca0c6481a8f630a322b141218adb071a00041d38623251e03ca083cf7b05f23c940a38e6f1b5e049408340bd80fa12cc1d480bd112a127437483df159e2d1457640bd8f6a1462026c3a907ce170c26684d305ca08540738fab0ff61e3c09c84b3009a0ecc2c7919123f2450448f82d905ae0db2026c5c31f561fe43c587390ff61e3c32c838d0b42013430c83f704ee00cc2919199017a0b5c0c040338ca2478c019413987ce170c26684d300aa017423984d70612482c8b791890eaa14ec0b583ae816701142d083a90c1a182c31e804107ce01741c680e7009b170c2dc82071f561fdc10c8495027247ac01985230a2e0a0411d804d24490116022863d079d01160598197032619641728215079e21b44348a950b3e0b5c9b080bd0a2e0cfc18280d70089065e0c99199016714d42918abb05aa1944059843d23c60e7c17540b3879e0aec0c986590b860b9410a859f00ba21b44348a950066148c8cc82d7016628d485880bd0a2e0cfc182828b0089064e1d48ac483232dcc5978957142d055689b8239270205520c7cd1d0105062e6f98e3702ba35420c3c05501e6088434b90950a463e241d88082827f19540028fcd027e18ac84e80628303482c9e586d080074ed400140698bc201a206ac0d5000505f613680028147028c001417b8706000a0bad0a7000505c60c0800282db067c00141438286000a0b2c2790005057e116800282b7070c001415984de000a0abc17b0005005e2f08016829f0b0c00140fd81fa000a0a0c2d1000504fe0dc800282670acc001412d8be2000a01ec03d000504ae2f08d988253265400141278bc21b82090cca10005047e0d78002823308340014111a472000a085c197000504267f48002820b2d4c001410391c6000a080c603000503fe105800281f7348400140f99946000a07bcc93000503d6997800281df178496b40ed8bc21342075c5e1129d03a62f08a0681c706ac00140e18bc2242a06ec93f0005036641c8002819b2fb400140cb8eb2000a063d3e10005030e9b88002818342cc00140a5814a000a05dd383000502e62f08f8081634cc400140a78bc22612039c073000502862a48002813f151c001409b8bee000a04bc5d3000502562e880028127173c001408f8b6a000a046c5b10005022e3028002810f180400140838c0e000a03ec63d017d01ae32381471016003c128406980d2000c2708005146901a60018005095d019e15d83a480c7003c347405f8b4203e202ec2f900bd015e2d08316808318f421c403d803e3762016c38d0b961af43fb8219091a18543088292801b04ac1a5400982420032001c0550052010456a8abf0006126c01e82e5005a002409e85ab213e43b43cb879515be3fb43f785b90d4210c430791451479010601e813d0006024c02b914f02ca01045ed90ed1741010601e80090006))) (q (q (ReplayFast.packedGroup 6 0xea4031810f0cd600342298024808b01840098047013610840ad80170752023c031810f003e00dc060918300920ec41db803b1892311c02c80bf07920b0402281470296016c68a8d7d1afe36b46634063886e0cbc4c88b0680b73264052845908aa221c63c80b31975016600980470136007c060801700c20124210803b188e0edc01b918300b60b0402281470316326402c40498026056c459862b0091011e02380618caa016e00b801302b602fa023c4210026056c00f8093010e022c1c2804711660284063803b0ac6028c34c83a900b6106c76d896e80b7004c00b815b0c6e01267e680be808f011c3608160808f004c00f8093010e022c1c2815b014219cc05181210082042c59d403b8ce6004c34c83b1075a3e243e68c8f0259005e00b863d00b9005e00983a9009203e40068017008e3e0c19784c505ba0304233401780b6004c00f83a9009203e40068fef0f2240cc8cb83430f2e3fb409e83110d8200ec00b83c100360ab4164832f02e20b743e684c480b7004c1d4804901f2003409086970076005c262801b05ba0cba024c4570cba130c08780250019011e00980dc803705ec009c055000a1ad41d480130091005e07c80e680270e6400b801301b23ed402d801b06c628dc0238a3080370ea42ed801b154d008e0b483aa8037405c336801b07521a6402e863b051223040318a9309f64d8c66c810f076e008a02dc01301b20e6417483a915522b1c0238a9880af127c006401385d20e6400b8061002619ec2cf849b027a016c03640138cf6167c24d806d0fda1f943f783190f1e40d43d0826309360ea431e859f042a237446c800d00260f6c194878d262e024426085c500ae02ac20786f30a760eba030cadd001900c60fb81fb078d005e10f8017017d008603383e4802f0ea4018801700ce018417484e2802f0ea433a801702c6138a00bc00d075200c431e8b2b0fca40d43f6878f09660ac484f8021002e2ab2030c0610fde1e8400683a90062127c1ed93bc80cf27241818aa680c30ea4006911700610176374800c80a70f6c00640518c122f3a027c29702a901360078036809300c400283e680630ba41cc800d0092113c25e835b055e00c41cc804909560d6c174844f001a0c447c180bd084d0126174800d0b42012426181891fde01e43c98797086e3fb488c86170075012600682e907320e34024846100f202e414c8486809319ac08780f9063a02e460293f680770c44233403183f60e72006c00d07a601240c18031001a10141d4812f007610ac06880f903f612947da83d8809300c40068399080900ee018800d080a0ba4050400d8052002c0068031174e04bc0188ac51322280c24d8b19229e014c5d7400d801604bc09e839903060fdc01d815b00a201244c8849b216e1e448198387001a2c5419781b30a46055a006c00b025e04f424d90b70f2e1c443c890330e72264400f82af01f22fcc882916901e6246422a800c809324ac07c8b0e8077060c01d859f027a126c1b190b70f2a00143f78a351f6a01b2021c095023d00c600580308077001455c4033803e025407a811101c60422018c12f007600c450e8182806304bc01d80310066005405f8043205e1fec3c78671029e170c2cf80b6808704bc01880330c122ae201dca95006704fc0188033025e2c5431e803b0f9e0c0c08d86a2807700140198b150cb200c40148b0f00761f643eb90491ec64d9c52380c3273e07a201dc03100662c5431e865900522c3c35a803b0a461a04229914f066a07a4199849b09d500ee0188033088a07a42d28b150c7a1964014830b161d00ce014812f002a1994018813f003e00cc12d830313fe02745d586410b4a2e1a019c13f003900c601886b509ea3d841e74031827e0f3a017c30d0055002e01b800980560004186800b005e03cc0189305248605144b08d791e0e344470d8dbb1d4e032400440318056015400080f3005e002c01882211d4d00c60188027001600ac0bb8033029605447ac4033800234a2017c02b001600040178147029634a2017c02b000203cc1869205001605cc01780b5057a438414a402fa60a0a52005c031004e00ac000830d07521a6c01782f7260a490c0a28177028e05cc0b7800b007604a40468033240a484c5f380f300aa080c11280c502a235d2019c027006500ee015830d075200bc005817702de05cc0a38031004e05149219305000201540218033896200ec01983ed015a4582021c4b1240a0124021808901dd0126079804303da38cc6898979031e36b46648d5a8087069c0218651026100be0158001061a00bc9028be501e605bc0b9817723d600c401383a90092013402780050346022407780fd05be0a1c0a8404f9ec205d404681a8809b01540bb80010296002c0d181a9011201340468174809b03cc07789531a26013c6b282be809347ac6ee8a25056a012489c402f805647ac018802700020c341d4811d005e1fd40bb83ed009a00ee01d805501e6088402e8ea4809b05dc0a5802b07520004018811d01e6009c3be803b87c6275c4e589cf138e01f41c5402f805600041d4802f00760594041403b805e460c007802b023a00c4013800101e6015416581a504420cbc01d89c9104e043c33f8e1c8077329c78483b7057100be015816f02e600ec8f58001061a01c4017861d0c5619dc21f841b05fe) (ReplayFast.packedGroup 6 0x400285690f2a427c3d0849902ce00240bc84c1005a0f541dd80950161002e00285690f2a427c0178486800700047b0801f001600dc0b7817300de0cf404180cd0336469c0b082c100d605b43d280970022000c8cd83b71a51002e00080f700fa0df41c08082800b0004002800b002a002403580dc802b002c0028001003e0c7c019802700d5002e0008005011e025c99e80cb02b207b419e9358800b010402180470052004c7b0804508460032000c00500160004020400b800a0054000805d00160a1c0fa85c50052004c0ff800c80170014005800100610056017800b0002001403a805480234f541ba400b800a000400580770052004c0088071007601ec09e805d001a01e41ce909f071a43b42b98793064216e400a400b80160064338802900260004017800d00ba17141ed859f00161e345da84530f8a191c43785e880330064000806680330064008c0570021006600c859f0d421f9481a802900263fbc0064019802219040028001001a00542dc860d0b3e2ed41ed8fef0f8a3f9c3c980a90632444c966805d06661714910843c80030064000801d00224f9c3fd878f0ad21dcc3ca85c3004219940158485090600d400685a1071a0f6c0e3842d0c46482c02f83a7231225941b583eb0276078410d8022806b00d4005402b8022006401f800a804315a43ca80210985006600885690f2a0064010d09f00190066000801d00220d6c675800c80030004008c02900250006000838d001900069f387fb0f1e002c32380010ce211b4345852324160032000c0110ad21dcc9f387fb096600ac0008009003a170c030802118de125c802800d078a16841ed83a7015204da008c02f00d1002e014801100fe004c01b8019076e002c122805300c9002e005804a8033002c00c804b80d6058200cc011006e052c0058055092e001402780bf00ea09cc00c401180fe01840088013001a0f6c03f842100963d3407280a702560ddc1d883b701da3cdc7ad8f431ea6020440a81b1135d02060a28e511b7203c40574011802600341ed85a100fe00dc0b38173002203cc040842100963d346558d0f09820ec41db80e101d6033c3cf8f431aea3d6c79b81e10bc60e6c1a487990ed2092410d87348103018403fc01300fe34440428f59001a0f6c1d18f4f1e7203a4075837d010205cc0eb8cee810b021c03f8085028e00da042c013001a0f6c7a78377009a3d5404281730022049c0708d84810b045c0424087802600341ed8f4f006e111c077407f802600341ed8f4f01ca029c07692a7006d0196008814b028e03cc6858e4d1b6a015404885b709121bcc03292e08097004c24c800c801f003c0254019801e0062037c00f00dd01f6007833480f3003c1214077801e266a003c00f000d01d600784d480e3003c551406b801e0c52033c00f159d018e0078b8a80c3003c258405d801e290a02dc00f1615016600788fe8093003c47d4047801e1192022c00f0849010e00783f88083003c1f3403b801e2ad2018c00f13ad00960078a2c8037003c41b4017801e2de200ac00f15c9004e00680251256005c009864116561f947b1917b001e00547b08ada802b0034007801516e6006c0094025802a04fc0058aa88043003c0268114802b003c00a800d08e2005c09e90ec802b00841728017002a24ac09f80250c8200c4271800d093a41445ef909d140900c601280170c82008400a892b001a127445e8032804b008400a892b001a191c09e8a1d1fca3dcc227849706b900860c480211532003409f892b0cb24c72010c00f165d005e0078017125600845b48f6115a100860078013002e24ac31e8021000a453c00f8f6103ca00942d6805501760c0c55690131ec209f2012c00f229e00944954021801e004c0108ada804b18f40c84021953244f4006401ba27a2bfa00bc013027e005c021801b003b1384006401b801e2b6a00bc13f15a1004e239800f1ec213b409f892a801f004c050800f002e056c49540178036004c050800f002e0ea423080f90311006e31e805d002f0e6400780130142113c563863d001e004c050844f0752006c5ae8b1b12ae2812007c013002e00740b0800f0082023c0068025004200c401d82af073900ee1cc84bc80430094010800d222e1f9481a909e804b003401d849f004900ee1d4801707320d6a012c021002605840078041001a445c3f683a9011a023c00f8017073227b45af818705cd0086009815b002e0e64196400f806e0e640b9816f003a004c00f800f0d2e027c01d8082801f00940078013002e05cc00e8045011e004c0ad832d0752007c079805500423f341e4848101b62f940448edb260629342bc822501890116009815b002e0cb40b3801d0752007c04980870a4601140068013003e024c04583d500790116255835b097a0704213403d893e4f3488b402582e605bc009801f011a04640ba401d8026030200bc017002602840ad800d003a004c022802501aa00da012c013002e056c1d4806300b616ac022803d07aa007c05d83f71fce00941c489f2804b0fdc7ed87950fde1e4439c866b021e009422c82af00f604f403b9169056e03ca022c01302b60ea400b800d008e023c0318049008a016402dc4910846129a02cc01302b60ea403183f7001a3f6c00f80830a4601645bb9087156101661f789910c82142a024c01302b6)) (q (ReplayFast.packedGroup 3 0x12488b803d0fd61fbc1ea83d70f161e840418141097e027c00b845f155a22e44ad86ea800f000400f80f3006e00240b9816f02ce000c00685ab0026127c04a8005048a0c6c003800b07aa035c1eb80830282148c04f8aad001e19a400880630092005c37f909508be3f42008d18b13562dda005c49f007a13040318e150f35001e001831b006e00240028003002600342d5849f160e26ac02d4005800a11b402640058002191c00f8005000e002c0b781730836050c1be80728017004c84e806112ba000407d400580260014677909d00c100160008647003e05bc0b9814301fe08d4039400380260034001800b006e) (q (ReplayFast.packedGroup 2 0x27c285909511b600e40ec87e50fde3d8c3d084bf00a2009400d845f07e1003e24f803d098200943ce879b20923d8c7d6860b0d75002e0008167022202c41ea837309821a7c036400780060c6c0008007006e00240b9816f02ce000c00f800d0026127c04a800502f200b400080f305060a1424f806300b2) (ReplayFast.packedGroup 1 0x520004002801f0006004c04a800d093e16ac01b816702de05cc00480f3000e002c00783d501ae0f5c04181410a46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31921 : (runProg 6 (evenMask 217) (s31921,get4 s31921 0) p31921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h31 h45 h47 h64 h74 h78 h91 h92 h94 h96 h102 h103 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s31921 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3914 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1043 53),(R Z5136 u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5866,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2907 u128 128),(R Z7260 u31 31),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4296 u26 26),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1182,Z5299,Z1182,Z1182⟩,⟨Z2285,(R (R (R Z6532 u64 64) u92 92) u128 128),Z2285,Z2285⟩,⟨(R Z3073 u64 64),Z7481,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z436 u74 74),Z4420,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1499,(R Z5425 u91 91),Z1499,Z1499⟩,⟨Z2609,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2609,Z2609⟩,⟨Z3415,(R (R (R Z7722 u64 64) u92 92) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z840 65),Z4696,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1860 68),Z5580,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2739 117),(R (R Z7042 u74 74) u92 92),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4166,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1087,Z5182,Z1087,Z1087⟩,⟨Z2189,Z6078,Z2189,Z2189⟩,⟨(R u121 Z2932 121),Z7301,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4316 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1219 96),(R (R Z5325 u26 26) u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2386 106),(R (R Z6672 u64 64) u128 128),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7556 u64 64) u128 128),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4508 u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5477 u91 91),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2665,Z6910,Z2665,Z2665⟩,⟨Z3495,(R (R (R Z7786 u31 31) u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z908,Z4718,Z908,Z908⟩,⟨Z1939,(R Z5689 u102 102),Z1939,Z1939⟩,⟨(R u53 Z2756 53),(R (R (R Z7117 u64 64) u74 74) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4195 u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1127 u94 94),(R Z5206 u26 26),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2233,(R (R Z6232 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u57 Z2951 57),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4357 u91 91),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R (R Z1335 u74 74) u92 92) u94 94),(R (R Z5360 u26 26) u102 102),(R (R (R Z1335 u74 74) u92 92) u94 94),(R (R (R Z1335 u74 74) u92 92) u94 94)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6722 u31 31),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3256,(R (R (R Z7604 u31 31) u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨(R u78 Z633 78),Z4615,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1761 u102 102),(R Z5503 u91 91),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2694,(R Z6962 u31 31),Z2694,Z2694⟩,⟨Z3583,(R (R Z7826 u64 64) u128 128),Z3583,Z3583⟩⟩,⟨⟨Z947,Z5071,Z947,Z947⟩,⟨(R u103 Z2020 103),Z5798,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2807 53),Z7182,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4254 u26 26) u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1160,Z5231,Z1160,Z1160⟩,⟨(R Z2264 u42 42),(R (R Z6400 u64 64) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3010 57),Z7432,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4393,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1419 u32 32),(R Z5405 u26 26),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6782 u92 92),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3337,(R (R Z7666 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4669,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u4 Z1822 4),Z5554,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2715,(R Z7004 u31 31),Z2715,Z2715⟩,Z3637⟩,⟨⟨(R u4 Z989 4),(R Z5096 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2047,Z5842,Z2047,Z2047⟩,⟨Z2859,Z7222,Z2859,Z2859⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4124,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1059 117),Z5161,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u106 Z2164 106),Z5954,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2911 u128 128),(R Z7269 u47 47),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4303 u26 26),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1189,Z5304,Z1189,Z1189⟩,⟨(R u45 Z2302 45),(R (R (R Z6597 u31 31) u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3092,(R Z7486 u47 47),Z3092,Z3092⟩⟩,⟨⟨Z493,(R Z4488 u102 102),Z493,Z493⟩,⟨(R (R Z1525 u14 14) u26 26),(R Z5429 u91 91),(R (R Z1525 u14 14) u26 26),(R (R Z1525 u14 14) u26 26)⟩,⟨Z2623,Z6872,Z2623,Z2623⟩,⟨Z3422,(R (R (R Z7732 u64 64) u92 92) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z851 65),Z4701,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z5584,Z1871,Z1871⟩,⟨(R u117 Z2743 117),(R (R (R Z7052 u64 64) u74 74) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4178,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1094,Z5189,Z1094,Z1094⟩,⟨(R Z2210 u47 47),(R Z6146 u74 74),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2937 121),(R (R Z7319 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z228,(R Z4336 u91 91),Z228,Z228⟩,⟨(R u96 Z1228 96),(R Z5333 u26 26),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u103 Z2432 103),(R (R Z6688 u64 64) u128 128),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R Z3183 u61 61),(R (R Z7566 u64 64) u128 128),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u4 Z561 4),Z4596,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1692 65),(R Z5490 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,Z6920,Z2669,Z2669⟩,⟨Z3538,(R (R (R Z7796 u31 31) u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨Z915,Z4726,Z915,Z915⟩,⟨Z1949,(R Z5694 u102 102),Z1949,Z1949⟩,⟨(R u53 Z2760 53),(R (R (R (R Z7127 u64 64) u74 74) u92 92) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4218,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1132,(R Z5213 u91 91),Z1132,Z1132⟩,⟨Z2237,Z6274,Z2237,Z2237⟩,⟨(R u121 Z2976 121),(R (R Z7367 u31 31) u47 47),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4362 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5386 u26 26),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2485,(R Z6733 u74 74),Z2485,Z2485⟩,⟨(R Z3260 u128 128),(R (R Z7626 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u78 Z687 78),Z4650,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1787 u39 39),(R Z5507 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2699,(R Z6973 u31 31),Z2699,Z2699⟩,⟨Z3591,Z7835,Z3591,Z3591⟩⟩,⟨⟨(R Z967 u91 91),(R Z5079 u26 26),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2024 103),Z5804,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2819 53),(R Z7193 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4265 u26 26) u102 102),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1164,(R Z5249 u102 102),Z1164,Z1164⟩,⟨(R u106 Z2269 106),Z6442,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z3014 57),(R (R (R Z7443 u64 64) u92 92) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4400,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5409 u26 26),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2576,Z6799,Z2576,Z2576⟩,⟨Z3353,(R (R Z7681 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z765 15),Z4673,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1831 4),Z5566,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3649⟩,⟨⟨(R u68 Z1006 68),(R Z5101 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2055 u39 39),Z5848,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2880 u64 64),(R Z7229 u31 31),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4132 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1069 117),Z5174,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 Z2176 106),(R Z6018 u47 47),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2921 57),(R Z7284 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4307 u26 26),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1203 u32 32),Z5310,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R (R u45 Z2319 45) u47 47) u61 61),Z6634,(R (R (R u45 Z2319 45) u47 47) u61 61),(R (R (R u45 Z2319 45) u47 47) u61 61)⟩,⟨(R Z3102 u92 92),(R (R Z7500 u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z517,(R Z4494 u102 102),Z517,Z517⟩,⟨(R u96 Z1588 96),(R (R Z5448 u91 91) u102 102),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2646,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2646,Z2646⟩,⟨Z3467,(R (R (R Z7758 u64 64) u94 94) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R Z888 u26 26),Z4709,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u53 (R u45 Z1891 45) 53),(R Z5674 u102 102),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u117 Z2748 117),(R Z7077 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4183,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,(R (R Z5193 u26 26) u91 91),Z1114,Z1114⟩,⟨Z2220,(R (R (R Z6168 u64 64) u74 74) u128 128),Z2220,Z2220⟩,⟨(R u121 Z2941 121),(R Z7340 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4348 u91 91),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 Z1251 57),(R Z5337 u26 26),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R (R Z6706 u47 47) u64 64) u128 128),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7577 u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4601,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1706,(R Z5494 u91 91),Z1706,Z1706⟩,⟨Z2674,(R (R Z6931 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3547,(R (R Z7807 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨Z924,Z4732,Z924,Z924⟩,⟨(R u103 Z2008 103),(R Z5698 u102 102),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2780 117),(R (R (R Z7151 u64 64) u74 74) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4230,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1151 u31 31),(R Z5219 u91 91),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2241,Z6342,Z2241,Z2241⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7394 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4373 u102 102),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1363 u31 31),(R Z5397 u26 26),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2498,(R Z6742 u74 74),Z2498,Z2498⟩,⟨Z3319,(R Z7638 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4656,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u103 Z1797 103),(R Z5526 u102 102),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2704,(R (R Z6982 u92 92) u94 94),Z2704,Z2704⟩,⟨Z3596,(R (R Z7842 u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨(R u4 Z973 4),(R Z5084 u26 26),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2028 103),Z5812,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7201 u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4278 u26 26),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1172,Z5281,Z1172,Z1172⟩,⟨Z2274,(R Z6482 u47 47),Z2274,Z2274⟩,⟨(R u121 Z3028 121),Z7462,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4412,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5413 u26 26),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2598,(R (R Z6817 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3373,(R (R Z7691 u92 92) u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z797 78),Z4680,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1837 4),Z5570,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3675⟩,⟨⟨(R Z1018 u92 92),Z5109,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2076,Z5852,Z2076,Z2076⟩,⟨Z2891,(R (R Z7237 u64 64) u128 128),Z2891,Z2891⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4154,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1078,Z5178,Z1078,Z1078⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6038,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u57 Z2928 57),(R Z7290 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4312 u26 26),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1212,(R (R Z5320 u26 26) u91 91),Z1212,Z1212⟩,⟨(R u45 Z2350 45),(R Z6662 u47 47),(R u45 Z2350 45),(R u45 Z2350 45)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7521 u64 64) u92 92) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4501 u102 102),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R (R Z5453 u91 91) u102 102),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2659,(R (R Z6891 u74 74) u94 94),Z2659,Z2659⟩,⟨Z3472,(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),Z3472,Z3472⟩⟩,⟨⟨Z897,Z4713,Z897,Z897⟩,⟨Z1929,(R Z5678 u102 102),Z1929,Z1929⟩,⟨(R u117 Z2752 117),(R Z7112 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4190 u26 26),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1123 u94 94),(R Z5201 u26 26),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2225,Z6210,Z2225,Z2225⟩,⟨(R u121 Z2945 121),(R Z7347 u92 92),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4353 u91 91),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u121 Z1271 121),(R (R Z5356 u26 26) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2469,(R (R Z6712 u64 64) u128 128),Z2469,Z2469⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z7586 u92 92),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4610,Z599,Z599⟩,⟨(R Z1736 u42 42),(R Z5498 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2683,Z6942,Z2683,Z2683⟩,⟨Z3575,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z938,Z5064,Z938,Z938⟩,⟨(R u103 Z2013 103),(R Z5704 u102 102),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2786 117),(R (R (R Z7169 u64 64) u74 74) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4240,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1155 u31 31),Z5226,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2249,(R Z6358 u92 92),Z2249,Z2249⟩,⟨(R u57 Z3000 57),(R (R Z7410 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4385,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1404,(R Z5401 u26 26),Z1404,Z1404⟩,⟨(R Z2506 u128 128),(R Z6761 u47 47),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3326,(R (R (R Z7642 u64 64) u92 92) u128 128),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z707 15),Z4664,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1805,(R Z5530 u102 102),Z1805,Z1805⟩,⟨Z2709,(R Z6988 u92 92),Z2709,Z2709⟩,⟨Z3603,(R (R (R Z7850 u47 47) u64 64) u128 128),Z3603,Z3603⟩⟩,⟨⟨(R u4 Z982 4),(R Z5088 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2042,Z5838,Z2042,Z2042⟩,⟨(R u117 Z2845 117),(R Z7217 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4291 u26 26),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1178,Z5295,Z1178,Z1178⟩,⟨(R u106 Z2280 106),(R Z6510 u92 92),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3050 u91 91),(R (R Z7473 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u65 Z427 65),Z4416,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1495 u94 94),(R Z5417 u26 26),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2602,(R Z6833 u92 92),Z2602,Z2602⟩,⟨Z3380,(R Z7708 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u96 Z803 96),Z4686,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1853 68),Z5576,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3696⟩,⟨⟨(R u53 Z1036 53),(R Z5131 u102 102),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u57 (R u45 Z2100 45) 57),Z5861,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨Z2898,(R Z7244 u92 92),Z2898,Z2898⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3926 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1053 117),(R Z5137 u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2123 121),Z5869,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2908,(R Z7261 u31 31),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z170 68),(R Z4298 u26 26),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1183,Z5300,Z1183,Z1183⟩,⟨Z2287,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2287,Z2287⟩,⟨(R Z3074 u64 64),(R (R Z7482 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4478 u102 102),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1509,(R Z5426 u91 91),Z1509,Z1509⟩,⟨Z2610,(R Z6850 u31 31),Z2610,Z2610⟩,⟨Z3417,(R (R (R Z7726 u64 64) u92 92) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z843 65),Z4697,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1862 68),Z5581,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2740 117),(R (R Z7043 u74 74) u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4169,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,Z5183,Z1088,Z1088⟩,⟨Z2191,(R (R Z6098 u64 64) u128 128),Z2191,Z2191⟩,⟨(R u121 Z2933 121),Z7303,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4322 u91 91) u102 102),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1222 96),(R (R Z5326 u26 26) u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 (R u78 Z2387 78) 106),(R Z6678 u47 47),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7560 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4510 u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R Z5478 u91 91),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨Z2666,Z6911,Z2666,Z2666⟩,⟨Z3498,(R (R (R Z7790 u31 31) u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z911,Z4720,Z911,Z911⟩,⟨Z1942,(R Z5690 u102 102),Z1942,Z1942⟩,⟨(R u53 Z2757 53),(R (R Z7122 u74 74) u92 92),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3763⟩⟩,⟨⟨⟨Z88,Z4200,Z88,Z88⟩,⟨(R Z1128 u94 94),(R Z5207 u26 26),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2234,Z6234,Z2234,Z2234⟩,⟨(R u121 Z2973 121),(R Z7364 u31 31),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z334,(R Z4358 u91 91),Z334,Z334⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5361 u26 26) u102 102),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6725,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3257,(R (R Z7617 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4616,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1765,(R Z5504 u91 91),Z1765,Z1765⟩,⟨Z2695,(R Z6968 u47 47),Z2695,Z2695⟩,⟨Z3585,(R (R Z7829 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨Z950,(R (R Z5073 u26 26) u91 91),Z950,Z950⟩,⟨(R u103 Z2021 103),Z5799,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2808 53),(R Z7185 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4256 u26 26) u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1161,Z5232,Z1161,Z1161⟩,⟨(R Z2265 u42 42),(R Z6406 u92 92),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 Z3011 57),(R (R Z7433 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4394,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5406 u26 26),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6787,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3341,(R (R Z7672 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4670,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u4 Z1825 4),Z5555,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2716,(R Z7005 u31 31),Z2716,Z2716⟩,Z3641⟩,⟨⟨(R u4 Z990 4),(R Z5098 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2050,Z5843,Z2050,Z2050⟩,⟨Z2866,(R Z7224 u47 47),Z2866,Z2866⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4126 u26 26),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1062 117),Z5162,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u106 Z2167 106),(R Z5986 u92 92),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2914 57),(R (R Z7271 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4304 u26 26),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1192,Z5305,Z1192,Z1192⟩,⟨(R u45 Z2304 45),(R (R (R Z6600 u31 31) u64 64) u128 128),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3099 u128 128),(R (R (R Z7487 u47 47) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4490 u102 102),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R (R (R Z1526 u14 14) u26 26) u32 32),(R Z5430 u91 91),(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R (R Z1526 u14 14) u26 26) u32 32)⟩,⟨Z2634,(R (R Z6873 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3424,(R (R (R (R Z7740 u31 31) u64 64) u94 94) u128 128),Z3424,Z3424⟩⟩,⟨⟨Z859,Z4702,Z859,Z859⟩,⟨(R u53 Z1877 53),Z5585,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2744 117),(R (R Z7058 u74 74) u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4180,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,Z5190,Z1103,Z1103⟩,⟨(R Z2212 u47 47),(R Z6150 u74 74),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2938 121),(R Z7329 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4342 u91 91),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1231,(R Z5334 u26 26),Z1231,Z1231⟩,⟨Z2433,(R (R Z6697 u64 64) u128 128),Z2433,Z2433⟩,⟨(R Z3205 u128 128),(R Z7567 u92 92),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4597,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1694 65),(R Z5491 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2671,(R Z6923 u31 31),Z2671,Z2671⟩,⟨Z3539,(R (R Z7802 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨Z916,Z4727,Z916,Z916⟩,⟨(R u103 Z2004 103),(R Z5695 u102 102),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2761 53),(R (R (R (R Z7136 u64 64) u74 74) u94 94) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4220,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1135,(R Z5215 u91 91),Z1135,Z1135⟩,⟨Z2238,Z6286,Z2238,Z2238⟩,⟨(R u121 Z2977 121),(R (R (R Z7369 u31 31) u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4364 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u94 94),(R Z5387 u26 26),(R (R (R Z1340 u74 74) u92 92) u94 94),(R (R (R Z1340 u74 74) u92 92) u94 94)⟩,⟨Z2487,(R Z6734 u74 74),Z2487,Z2487⟩,⟨(R Z3261 u128 128),(R (R Z7629 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u78 Z693 78),Z4652,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1788 u39 39),(R Z5508 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2700,Z6976,Z2700,Z2700⟩,⟨Z3593,(R (R Z7836 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨(R Z968 u91 91),(R Z5081 u26 26),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u103 Z2025 103),Z5807,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2821 53),Z7196,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4266 u26 26) u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1165,(R Z5251 u102 102),Z1165,Z1165⟩,⟨(R u106 Z2270 106),(R (R Z6448 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3015 57),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4406,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5410 u26 26),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2581,(R Z6803 u47 47),Z2581,Z2581⟩,⟨Z3355,(R (R Z7684 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z767 15),Z4674,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1833 4),Z5567,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3651⟩,⟨⟨(R u68 Z1008 68),(R Z5103 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2064 103),Z5849,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2881 u64 64),Z7233,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4134,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1070,Z5175,Z1070,Z1070⟩,⟨(R u106 Z2179 106),Z6022,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2922 57),(R (R Z7286 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z188 1),(R Z4308 u26 26),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R Z1207 u32 32),(R (R Z5313 u26 26) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R u45 Z2320 45) u61 61),Z6646,(R (R u45 Z2320 45) u61 61),(R (R u45 Z2320 45) u61 61)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7507,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4496 u102 102),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1594,(R (R Z5450 u91 91) u102 102),Z1594,Z1594⟩,⟨Z2648,(R (R Z6883 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3469,(R (R (R Z7762 u64 64) u94 94) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R Z890 u26 26),Z4710,(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5675 u102 102),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2749 117),(R (R (R Z7081 u64 64) u74 74) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4184,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,(R Z5194 u26 26),Z1115,Z1115⟩,⟨Z2221,Z6170,Z2221,Z2221⟩,⟨(R u121 Z2942 121),Z7341,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4349 u91 91),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 Z1253 57),(R Z5338 u26 26),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2454,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2454,Z2454⟩,⟨(R Z3209 u94 94),(R Z7581 u92 92),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u68 Z581 68),Z4604,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1712,(R Z5495 u91 91),Z1712,Z1712⟩,⟨Z2675,Z6933,Z2675,Z2675⟩,⟨Z3548,Z7810,Z3548,Z3548⟩⟩,⟨⟨Z928,(R Z5057 u26 26),Z928,Z928⟩,⟨(R u103 Z2009 103),(R Z5700 u102 102),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2781 117),(R (R (R Z7157 u64 64) u74 74) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4232,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1152,(R Z5220 u91 91),Z1152,Z1152⟩,⟨Z2242,(R (R Z6345 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u121 Z2981 121),(R Z7395 u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4374 u102 102),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1364 u31 31),(R Z5398 u26 26),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2503 u128 128),(R (R (R Z6747 u64 64) u74 74) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3321,(R Z7639 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u94 94),Z4658,(R (R u78 (R Z703 u74 74) 78) u94 94),(R (R u78 (R Z703 u74 74) 78) u94 94)⟩,⟨Z1799,(R Z5527 u102 102),Z1799,Z1799⟩,⟨Z2705,(R (R Z6983 u31 31) u92 92),Z2705,Z2705⟩,⟨Z3599,(R (R Z7845 u64 64) u128 128),Z3599,Z3599⟩⟩,⟨⟨(R u4 Z976 4),(R Z5085 u26 26),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2029 103),Z5814,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2836 117),(R (R Z7214 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4286 u26 26),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1173,Z5282,Z1173,Z1173⟩,⟨Z2276,(R (R Z6490 u64 64) u128 128),Z2276,Z2276⟩,⟨(R u121 Z3036 121),Z7466,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4413,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1484,(R Z5414 u26 26),Z1484,Z1484⟩,⟨Z2599,(R Z6826 u47 47),Z2599,Z2599⟩,⟨Z3375,(R (R (R (R Z7696 u64 64) u92 92) u94 94) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4682,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1838 4),Z5571,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),(R Z7031 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3677⟩,⟨⟨Z1023,Z5112,Z1023,Z1023⟩,⟨(R Z2082 u102 102),Z5853,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2892,(R (R Z7238 u92 92) u94 94),Z2892,Z2892⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4156,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,Z5179,Z1079,Z1079⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6042,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R (R Z7291 u47 47) u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4313 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1213 96),(R (R Z5321 u26 26) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u45 Z2351 45),Z6666,(R u45 Z2351 45),(R u45 Z2351 45)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7528 u47 47) u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z546,(R Z4502 u102 102),Z546,Z546⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R Z5474 u91 91),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨Z2660,(R (R (R Z6900 u64 64) u74 74) u128 128),Z2660,Z2660⟩,⟨Z3489,(R (R (R Z7768 u64 64) u94 94) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z901,Z4714,Z901,Z901⟩,⟨Z1931,(R Z5679 u102 102),Z1931,Z1931⟩,⟨Z2753,(R Z7113 u74 74),Z2753,Z2753⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4191 u26 26),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1124 u94 94),(R Z5203 u26 26),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2228,Z6214,Z2228,Z2228⟩,⟨Z2946,(R Z7348 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z304 u39 39),(R Z4354 u91 91),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 Z1279 121),(R (R Z5357 u26 26) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2472,Z6715,Z2472,Z2472⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R Z7587 u64 64) u92 92) u128 128),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u15 Z614 15) 45),Z4612,(R u45 (R u15 Z614 15) 45),(R u45 (R u15 Z614 15) 45)⟩,⟨(R Z1738 u42 42),(R Z5499 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2684,(R Z6943 u47 47),Z2684,Z2684⟩,⟨Z3579,(R (R Z7817 u64 64) u128 128),Z3579,Z3579⟩⟩,⟨⟨Z940,Z5067,Z940,Z940⟩,⟨(R u103 Z2014 103),(R Z5705 u102 102),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2788 117),(R (R (R (R Z7171 u47 47) u64 64) u74 74) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4244,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1156,Z5228,Z1156,Z1156⟩,⟨Z2252,Z6378,Z2252,Z2252⟩,⟨(R u57 Z3001 57),(R Z7412 u92 92),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4386,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5402 u26 26),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6763 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3331,(R (R Z7649 u47 47) u94 94),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z710 15),Z4665,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u103 Z1808 103),(R Z5531 u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2710,(R (R (R Z6991 u64 64) u92 92) u128 128),Z2710,Z2710⟩,⟨Z3613,(R (R Z7851 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5090 u91 91) u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2044,Z5839,Z2044,Z2044⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7219,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4292 u26 26),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1179,Z5296,Z1179,Z1179⟩,⟨(R u106 Z2281 106),(R Z6514 u92 92),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3052,Z7474,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z428 65),Z4417,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1496 u94 94),(R (R Z5419 u91 91) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2605,(R Z6835 u92 92),Z2605,Z2605⟩,⟨Z3382,(R (R (R Z7711 u64 64) u92 92) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u96 Z804 96),Z4688,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1854 68),Z5577,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7036 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3718⟩,⟨⟨(R u53 Z1038 53),(R Z5132 u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 (R u45 Z2102 45) 57),Z5863,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨Z2901,(R (R (R Z7247 u64 64) u92 92) u128 128),Z2901,Z2901⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3954,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1056 117),Z5158,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2125 121),Z5870,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2909 u128 128),(R (R Z7262 u31 31) u47 47),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4301 u26 26),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1185,Z5301,Z1185,Z1185⟩,⟨Z2293,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2293,Z2293⟩,⟨(R Z3075 u64 64),(R Z7483 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R Z4480 u102 102),(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),(R Z5427 u91 91),(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨Z2611,(R (R (R Z6855 u31 31) u64 64) u128 128),Z2611,Z2611⟩,⟨Z3418,(R (R (R Z7729 u64 64) u92 92) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z845 65),Z4699,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1863 68),Z5582,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2741 117),(R (R Z7044 u31 31) u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4172,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1090,Z5187,Z1090,Z1090⟩,⟨Z2198,(R (R Z6100 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u121 Z2934 121),(R Z7304 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4324 u91 91) u102 102),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1223 96),(R (R Z5328 u26 26) u102 102),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u78 Z2390 78),Z6682,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7563 u64 64) u128 128),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4512 u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u1 Z1663 1),(R Z5479 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,(R Z6914 u47 47),Z2667,Z2667⟩,⟨Z3503,(R (R (R Z7793 u31 31) u64 64) u128 128),Z3503,Z3503⟩⟩,⟨⟨Z913,Z4722,Z913,Z913⟩,⟨Z1945,(R Z5691 u102 102),Z1945,Z1945⟩,⟨(R u53 Z2758 53),(R (R Z7123 u74 74) u92 92),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4206 u102 102),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,(R Z5208 u91 91),Z1129,Z1129⟩,⟨Z2235,(R Z6250 u92 92),Z2235,Z2235⟩,⟨(R u121 Z2974 121),(R Z7365 u31 31),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4359 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R (R Z1337 u74 74) u92 92) u94 94),(R (R Z5362 u26 26) u102 102),(R (R (R Z1337 u74 74) u92 92) u94 94),(R (R (R Z1337 u74 74) u92 92) u94 94)⟩,⟨Z2481,(R (R Z6730 u64 64) u128 128),Z2481,Z2481⟩,⟨(R Z3258 u128 128),Z7619,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u78 Z680 78),Z4618,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1773,(R Z5505 u91 91),Z1773,Z1773⟩,⟨Z2697,(R (R Z6970 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3586,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3586,Z3586⟩⟩,⟨⟨(R Z964 u91 91),(R Z5074 u26 26),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u103 Z2022 103),Z5800,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2810 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4258 u26 26),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1162,Z5233,Z1162,Z1162⟩,⟨(R Z2266 u42 42),Z6422,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3012 57),(R Z7439 u92 92),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4396,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1447,(R Z5407 u26 26),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6792 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3351,(R (R Z7677 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z4671,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R u4 Z1827 4),Z5556,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2717,(R (R Z7006 u31 31) u47 47),Z2717,Z2717⟩,Z3642⟩,⟨⟨(R u68 Z999 68),(R Z5099 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2052 u39 39),Z5845,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2869,(R (R Z7226 u64 64) u128 128),Z2869,Z2869⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4128 u26 26),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1064 117),Z5163,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u106 Z2173 106),Z6006,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2917 57),(R (R Z7277 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z175,(R Z4305 u26 26),Z175,Z175⟩,⟨Z1195,Z5307,Z1195,Z1195⟩,⟨(R (R (R u45 Z2316 45) u47 47) u61 61),(R (R Z6626 u64 64) u128 128),(R (R (R u45 Z2316 45) u47 47) u61 61),(R (R (R u45 Z2316 45) u47 47) u61 61)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7488 u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4492 u102 102),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u96 Z1581 96),(R (R Z5445 u91 91) u102 102),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2635,(R (R Z6877 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3462,(R (R (R Z7747 u64 64) u94 94) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z864,Z4704,Z864,Z864⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5586,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u117 Z2745 117),(R (R (R Z7067 u64 64) u74 74) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4181,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,Z5191,Z1105,Z1105⟩,⟨(R Z2214 u47 47),(R Z6162 u74 74),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2939 121),(R (R Z7331 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4344 u91 91),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1235,(R Z5335 u26 26),Z1235,Z1235⟩,⟨(R u103 Z2435 103),(R (R Z6698 u64 64) u128 128),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7575 u47 47),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4598,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1698 65),(R Z5492 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2672,Z6926,Z2672,Z2672⟩,⟨Z3540,Z7803,Z3540,Z3540⟩⟩,⟨⟨Z917,Z4728,Z917,Z917⟩,⟨(R u103 Z2005 103),(R Z5696 u102 102),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2762 53),(R (R Z7139 u31 31) u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4226,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1141,(R Z5217 u91 91),Z1141,Z1141⟩,⟨Z2239,(R (R Z6290 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7387 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4366 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1343,(R Z5388 u26 26),Z1343,Z1343⟩,⟨Z2489,(R Z6736 u74 74),Z2489,Z2489⟩,⟨Z3263,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),Z4653,(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨Z1789,(R Z5523 u102 102),Z1789,Z1789⟩,⟨Z2701,Z6980,Z2701,Z2701⟩,⟨Z3594,(R (R Z7839 u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨(R Z969 u91 91),(R Z5082 u26 26),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u103 Z2026 103),Z5809,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2833 117),Z7198,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4267 u26 26) u102 102),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1167,(R Z5254 u102 102),Z1167,Z1167⟩,⟨(R u106 Z2271 106),Z6470,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3026 121),(R (R Z7458 u31 31) u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z387,Z4408,Z387,Z387⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5411 u26 26),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2582,(R (R Z6805 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3357,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4676,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1834 4),Z5568,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),Z7023,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3671⟩,⟨⟨(R u68 Z1012 68),Z5106,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2066 103),Z5850,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2883 u64 64),(R Z7235 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4142 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,Z5176,Z1076,Z1076⟩,⟨(R u106 Z2183 106),(R (R Z6026 u64 64) u128 128),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2926 57),(R Z7287 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4309 u26 26),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1208 u32 32),(R (R (R Z5315 u26 26) u91 91) u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R Z6650 u64 64) u128 128),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7509 u47 47),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4498 u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5451 u91 91) u102 102),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2649,(R Z6884 u74 74),Z2649,Z2649⟩,⟨Z3470,(R (R Z7763 u47 47) u94 94),Z3470,Z3470⟩⟩,⟨⟨Z891,Z4711,Z891,Z891⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5676 u102 102),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2750 117),(R (R (R Z7094 u64 64) u74 74) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4186,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1118,(R (R Z5196 u26 26) u102 102),Z1118,Z1118⟩,⟨Z2222,Z6174,Z2222,Z2222⟩,⟨(R u121 Z2943 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z277 u102 102),(R Z4350 u91 91),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u121 Z1268 121),(R Z5339 u26 26),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2465,(R (R Z6709 u64 64) u128 128),Z2465,Z2465⟩,⟨Z3211,(R Z7582 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z590 68),Z4606,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1724,(R Z5496 u91 91),Z1724,Z1724⟩,⟨Z2677,(R Z6937 u31 31),Z2677,Z2677⟩,⟨Z3550,(R (R Z7811 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨Z930,(R Z5058 u91 91),Z930,Z930⟩,⟨(R u103 Z2011 103),(R Z5702 u102 102),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2783 117),(R (R (R Z7162 u64 64) u74 74) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4236,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1153 u31 31),(R Z5221 u91 91),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2247,(R (R Z6346 u64 64) u128 128),Z2247,Z2247⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4375 u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1367 u31 31),(R Z5399 u26 26),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2504 u128 128),Z6750,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3324,(R (R Z7640 u47 47) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u94 94),Z4660,(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨(R u103 Z1802 103),(R Z5528 u102 102),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2706,(R Z6986 u92 92),Z2706,Z2706⟩,⟨Z3601,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3601,Z3601⟩⟩,⟨⟨(R u4 Z978 4),(R Z5086 u26 26),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2030,Z5815,Z2030,Z2030⟩,⟨(R u117 Z2843 117),Z7215,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4289 u26 26),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1176,Z5283,Z1176,Z1176⟩,⟨Z2278,(R (R Z6492 u64 64) u128 128),Z2278,Z2278⟩,⟨(R u121 Z3037 121),(R (R Z7467 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4414,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1485,(R Z5415 u26 26),Z1485,Z1485⟩,⟨Z2600,(R (R Z6828 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3376,(R (R (R (R Z7704 u31 31) u64 64) u92 92) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z799 78),Z4684,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u68 Z1848 68),Z5573,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),(R (R Z7033 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3691⟩,⟨⟨(R u53 Z1027 53),Z5113,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2083,Z5857,Z2083,Z2083⟩,⟨Z2895,(R Z7242 u92 92),Z2895,Z2895⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4162,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1081,Z5180,Z1081,Z1081⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6054,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u121 Z2930 121),(R (R Z7292 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4314 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1216 96),(R (R Z5323 u26 26) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u45 Z2356 45),(R (R Z6669 u64 64) u128 128),(R u45 Z2356 45),(R u45 Z2356 45)⟩,⟨Z3158,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z548 4),(R Z4504 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R Z5475 u91 91),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨Z2661,Z6904,Z2661,Z2661⟩,⟨Z3491,(R (R (R Z7775 u31 31) u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z903,Z4715,Z903,Z903⟩,⟨Z1935,(R Z5687 u102 102),Z1935,Z1935⟩,⟨(R u53 Z2754 53),(R Z7114 u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4192 u26 26),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1125,(R Z5204 u26 26),Z1125,Z1125⟩,⟨Z2230,Z6226,Z2230,Z2230⟩,⟨(R u57 Z2947 57),(R (R Z7350 u47 47) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4355 u91 91),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u121 Z1280 121),(R (R Z5358 u26 26) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6716,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R Z7596 u64 64) u94 94) u128 128),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u15 Z615 15) 45),Z4613,(R u45 (R u15 Z615 15) 45),(R u45 (R u15 Z615 15) 45)⟩,⟨(R u106 Z1746 106),(R Z5500 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2690,(R (R Z6945 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3581,Z7819,Z3581,Z3581⟩⟩,⟨⟨Z942,Z5069,Z942,Z942⟩,⟨(R u103 Z2016 103),(R Z5706 u102 102),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2805 u102 102),(R (R (R Z7172 u64 64) u74 74) u128 128),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4248,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1157,Z5229,Z1157,Z1157⟩,⟨Z2259,Z6394,Z2259,Z2259⟩,⟨(R u57 Z3002 57),Z7421,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4387,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1417 u26 26) u32 32),(R Z5403 u26 26),(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6767,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3333,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u15 Z716 15),Z4666,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1815,Z5552,Z1815,Z1815⟩,⟨Z2713,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2713,Z2713⟩,⟨Z3620,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R u4 Z986 4),(R Z5093 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2045,Z5840,Z2045,Z2045⟩,⟨(R u117 Z2847 117),Z7220,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4293 u26 26),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1180,Z5297,Z1180,Z1180⟩,⟨(R u106 Z2282 106),(R Z6526 u92 92),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3068,Z7477,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z430 65),Z4418,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1497 u94 94),(R Z5422 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2607,(R (R (R Z6838 u64 64) u92 92) u128 128),Z2607,Z2607⟩,⟨Z3412,(R (R (R Z7717 u64 64) u92 92) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z811,Z4690,Z811,Z811⟩,⟨(R u68 Z1857 68),Z5578,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2737 117),(R Z7040 u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3719⟩,⟨⟨(R u53 Z1039 53),(R Z5134 u102 102),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5864,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2904,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2904,Z2904⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3970,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1058 117),Z5159,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u106 Z2163 106),Z5871,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z2910 u128 128),(R (R (R Z7264 u31 31) u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4302 u26 26),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1186,Z5303,Z1186,Z1186⟩,⟨(R u45 Z2300 45),(R (R Z6590 u31 31) u47 47),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3086,(R (R Z7485 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R Z4486 u102 102),(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R (R (R Z1523 u14 14) u26 26) u32 32),(R Z5428 u91 91),(R (R (R Z1523 u14 14) u26 26) u32 32),(R (R (R Z1523 u14 14) u26 26) u32 32)⟩,⟨Z2613,(R (R Z6862 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3420,(R (R (R (R Z7731 u47 47) u64 64) u92 92) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z849 65),Z4700,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1864 68),Z5583,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),(R (R Z7050 u47 47) u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4174,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1093,Z5188,Z1093,Z1093⟩,⟨Z2204,(R (R Z6126 u74 74) u92 92),Z2204,Z2204⟩,⟨(R u121 Z2936 121),(R (R Z7306 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z225,(R Z4334 u91 91),Z225,Z225⟩,⟨(R u96 Z1226 96),(R Z5331 u26 26),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R (R Z6686 u64 64) u128 128),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R (R Z7565 u47 47) u64 64) u128 128),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4594,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1689 65),(R Z5488 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,(R (R Z6916 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3536,(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨Z914,Z4724,Z914,Z914⟩,⟨Z1948,(R Z5692 u102 102),Z1948,Z1948⟩,⟨(R u53 Z2759 53),(R (R Z7124 u74 74) u92 92),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4208 u102 102),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1130,(R (R Z5210 u91 91) u102 102),Z1130,Z1130⟩,⟨Z2236,Z6270,Z2236,Z2236⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7366 u31 31),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4360 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1338 u74 74) u92 92),(R Z5383 u26 26),(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,⟨Z2482,(R Z6731 u74 74),Z2482,Z2482⟩,⟨(R Z3259 u128 128),(R (R Z7622 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u78 Z682 78),Z4620,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1779,(R Z5506 u91 91),Z1779,Z1779⟩,⟨Z2698,(R Z6971 u92 92),Z2698,Z2698⟩,⟨Z3589,(R (R Z7832 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨Z966,(R (R Z5076 u26 26) u102 102),Z966,Z966⟩,⟨(R u103 Z2023 103),Z5801,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2817 53),(R Z7191 u92 92),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4259 u26 26),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1163,Z5234,Z1163,Z1163⟩,⟨(R Z2268 u42 42),Z6426,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3013 57),(R Z7442 u92 92),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4398,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1452,(R Z5408 u26 26),Z1452,Z1452⟩,⟨Z2560,Z6798,Z2560,Z2560⟩,⟨Z3352,Z7680,Z3352,Z3352⟩⟩,⟨⟨Z758,Z4672,Z758,Z758⟩,⟨(R u4 Z1828 4),Z5557,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2718,(R (R (R Z7008 u31 31) u64 64) u128 128),Z2718,Z2718⟩,Z3647⟩,⟨⟨(R u68 Z1002 68),(R Z5100 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2053 u39 39),Z5847,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2878,(R Z7227 u92 92),Z2878,Z2878⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4130 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1067 117),Z5172,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2174 106),Z6010,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2918 57),(R (R Z7282 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4306 u26 26),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1198,Z5308,Z1198,Z1198⟩,⟨(R (R (R u45 Z2318 45) u47 47) u61 61),Z6630,(R (R (R u45 Z2318 45) u47 47) u61 61),(R (R (R u45 Z2318 45) u47 47) u61 61)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7492 u31 31),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4493 u102 102),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1583 96),(R (R Z5447 u91 91) u102 102),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2639,(R (R Z6880 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3465,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R Z885 u26 26),Z4708,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R Z5673 u102 102),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u117 Z2747 117),(R (R Z7071 u74 74) u92 92),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4182,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,Z5192,Z1108,Z1108⟩,⟨(R Z2215 u47 47),(R (R (R Z6166 u64 64) u74 74) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2940 121),(R Z7334 u31 31),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4346 u91 91),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1248 57),(R Z5336 u26 26),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u103 Z2444 103),(R (R (R Z6705 u47 47) u64 64) u128 128),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7576,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4600,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1700 65),(R Z5493 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2673,(R Z6929 u47 47),Z2673,Z2673⟩,⟨Z3546,Z7806,Z3546,Z3546⟩⟩,⟨⟨Z922,Z4730,Z922,Z922⟩,⟨(R u103 Z2007 103),(R Z5697 u102 102),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2763 53),(R (R (R (R Z7144 u31 31) u64 64) u74 74) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4228,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1148,(R Z5218 u91 91),Z1148,Z1148⟩,⟨Z2240,(R (R Z6292 u64 64) u128 128),Z2240,Z2240⟩,⟨(R u121 Z2979 121),(R (R Z7391 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4368 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1349,(R Z5389 u26 26),Z1349,Z1349⟩,⟨Z2491,(R Z6740 u74 74),Z2491,Z2491⟩,⟨Z3317,(R (R Z7632 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u94 94),Z4654,(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨(R u103 Z1796 103),(R Z5525 u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2703,(R (R Z6981 u64 64) u128 128),Z2703,Z2703⟩,⟨Z3595,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨Z970,(R Z5083 u26 26),Z970,Z970⟩,⟨(R u103 Z2027 103),Z5811,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2834 117),(R Z7199 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4268 u26 26) u102 102),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1169,(R Z5256 u102 102),Z1169,Z1169⟩,⟨(R u106 Z2272 106),(R Z6481 u47 47),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3027 121),(R (R (R Z7460 u31 31) u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4410,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1472 u61 61),(R Z5412 u26 26),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2585,(R Z6809 u31 31),Z2585,Z2585⟩,⟨Z3359,(R (R Z7687 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4678,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u4 Z1836 4),Z5569,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3674⟩,⟨⟨(R u68 Z1015 68),Z5108,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2073,Z5851,Z2073,Z2073⟩,⟨(R Z2885 u64 64),Z7236,(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4144 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,Z5177,Z1077,Z1077⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6034,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u57 Z2927 57),(R (R Z7289 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4310 u26 26),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1210 96),(R (R Z5318 u26 26) u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2348,Z6654,Z2348,Z2348⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7511 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4500 u102 102),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1640 96),(R (R Z5452 u91 91) u102 102),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2658,(R Z6889 u74 74),Z2658,Z2658⟩,⟨Z3471,(R (R (R Z7765 u64 64) u94 94) u128 128),Z3471,Z3471⟩⟩,⟨⟨Z895,Z4712,Z895,Z895⟩,⟨Z1926,(R Z5677 u102 102),Z1926,Z1926⟩,⟨(R u117 Z2751 117),(R (R (R Z7106 u64 64) u74 74) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4187,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1121,(R Z5199 u26 26),Z1121,Z1121⟩,⟨Z2224,(R Z6190 u92 92),Z2224,Z2224⟩,⟨(R u121 Z2944 121),(R (R Z7343 u92 92) u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z281,(R Z4352 u91 91),Z281,Z281⟩,⟨(R u121 Z1270 121),(R (R Z5354 u26 26) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2467,(R (R Z6710 u64 64) u128 128),Z2467,Z2467⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7584 u92 92),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z595 u74 74) u92 92),Z4608,(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,⟨(R Z1734 u42 42),(R Z5497 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2680,Z6940,Z2680,Z2680⟩,⟨Z3574,(R (R Z7814 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨Z935,Z5059,Z935,Z935⟩,⟨(R u103 Z2012 103),(R Z5703 u102 102),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2784 117),(R (R (R Z7166 u64 64) u74 74) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3793⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4238,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1154 u31 31),(R Z5223 u102 102),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2248,(R (R Z6348 u64 64) u128 128),Z2248,Z2248⟩,⟨Z2999,(R (R Z7397 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z353 4),(R Z4376 u102 102),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1403,(R Z5400 u26 26),Z1403,Z1403⟩,⟨(R Z2505 u128 128),Z6751,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3325,(R Z7641 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z706 15),Z4662,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u103 Z1803 103),(R Z5529 u102 102),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2707,(R Z6987 u92 92),Z2707,Z2707⟩,⟨Z3602,(R (R Z7848 u64 64) u128 128),Z3602,Z3602⟩⟩,⟨⟨(R u4 Z980 4),(R Z5087 u26 26),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2041,Z5816,Z2041,Z2041⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7216 u92 92),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4290 u26 26),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1177,Z5294,Z1177,Z1177⟩,⟨(R u106 Z2279 106),(R Z6506 u92 92),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z3039 121),Z7468,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4415,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,(R Z5416 u26 26),Z1487,Z1487⟩,⟨Z2601,(R Z6831 u92 92),Z2601,Z2601⟩,⟨Z3378,(R Z7706 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4685,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u68 Z1851 68),Z5574,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),(R Z7034 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3692⟩,⟨⟨(R u53 Z1032 53),(R Z5129 u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z5859,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨Z2897,(R Z7243 u92 92),Z2897,Z2897⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4164,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1082,Z5181,Z1082,Z1082⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6074,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u121 Z2931 121),(R Z7298 u31 31),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4315 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1217 96),(R (R Z5324 u26 26) u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2362,(R (R Z6670 u64 64) u128 128),Z2362,Z2362⟩,⟨Z3177,(R (R (R Z7538 u31 31) u64 64) u128 128),Z3177,Z3177⟩⟩,⟨⟨(R u4 Z551 4),(R Z4506 u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5476 u91 91),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2662,(R Z6908 u31 31),Z2662,Z2662⟩,⟨Z3493,(R (R (R Z7781 u31 31) u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨Z905,Z4716,Z905,Z905⟩,⟨Z1937,(R Z5688 u102 102),Z1937,Z1937⟩,⟨(R u53 Z2755 53),(R (R Z7115 u47 47) u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4193 u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1126 u94 94),(R Z5205 u26 26),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2232,(R (R Z6230 u64 64) u128 128),Z2232,Z2232⟩,⟨(R u57 Z2948 57),(R (R (R Z7352 u64 64) u92 92) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4356 u91 91),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R Z1282 u91 91),(R (R Z5359 u26 26) u102 102),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6720 u92 92),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),(R Z7601 u31 31),(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨(R u78 Z631 78),Z4614,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u106 Z1752 106),(R Z5501 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2693,(R (R Z6958 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3582,(R (R Z7822 u64 64) u128 128),Z3582,Z3582⟩⟩,⟨⟨Z944,Z5070,Z944,Z944⟩,⟨(R u103 Z2018 103),(R Z5707 u102 102),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2806,(R Z7179 u31 31),Z2806,Z2806⟩,Z3808⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4252,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1158,Z5230,Z1158,Z1158⟩,⟨Z2261,(R (R Z6398 u64 64) u128 128),Z2261,Z2261⟩,⟨(R u57 Z3003 57),(R (R Z7422 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4388,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1418 u26 26),(R Z5404 u26 26),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6778 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3335,(R (R (R Z7659 u31 31) u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4668,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1818,Z5553,Z1818,Z1818⟩,⟨Z2714,(R Z7003 u31 31),Z2714,Z2714⟩,Z3635⟩,⟨⟨(R u4 Z987 4),(R Z5095 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2046,Z5841,Z2046,Z2046⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7221,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4294 u26 26),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1181,Z5298,Z1181,Z1181⟩,⟨(R u106 Z2284 106),(R (R (R Z6530 u64 64) u92 92) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3072,(R (R Z7478 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z431 65),Z4419,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1498 u94 94),(R Z5424 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2608,(R (R Z6845 u47 47) u94 94),Z2608,Z2608⟩,⟨Z3413,(R Z7719 u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),Z4692,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1859 68),Z5579,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2738 117),(R Z7041 u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3721⟩,⟨⟨(R u53 Z1041 53),(R Z5135 u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5865,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2906 u128 128),(R Z7259 u31 31),(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31921 ok31921)
