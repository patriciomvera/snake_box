import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37002 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3506547) (lf 999917875672842278) (lf 90119)) (node (lf 783718705347707014) (lf 9298185929530488422446) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12249124497688531386380) (lf 9298194966416557129828) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 141303419347121) (lf 7305631307199385174030) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1138699) (lf 1135006070465789959) (lf 122059749982268) (lf 1138699)) (node (lf 131403519221927) (lf 102261024309302) (lf 131403519221927) (lf 131403519221927)) (node (lf 122610110882003) (lf 1022424877619511318) (lf 122610110882003) (lf 122610110882003)) (node (lf 140753864687800) (lf 7231952420594004721684) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 12013756563) (lf 139647037456460) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296204436) (lf 8043744288718243676218) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 811043) (lf 1022431476434206768) (lf 811043) (lf 811043)) (node (lf 3326221) (lf 999913476552523798) (lf 3326221) (lf 3326221))) (node (node (lf 14832378011) (lf 1135032459349426276) (lf 14832378011) (lf 14832378011)) (node (lf 55531042021443) (lf 1026938369496236116) (lf 55531042021443) (lf 55531042021443)) (node (lf 909387) (lf 1044959922616074328) (lf 909387) (lf 909387)) (node (lf 3391821) (lf 891817190561988640) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335435) (lf 3441023) (lf 1044931877553012784) (lf 1335435)) (node (lf 11342766245) (lf 837768492375031860) (lf 11342766245) (lf 11342766245)) (node (lf 14966907023) (lf 1022413881831981068) (lf 14966907023) (lf 14966907023)) (node (lf 974931) (lf 122055320633358) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 131950321729590) (lf 120960239255632) (lf 1155085)) (node (lf 7583703087) (lf 6443139126) (lf 7583703087) (lf 7583703087)) (node (lf 53332287348821) (lf 1022424877887946778) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050675347516) (lf 1153040261795479572) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5838659603) (lf 138547391594580) (lf 5838659603) (lf 5838659603)) (node (lf 1531963) (lf 1135009369001033786) (lf 1531963) (lf 1531963)) (node (lf 128108474179749) (lf 12751495228) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490079) (lf 8560009910810986151962) (lf 3490079) (lf 3490079))) (node (node (lf 1812127759) (lf 1144046255673950320) (lf 1812127759) (lf 1812127759)) (node (lf 12027664485213765386246) (lf 1144039658134208596) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1859755) (lf 7231790286609372577804) (lf 1859755) (lf 1859755)) (node (lf 3211609) (lf 7969930276531855818784) (lf 3211609) (lf 3211609)))) (node (node (node (lf 122887) (lf 95666572099630) (lf 104465953161272) (lf 122887)) (node (lf 10994520702000933650442) (lf 981883680853753908) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 62128917192721) (lf 78071969841166) (lf 62128917192721) (lf 62128917192721)) (node (lf 1126034062429536434) (lf 140752387686414) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 3288473615) (lf 102261024309255) (lf 8560226106682844512324) (lf 3288473615)) (node (lf 3557187603) (lf 1144034160575987766) (lf 3557187603) (lf 3557187603)) (node (lf 12765696388194831515674) (lf 124809335013408) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304358887615) (lf 7969714098252183502870) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3825475609) (lf 119853210615813) (lf 3825475609) (lf 3825475609)) (node (lf 8389107771) (lf 126450682986572) (lf 8389107771) (lf 8389107771)) (node (lf 8781695141208057757862) (lf 17180680252) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375413) (lf 140752387784730) (lf 3375413) (lf 3375413))) (node (node (lf 12013838499) (lf 1135002771930923054) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 1135024762163822678) (lf 4899528773) (lf 4899528773)) (node (lf 1941733) (lf 1153018271025725452) (lf 1941733) (lf 1941733)) (node (lf 3514795) (lf 1153018272636338212) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1106053) (lf 98961147199495) (lf 122060556140600) (lf 1106053)) (node (lf 15906152589) (lf 1035926877187604532) (lf 15906152589) (lf 15906152589)) (node (lf 981902380672499858) (lf 124807321649172) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523800631) (lf 7231844334202947633172) (lf 8523800631) (lf 8523800631))) (node (node (lf 14027071633) (lf 9060384844) (lf 140752254009424) (lf 14027071633)) (node (lf 33538661720085) (lf 963872580610654266) (lf 33538661720085) (lf 33538661720085)) (node (lf 16913244378) (lf 1022418281623388198) (lf 16913244378) (lf 16913244378)) (node (lf 3293443) (lf 122055857504278) (lf 3293443) (lf 3293443))) (node (node (lf 3959644171) (lf 1144034161180262490) (lf 3959644171) (lf 3959644171)) (node (lf 175925887434784) (lf 1144034160575987788) (lf 175925887434784) (lf 175925887434784)) (node (lf 132506789404873) (lf 1022435875822960708) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408193) (lf 1153018272367902752) (lf 3408193) (lf 3408193))) (node (node (lf 15369281699) (lf 1144009971320061998) (lf 15369281699) (lf 15369281699)) (node (lf 15638012101) (lf 8855464095949909688410) (lf 15638012101) (lf 15638012101)) (node (lf 2089199) (lf 6124994650483552600078) (lf 2089199) (lf 2089199)) (node (lf 3391851) (lf 855785095410679846) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 855785096081768496) (lf 155659)) (node (lf 1035923583015338118) (lf 9298239972726016966702) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966989003) (lf 9372081021903331885156) (lf 14966989003) (lf 14966989003)) (node (lf 141303419117745) (lf 8560009904213916385294) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1812062219) (lf 102263507337270) (lf 140751984590908) (lf 1812062219)) (node (lf 105015105904807) (lf 1135009369000722486) (lf 105015105904807) (lf 105015105904807)) (node (lf 122610110881943) (lf 124809334931478) (lf 122610110881943) (lf 122610110881943)) (node (lf 1040507) (lf 936830091722719252) (lf 1040507) (lf 1040507))) (node (node (lf 46732801155093) (lf 6443139077) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512781245968695318) (lf 8855401027962940342330) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1859747) (lf 1044959919931719728) (lf 1859747) (lf 1859747)) (node (lf 3195157) (lf 1153040261929697302) (lf 3195157) (lf 3195157))) (node (node (lf 10805747853) (lf 1080990361923141637) (lf 10805747853) (lf 10805747853)) (node (lf 55531042086981) (lf 119853210615892) (lf 55531042086981) (lf 55531042086981)) (node (lf 614443) (lf 17181671523) (lf 614443) (lf 614443)) (node (lf 3244369) (lf 122058542678048) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597603) (lf 131950321729543) (lf 140750240481328) (lf 1597603)) (node (lf 11879653541) (lf 8412553066105004310580) (lf 11879653541) (lf 11879653541)) (node (lf 999913480043151502) (lf 124807321583628) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 679987) (lf 122058542530574) (lf 679987) (lf 679987))) (node (node (lf 1155211) (lf 138547525812278) (lf 140751985426520) (lf 1155211)) (node (lf 11879702697) (lf 139646433132598) (lf 11879702697) (lf 11879702697)) (node (lf 103971162662587912732344344) (lf 140752723329050) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9445872513900345131228) (lf 7231817313704694988822) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 83573018345606) (lf 139646433132551) (lf 83573018345606) (lf 83573018345606)) (node (lf 11585104750433446215706) (lf 9298185936127558189114) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 9003056068993060733092) (lf 108858295500860) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195173) (lf 1153018271965249562) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 1144052852877934716) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 1135039055815114836) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9224444023323630321834) (lf 6493974566855176880140) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3359067) (lf 1153035864554209312) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1171591) (lf 1080959577006932014) (lf 1044936275599523896) (lf 1171591)) (node (lf 1400971) (lf 1135006070466052148) (lf 1400971) (lf 1400971)) (node (lf 16174948497) (lf 1022431474152505358) (lf 16174948497) (lf 16174948497)) (node (lf 8389566517) (lf 6789077440436839301140) (lf 8389566517) (lf 8389566517))) (node (node (lf 5435957261) (lf 1035930177802911802) (lf 122060556238916) (lf 5435957261)) (node (lf 12550840499) (lf 138546787385398) (lf 12550840499) (lf 12550840499)) (node (lf 122610379350171) (lf 140754333990944) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153061709118554302) (lf 1153009475603660822) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10805780631) (lf 1026940570868416602) (lf 10805780631) (lf 10805780631)) (node (lf 140200551866543) (lf 981902372551442508) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243941) (lf 124808529952848) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424567) (lf 6789149504627947126816) (lf 3424567) (lf 3424567))) (node (node (lf 8338730055520019054755) (lf 7896044228741662457902) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 9371972927815693402198) (lf 5436416069) (lf 5436416069)) (node (lf 8523751535) (lf 120959030886412) (lf 8523751535) (lf 8523751535)) (node (lf 3457381) (lf 104464610983972) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1646727) (lf 98965106884660) (lf 114361960628284) (lf 1646727)) (node (lf 129754184630412) (lf 9298185932829023305780) (lf 129754184630412) (lf 129754184630412)) (node (lf 64327403610133) (lf 1022435872601735188) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248985321) (lf 999887088138846228) (lf 17248985321) (lf 17248985321))) (node (node (lf 1543675923) (lf 117656804573260) (lf 1044957173837004888) (lf 1543675923)) (node (lf 101716973740197) (lf 1035930175722324026) (lf 101716973740197) (lf 101716973740197)) (node (lf 17114587351) (lf 1022424878693253158) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 120959030968342) (lf 3547567) (lf 3547567))) (node (node (lf 50031738707979) (lf 126452897726560) (lf 50031738707979) (lf 50031738707979)) (node (lf 1597507) (lf 139646433230924) (lf 1597507) (lf 1597507)) (node (lf 16175145189) (lf 140752723673156) (lf 16175145189) (lf 16175145189)) (node (lf 3178821) (lf 990893083829141536) (lf 3178821) (lf 3178821))) (node (node (lf 15369412773) (lf 1135002771931168814) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 9298194960918998990938) (lf 1663051) (lf 1663051)) (node (lf 62129856913489) (lf 990874390923231246) (lf 62129856913489) (lf 62129856913489)) (node (lf 3285391) (lf 104464745201702) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1153022671488221232) (lf 1138821)) (node (lf 3825541159) (lf 98961147215924) (lf 3825541159) (lf 3825541159)) (node (lf 14027382927) (lf 9372081028500401651824) (lf 14027382927) (lf 14027382927)) (node (lf 9445818464107209818288) (lf 1153012773601722382) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11476770955) (lf 8926167094) (lf 127558247841852) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 119852807847990) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 118211661586583) (lf 140754333909014) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 140747420958740) (lf 2089211) (lf 2089211))) (node (node (lf 10182981059645284720644) (lf 125353251864660) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825655861) (lf 8412697184591615311930) (lf 3825655861) (lf 3825655861)) (node (lf 57731139018789) (lf 124806918275128) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326229) (lf 140752387751958) (lf 3326229) (lf 3326229))) (node (node (lf 87971266199692) (lf 1135033558995271782) (lf 87971266199692) (lf 87971266199692)) (node (lf 125907571876035) (lf 1135026961187029076) (lf 125907571876035) (lf 125907571876035)) (node (lf 2056429) (lf 17181728990) (lf 2056429) (lf 2056429)) (node (lf 3473749) (lf 7674728328156437577760) (lf 3473749) (lf 3473749)))) (node (node (node (lf 172037) (lf 95666437537838) (lf 990906279042613296) (lf 172037)) (node (lf 15637815465) (lf 98961684267060) (lf 15637815465) (lf 15637815465)) (node (lf 1071978770662473870) (lf 124809334849548) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2007251) (lf 1153029266276384782) (lf 2007251) (lf 2007251))) (node (node (lf 3154239499) (lf 102263507484730) (lf 140753059168360) (lf 3154239499)) (node (lf 132503030849681) (lf 1080981565829988406) (lf 132503030849681) (lf 132503030849681)) (node (lf 12691792317210304249880) (lf 1022418281220735008) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1139548161054703836) (lf 1153006177068728342) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1253401) (lf 117656670437462) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 9371981919621785370682) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731273252903) (lf 124809065988156) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309863) (lf 140747823611930) (lf 3309863) (lf 3309863))) (node (node (lf 6509830169) (lf 810743596881182766) (lf 6509830169) (lf 6509830169)) (node (lf 15503794375) (lf 8412697199984778100822) (lf 15503794375) (lf 15503794375)) (node (lf 7584194637) (lf 990879888347234316) (lf 7584194637) (lf 7584194637)) (node (lf 3490139) (lf 1153040262600785952) (lf 3490139) (lf 3490139)))) (node (node (node (lf 204807) (lf 1144009971790233646) (lf 120959031246904) (lf 204807)) (node (lf 12550758563) (lf 9371909858729212428340) (lf 12550758563) (lf 12550758563)) (node (lf 6107603027) (lf 140754333843470) (lf 6107603027) (lf 6107603027)) (node (lf 2072821) (lf 999881590580625428) (lf 2072821) (lf 2072821))) (node (node (lf 9731956877) (lf 1080966172666970119) (lf 990906280519008326) (lf 9731956877)) (node (lf 12550824083) (lf 1144039658134208566) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 124805576097828) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304359002353) (lf 1153012774138593302) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 12416393365) (lf 1080983766262743130) (lf 12416393365) (lf 12416393365)) (node (lf 139650796044462) (lf 1080981565829988428) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454227529) (lf 16846127294) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391803) (lf 1153012774809681952) (lf 3391803) (lf 3391803))) (node (node (lf 10773132748219717271556) (lf 8855274920576303972398) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7047094345) (lf 9372026971011221946454) (lf 7047094345) (lf 7047094345)) (node (lf 8523735087) (lf 122060555780108) (lf 8523735087) (lf 8523735087)) (node (lf 3424615) (lf 140750240383012) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1646725) (lf 1026919677798285319) (lf 127556100358204) (lf 1646725)) (node (lf 26941189316623) (lf 9371981916323250487348) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308436063486623764) (lf 1022401787874983958) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16443580601) (lf 7231862348601457147924) (lf 16443580601) (lf 16443580601))) (node (node (lf 5570256915) (lf 126452897726540) (lf 5570256915) (lf 5570256915)) (node (lf 134702591025317) (lf 963872580610719802) (lf 134702591025317) (lf 134702591025317)) (node (lf 193520556769312) (lf 124809469280294) (lf 193520556769312) (lf 193520556769312)) (node (lf 3227913) (lf 7674728322658879438870) (lf 3227913) (lf 3227913))) (node (node (lf 12550627467) (lf 138547391594592) (lf 12550627467) (lf 12550627467)) (node (lf 13624713411) (lf 1080990361923141708) (lf 13624713411) (lf 13624713411)) (node (lf 16175145129) (lf 140752723689542) (lf 16175145129) (lf 16175145129)) (node (lf 3293509) (lf 104464342548512) (lf 3293509) (lf 3293509))) (node (node (lf 56628540153895) (lf 981880382721572910) (lf 56628540153895) (lf 56628540153895)) (node (lf 1794251) (lf 9372081016405773746266) (lf 1794251) (lf 1794251)) (node (lf 13577312605488510795824) (lf 7231817309306648477710) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3457393) (lf 882809991709884454) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 936845484885508144) (lf 1204359)) (node (lf 7046766629) (lf 1080962874132054068) (lf 7046766629) (lf 7046766629)) (node (lf 14966939847) (lf 1022399588180606988) (lf 14966939847) (lf 14966939847)) (node (lf 958563) (lf 999900281875922958) (lf 958563) (lf 958563))) (node (node (lf 13624270987) (lf 125353251864630) (lf 122058945577028) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 131948912148534) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 972895731106496662) (lf 1022413882771505178) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1711436586065756268) (lf 999906879348441108) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1237015) (lf 131948912214021) (lf 1237015) (lf 1237015)) (node (lf 11511025036863824265240) (lf 9371927876426256826426) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 130307766132933) (lf 1022435875017654328) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326231) (lf 7231844337501482516506) (lf 3326231) (lf 3326231))) (node (node (lf 120957017686156) (lf 1135039055815114757) (lf 120957017686156) (lf 120957017686156)) (node (lf 125357748953220) (lf 131948912312404) (lf 125357748953220) (lf 125357748953220)) (node (lf 2056431) (lf 5903597691702104670220) (lf 2056431) (lf 2056431)) (node (lf 3424599) (lf 1153029267484344352) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1220741) (lf 95666437718062) (lf 122060556075056) (lf 1220741)) (node (lf 3959808043) (lf 1026919677798481972) (lf 3959808043) (lf 3959808043)) (node (lf 62128917192781) (lf 1022405085873045518) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056371) (lf 1153040261392826382) (lf 2056371) (lf 2056371))) (node (node (lf 783705509597364358) (lf 102263641767994) (lf 1153030369411907652) (lf 783705509597364358)) (node (lf 1466419) (lf 1026940568519524406) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1022424878290599968) (lf 1794139) (lf 1794139)) (node (lf 210015244730486) (lf 720658407778156566) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 5972893719) (lf 1080981567239487574) (lf 5972893719) (lf 5972893719)) (node (lf 1126004372998013082) (lf 117653516222540) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 128108608413863) (lf 14898978876) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457327) (lf 990899680496353306) (lf 3457327) (lf 3457327))) (node (node (lf 2886000675) (lf 981880382318624814) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 9371927891819419615318) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177957) (lf 6789194529629104635916) (lf 16175177957) (lf 16175177957)) (node (lf 3408225) (lf 1044957170078908448) (lf 3408225) (lf 3408225)))) (node (node (node (lf 335897) (lf 837768495663366196) (lf 990906279579484216) (lf 335897)) (node (lf 11476967565) (lf 8855419039062914973748) (lf 11476967565) (lf 11476967565)) (node (lf 14430134467) (lf 1022413882368851988) (lf 14430134467) (lf 14430134467)) (node (lf 16980549813) (lf 6493974571253223391252) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805715085) (lf 1144016568860000314) (lf 999917878491414608) (lf 10805715085)) (node (lf 29140480991253) (lf 1135039055815114806) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029609626) (lf 124809335046180) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 999900282412793878) (lf 3162371) (lf 3162371))) (node (node (lf 14564139161) (lf 1135026961791287386) (lf 14564139161) (lf 14564139161)) (node (lf 4094107681) (lf 1026940568519524428) (lf 4094107681) (lf 4094107681)) (node (lf 13282160193960214593576) (lf 17181728958) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3522875) (lf 7674638256163890004000) (lf 3522875) (lf 3522875))) (node (node (lf 10773348927599102173188) (lf 963865983540887598) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14564270279) (lf 1080983764853325914) (lf 14564270279) (lf 14564270279)) (node (lf 16175194287) (lf 5903624714399380570126) (lf 16175194287) (lf 16175194287)) (node (lf 3260777) (lf 792724797909237798) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1384601) (lf 1035926879402246196) (lf 140750642249788) (lf 1384601)) (node (lf 105015240155307) (lf 102259682132022) (lf 105015240155307) (lf 105015240155307)) (node (lf 48934106488855) (lf 1022418280549646358) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248755897) (lf 792714902304587796) (lf 17248755897) (lf 17248755897))) (node (node (lf 14161191059) (lf 138547525812300) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319140) (lf 1035930175722389562) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1859683) (lf 96763667513392) (lf 1859683) (lf 1859683)) (node (lf 3178765) (lf 1153029266813255702) (lf 3178765) (lf 3178765))) (node (node (lf 120409073868939) (lf 139647037456480) (lf 120409073868939) (lf 120409073868939)) (node (lf 14161633475) (lf 1144046255204073548) (lf 14161633475) (lf 14161633475)) (node (lf 893003) (lf 1044959922079203408) (lf 893003) (lf 893003)) (node (lf 3260743) (lf 122056528592928) (lf 3260743) (lf 3260743))) (node (node (lf 88859811084653856798556166) (lf 1035923578652721198) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 1144040757645852768) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303419363537) (lf 1153006176531857422) (lf 141303419363537) (lf 141303419363537)) (node (lf 3359091) (lf 999906880556400678) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 155655) (lf 3539315) (lf 8560262118987189125158) (lf 155655)) (node (lf 8486285992611741450374) (lf 9371972905825460846638) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124496039062568972) (lf 9371981942711529554020) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419314385) (lf 7674566188674247294990) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1006739467) (lf 1135006071204577332) (lf 140751447654460) (lf 1006739467)) (node (lf 105015240155279) (lf 1026922976333217846) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311441748167) (lf 1022425977131155478) (lf 119311441748167) (lf 119311441748167)) (node (lf 134155989614776) (lf 7674674278363839266836) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 14161240211) (lf 117656670355540) (lf 14161240211) (lf 14161240211)) (node (lf 31339772698647) (lf 963872581281824826) (lf 31339772698647) (lf 31339772698647)) (node (lf 1876195) (lf 1022435874480783408) (lf 1876195) (lf 1876195)) (node (lf 3162383) (lf 1153035863883120662) (lf 3162383) (lf 3162383))) (node (node (lf 10403094669) (lf 1135032459483644004) (lf 10403094669) (lf 10403094669)) (node (lf 46734412161093) (lf 1080981565829988436) (lf 46734412161093) (lf 46734412161093)) (node (lf 909355) (lf 140752723837016) (lf 909355) (lf 909355)) (node (lf 3440973) (lf 936853186835775520) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597579) (lf 3473791) (lf 140749300006960) (lf 1597579)) (node (lf 11879653543) (lf 7896044232040197341236) (lf 11879653543) (lf 11879653543)) (node (lf 16040648847) (lf 1022418279878557708) (lf 16040648847) (lf 16040648847)) (node (lf 974899) (lf 140747018305550) (lf 974899) (lf 974899))) (node (node (lf 1206973497100812292) (lf 131948911968263) (lf 140751448555600) (lf 1206973497100812292)) (node (lf 7583703081) (lf 125351037141046) (lf 7583703081) (lf 7583703081)) (node (lf 53332287348761) (lf 1022431474957811738) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711436585663037500) (lf 122060555845652) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 5838921751) (lf 138547525812308) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487963) (lf 1144016568389992506) (lf 33539064487963) (lf 33539064487963)) (node (lf 134705543946405) (lf 15235268668) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522847) (lf 1153009475872096282) (lf 3522847) (lf 3522847))) (node (node (lf 157232310468630) (lf 1144046255808168048) (lf 157232310468630) (lf 157232310468630)) (node (lf 12027736542807803314182) (lf 1080990361923141716) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2056395) (lf 999881590043754508) (lf 2056395) (lf 2056395)) (node (lf 3277145) (lf 990906277968871456) (lf 3277145) (lf 3277145)))) (node (node (node (lf 188423) (lf 1026916381478387758) (lf 936849882932019256) (lf 188423)) (node (lf 1433771) (lf 98962489638964) (lf 1433771) (lf 1433771)) (node (lf 12396716465226405969936) (lf 124807321600014) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2007157) (lf 1153049057485979662) (lf 2007157) (lf 2007157))) (node (node (lf 5435957263) (lf 102263641866298) (lf 999917877686108228) (lf 5435957263)) (node (lf 3959873587) (lf 125351037239350) (lf 3959873587) (lf 3959873587)) (node (lf 12765696388194831515674) (lf 124809469231136) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304358756543) (lf 990879889018322966) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 5972959257) (lf 119855693693018) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860085) (lf 131948912214092) (lf 68723570860085) (lf 68723570860085)) (node (lf 1044962122311188646) (lf 17181728828) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3424565) (lf 855774099891585056) (lf 3424565) (lf 3424565))) (node (node (lf 11476983971) (lf 1144009971319881774) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 1144031961552781398) (lf 5436416071) (lf 5436416071)) (node (lf 2072813) (lf 7231952416195958210572) (lf 2072813) (lf 2072813)) (node (lf 3375461) (lf 7231952429390097743908) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1187975) (lf 98965106819124) (lf 1044956072177893432) (lf 1187975)) (node (lf 96768433094796) (lf 1080962874132398132) (lf 96768433094796) (lf 96768433094796)) (node (lf 48933972369429) (lf 1022424877485293588) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798679) (lf 7674566191972782178324) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027202705) (lf 117653516156933) (lf 1153049061915164752) (lf 14027202705)) (node (lf 93091568025198314593337380) (lf 981886979388571706) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070935) (lf 91266109374502) (lf 14967070935) (lf 14967070935)) (node (lf 3416479) (lf 140747555176470) (lf 3416479) (lf 3416479))) (node (node (lf 6107127819) (lf 125353251864672) (lf 6107127819) (lf 6107127819)) (node (lf 175925887369248) (lf 125351037239372) (lf 175925887369248) (lf 175925887369248)) (node (lf 132506789404841) (lf 124809335308356) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473729) (lf 828750296393383968) (lf 3473729) (lf 3473729))) (node (node (lf 125906229436579) (lf 963865983540953134) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564335817) (lf 9298185953719744233562) (lf 14564335817) (lf 14564335817)) (node (lf 17114718383) (lf 855766402102116366) (lf 17114718383) (lf 17114718383)) (node (lf 3441003) (lf 999900283486535718) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 286731) (lf 3219847) (lf 7674674293757002055728) (lf 286731)) (node (lf 1384489) (lf 9372026949020989390894) (lf 1384489) (lf 1384489)) (node (lf 14027415695) (lf 9298240003512342544486) (lf 14027415695) (lf 14027415695)) (node (lf 9445818464107210014928) (lf 1153009475066789902) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2885902347) (lf 102263641554998) (lf 14899970108) (lf 2885902347)) (node (lf 96218744414351) (lf 1144016568389681206) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441649815) (lf 124809469149206) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007707) (lf 972858889278554132) (lf 1007707) (lf 1007707))) (node (node (lf 10182836929063844724740) (lf 8926265428) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437512781245968597014) (lf 9298122885732774887482) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1876069) (lf 140752723509296) (lf 1876069) (lf 1876069)) (node (lf 3227925) (lf 122060555862038) (lf 3227925) (lf 3227925))) (node (node (lf 14832378005) (lf 1080990363466727526) (lf 14832378005) (lf 14832378005)) (node (lf 97926090784102505085681668) (lf 1026940568519524436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288176133264657432618) (lf 17181728988) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3375445) (lf 1044939577892864032) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7158066364012550996100) (lf 138547525812229) (lf 990899681972748336) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 8855274923874838855732) (lf 12416524453) (lf 12416524453)) (node (lf 1071971074081079438) (lf 1022424876948422668) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 111830139851395718072385586) (lf 140750240202766) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187981) (lf 139646903238710) (lf 14899970238) (lf 1187981)) (node (lf 11879702673) (lf 981902372551442486) (lf 11879702673) (lf 11879702673)) (node (lf 12691792317210438565912) (lf 1022407286104293408) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1153060609606975724) (lf 7305604289999667413014) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 963853893275631750) (lf 139647037456468) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178115550791936065562) (lf 9371972912422530613306) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9003074083391570215076) (lf 114355853721660) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260709) (lf 999900282681229338) (lf 3260709) (lf 3260709))) (node (node (lf 270361) (lf 6862999539014284247086) (lf 270361) (lf 270361)) (node (lf 13490512067) (lf 1144046255204073556) (lf 13490512067) (lf 13490512067)) (node (lf 1941613) (lf 720652910220017676) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 990910676015448096) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1237127) (lf 1080959577141149742) (lf 140749836877880) (lf 1237127)) (node (lf 11745452195) (lf 1144013269855010868) (lf 11745452195) (lf 11745452195)) (node (lf 131955422724240) (lf 124809334865934) (lf 131955422724240) (lf 131955422724240)) (node (lf 7852564565) (lf 675621311992741908) (lf 7852564565) (lf 7852564565))) (node (node (lf 3288604689) (lf 1035930177937129530) (lf 140752253911108) (lf 3288604689)) (node (lf 12148170915) (lf 139646433230902) (lf 12148170915) (lf 12148170915)) (node (lf 121510733439179) (lf 1022408385884373028) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153061709118423230) (lf 999889287296352278) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 12416393367) (lf 1035947767908483077) (lf 12416393367) (lf 12416393367)) (node (lf 12819316910) (lf 117654187327564) (lf 12819316910) (lf 12819316910)) (node (lf 57731273498697) (lf 124809066823768) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473719) (lf 747685503100567584) (lf 3473719) (lf 3473719))) (node (node (lf 1351717) (lf 8043618181331607306286) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 8855473100950141190230) (lf 5973286981) (lf 5973286981)) (node (lf 7584210991) (lf 140750240186380) (lf 7584210991) (lf 7584210991)) (node (lf 3506533) (lf 936838887815741476) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1187973) (lf 98964972765236) (lf 118760007204924) (lf 1187973)) (node (lf 129753781928076) (lf 9371972909123995729972) (lf 129753781928076) (lf 129753781928076)) (node (lf 64327135043605) (lf 124809334915092) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985305) (lf 8560009907512451268628) (lf 17248985305) (lf 17248985305))) (node (node (lf 1812111379) (lf 119855827861580) (lf 140752388292696) (lf 1812111379)) (node (lf 101716973740181) (lf 1080966172667117626) (lf 101716973740181) (lf 101716973740181)) (node (lf 139652943790294) (lf 1022425978204897318) (lf 139652943790294) (lf 139652943790294)) (node (lf 3383707) (lf 122058542596118) (lf 3383707) (lf 3383707))) (node (node (lf 10404369013426299748362) (lf 131950321729632) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 4765294659) (lf 1035953265466703948) (lf 4765294659) (lf 4765294659)) (node (lf 15638241481) (lf 1022435875957178438) (lf 15638241481) (lf 15638241481)) (node (lf 3195205) (lf 999900283083882528) (lf 3195205) (lf 3195205))) (node (node (lf 8412526037914533249156) (lf 1144009971320127534) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107537483) (lf 9371981937213971415130) (lf 6107537483) (lf 6107537483)) (node (lf 62129454063665) (lf 999881590177972238) (lf 62129454063665) (lf 62129454063665)) (node (lf 3375473) (lf 120957419618342) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 104465416290352) (lf 1204357)) (node (lf 7046766631) (lf 98961684086836) (lf 7046766631) (lf 7046766631)) (node (lf 16040845521) (lf 16845135932) (lf 16040845521) (lf 16040845521)) (node (lf 9445818464106941382832) (lf 792711603769704462) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 13624254603) (lf 117656670355510) (lf 17181687868) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 6443073590) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976533143) (lf 1022405086678351898) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056411) (lf 936853186030469140) (lf 2056411) (lf 2056411))) (node (node (lf 12147925139) (lf 125351037140999) (lf 12147925139) (lf 12147925139)) (node (lf 3825655849) (lf 8486484160886587736122) (lf 3825655849) (lf 3825655849)) (node (lf 107598678076773038304280644) (lf 124807321944120) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162391) (lf 1153049058022850582) (lf 3162391) (lf 3162391))) (node (node (lf 990879889287708812) (lf 1144040758115811430) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 109964384813188) (lf 1144034160575987796) (lf 109964384813188) (lf 109964384813188)) (node (lf 1941707) (lf 17181925598) (lf 1941707) (lf 1941707)) (node (lf 3490133) (lf 990899680899006496) (lf 3490133) (lf 3490133)))) (node (node (node (lf 303109) (lf 95666571755566) (lf 1153035865627951152) (lf 303109)) (node (lf 15637881001) (lf 963869282075770932) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 124809469067276) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 1153030365788028942) (lf 2007219) (lf 2007219))) (node (node (lf 9961448974183116652550) (lf 102259682131975) (lf 990900782826569796) (lf 9961448974183116652550)) (node (lf 16174686377) (lf 1135024762163740726) (lf 16174686377) (lf 16174686377)) (node (lf 14564384969) (lf 87967574491168) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 6125039690877872898070) (lf 2089087) (lf 2089087))) (node (node (lf 1677910037) (lf 117656804655190) (lf 1677910037) (lf 1677910037)) (node (lf 102816351084699) (lf 9298239979323086733370) (lf 102816351084699) (lf 102816351084699)) (node (lf 108203214782563847118798918) (lf 14764761148) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326247) (lf 120959031001114) (lf 3326247) (lf 3326247))) (node (node (lf 6509830161) (lf 9297969756748374245422) (lf 6509830161) (lf 6509830161)) (node (lf 127008023060679) (lf 8486484176279750525014) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501029) (lf 999887087601975308) (lf 8389501029) (lf 8389501029)) (node (lf 3539291) (lf 122060555943968) (lf 3539291) (lf 3539291)))) (node (node (node (lf 204805) (lf 1144009971924451374) (lf 1044939579503476792) (lf 204805)) (node (lf 12550758539) (lf 981883681256456244) (lf 12550758539) (lf 12550758539)) (node (lf 6107619411) (lf 1022405086275698708) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 1153003977911222292) (lf 2007269) (lf 2007269))) (node (node (lf 10805715087) (lf 1135009369605242938) (lf 999917877820325958) (lf 10805715087)) (node (lf 837768498751226002) (lf 1080990361923141686) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610245001371) (lf 1022424878559035428) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249067249) (lf 792716001816215574) (lf 17249067249) (lf 17249067249))) (node (node (lf 14563877013) (lf 1080983764853276679) (lf 14563877013) (lf 14563877013)) (node (lf 17047216302) (lf 1135024762163740748) (lf 17047216302) (lf 17047216302)) (node (lf 62129454227497) (lf 15235530942) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440955) (lf 6789194540624220913696) (lf 3440955) (lf 3440955))) (node (node (lf 10773348921001831055364) (lf 9297996778346138517550) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047159881) (lf 9372081014206750490710) (lf 7047159881) (lf 7047159881)) (node (lf 16175194343) (lf 140752253452300) (lf 16175194343) (lf 16175194343)) (node (lf 3457383) (lf 1044956070835716132) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1253521) (lf 1026919680147488820) (lf 17181425724) (lf 1253521)) (node (lf 25841409253391) (lf 9298239976024551850036) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544308434414017740820) (lf 1022405086409916438) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443449529) (lf 7674584206371291693076) (lf 16443449529) (lf 16443449529))) (node (node (lf 10134659219) (lf 131950321729612) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 981886979388637242) (lf 134702591025301) (lf 134702591025301)) (node (lf 193520556703776) (lf 1044959919260631078) (lf 193520556703776) (lf 193520556703776)) (node (lf 3260681) (lf 7969876227838769135638) (lf 3260681) (lf 3260681))) (node (node (lf 14698111115) (lf 138546787385351) (lf 14698111115) (lf 14698111115)) (node (lf 14161584323) (lf 1135033558256894028) (lf 14161584323) (lf 14161584323)) (node (lf 8855486620552901755048) (lf 1022435876628267088) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342661) (lf 882793492458733600) (lf 3342661) (lf 3342661))) (node (node (lf 56628003266595) (lf 9298140893534214635566) (lf 56628003266595) (lf 56628003266595)) (node (lf 1663115) (lf 1135032458745249888) (lf 1663115) (lf 1663115)) (node (lf 13577312605488242360368) (lf 7305604285601620901902) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3482023) (lf 936853187238428710) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 972874282441343024) (lf 1335431)) (node (lf 3825606697) (lf 1135006070465806388) (lf 3825606697) (lf 3825606697)) (node (lf 13624729743) (lf 1022405085738827788) (lf 13624729743) (lf 13624729743)) (node (lf 958547) (lf 1153022669206519822) (lf 958547) (lf 958547))) (node (node (lf 11476885643) (lf 126452763508790) (lf 140750643249220) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 138546787221558) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999917878962077846) (lf 84669039607834) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 14020088513050675347516) (lf 999913476418306068) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3691192343) (lf 131950321729620) (lf 3691192343) (lf 3691192343)) (node (lf 12416622761) (lf 1026922976333529146) (lf 12416622761) (lf 12416622761)) (node (lf 130307766132901) (lf 124809335210040) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162395) (lf 7305631313796454940698) (lf 3162395) (lf 3162395))) (node (node (lf 2214813719) (lf 1135039056419192944) (lf 2214813719) (lf 2214813719)) (node (lf 1630279) (lf 138546787385428) (lf 1630279) (lf 1630279)) (node (lf 1958091) (lf 7674485122781442850828) (lf 1958091) (lf 1958091)) (node (lf 3473751) (lf 990900780410650656) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1351813) (lf 95666571935790) (lf 140752253747248) (lf 1351813)) (node (lf 3154468875) (lf 1080962874132234292) (lf 3154468875) (lf 3154468875)) (node (lf 53331750395921) (lf 1022407284896333838) (lf 53331750395921) (lf 53331750395921)) (node (lf 1859795) (lf 122060555796494) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 963872583764852794) (lf 7969930296323065118788) (lf 1187857)) (node (lf 3691421747) (lf 1035947767908483126) (lf 3691421747) (lf 3691421747)) (node (lf 1558312547387064394) (lf 1022425977802244128) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 210015244730478) (lf 855771900197208086) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 2214797333) (lf 1135024762768031830) (lf 2214797333) (lf 2214797333)) (node (lf 1126002723126591642) (lf 119852807913548) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 131407143297191) (lf 15235530812) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211569) (lf 999913476820959258) (lf 3211569) (lf 3211569))) (node (node (lf 87650737709102135901454371) (lf 95663954509870) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15503909063) (lf 1026938369496318038) (lf 15503909063) (lf 15503909063)) (node (lf 16980517101) (lf 792710504258076684) (lf 16980517101) (lf 16980517101)) (node (lf 3440993) (lf 140752387833888) (lf 3440993) (lf 3440993)))) (node (node (node (lf 598041) (lf 837768495797583924) (lf 999913478834225208) (lf 598041)) (node (lf 11879620749) (lf 9298140896832749518900) (lf 11879620749) (lf 11879620749)) (node (lf 14430134419) (lf 1022418280415428628) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 6789122476433113088020) (lf 16443547829) (lf 16443547829))) (node (node (lf 11879456909) (lf 1144016568389681159) (lf 8560262142076933308496) (lf 11879456909)) (node (lf 33538930286629) (lf 1144046255204073526) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224362949183415074970) (lf 1044959919126413348) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195139) (lf 104463671459862) (lf 3195139) (lf 3195139))) (node (node (lf 7969822190145161576596) (lf 1135026961187028999) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094042145) (lf 1035947767908483148) (lf 4094042145) (lf 4094042145)) (node (lf 132506789404901) (lf 17181925566) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244349) (lf 990888685782564896) (lf 3244349) (lf 3244349))) (node (node (lf 11342749859) (lf 981880382318805038) (lf 11342749859) (lf 11342749859)) (node (lf 15638012103) (lf 1135026961187078234) (lf 15638012103) (lf 15638012103)) (node (lf 17114718439) (lf 999880490666328078) (lf 17114718439) (lf 17114718439)) (node (lf 3309929) (lf 855780697364103206) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1646745) (lf 1080962875676033076) (lf 120959567183932) (lf 1646745)) (node (lf 97318524510351) (lf 102260219002934) (lf 97318524510351) (lf 97318524510351)) (node (lf 12618104419557713788998) (lf 82470016352278) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 15638143161) (lf 990888684977258516) (lf 15638143161) (lf 15638143161))) (node (node (lf 10403111059) (lf 139646433067013) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319124) (lf 1080966172667183162) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 827491) (lf 124806381404208) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 990900779739562006) (lf 3195149) (lf 3195149))) (node (node (lf 981886983751221386) (lf 1035953265466703877) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8338874188302428700867) (lf 1144052852273938508) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 892971) (lf 140752723771472) (lf 892971) (lf 892971)) (node (lf 3293511) (lf 1044923081459990560) (lf 3293511) (lf 3293511))) (node (node (lf 88859811120682653817520134) (lf 1080959575597514798) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388872717) (lf 1135039055815114848) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419363505) (lf 6125039686479826386958) (lf 141303419363505) (lf 141303419363505)) (node (lf 3391859) (lf 1153029267886997542) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 286727) (lf 3252619) (lf 140752253665318) (lf 286727)) (node (lf 1035920284480454790) (lf 9298194936729743179822) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124497688531337228) (lf 9298240002412830916708) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 141303419314353) (lf 990879888481452046) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1812045835) (lf 1144013270325116980) (lf 120960775290940) (lf 1812045835)) (node (lf 131404458762415) (lf 1035930175722176566) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311441748119) (lf 1022431474689376278) (lf 119311441748119) (lf 119311441748119)) (node (lf 140753059381432) (lf 990893083023835156) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 7748434236364146507923) (lf 119855693643860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437233557518980268054) (lf 8412679170193105797178) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1892579) (lf 124809335144496) (lf 1892579) (lf 1892579)) (node (lf 3211535) (lf 999917874599100438) (lf 3211535) (lf 3211535))) (node (node (lf 14832328853) (lf 1144039658604183652) (lf 14832328853) (lf 14832328853)) (node (lf 55530505183301) (lf 1135024762163740756) (lf 55530505183301) (lf 55530505183301)) (node (lf 811083) (lf 15235530972) (lf 811083) (lf 811083)) (node (lf 3457357) (lf 972881983854805024) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335443) (lf 3506559) (lf 972881984928546864) (lf 1335443)) (node (lf 12416524455) (lf 8043618184630142189620) (lf 12416524455) (lf 12416524455)) (node (lf 16040845455) (lf 76972458213388) (lf 16040845455) (lf 16040845455)) (node (lf 811091) (lf 936853185627815950) (lf 811091) (lf 811091))) (node (node (lf 9887797105876965343236) (lf 131950455947318) (lf 120960776126552) (lf 9887797105876965343236)) (node (lf 7583703057) (lf 131948912214070) (lf 7583703057) (lf 7583703057)) (node (lf 53332287332425) (lf 1022435873004388378) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304224719069) (lf 140752253517844) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 84023517546404981246148614) (lf 139646433132549) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11585104750433446281258) (lf 8486529196882861523002) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 9003074085041039229124) (lf 107758783856700) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457315) (lf 792718200839471130) (lf 3457315) (lf 3457315))) (node (node (lf 157232310468622) (lf 1144052852743716988) (lf 157232310468622) (lf 157232310468622)) (node (lf 98531217821732469624815622) (lf 1135033558256894036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056363) (lf 1153003977374351372) (lf 2056363) (lf 2056363)) (node (lf 3293529) (lf 999913477223612448) (lf 3293529) (lf 3293529)))) (node (node (node (lf 319495) (lf 1035923580733145134) (lf 120958627577912) (lf 319495)) (node (lf 1400995) (lf 1026919677798547508) (lf 1400995) (lf 1400995)) (node (lf 12396716473473078722576) (lf 1022424877082640398) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8389566565) (lf 5682272796012252938260) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214731789) (lf 1026922978548154426) (lf 8560262135479863541828) (lf 2214731789)) (node (lf 3959840803) (lf 126450683084854) (lf 3959840803) (lf 3959840803)) (node (lf 122610379350227) (lf 1044959918857977888) (lf 122610379350227) (lf 122610379350227)) (node (lf 140203773386943) (lf 999887088273063958) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5973155865) (lf 119853210615815) (lf 5973155865) (lf 5973155865)) (node (lf 8389107765) (lf 138546787287116) (lf 8389107765) (lf 8389107765)) (node (lf 1071983720075411622) (lf 17181925436) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359031) (lf 7674584212968361459744) (lf 3359031) (lf 3359031))) (node (node (lf 12013854883) (lf 837765193303277614) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 8486529212276024311894) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 104463000371212) (lf 1957999) (lf 1957999)) (node (lf 3391845) (lf 7674674287159932289060) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1253511) (lf 98964972666932) (lf 140752253812792) (lf 1253511)) (node (lf 129754184630436) (lf 1135006070466150452) (lf 129754184630436) (lf 129754184630436)) (node (lf 46734814781461) (lf 1022425976996937748) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 7969714097152671875092) (lf 7986798647) (lf 7986798647))) (node (node (lf 7674638256168252850316) (lf 117656670355532) (lf 122060556402776) (lf 7674638256168252850316)) (node (lf 93091568025198314593337364) (lf 102261024456762) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 140202699612375) (lf 124805710315558) (lf 140202699612375) (lf 140202699612375)) (node (lf 3449251) (lf 936853186164686870) (lf 3449251) (lf 3449251))) (node (node (lf 6107389979) (lf 125353386082400) (lf 6107389979) (lf 6107389979)) (node (lf 175925618933792) (lf 131948912312396) (lf 175925618933792) (lf 175925618933792)) (node (lf 15638257865) (lf 124809469526084) (lf 15638257865) (lf 15638257865)) (node (lf 3522881) (lf 855785095008026656) (lf 3522881) (lf 3522881))) (node (node (lf 12148088997) (lf 981880382318870574) (lf 12148088997) (lf 12148088997)) (node (lf 15638077641) (lf 9371972930014716657754) (lf 15638077641) (lf 15638077641)) (node (lf 1958063) (lf 7231799294908138962958) (lf 1958063) (lf 1958063)) (node (lf 3457387) (lf 8560118003799113007142) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548883) (lf 3375485) (lf 999900284157624368) (lf 548883)) (node (lf 2751782949) (lf 9372080992216517935150) (lf 2751782949) (lf 2751782949)) (node (lf 14966988999) (lf 9372026979807314968678) (lf 14966988999) (lf 14966988999)) (node (lf 9445818464107210014896) (lf 999889286759481358) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 9597722763) (lf 8926101558) (lf 127558113624124) (lf 9597722763)) (node (lf 105015105904783) (lf 5637767222) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609976631495) (lf 1044959918186889238) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007675) (lf 120956211658772) (lf 1007675) (lf 1007675))) (node (node (lf 10182981044251920580612) (lf 6443139079) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437512780695877238806) (lf 9371909862027747311674) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 59930430971973) (lf 140754334122032) (lf 59930430971973) (lf 59930430971973)) (node (lf 3277077) (lf 140752253534230) (lf 3277077) (lf 3277077))) (node (node (lf 14832377997) (lf 1135033558256893957) (lf 14832377997) (lf 14832377997)) (node (lf 97926681079912863791333380) (lf 1035947767908483156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958125) (lf 17181925596) (lf 1958125) (lf 1958125)) (node (lf 3391829) (lf 140750240350240) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1089541) (lf 139647037456389) (lf 1153029268558086192) (lf 1089541)) (node (lf 15637749925) (lf 9297996781644673400884) (lf 15637749925) (lf 15637749925)) (node (lf 1071978771065159822) (lf 1022431474018287628) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2056437) (lf 990899679691046926) (lf 2056437) (lf 2056437))) (node (node (lf 1171471) (lf 139647037456438) (lf 17181671614) (lf 1171471)) (node (lf 16174686383) (lf 1026938369496236086) (lf 16174686383) (lf 16174686383)) (node (lf 12691760790363645214744) (lf 1022408385615937568) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1153060609606975708) (lf 990876590483390486) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 117657945956486) (lf 981902375437156438) (lf 117657945956486) (lf 117657945956486)) (node (lf 11585104749883086422042) (lf 8855473085556978401338) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1892455) (lf 124808529051708) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 104463939895322) (lf 3309861) (lf 3309861))) (node (node (lf 270353) (lf 810743595539005486) (lf 270353) (lf 270353)) (node (lf 118210990497987) (lf 1144052852273938516) (lf 118210990497987) (lf 118210990497987)) (node (lf 7584194661) (lf 855771899526119436) (lf 7584194661) (lf 7584194661)) (node (lf 3440987) (lf 999917875270189088) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1368199) (lf 1135002772535476270) (lf 936853188446388280) (lf 1368199)) (node (lf 12550791339) (lf 963869282746941492) (lf 12550791339) (lf 12550791339)) (node (lf 1728595) (lf 1044959917650018318) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 855766402504769556) (lf 7852564533) (lf 7852564533))) (node (node (lf 5436088337) (lf 1080966172666970117) (lf 1044957172494827588) (lf 5436088337)) (node (lf 12148170899) (lf 1080989262411497526) (lf 12148170899) (lf 12148170899)) (node (lf 121510733439131) (lf 1022418281489170468) (lf 121510733439131) (lf 121510733439131)) (node (lf 1148555359906676926) (lf 990883187553255446) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14563877015) (lf 1035947770123173978) (lf 14563877015) (lf 14563877015)) (node (lf 139650796044462) (lf 1026938369496236108) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454243913) (lf 14765506659) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309881) (lf 855775199403229216) (lf 3309881) (lf 3309881))) (node (node (lf 55528894275619) (lf 837765194645454894) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047028805) (lf 9298194958719975735382) (lf 7047028805) (lf 7047028805)) (node (lf 8523735143) (lf 1153029266142167052) (lf 8523735143) (lf 8523735143)) (node (lf 3359079) (lf 140748494700580) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1253509) (lf 98965106982964) (lf 14765506620) (lf 1253509)) (node (lf 129754184581260) (lf 8855473082258443518004) (lf 129754184581260) (lf 129754184581260)) (node (lf 12544308436063486623812) (lf 1044959918052671508) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17248985273) (lf 1153009475469443092) (lf 17248985273) (lf 17248985273))) (node (node (lf 5570207763) (lf 9060483148) (lf 17181688028) (lf 5570207763)) (node (lf 99517816152213) (lf 1135009369000869946) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287299617) (lf 1022431475763118118) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178761) (lf 140750240268310) (lf 3178761) (lf 3178761))) (node (node (lf 12550627475) (lf 131950455947360) (lf 12550627475) (lf 12550627475)) (node (lf 5570617411) (lf 1135032458745249868) (lf 5570617411) (lf 5570617411)) (node (lf 15638241449) (lf 124809469542470) (lf 15638241449) (lf 15638241449)) (node (lf 3227973) (lf 8560118000500578123808) (lf 3227973) (lf 3227973))) (node (node (lf 1368103) (lf 8043744282121173909550) (lf 1368103) (lf 1368103)) (node (lf 6107521091) (lf 9298239996915272777818) (lf 6107521091) (lf 6107521091)) (node (lf 13577312605488510992464) (lf 1153003977508569102) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3408241) (lf 1044926379994873894) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 882802288551755824) (lf 1335429)) (node (lf 3288670245) (lf 98962489393204) (lf 3288670245) (lf 3288670245)) (node (lf 14966988943) (lf 1022395190134030348) (lf 14966988943) (lf 14966988943)) (node (lf 9445818463007429755056) (lf 999895883829346318) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10403045515) (lf 8926265398) (lf 140753058463804) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 125351037075510) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 999917878962176198) (lf 1022407285701640218) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2056379) (lf 122058542579732) (lf 2056379) (lf 2056379))) (node (node (lf 12147957909) (lf 126450682986501) (lf 12147957909) (lf 12147957909)) (node (lf 3825655833) (lf 8855419042361449857082) (lf 3825655833) (lf 3825655833)) (node (lf 107598678076773038304280612) (lf 1022424879901212728) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211543) (lf 6125039693076896153626) (lf 3211543) (lf 3211543))) (node (node (lf 120957017735316) (lf 1144040757645852679) (lf 120957017735316) (lf 120957017735316)) (node (lf 1026930679425286276) (lf 125351037239380) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941675) (lf 140753059471464) (lf 1941675) (lf 1941675)) (node (lf 3359063) (lf 999906880153747488) (lf 3359063) (lf 3359063)))) (node (node (node (lf 565253) (lf 837765197128482862) (lf 990910677089189936) (lf 565253)) (node (lf 1400875) (lf 981883680853688372) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 1022399588314824718) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056419) (lf 990906276760911886) (lf 2056419) (lf 2056419))) (node (node (lf 11745239183) (lf 102263641702458) (lf 999907982081310788) (lf 11745239183)) (node (lf 16174686353) (lf 1144031961552699446) (lf 16174686353) (lf 16174686353)) (node (lf 14564384921) (lf 124805307662368) (lf 14564384921) (lf 14564384921)) (node (lf 1720444884832141422) (lf 6493974572352735019030) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2214797335) (lf 1035945568885194757) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998078634) (lf 9372026955618059157562) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 108203214782563847118798886) (lf 15235514428) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309867) (lf 122058542628890) (lf 3309867) (lf 3309867))) (node (node (lf 10805772432) (lf 9371756733043346669614) (lf 10805772432) (lf 10805772432)) (node (lf 14430036163) (lf 8855419057754612645974) (lf 14430036163) (lf 14430036163)) (node (lf 7315693645) (lf 1153009474932572172) (lf 7315693645) (lf 7315693645)) (node (lf 3318163) (lf 1044956070567280672) (lf 3318163) (lf 3318163)))) (node (node (node (lf 335889) (lf 98964972421172) (lf 140750240546872) (lf 335889)) (node (lf 11879669925) (lf 8412697181293080428596) (lf 11879669925) (lf 11879669925)) (node (lf 6107586627) (lf 1022407285298987028) (lf 6107586627) (lf 6107586627)) (node (lf 2007221) (lf 5903651739295679725588) (lf 2007221) (lf 2007221))) (node (node (lf 11879456911) (lf 1135009369739460666) (lf 122060556255302) (lf 11879456911)) (node (lf 1482805) (lf 1135033558256894006) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675210) (lf 1022431475628900388) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050865) (lf 999895884366217238) (lf 17249050865) (lf 17249050865))) (node (node (lf 12416458905) (lf 1080983766396960858) (lf 12416458905) (lf 12416458905)) (node (lf 139650796044462) (lf 1144031961552699468) (lf 139650796044462) (lf 139650796044462)) (node (lf 108807456308923179341512744) (lf 16846143678) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473723) (lf 792721499374354464) (lf 3473723) (lf 3473723))) (node (node (lf 88255274414891845003001860) (lf 9371783754641110941742) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 1026940568519573594) (lf 13490512069) (lf 13490512069)) (node (lf 17114734831) (lf 5534689832924518449166) (lf 17114734831) (lf 17114734831)) (node (lf 3178857) (lf 140752253648932) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1384593) (lf 1035926877187244037) (lf 120959432949820) (lf 1384593)) (node (lf 11142328842871013457958) (lf 9372026952319524274228) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 12544308436063486509076) (lf 1022407285433204758) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17248887001) (lf 855775198597922836) (lf 17248887001) (lf 17248887001))) (node (node (lf 10403094675) (lf 131950455947340) (lf 10403094675) (lf 10403094675)) (node (lf 134702322458773) (lf 102261024522298) (lf 134702322458773) (lf 134702322458773)) (node (lf 1585320401054597152) (lf 140752723427366) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293449) (lf 990899680227917846) (lf 3293449) (lf 3293449))) (node (node (lf 14698373275) (lf 138547525812320) (lf 14698373275) (lf 14698373275)) (node (lf 13624729795) (lf 1144040757645852748) (lf 13624729795) (lf 13624729795)) (node (lf 909421) (lf 124809335406672) (lf 909421) (lf 909421)) (node (lf 3162439) (lf 936836688792485920) (lf 3162439) (lf 3162439))) (node (node (lf 56628540203047) (lf 9371927869829187059758) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504387) (lf 1144039658134208608) (lf 14698504387) (lf 14698504387)) (node (lf 13577312604388730732592) (lf 990876589946519566) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3506545) (lf 120959031099430) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 120958090706992) (lf 1597575)) (node (lf 7046832169) (lf 1144013269854765108) (lf 7046832169) (lf 7046832169)) (node (lf 14966939791) (lf 1022407284762116108) (lf 14966939791) (lf 14966939791)) (node (lf 958515) (lf 104463134588942) (lf 958515) (lf 958515))) (node (node (lf 13624369291) (lf 126452897726518) (lf 122059079794758) (lf 13624369291)) (node (lf 1450033) (lf 139646433067062) (lf 1450033) (lf 1450033)) (node (lf 999917328870719638) (lf 124804905009178) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1711436586065756220) (lf 999917874464882708) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 5838675991) (lf 131948912214023) (lf 5838675991) (lf 5838675991)) (node (lf 12416622745) (lf 1035930175722487866) (lf 12416622745) (lf 12416622745)) (node (lf 134705812644037) (lf 1044959920468590648) (lf 134705812644037) (lf 134705812644037)) (node (lf 3359007) (lf 990879889286758426) (lf 3359007) (lf 3359007))) (node (node (lf 2214813711) (lf 1135039055815114759) (lf 2214813711) (lf 2214813711)) (node (lf 56630687899719) (lf 139646433230932) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958059) (lf 999877191997177868) (lf 1958059) (lf 1958059)) (node (lf 3490135) (lf 8560181050895361425440) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1613957) (lf 95666437783598) (lf 140752387964976) (lf 1613957)) (node (lf 3959775267) (lf 1135006070465986612) (lf 3959775267) (lf 3959775267)) (node (lf 62127843418129) (lf 1022408384407977998) (lf 62127843418129) (lf 62127843418129)) (node (lf 1859763) (lf 140752253468686) (lf 1859763) (lf 1859763))) (node (node (lf 1140973581) (lf 102261024309253) (lf 990906280384790596) (lf 1140973581)) (node (lf 3959857203) (lf 1080983764853276726) (lf 3959857203) (lf 3959857203)) (node (lf 1558312547387064346) (lf 1022431475360464928) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1720444884832141422) (lf 7231844335302459260950) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3825410069) (lf 1135024762902249558) (lf 3825410069) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 6443139148) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1071984270166999238) (lf 127550328954940) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3244337) (lf 122060555894810) (lf 3244337) (lf 3244337))) (node (node (lf 11208532131) (lf 1026916379263418414) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 1035945568885276758) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974509) (lf 7674638245168773726220) (lf 1974509) (lf 1974509)) (node (lf 3473761) (lf 855775199671664676) (lf 3473761) (lf 3473761)))) (node (node (node (lf 598057) (lf 98961147199493) (lf 999917876880801848) (lf 598057)) (node (lf 15906250917) (lf 9371927873127721943092) (lf 15906250917) (lf 15906250917)) (node (lf 14698569923) (lf 81370504724500) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 720657308266528788) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 1144016568994218042) (lf 1153040265822011472) (lf 14026940557)) (node (lf 33538930286613) (lf 1144052852273938486) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956382669815962) (lf 140752723410980) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227907) (lf 972859988790181910) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 1135026961925505114) (lf 1269787) (lf 1269787)) (node (lf 3825606689) (lf 1080983764853276748) (lf 3825606689) (lf 3825606689)) (node (lf 15638257893) (lf 1022425980218163268) (lf 15638257893) (lf 15638257893)) (node (lf 3350935) (lf 999895885037305888) (lf 3350935) (lf 3350935))) (node (node (lf 99517145063587) (lf 95663954690094) (lf 99517145063587) (lf 99517145063587)) (node (lf 14027399365) (lf 1144034160576036954) (lf 14027399365) (lf 14027399365)) (node (lf 1958119) (lf 1153002877996924942) (lf 1958119) (lf 1958119)) (node (lf 3342697) (lf 8560081975002093977638) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1646761) (lf 1135006070465789957) (lf 140750776483900) (lf 1646761)) (node (lf 105015240155303) (lf 963872580610506806) (lf 105015240155303) (lf 105015240155303)) (node (lf 12618104419557713788950) (lf 124804636573718) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 140753864818904) (lf 1153018271562596372) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 12013723795) (lf 139646903238732) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 1135009369000935482) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 843875) (lf 138000520937520) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 999907978994302998) (lf 3244301) (lf 3244301))) (node (node (lf 10805797013) (lf 1035953267547095140) (lf 10805797013) (lf 10805797013)) (node (lf 1613893) (lf 981902372551442516) (lf 1613893) (lf 1613893)) (node (lf 909411) (lf 124809335472216) (lf 909411) (lf 909411)) (node (lf 3342663) (lf 140748226265120) (lf 3342663) (lf 3342663))) (node (node (lf 96218610196643) (lf 1135002771931267118) (lf 96218610196643) (lf 96218610196643)) (node (lf 12249124497688531386436) (lf 1144046255204073568) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 141303419347177) (lf 855771899660337166) (lf 141303419347177) (lf 141303419347177)) (node (lf 3424627) (lf 990906278371524646) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 548871) (lf 3449251) (lf 828759092486406192) (lf 548871)) (node (lf 1035923583082487942) (lf 9371981913024715604014) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027415751) (lf 9372026978707803340900) (lf 14027415751) (lf 14027415751)) (node (lf 132506789224625) (lf 999887087736193038) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2885787659) (lf 1144013270459334708) (lf 122060286918716) (lf 2885787659)) (node (lf 131403519221903) (lf 1080966172666970166) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110881991) (lf 972859989528608790) (lf 122610110881991) (lf 122610110881991)) (node (lf 1024123) (lf 104463537242132) (lf 1024123) (lf 1024123))) (node (node (lf 1220629) (lf 119855827861588) (lf 1220629) (lf 1220629)) (node (lf 11437512781245968695334) (lf 8486466146488078221370) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1859779) (lf 124809469362224) (lf 1859779) (lf 1859779)) (node (lf 3178773) (lf 8560262110191096102934) (lf 3178773) (lf 3178773))) (node (node (lf 14832328845) (lf 1144039658738401380) (lf 14832328845) (lf 14832328845)) (node (lf 55531042054213) (lf 1144031961552699476) (lf 55531042054213) (lf 55531042054213)) (node (lf 811051) (lf 127558584336488) (lf 811051) (lf 811051)) (node (lf 3490125) (lf 120959031050272) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597587) (lf 3539327) (lf 120959031181360) (lf 1597587)) (node (lf 15637749927) (lf 837768493180338228) (lf 15637749927) (lf 15637749927)) (node (lf 1071978771065159878) (lf 124803965485068) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 811059) (lf 120959030902798) (lf 811059) (lf 811059))) (node (node (lf 1207006482650996740) (lf 138547391594550) (lf 122060287754328) (lf 1207006482650996740)) (node (lf 11216124826914795094032) (lf 138546787287094) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332287332377) (lf 124809334964250) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304224653533) (lf 855768601662275606) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 118207768879251) (lf 139646903238740) (lf 118207768879251) (lf 118207768879251)) (node (lf 11585104750433446281242) (lf 8855464078357723643962) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 9003074085041039229092) (lf 124807723647036) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178789) (lf 999895884634652698) (lf 3178789) (lf 3178789))) (node (node (lf 157232310435854) (lf 1144052852273938439) (lf 157232310435854) (lf 157232310435854)) (node (lf 12027736550504451858438) (lf 1144040757645852756) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1663147) (lf 855768600991186956) (lf 1663147) (lf 1663147)) (node (lf 3342681) (lf 8560226086891635212320) (lf 3342681) (lf 3342681)))) (node (node (node (lf 581639) (lf 1035923580867362862) (lf 122058139205688) (lf 581639)) (node (lf 1532075) (lf 1080962874132299828) (lf 1532075) (lf 1532075)) (node (lf 16174948553) (lf 1022425976594284558) (lf 16174948553) (lf 16174948553)) (node (lf 8389566549) (lf 5903633724897170210836) (lf 8389566549) (lf 8389566549))) (node (node (lf 3288473613) (lf 1026922978682372154) (lf 1153040265016705092) (lf 3288473613)) (node (lf 3959840787) (lf 131948912312374) (lf 3959840787) (lf 3959840787)) (node (lf 122610379350219) (lf 140752723378208) (lf 122610379350219) (lf 122610379350219)) (node (lf 1153061709118554334) (lf 8560009908611962896406) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 10268893333) (lf 119855827910746) (lf 10268893333) (lf 10268893333)) (node (lf 1423205656064114740) (lf 139646433132620) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1908841) (lf 124807724646468) (lf 1908841) (lf 1908841)) (node (lf 3408183) (lf 999889287967440928) (lf 3408183) (lf 3408183))) (node (node (lf 12013887651) (lf 837765193840148526) (lf 12013887651) (lf 12013887651)) (node (lf 7047028807) (lf 9298185951520720978006) (lf 7047028807) (lf 7047028807)) (node (lf 7584211047) (lf 140746884087820) (lf 7584211047) (lf 7584211047)) (node (lf 3424613) (lf 990893084097576996) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1384583) (lf 98961684070407) (lf 107764890763324) (lf 1384583)) (node (lf 1062946280492531852) (lf 1144013269855109172) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 48933972254741) (lf 1022431474555158548) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 990879888884105236) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 117653516156935) (lf 140752254074968) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 1026922976333365306) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 17114587355) (lf 124807321796646) (lf 17114587355) (lf 17114587355)) (node (lf 3514795) (lf 972881983183716374) (lf 3514795) (lf 3514795))) (node (node (lf 50031738707987) (lf 126450683084805) (lf 50031738707987) (lf 50031738707987)) (node (lf 1441184869865881632) (lf 138546787385420) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 15638257833) (lf 1044959921273897028) (lf 15638257833) (lf 15638257833)) (node (lf 3547567) (lf 7674674284960909033504) (lf 3547567) (lf 3547567))) (node (node (lf 15369314469) (lf 95663954755630) (lf 15369314469) (lf 15369314469)) (node (lf 15638143177) (lf 8855473103149164445786) (lf 15638143177) (lf 15638143177)) (node (lf 1974385) (lf 7305586271203111387150) (lf 1974385) (lf 1974385)) (node (lf 3506539) (lf 1153022670817132582) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 8560118009296671146032) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 837768490630168628) (lf 3288670247) (lf 3288670247)) (node (lf 16040730823) (lf 9372081023002843512934) (lf 16040730823) (lf 16040730823)) (node (lf 8892402629997261095088) (lf 1153011674090078222) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403029131) (lf 9060319286) (lf 17181671484) (lf 10403029131)) (node (lf 105015105872015) (lf 117653516156982) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609976631447) (lf 140752723296278) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072827) (lf 122055723286548) (lf 2072827) (lf 2072827))) (node (node (lf 83418980840614172431630340) (lf 9060483156) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 981886979791339578) (lf 1515577) (lf 1515577)) (node (lf 59930430971941) (lf 101161714024504) (lf 59930430971941) (lf 59930430971941)) (node (lf 3293461) (lf 1044957169407819798) (lf 3293461) (lf 3293461))) (node (node (lf 14832279693) (lf 1135033558861054054) (lf 14832279693) (lf 14832279693)) (node (lf 97926681115941660810297348) (lf 1080983764853276756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941731) (lf 127558584352872) (lf 1941731) (lf 1941731)) (node (lf 3424597) (lf 7305793446681575456800) (lf 3424597) (lf 3424597)))) (node (node (node (lf 106501) (lf 810743599364210734) (lf 1153030368069730352) (lf 106501)) (node (lf 12416589993) (lf 9371783757939645825076) (lf 12416589993) (lf 12416589993)) (node (lf 1071978771065127054) (lf 1022435872064864268) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2007267) (lf 999906878945787918) (lf 2007267) (lf 2007267))) (node (node (lf 3154255887) (lf 102259682131973) (lf 17181687998) (lf 3154255887)) (node (lf 132503030849705) (lf 1035945568885194806) (lf 132503030849705) (lf 132503030849705)) (node (lf 12691792317210438467608) (lf 1022413883174158368) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153060609606910172) (lf 999883789738131478) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 117657878806662) (lf 981902375571374166) (lf 117657878806662) (lf 117657878806662)) (node (lf 105015911276699) (lf 9298194943326812946490) (lf 105015911276699) (lf 105015911276699)) (node (lf 65428391796839) (lf 118753900298300) (lf 65428391796839) (lf 65428391796839)) (node (lf 3162407) (lf 122056125939738) (lf 3162407) (lf 3162407))) (node (node (lf 794657) (lf 8043591159733843034158) (lf 794657) (lf 794657)) (node (lf 14430052551) (lf 981902372954128470) (lf 14430052551) (lf 14430052551)) (node (lf 8389533805) (lf 7674566187574735667212) (lf 8389533805) (lf 8389533805)) (node (lf 3473755) (lf 8560262115688654241824) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1630343) (lf 1135002772669693998) (lf 972881985465417784) (lf 1630343)) (node (lf 11745452171) (lf 9298122882434240004148) (lf 11745452171) (lf 11745452171)) (node (lf 5839167571) (lf 140752723230734) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 7969669061156398088212) (lf 7852433461) (lf 7852433461))) (node (node (lf 5436219409) (lf 1080966174076698682) (lf 1153049061109858372) (lf 5436219409)) (node (lf 12550824099) (lf 1135032458745249846) (lf 12550824099) (lf 12550824099)) (node (lf 121510733373595) (lf 90166597746724) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249067261) (lf 999890386807996438) (lf 17249067261) (lf 17249067261))) (node (node (lf 10805780629) (lf 1080983764853276677) (lf 10805780629) (lf 10805780629)) (node (lf 17047216314) (lf 1035945568885194828) (lf 17047216314) (lf 17047216314)) (node (lf 62129454243881) (lf 15235514558) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359035) (lf 999890387479085088) (lf 3359035) (lf 3359035))) (node (node (lf 55528894308389) (lf 8412553062806469427246) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973352521) (lf 9298239994716249522262) (lf 5973352521) (lf 5973352521)) (node (lf 7449927727) (lf 1153040261258608652) (lf 7449927727) (lf 7449927727)) (node (lf 3408231) (lf 936853187104210980) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1384581) (lf 1026919680013271092) (lf 14899724348) (lf 1384581)) (node (lf 1433647) (lf 9298194940028278063156) (lf 1433647) (lf 1433647)) (node (lf 12544182333624451366932) (lf 140752723279892) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16443580633) (lf 6789140490831622602772) (lf 16443580633) (lf 16443580633))) (node (node (lf 1812127763) (lf 126450682920965) (lf 140753059414120) (lf 1812127763)) (node (lf 101716973625493) (lf 1144016568389828666) (lf 101716973625493) (lf 101716973625493)) (node (lf 193520556769360) (lf 124809335062566) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211529) (lf 7305793441184017317910) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 138546787385349) (lf 14698111123) (lf 14698111123)) (node (lf 13356277955) (lf 1144039658134208588) (lf 13356277955) (lf 13356277955)) (node (lf 16175145161) (lf 1044959921408114758) (lf 16175145161) (lf 16175145161)) (node (lf 3260741) (lf 1153022670414479392) (lf 3260741) (lf 3260741))) (node (node (lf 56628003282983) (lf 9298122879135705120814) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663171) (lf 9372026973210245202010) (lf 1663171) (lf 1663171)) (node (lf 13577312605488510992432) (lf 855768601125404686) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3441009) (lf 140748628918310) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 891809487940714544) (lf 1138823)) (node (lf 3825541157) (lf 1026919677798301748) (lf 3825541157) (lf 3825541157)) (node (lf 16040730767) (lf 1022398488668962828) (lf 16040730767) (lf 16040730767)) (node (lf 974965) (lf 1153018271159943182) (lf 974965) (lf 974965))) (node (node (lf 11476787339) (lf 9060483126) (lf 120959433949252) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 126450682921014) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 999917878962176150) (lf 1022408385213284378) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2072701) (lf 140750240251924) (lf 2072701) (lf 2072701))) (node (node (lf 810731505810817156) (lf 126452897726548) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639465) (lf 9298140900131284402234) (lf 3825639465) (lf 3825639465)) (node (lf 107598678076771388835266596) (lf 1022431476971077688) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277079) (lf 855771900465643546) (lf 3277079) (lf 3277079))) (node (node (lf 120957017735308) (lf 1144040758250029158) (lf 120957017735308) (lf 120957017735308)) (node (lf 125357547602052) (lf 126450683084884) (lf 125357547602052) (lf 125357547602052)) (node (lf 1958115) (lf 140754334580840) (lf 1958115) (lf 1958115)) (node (lf 3408215) (lf 8560172043696106668064) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1155205) (lf 837765197262700590) (lf 1153040263674527792) (lf 1155205)) (node (lf 3154468899) (lf 98962489573428) (lf 3154468899) (lf 3154468899)) (node (lf 62127843418185) (lf 1022401787338113038) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056403) (lf 1153035863346249742) (lf 2056403) (lf 2056403))) (node (node (lf 11745222795) (lf 102263507550266) (lf 8560181070686570725444) (lf 11745222795)) (node (lf 1080961229026295952) (lf 119853210615862) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311374549144) (lf 124807321747488) (lf 119311374549144) (lf 119311374549144)) (node (lf 1720444884832141422) (lf 6789122477532624715798) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3825410071) (lf 1035945571099918422) (lf 3825410071) (lf 3825410071)) (node (lf 1126004372998078618) (lf 9372080998813587701818) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 131407277777063) (lf 16846127164) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440943) (lf 140750240301082) (lf 3440943) (lf 3440943))) (node (node (lf 2617548835) (lf 95662612332590) (lf 2617548835) (lf 2617548835)) (node (lf 15503777987) (lf 9298140915524447191126) (lf 15503777987) (lf 15503777987)) (node (lf 8389501005) (lf 855775198061051916) (lf 8389501005) (lf 8389501005)) (node (lf 3375457) (lf 140752253616160) (lf 3375457) (lf 3375457)))) (node (node (node (lf 598033) (lf 98965106638900) (lf 999907981276004408) (lf 598033)) (node (lf 11879669901) (lf 8486484157588052852788) (lf 11879669901) (lf 11879669901)) (node (lf 14698602707) (lf 1022408384810631188) (lf 14698602707) (lf 14698602707)) (node (lf 16980549861) (lf 855768601528057876) (lf 16980549861) (lf 16980549861))) (node (node (lf 14026940559) (lf 1144016568389681157) (lf 140752253927494) (lf 14026940559)) (node (lf 33538661834773) (lf 1144040757645852726) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029675162) (lf 1022435873675477028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304291885296) (lf 1153018271696814102) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 14563942553) (lf 1135026961187028997) (lf 14563942553) (lf 14563942553)) (node (lf 4094107697) (lf 119853210615884) (lf 4094107697) (lf 4094107697)) (node (lf 13282128667113555558440) (lf 127558584090728) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3506491) (lf 855780696961450016) (lf 3506491) (lf 3506491))) (node (node (lf 10773348927598900822020) (lf 95663149383726) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14027399367) (lf 1035947767908532314) (lf 14027399367) (lf 14027399367)) (node (lf 1974511) (lf 5682263785514463297550) (lf 1974511) (lf 1974511)) (node (lf 3211625) (lf 6789194543922755797030) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1646737) (lf 1035926879268028468) (lf 122058944577596) (lf 1646737)) (node (lf 11142328842871013457934) (lf 9372080995515052818484) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1761367) (lf 1022408384944848918) (lf 1761367) (lf 1761367)) (node (lf 17248886969) (lf 6789194534027151147028) (lf 17248886969) (lf 17248886969))) (node (node (lf 12013707411) (lf 138547391594572) (lf 12013707411) (lf 12013707411)) (node (lf 828761849185206420) (lf 1026922976333430842) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1585320401054597152) (lf 1022418282294476848) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326217) (lf 999906879482658838) (lf 3326217) (lf 3326217))) (node (node (lf 120409073868947) (lf 139646903238752) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 1135039055815114828) (lf 14161600707) (lf 14161600707)) (node (lf 893027) (lf 124809469624400) (lf 893027) (lf 893027)) (node (lf 3211591) (lf 120957016965152) (lf 3211591) (lf 3211591))) (node (node (lf 88858040197222780681601030) (lf 1026916379263762478) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698504331) (lf 1135033558256894048) (lf 14698504331) (lf 14698504331)) (node (lf 141303419363561) (lf 999883789201260558) (lf 141303419363561) (lf 141303419363561)) (node (lf 3539313) (lf 140750240399398) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 122057602334768) (lf 1204363)) (node (lf 7046897705) (lf 837768491838160948) (lf 7046897705) (lf 7046897705)) (node (lf 16040845511) (lf 1022408384273760268) (lf 16040845511) (lf 16040845511)) (node (lf 974947) (lf 120955809005582) (lf 974947) (lf 974947))) (node (node (lf 7453250302387237781643) (lf 131948911968261) (lf 972891881472720976) (lf 7453250302387237781643)) (node (lf 3288719401) (lf 119852807913526) (lf 3288719401) (lf 3288719401)) (node (lf 1777753) (lf 124807321698330) (lf 1777753) (lf 1777753)) (node (lf 1711436586065690684) (lf 8560262109091584475156) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 3691175955) (lf 131950455947348) (lf 3691175955) (lf 3691175955)) (node (lf 101716906541208) (lf 1080966172667281466) (lf 101716906541208) (lf 101716906541208)) (node (lf 134705812644005) (lf 140752723574840) (lf 134705812644005) (lf 134705812644005)) (node (lf 3408159) (lf 999887088541499418) (lf 3408159) (lf 3408159))) (node (node (lf 2214780943) (lf 1135039056553410672) (lf 2214780943) (lf 2214780943)) (node (lf 56630687883331) (lf 1135032458745249876) (lf 56630687883331) (lf 56630687883331)) (node (lf 1859787) (lf 666609714691473420) (lf 1859787) (lf 1859787)) (node (lf 3178841) (lf 1153030366995988512) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1105927) (lf 981880385338818606) (lf 1153049059767681072) (lf 1105927)) (node (lf 3959775243) (lf 1144013269854945332) (lf 3959775243) (lf 3959775243)) (node (lf 62128917192777) (lf 1022413881966198798) (lf 62128917192777) (lf 62128917192777)) (node (lf 1728691) (lf 1044957168870948878) (lf 1728691) (lf 1728691))) (node (node (lf 2214731791) (lf 102263507648570) (lf 999913479639531588) (lf 2214731791)) (node (lf 3557187619) (lf 1135026961187029046) (lf 3557187619) (lf 3557187619)) (node (lf 1558312547386998810) (lf 1022435873407041568) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 141304358887647) (lf 7305631311597431685142) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 5972893717) (lf 1144031962157006934) (lf 5972893717) (lf 5972893717)) (node (lf 4094124085) (lf 125351037141068) (lf 4094124085) (lf 4094124085)) (node (lf 1071984270166999206) (lf 127558583386172) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3309873) (lf 1044957169676255258) (lf 3309873) (lf 3309873))) (node (node (lf 11476967587) (lf 1080959575597170734) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 1080981565830070358) (lf 1646665) (lf 1646665)) (node (lf 16980484325) (lf 990888684440387596) (lf 16980484325) (lf 16980484325)) (node (lf 3490145) (lf 792723698397610020) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760605869320014184452) (lf 98964972601396) (lf 1153040264211398712) (lf 79791760605869320014184452)) (node (lf 15906250893) (lf 1026919677798645812) (lf 15906250893) (lf 15906250893)) (node (lf 14698569875) (lf 124804502355988) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 855771900062990356) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879587985) (lf 8926167116) (lf 122060556337232) (lf 11879587985)) (node (lf 31339638464533) (lf 102260219150394) (lf 31339638464533) (lf 31339638464533)) (node (lf 16980353243) (lf 1022413883576811558) (lf 16980353243) (lf 16980353243)) (node (lf 3260675) (lf 120956345876502) (lf 3260675) (lf 3260675))) (node (node (lf 3959644179) (lf 1144034161046044762) (lf 3959644179) (lf 3959644179)) (node (lf 175925887434800) (lf 1135026961187029068) (lf 175925887434800) (lf 175925887434800)) (node (lf 16175145191) (lf 1022431477776384068) (lf 16175145191) (lf 16175145191)) (node (lf 3375425) (lf 8560081971703559094304) (lf 3375425) (lf 3375425))) (node (node (lf 12148056227) (lf 1135002771931103278) (lf 12148056227) (lf 12148056227)) (node (lf 14564270277) (lf 8486529214475047567450) (lf 14564270277) (lf 14564270277)) (node (lf 16040911023) (lf 5903633721598635327502) (lf 16040911023) (lf 16040911023)) (node (lf 3359083) (lf 1153018272770555942) (lf 3359083) (lf 3359083)))) (node (node (node (lf 7379454317793767374980) (lf 1135006071070359604) (lf 120960238354492) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 981886979388424246) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419007622332438) (lf 124807321665558) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140753864818872) (lf 828743699323617300) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 14161207443) (lf 139646433067015) (lf 14161207443) (lf 14161207443)) (node (lf 1098977826827436180) (lf 1144016568389894202) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 811075) (lf 1022424879364341808) (lf 811075) (lf 811075)) (node (lf 3260685) (lf 990906277297782806) (lf 3260685) (lf 3260685))) (node (node (lf 10805797005) (lf 1080989263820882020) (lf 10805797005) (lf 10805797005)) (node (lf 55530505150531) (lf 117654187327572) (lf 55530505150531) (lf 55530505150531)) (node (lf 1007727) (lf 124809469689944) (lf 1007727) (lf 1007727)) (node (lf 3375437) (lf 882809991307231264) (lf 3375437) (lf 3375437))) (node (node (lf 127005338427555) (lf 1144009971320225838) (lf 127005338427555) (lf 127005338427555)) (node (lf 12248998395249496195084) (lf 1144052852273938528) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 141303419347153) (lf 7231844330904412749838) (lf 141303419347153) (lf 141303419347153)) (node (lf 3473779) (lf 999913477626265638) (lf 3473779) (lf 3473779)))))))
set_option maxRecDepth 524288 in
private def p37002 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x485c26d85a908be117412482450055474e34885e323a5490e34582c302ca44a425e92418eb21d9c3d9523f8d1a43fa91ec4f3227744ec3d4523b81be06d291cc8070f3148de0ac822f246b038c03f52338ece1d62918c74b245f1fcc3e9522d894243aa915c3bb0a791d3e40d874f24531a2435b86230649489e3dc84f0a44b450440651a38d1a468a8a9c68d02ca4424193858922a5488e22984baa4431a340b284be8dd71ea40d786eb0f6e13ca90fc63d0b5148768de85a8a43720443dc52198f7247d290bc59f0c76136a90ac7bf237d484e2a485eea4230f8403f520f8d2a43cc19d90fb059e0b448e5471b90121c6a906c53700bd43ce34a85a704a2094c879474d8f6a1d32905c45308f948262e491f88fcb1f942c552078baa1b1a902c5bd24070fc48ef52018bb20a4a8ffc6870cbe1ae28e4c6950c7e0b3c16891c909b91b8e371880ea3671a2c1f585b72365455e3229156a3fb09342d451f98d161efc8fc91bea3f71a541a485e30d9947e63d486b50dd6185c4068698a3ef20743d451bf8d1612fc25e8581237d47b634587ab101e47b289bc69502f20fdc89b91f68d771a2435d51f78d2a094c0bc833aa3eb06bc27951f383023eea8f8c80f10221d828f7c5d722f91efe343881b103e1bac371880d0f5647b2373c6e70f7d47b625f84bd0af2186c34c51eb81f604ba8f4c4a108f9479e056842ca3cb16dc8ed51e38f521bac3f585f0a3c317448a651df8bae16a28eec3f307de00aa8edc6890d3247663a891d78d1219742e686b6a3ab14142ee83bb0a891a8e2db86470d45474e1a486c8a3a3089c1108526a1fb141428482028fbf1bac3ef858a8f631ec487e914ca39f1b9c3d846b18d2a1ac28e6c8110f55472e1fb91c987ea00aa8e3c6b5227344e43d551c58c82470e04e8379020600aa8e0c7d1104146fe31086b4a37b141c284802aa37720543c2c7f30f0946e62f791b7901e20443f651b5a20a1faa8d9c81f0dc61eac40d86eb101a1a6430d84baa363172435a51af8a06195c2df8526a35b093414b51918a0617048be4751a326206a372c6890d7a20843728749103e1b8c3a882390586464419291ab86ae0c1a39bc7370fa3201c3e851a9847209d23f0c7e10b151e6e3e987f30f35469e06d82b6a3231af48c88274a34b162c3d787f30fc9468e1618324a34308e4161832ca33f0534094519d88ae135235ac6890d69466e25d840123331ea440e877ea32f08e41508274a32b1ea48c9c81d10191ce63f98738a3231ce43f98822a31f08042ef8204a31b03cc08b45378fd21bca140c04d0a6e0a041014301807608840de81ea85ef0bdc3198300a3170134111827d0401462622b84d6a30f03e407b8640a30b0b2419a51838c7e12527d7c4810c813e868c18faf07a23e828c1c3d3079e3e9a8c0c03902a201fa8b9c53907b645ca8bfc65505f53e76111822104c93e5e8bf8f9707923e9a7c7cf8f1f3a0f047cb4f8f878e0f347c7517f87a20f347c8517d8d2a091c2d4517b82b20f9c8bb516d848645b28b9c04d22e545e613e834aa2ef0134112807ea2eb0d2c2f1834ea2e7081401483bca2e31234320516f8c06112a8b6c5df052945ae02783db00fd45a634a834ea2cf1a44320516585e2194c0f55163863e458632a82fea2bf05f417f515d83120bfa394c80b0e513e2e1108f8aa2b705540da4f8b809a06f41024f5f9f1609f47af515984fa013411182068eeb20243ba51578dd61a8640686a0a2ab1a1c3a787570dd61b9c40687b1097a12fc30d85790d41454e31484c0a2a3091c13581870675453e34785bf0cae1aaa8a6c6890cc21af28a5c3e500fd45268a486a1101a1bac3a787f9064a161c31551498aee15ec31583250ffa201c3a9514780e612da8a2c44f094211ea8a1c5e50861450640e874ea27f1a241618661065a447435b513da24a13ba89dc81d0f6d44e6371881ea26f18fc26e50f1a1e2137289ad0671b8a0fec834513386220d82898c2c905fd44be3d4845107121bac3c5846ca25b02840e5826aa21f1a3c2e186510d55440e25084ee97cf140c2924b718d26443a536cc0d14da2f9c8818b7094db29b460587658ca243e2374c6e90ec944ae1ef867ca25305941965125a20a1eda5e5c12303452e8e32890f694db1a245368b2d17961bac40691250c8e2e8a893c69f0af60c92892c3410d394486349845709c60fc426a4bcb8d121d3c40d86b90d76188c32f858317960cb40ae816517ce4406349845709c60fc426e4a6d8d1229b440686eb10364402536c68914da1a24891815d2242185c30d86b9103e05d43718be70f5612f2891c695048e0cea890c68902ba1a642ba85790d76207c0ba86e317ce1eac25f4a6d859229b432483450d39447e344911ea2331a2488c86eb101a44543a886e3103e447e35c86bb0c2e15d434d5115864e187488a511d903e446e4088750a2331a243a7881b064e188c35c5117857a0c9288ac3290af61a6a889c6890f521eac37586e3101a207c34c85750d6944461238338a21f0fc422b84dc8fc320443f0510d8d16114425d510b86de0f543298394a2131a2c0b28328a20f1d7c882c81d1035440e3458c0d07d6440440f86e30f5612ec2288ba2a2032b4c87fc6610d7143f63738824a1f7136c31f833aa1f3137c87bc5c321eb1a3c35850f389b643c622e845f0055) (ReplayFast.packedGroup 6 0x14ae281852a8d5f1a3c35746ab8d1e1aaa354c68f0d51006e01d801aa42f16e494c51ed8b7a4ad2885c693242d43f602690fc8fa700f4885479995b21e643e985910b1a2ac4363881b89ce2af42d586870b822b3454c864507d61a648ca92228fa72b4c34389bf15b61af440d881d101a16ac34385c10fa5203e2e085728fa72b3432286988f332b4c558866315b204b440785e115b6475c41088070f321f4c2a38685093e4bec0968ad3156217843e9853125fe01d48f652ff825a178497f83531dda067c0da8f8ca5ff0d4c85784251c551f4e3e992fea3db081c980480f95a62b6497e87a925fe04b455887d3937e2b6c27e866323ae208c3f987d325ce07bc2e78533101e07b44508c91159a15b403f91ed06a64b740699253835e3e328f6c0bb1146227c1a98eed2146047497b4c918b6619148ed480f86a642c23d4cab115a604b434886c725f2139c4078ac7157a3b5c81d87a9033e06847b081811e511ea670b87a901a606bc7b0480f8d221b1c5698663137e173c27e868709ce2af4229880f04e214d43e788110f5647b425d81a107d23b4464785a903860822407c6910d8e2b1c2738abd0d921a1c56987a900ea15cc28186530d02127c1a581af09e245f43dc83e924a51ea62298663137e173c27e8687114201fc648856d159a16cc3228699102a203440787f3103a20443e987a90f7214cc25e8479033613c2980c3531fed1b6636c800ea5ff0d4c81452fd8a8e4be297dc47b089e2a9297cc4b70d0932466f68c8f1922025a97bc3c30889025e05c8097013216a297ac05f02161c2437752f3877a141c1bb8640a5e3168412982510c824bbe22c845b00554bb67be908309da4222975c5a125d54a3e09f8035251d4bae2cf809f23794ba67ec900706063b4a83dcf7d20960d748114feba0f614c47f552e78b9a14d2972c24301ae037414a8f8b04cd4b8e317867ca5c3194c2b4867ca457175c282855f24551af62e7865d0d794b4e15a92d2a5bf197432f8bcca5bb38ac1388ff68a4b194c8958524a5b7125c96ac6310d013c66123817f04d13af625a849a8037019c00d81ea9bff37fc75e81a11e313c7678e8ec303423812969c5d708921842967c5d70ade111c30552b9a20a1f0a951c4fd0b9e199495152a9861e0b8a90dd21b101d4a8e0fa85348e9f1a1c3a746a18c8a16cc34386a0a2af19142d9869b8d0e1a6a7dec505259d018695a806090ef3f3474882df2095018603092a906963562422c1af198d1ade01c803b18be334416f8d1080c34a8c01e92991b1a4ae443b92a90d66018400a806f04020d349678ff70d6e210c41a88450b6619141a091d88d6f1adc1a088c903ea222235bc5d10d0e3ef433081f50d6e25f440d85b322ad49de01c803b25ad3ef644c864525a921de43b806100de005410092cf007a4a64969806100de0054100803b007a22ac428898513260d3446c84fb0b9e19940fa8ff11f7a0d0411c8511234649dc29a487780da01ac0da8039007621dc96b882e90ef0184037801504024b3c01c803b25b24b5c43b81f51ea206bc43552d9807200ec42a92d78caa44c295cd2a3007a4a64030801500de080496792d72571441e8838360a5af01b416a806f063e0d1432492d50622412a96ac899113616cc8ec52b980c201bc00a8201259e01b416a831f1b1a4aa496988ab069a214495c8992a5a70d2c95252d18472468a34ec6870d39445e11c9116a59f157c94f52cd83da0a7413a52cb8abe4b262e9860ca327114c25e474f8d36464c3a752c7a0e2144483352c5835e0d82961c039006e004c0088199032213240bd52c190321ba41af51d98d0e476434d528f88ce4a3a95fc037007609aa95ec68d04720c9295dc5a704d54ae60fa83111fc14ade91892b2a56b00dc01d82ad0486099a959c2bb06220c1a958c59d0c214abe39c8754a55708346795287a50e017a951d2ab25454ab602f9287014d4aae036806b03694aa601b803b048e09aa953c40b0b514a962ea86c8a547248401e9299130223dc4b88389007a06bc7cc52a18bb20ab4306529f8ba614fa94ed1410ebd4a6e3d4881d0f6e13ba8ccd19907f94a6628186530ad2149294bc1af1f751f263f987c8a52b1a4434a828306a14a4e2e685328de32014378805e888b111492dd25b00bd498602f926103a14a463e388071025080e13e82028e272024389527182aa49c23fdc8110ff618aa379c6f300bd4a3e945810d251b1e84384c80b0e114a2e1e584b0a513017c05192878df61bba6c6c6931b194a1632e866515b94a0e15e82c314354a0618488210e93201c3a4527f89c2066293ec64d0ffb201c3fe862a8e072024381527b869e0a4a93cc65d0b9a10ac1cd86bd238214ca93bd22f0ea91e6e331847b0f3614ca93ac6910d2613aa37dc80b0df549ce0ab927181be01fa937c22f0ae21832936c3e30cf949ae070807ea4d302ac1345267868a0d04514526582b219fa6c6c4e11b19258e4b1896500fd498e02f81d324c31ca4377525fa2361d1a379c6f3021a1fa4386525d896214de02f85370f45496e37888050f11496615a807ea2d31a448b45257930a261c03f525581ae01fa929d1cd24454946883835ea49f056403f524d855a176414b524ba21a191c2bc869889870ca492084c2a33b0fc48ce52498d26178436652478d2613642cd86cca48b)) (q (ReplayFast.packedGroup 6 0x48b2938ca992252191c55249bf903e1b8c8e692708f33466c56d91d7104a1b9c40f86e3239a208c917865d1b22364c97e8aa5157a26fc1f88ad90ca24a4c34091650a8e0e6c3f44237a5fe08dc9808798a60f06bc7db530195621794569930115b613ac8eb869307e2207c3718a992252191456693058a06090c981c5c10b514c0627391d3157a2a1c2298165068212f48aa919510054bfe56984e909c62b6c55e91d7103e473497ecaa5224e2a6297dc6510d554be628992f788da488e3c987caa25316dc34c49bf8c8e1a642d98acd0ca61a0424f92ac903716dc9728413a32a1a6211bc237233644a211bc237158e10cc4df8ad308262b64328922309d21a0456d849f227a1af23d4c6e709dd104e11b8ac7086626fc56992f71562104c56d86bd104a1b9c8818aa488272ac411b8413114a228497c854710361ea4071823100fd4bde27484e3154a2b6c55e92e78c8e197488991db0af24432972c45311470fac25d4237846e228c969c4e923354ab60d784f0a527194433f5279846215ca929c46d0f1e1eb28b2c45709ba190424e8101233d438e07d81289e270fac25f4d978936125422d8128914726fc56d8ad30d7a20943738d9711462b626cbc6511b2d228e56989bf15b61af441286e71146194c6cbc681093e2b1c27881a924a5228e56d8ad319222b3244fc6530ae5203e325879b8712144a11bc2370f33488c56c423b84720cb211bc799046e4be4118880e846f1a1c3cc8ad31562198c4df85cf09fa229444f88a31142365c8cd85e125f2139c2a382310ae62af403f865308a602ec06a8681093e1e6c1cd839d073e10ac1f487e315321ebc3d691cf0b6e48bc91c858b0a6a482c11d823703de45926cbd2fd137e2b6c56986bd104648bc3cc8ab10cc6173c27e88a5114214d429981f303de0e741cf91291e2649e403f82311b2e365404b90e2a4f32b6c27e80d521c7445c1f884ea9e272ac409689bf113e228c21292791e26438c721811d0242030c0589150a4f32284452823100fe037c563925386a6494a938c8071549492e05791508853166c2144799914a488c3cc524586de0ef2911c651096e1a028cdc5e10d8d1f3e3f087cea327473c25d5165823a04848a8c6d90dbd44a61a990aea24f0fac88651178d1249e288ac04725ed43fe01792aca1f71a4c92244c38d1a130a878c68b2335207634a915090231a1c8a4480b8d0e449a04bc049012d202615592e48f3713f43cd48078d0e492a402c69321e1200e34391148a4b140c2924801845645923ffc69521f51fe634691288fe713f497346bd8d121af23f8c68d222d1fa627e92928407013410147e7845e49c23f2c68923251f8e34592228fb3052c18f47cd8d1243fa194c68d0651144e27d8512821700c4085453389fa14ca0ebc03303ad074e01981d283ab00cc0ea41d1806607421c6c03507190e2e01a838a871f00d41c740a3805e028a052c02f0149029e01780a6824b010c092410f8062043a059c041016507e602281f883f701140fd41f7808a07da088c0310221076601981d8821b00c408643a3808e0e8a1d2c04707490e8602383a08753011c1d443a7808e0e9a35cc6890d7114d627e85348f0320443c0478d90221e323e2c8110f891bde40e86f68f8320743e64795903a1e523a2c81d0e891c7640e871c801f1fa4007476f8fd21dba395c7e90e551bfe3f486fe8ef31fa43ec476d8fd21de236ec8050db91d9e402876c8e17201438547238ece1c8a3cec7c10f391e4e3e087928f0f1f043c347218f821c823eec7f30fc906ee3f981ba8f8f1fcc3f84743900e1d0a3c7c8070f1d1dce40387c68ebb1d743b947b58eba1f723d3c75d0f4d1df63ae877c84831ed412047db8f6a1f6a39fc7b50e7d1cc63da87308e5b1ed439646db90161b6a3b5c80b0ed51b6640486d88e5f2024397462b900618aa39ac8010c551c963ff862a8def1fe4315458b8fce162a37ac7e30b15090639a824083771c940dd405f8dee017a377c6f500bd1bb6377805e8dbf1bb402f400f8dbe003a370c6e1001d1b7636e800e8db71b6c00752b5871216d43258403014209ac0e585168eb31d643b388270d691eae0b283270c521a2419485890c46160c35a881f10221eac26043258d1a0c92196c68d06590c9e346832686571a3419546998d0e1a6234fc6870d3d12fe34584be89771a2c25d44bd8d1612f2260c68b0981145627d85148a2f13ec28b52a58b7a4b4a8cfc04b233d4a7e34892a4a533141494f4d8d8d1e3632888c69522214676349919ca49b090c92652078d22481a924c4e724910a061118280a31f01348c751d18a0647428c6c039231947ae02591eaa3131a4c8c451858d2a46128b9c22722e508060268200840b01341024209809a08221dec04f07791b2e34886ca8d931a4436446c78d221b1a366c6910d99081e026820689b31a4c26c44d78d26135a19ec6950679137634984dc89ab1a4c26a44db8d26136a356c68f0d59072628481c886f7141c1bd45458a0a1512095c04b025504be025812e825b012c09640b9809202e208bc039022d04a602581288a4f140c29345298a0614a22a1c5050a85150628285408a7f141429f453d8a0a14f20f5c03b03d50e4e01e8392872f00f41cb4395807a0e521ccc03d07310cd634a8334866f1a5419b43398d2a0ce219dc6950675) (q (ReplayFast.packedGroup 6 0x191c523539796864e5c51d539982ca2bea921c14702511ec60b29243097a160c3d8539788a2198415d864f272a4e5c25d538d83d2149a505ca0b0d2a151c951938d18194e5e2c08585266a45329cac6610f5a473c3fe88250afa45329c9d1c1254548c633281f5254648c4183539189fa19943fe538f85920cda9c6c5050bba0eec2b386410a8a0b3c100538b8b1212fa9b8c6490d394cbe0fa8ff68f3b1e7423e53278246199c8f4c44f23d148762d38268a417048c333920aa38b0b0c1935189a2aa0c9a55ec14d02592ac639187b295330894103417982f205dc198921c901f1b048e2917c846f2a94993932f046e2b1c54c880f157a06bc9b88adb26ea2ac426f90ab231205d41a7480fa24e47dc3db81af09e21284367880f15614dc69b89326a71316242605387a32a12fa86ac47921a94e16039844aa7070b2417d537b829204a2993d37b15b22a949978ac707e2191c993869d102e1b9c406871d035e4d642788ab1093e115c24b84dd023205740d153818e121bb29bfc1e926fb1704295537b954a2af456c8a9926f3191c8949195224d483e0ba920ea6ef17942d4532fa65e2a929aec44f08d94cbe9ae8adb158e4cbc0d7937509c62ac29bac65f09424dce35c912509e14d769ae8ad926e31b3c11b535da65e08dc34b935d0dad4dbe1238334a6d30b24320535d89ca2ac456381af264e2a949acc64709421a7490d84f0a6930cec1268352a4b7496c221532fa65e13ac55e8a99154a203e56d91270f5e473c3e4882523ae29b41dd85dd101e14f299dc81f0dc61a62998c5b30c8a1a62997c237265e1b3c56c532f957a2b1c9ac8aa4a2cb091c8c24d9383be099223dc451266108de6c993491b2611ec11b936b15b6190c3298acd0b661a64406910526d2177431883bb0a7a19bc24a4d9388f64d74997847b26ba08dc2ee8d9326d62b6c8b2933aa6c7191c32f84a126c613c29aecabd08f62a9411b85dd26d62b6c9ae8ad91532449c3d787c9101e4a4c33e853d02b20f641dd84b6901f157440785b515994d76228933126ba197c5668ab10aba0eec8e8516587e2141422b83bb22ca12529b6c37307254dae2ed86c6a6d32ac49b3c65f0d71444e88984bb0af2160434c87510d694d968e788250d714d7e32787fca663191c40391130976207c9af447b846e1774552933109c6139c56d8aa5158e2ac4250865f26762b6454c847b229e2b3299dcab10cbe2a945638647153216dc894933b102a0e6c3e4880f0a794d8e3dc87b70dc6441434c85750d694d8688284bb26bf160435a5331846e17745638abd266213ac1dd853d0a8e1574566864b1532449c1c485b50f5e1f24289535d8c96114440385b3103e1a6440691f709764d6e2c086baa66313a455884a126624d6456c533188a24cc29acc4e9156206bc98f480f8a8e15744078acca6af151c33e447b871216d4325844f08da1e443c587c90f2a144c23d8547073614f29aac55d23a14d4e8e784bca693194456c51d18a7a150c2c685df23a24d2410053518ea21a6a9a7c80d220a1aea9a6c5df0a794d2e3c98816a69306f42935347857a0d0c9a247a98f52205a9a2c69b2687489419353418b6a1284325844f267f0e2423683fd0f0a1e423cec79d0e694cce0cd8eeca65b046424c530f844e080297fc151063d49c68e684ba95a719f432a831e846f08dc97f8ad323362b6c8eb881f0dc649c4997519d8c8e44a211bcabd25fe08dc569919b261e2b6c558919d23ad4c3e03d84b3075e365a97fd2ff261e2b64328932d158e2ac455e933315494cf61ec83db0cf94ce604b842aa61f4c3c5524f9f9f623e7c23c8ec8a61f2b4c5639339156212849878adb23ae209437392aca6771284323844f08f61a643718796a67308dc5698aa50c8e4ce434c880d220a13a48eb8adaa67316ac2d98acd0a4b15ac29253378d120af435a93358ff6207a97ec5bf25f94cce22984a12663453c566864b1532494e1c49252a657025405c530981f626fe0a58128846f2b1c984823715a626fc558919b15b6475c41386e9233a2af4995932f95b2137c876519d903e47349728a98937f2b1c984823715a6466c56d91d7137e209c55e86e926562b6426f919ca65308cc2b95309846e2b4c563930915b6475c41386e9265213ac9958ad90ca24cb626f86aca6570c3c0d7932706c14ca64df84e315794c9e1a2834114322a1c992c17526470b2489149bf95a6475c4df910f15b14c862e186aaa6134c242738abca61313a45588ac7046e4c240aa8159035e3ec42508aa4a6132b1c2748ab126422b6425b9308a64306bc552931f8942489e4039226a63b08bc18f531ba4721eb298cc24d06694c5e44f84bea62b1d643d55311857a0c9a984c651046e19f411993088f3716d43cd5253a4a6449a985c81f252f4734893489fa32a1a6a11bc237158e227c558930b154a12848758157252d4c2e44f930b15b613ac9888ad90ca2137c3548a990b7e2b34552839926270e24865531195a62a948eb881f0dc6191c8948a98a617227c558823700f22a94987930b15b14c3e2738abd0c8e206c54c4807a39a1b8c403530d87121284227864b08d94c2e9499309a29e15ca44fc89f046d4c0609287130dbd4bf632b8be6913f01e425a8685113e1a02916c2430b511e662f186c6846f08dc5638ad30f322ac45638aa5096e) (ReplayFast.packedGroup 6 0x47c4a2dc5af0c9251661a2869aa8af164c2d38264a8ab170c32cc65921e9514e10b8033008604dc9065451827e03a423c8124a89f48bc392544d8e5e07e2a25c1010c815126074810ca88f1c2c39e5445838207aa17ac22d004a461c17a94438a3e07aaa20c10b0012028aa1fc6530a4d50f637e80a2a87714841ca543981d60432a1bc709021950d6396870ea8670c0c0db81faa8630dbca17d2450aba0e52914c5c10b52096429340b3810602ca28ec51d0729189e88291412451187e30f8627285b1ad4a15d11d064950a6123912305920b3c134826b284f08a40f551b9a3721a628f4d1dd23d1509615d831105c5508e06f915aa42300f49084445879e13b40668444a84314841cc541f88ae125aa0ecb0706822f32a0dc453089e2e42a0cd2910a25188e31183249ce300c401a80331ce1505e2e882390e9d505639686eea8271bbc3ed8558a823114c2278b92a81f3d6c81a84ed2061503632e91d723821fa2a05c63f092d500e11c8276a803023405c524587aa49129d5c1b703a14e6e1708cd519ae32ac66984ed251d2ac63248a548f1b06bc1b246a78f1a1a9c26f8ab117f62ff45cc8b650c8e16dc9d393998cc208da558c6a709be13142648ab128024e649cd8ba9280e2f3a9cdd39b275620348829402a80f06bc9ba540189c61a9a9fbc1af27df1aec892d12509e52ac635384df0f1a30445d581af15621b9c27884a109c62f4290fc695049a179490f833aa7331a541648655067616843204db5848e4c84319833a9343052409646a78f1a26846da8bd909d64fdc35386a5171e2d749cc81af1042209441387490e421b9c37484f109e60f3c253843b17de25544a7895312a208dc33093ef14b20c449598365053a083c37782470e7e09a4153818704de4f929f7c69505924e9497893ef02ba05c40b6818506a606948de85e5015a1904a0392eea7ef36d43c686d69b6b26843c68db517da453c5ec9399171e2d745f081af1046209432585b507121f24373851327ee13c26dac9a10f1a2ac4373872117b24e640d7882709e61ba411b913314b20b24891815d0302061c0c281a3034a36d4736811b023e030ca005409853a028413451e98bba16a2120c2410dc11e368f484df0f1937f60d08dfca80b1d0c172478da3d21b3c4d091e916ba2e3c5ec914f046e2f84325838909d22ed4250844f0246199c23e878d08d947a627391e8a7b30aec9c853d78dce13c28f4c9a117da2f640d784e923d21b0c5da8237024644440c091eb1d7547a65da8237024647a4123833b05920b4452c812f068a3b8a8f4c18123d63b223cac4a10f2a47a29dbc21924194e66a018bee9b4f113c23e4ab1902e4f845d5919d16f126864d08da715624edc9cc4da79342473c4128da702ca50149ec89a11b4e05943d787c90d9e453c9eb53f3894213c26d3d1cf104a1ecc919872313424fcca0293f9279a2ff40d7834f1b4d5016a018b349caf16d49d94da7834a068c6d38f17030e4ebca028dac9b4f062c0c0818d1cae369ca02c0e9026602f4a00c0830216028c9ffc6ff0e194fe615e833f064d4f5e57d8aeb164e11449fc53d380e60ada9cbc24d067945b61bb846094170fac20149a1a7e64f6434784b909d626849eb8a0b0ca208dc558815d035e11dc3e686611042209441387490dce1ba427984f1079e45b489383eb0876247c48e891b123212ec9d2862905925004523516d91ea23cc9ff9396956312fc25e83eb08a22d0a505cb99224e2d924d0c68f0f5e1eb43d991cf23ee48bc39186e9104a1edc9e986a70d4a500c3a4868b1342268c5fe8bab16f206bc278845107d6127c11b8ab102ba4e9415c863f05920b44a028a75023204a4188864f034e0c140a58365272202b40f68683053a30348b68a0a956311440d789a313421a2c11b8ab1034a04640569405274a4fbc978817102da061c0c28353237a179432092ef280e29d41888365053a09a2a03c2ff05f606f41878295053a0d92a02c2b90c7e0b2424c8a750776193c9c88a6ca7a7473c41287af0f92453c9e994038f9a08daa00c31125660d94184820f02724fee90693faa7ff0b249d253fd8246199c9f153fb8f4612b29fcc5b50c960e24929851327ef127c2a393f58ca219f29f9d3d927e31b3c88753efa5e20cd29eec16527b94fb62db869ea7d703ec095479589e21e543db53e982ba448a9f3c6210b0212ea9f2c35306714f8e18882bb06114f8641288170d761ae42ba86170d31200e0b28802a7bf06bc5e553dd86824622401c34110054f6e1a586c8a7b312e42705357893e4d5a9e6c7b3239e48cc41293cca76f114489393b709794f4e5bc8c070b6a19449e953978d164e5a9ebcbab224e2de29eac5dd077614f29e9cbab16f2301c228864b24a60e2424f93570a254f460b293b4a79f207c88d87f8a79b1aec35c85830c460cb29e5c3430fe14f262e886baa78f191c34e53c58cb21aaa9e1c6c305354f063288680a77f15ec34d53bd848609a29ddc243052d4ee60b2832aa76f059457553b588a212f2558cab1097d4ece1c48516a76307a417f538f85924d249c753af830a060472f53ad85924bc48c25133868a44ca9d5d1290d3a0d1451d4ab19562068a9d4d1dd0b514e9e34c87510d714e96978833aa747194c9aa53a18b0a12ea3c6c78d0f2d4e7e2db8b64a73b0234015539b8c92)))) (q (q (ReplayFast.packedGroup 6 0x4fc088836b0a621c1c3ba83a2aaf7314c2818507072e32e465a863d0c5e324c0c880eb2afe32ac17f82e12b0232c433b8679198a54a4abd5581996a0b842d085050a1204f410b810b0e1a1cacab79569195955fe65a825b2ad632bc6568045041e55fca9e8357196155fe6298c9301d6140c2838397197218f431782d505f619dc33c8cc5197e0f3409f9547019e030465e8c39082a330aa88c5a1257e06140c78c9304d609a460d8229284e0214abe8113014632f405d80bd28ee0adc61c80692a2155f61fd80c9014d55ee2888a44aaf3456c17d557785ba04f408555758dd20d92ab9c7c70f5d55c62888cd0aab30d64672555786b2316a955c105237935e6aab8d67079235e266dd5592556336aab7c2e12755498eaa68d3f19a2317c6938ce51a5a5564aab813b0a2201140db80cd24c531a60a1813b18d155b61ad8c58aad7168428285092ad33e741025567aa9a14142848d3f19f6344464e8c5f1a4e0874065822b2a7a04ec07583cd05aa042c386920d008a081467255658e1a0432ab1c0d12801558604280a2a84f140c2849426aabf0c0c509555daaba317c16d8c54aabb0b7416f8cd0aab734b42768d30aab308641098ccaa82b50540ec555787a20f346af5261836e49823adc70b0eb543fe1fd90feaaab553c3765553818a033461655518de21bb437e94418e125102aa7c70902215536018803518c5552e06a954985060adaaa3c03125e955162cb859f084d54de177953c84cf013c2d085050a0e0f5c1de951504d609a401d822b01c6099ca9b807eaa435484684820f19e5548610e821319bd35fe1ec95209aef330c6bb84ed1afd550e63484ed18cd5506075928eaa7f31842338d46aa7b140c2849504aa7745043a055398a2232e23b7c76f0e2d54de0a595358c7612642068496aa673304a98cd7509da35f2a97c5030a1208b40f552f98b6a0e2497c552d88720e246af552b9ad2119c6c155299972119c65f552788a612f2a92c2b50c21548e3ed86eeaa431414283848707794ade33292a303ea4adaa8fcd831af613b4663551d87ba5452a8dc5030a0a2e845d58549174d5466281850500d2019c2b95517999a144468a551581ba112a133c15900fe08bc133551386020a4a133c22b04cd544605b91bcaa1715bc305526d8c5e0f94936533d8c5e4cf2a82c22b03d5520e1099482a71b193428882e2991735b46bf84791915390e119831e9c73140c2828e3380f601e42b94e318f6648cc1934e1b8cae43d2707c17302de00aa6eec65b271914ee021853b1bd914de29b84a898a317045f3491386de0e5229dc0471c6614ec2498e408a7731440228e11008e38cc8b98e431c3638e4489807b00fa04ac01280f30a760812489ce1b1c72011c71980451c2245cc721812f18a2011c7198027004a03cc1de853b9bba011c71980451c2214ec32a87d30ca654147188e0f08ce14444894e1b808e38cc0228e1122e6390c628814d025603cc32a87d30ce6194c6ee8e311c360c0470782df0a2221c2628c0471c663144627950b029a122ca4c550f87e210b2a85d50b1c1605246288c4f2a1b525c094550b808e38cc627950b18a2525c097849189221902a85c0451c22542c0238e33038a541c102550b8446089470b835d1c3554261128204aa0f14e433e518d828e4632a82c1eb060208b429f4335859e094419a55038a8a4c3c29e55018cda1902a7fc0d32655472631f91c8a9fb169c1288253100953ee22984c0a9f30e24a6654f7804a07aaa7ac5d30abe182aa79c5bb2789185632f84532225184e30a858d0c2553c68ca84c0a9df0aec33386f6a9db4f643d6454d84321532a75c1231d8953a60a5812ca9cf20543e385eca39313741fb91c8a9cb115c24a54e387761252a70c65f0d69537e2e08268a9bb0fc421354db8da21aaaa6cc21d018e028c15386fb0e75535e166918705fd535635a85830649534e3e48514a9a34db41c9836f0929533e3e487aea99b144c1fe94cb8f0e1f2a895c39907c244aaa64c3e10731531e1f08394a98b157434154c386fa0ff2a60d1cf102e1a7aa5fc16527f152f691c87bb09dd11f630e86170c36190c3a49239061211f4187849f0d0152ee94e835ea97317242d884390bd952de2a3829d0bdd52d60de8200a9670fd41ca54b182463b22a57c1e90b8209923e2c7c50fd952b60ab94ab81c206d2a54c2cd02260beaa53c26d04d2077c124802aa94b1924a51c3430d354e362e0938ca75b1a549d654a18c8e1a62a4fc44b01ae10c2a4ec0fd01fe526e3378640a93304aca4bc0ff01fa1902a4ac24b03fe177c1495493804a4deaa48c46701d2043aa47c5450ae55236165831ea9170b3c128833aa91314c40fc47338a6207e41d3877d0e65521e01780c90dbd521628c8394a9070314017804301d21bcaa40c2ef022d51fe0e7838e885f196c295438b88ce0dac1c54429885210baa3ec5db0d991cfe377873f054d15360228033036e15340fc872f0e4e1b7c2a881d2a89b5134393547b871651e63ae870095a70f941f1807d00f62b4aa3bc0e3089551d603e8079096d4f4e03c93d2a8e751ac086547182ae06d2a37c2b7045e08c4342546d80f606d2a35c75d0e2151a63af83608a9b00cc2a6854924c5519e06f82b728cb01e40da5463831e09aa8dcc5af237151861e386f0a8bf01f415b545da266) (q (ReplayFast.packedGroup 6 0x200480b95ab1da601741058025004e33ec67e867b203611e4a3f850b26aa08147ec820d1f7e50ec80a836b230e39e4233838f0ed21dd438983a503e25142a3fd5ab1da6082c012802719f633f40f58fbf041a3f64102852d230e39e4ade836b00ba11e41d287770e121daca3f55c99002009433895c5841640841098fd92b830814adad18f0a79200610580252b82408410c8fbf1002194c32a81ea9003082c01295c1204208647df8cfb19fa461cae28e7904160094ae0902104263f6410082191f7e200467d8cfd05aa0bc40818f252b9256d480d55c9ab563b4c02e80592b9201dc1ea83d7202a406423394910e221e9c25884ed2b9706d47aa55c9ab563b4c1059581016a570e0d08e12ab83082c01283db0ce219ecae38fd9041a3efcae0855d2af2570aae0d5ab1da6007c00c8013004a009c67d8cfd077a4bbc24b864108420404ae08e129003200433b9022ab8f14e41024801863a082c0098025204208647df88012b8b567c62855c3ab563b4c67d8cfd203e10843208e13020657060d08f24ab7f4064206901ea8ff017402c949108ce51faaded4c7202956eea1d9014ab730f6c1de55b7831e09a2628cc5103d556d633c9022ab5f066c7aa55ab841656bc803814b2b560c7aad9c01900260f7493555b18eea0e9423b812cab5f085c7df821f204233ec67e82111fb2525c28fc6550a3d56b63399496ab1f563c70955ab99f633f432a9496ab5308147ec55a79c2656960cf819d1da603ec79255a388ce56861c99014ab3f0dbc1ea8392ab3b0f7c25b559b83164072aa3c0c92a8d029604280a4ab3313a4a88559787860e82acac23300fd564e0ab80d303695646112831eab1f0a3c809558d8ad216e4306529f8da64a7aac5c67b2b1319d483d558781e604aaac2c22d22d551860239460ab0719541648faeab03004c00c807eaaff004400b807e85e30bc41748640a8831beca20557b86e20e528b7c3e522dd55e617481ea85d7045c17582f385e61902ab6c5dd0a7d55ae09d94388123024404985a8aacf12249f5555d87c6053424484b6a8770f84a1d46f380621bcaaacc031027e0f3c379555786d614c41d155558106551e1fd80a4aa4b16f4a9253eb829a4faaaa2c03701b201fa20bc40b082e16a2a96c3e3089554462f086cca9131794a005483867e1fc29cdc4e923f54946330831124a21ad2946c373072d108e8a784e0850f106c21185a884f709ec14385a8a29703ac16f810a8a3f147c1805147829a12240954d8f805207aa67bc10d251a12a207fc48f01fe04aa678c0fb233d334603b9146999b008405c4ca581c6452a64cc0350796483264bcc651a45325664a8cfb06ba344264ac35906b633da632c3591a25315e6c7853119e121ee04a91bc90d332942768ca289f31684a8841118222170c31786ab0d9e1b542d092bf21ea18f4281850709be0e5c64b84f904d6509c43481850226448c11485051f16165c2d0834f185221ec8de4c298092018c14d82b690f7167c2d0809f01aa02dc15b4869835218f4282862f03220bec33b8679063a3e2c8718869185246f40b8887a985305b443dc34f18d231846ab8c291a8e352c6738c7f079a119ca4148698b2e167c0348049009e018c225842a89f3140c2838397192e168495f863b0c7a18bc0c380ab0152063c12d912305fe315cab58869237a041427c822f0fb121a62818507072e01a4434887310f621b443195152a5913e664a813b0a06141c1cb804b237a039c085870d0e5613e466d8c6506b255649d58cd098cb319466644f98c5e18f417f84f90a06141493c867507ca32649cd8a2714be299c5308a4314a61a3416191d70cc2192c2289334a737556c1ac92639a2e13b468c4c998a06141c1cb8a1714262864508952d14293256aab8c5e98cb3474a8b821903b1315e12d85050a12316c1178677040a315a62dd55d199a34441708c5a98af326412d955d2a9a336c64a8c6d18c6315c62d8c550a2201140db822f0cf2074c15b8c690e4e1ca4137872f0dda52240668c6504ce319a64ac62f0c7a0bfc64a951500f601f41f1831f0d053256aae81a924c60b8464a8ccd01d619e49cd4c978b424afc31d863d0a061424317826904ca061c054818f2ad6325ca9e952f03d6006c341807d00f246f4a8a84b7020a122c244954499bf02fc6244c978c7a18bc16a82fb061e19dc33c95672a4231a464c956d192e33fc6508ce9019603ac022954699330efca8a8d78992f31a4aa6956d19be329464b8c9908ce0114065955499bf03ac1ad8cdf1a060114aa081b32a8d04462e1862f21ea1684088818d04d2044406f85c30c5e43d4abd863d031655e2abdc5a1031a5446135942704d13e3e629813f197d04462e1862f0d561b542d092bf21ea140c28285090a0e0e5c65c80351f1e1bf437d8111030a063c1358269183608a4a1382ef022632c465b8203195a011410895110cea33141e6957b0dda04dc639804b2a964baaabdc0bb017a0adc1418c38aa2332c401a85030a0a18bc65f86830796051493c86f107ca032465e41119f1e1bf438585030a0e0e5c2d0863d0c5e314cabd818704d609a4a1382d505f619e465f9529027e04427c7c5030a0e0e5c65c85a10c7a1414317951118a655ec0c3826b04d2306ca13957d05aa0bec65e8f8b0cee19e41338cad198a32fca948f8f1976) (ReplayFast.packedGroup 6 0x518403f81491eaa033405f947f20315186a30807b0176407c20a8e13017e572aa30d019019a0324aea8f548e2b518480f44ab85ea40843b7901b07a60e5473c80f901ce3b4c02184ab202a119c379871508f2407ca3090168e2b0f4c17944ab9da6010c17a90210ede406c1e983951cf200c407c871509563d54ad3958b2a89569e1e995a90e2a010c01880f907ba406406695a6ab53009cad155a789da514690687a3095d1c5602180f901ce009c23c901f202e0f54a309450895712ac17a90210ede406c1ca87151cf15146ad186f28e2b405c1ea83d301ce009cad182f289573b4c02182f520421dbc80d83d3072a39e407c80e7004e12aca2887150e261c24086901d031a36eca43901907ba568aac7c77d00bd14b601383dd072512ae01282f5204214b43b7901b07a60e5473c80e72b4e4ba4255831f05aa042cac78706ab4f0bd41cd95a1804a5702ac7c775074d14b629685312b51562e06684ed0a6d518620684212032030c709476f8ede3d54a3095a7202d562607d8190a8c31dbc7aa94612a8b4064a8ed5a528ff51fc80f5461872a0bd48108e79006203e43b78f55019a0f1c02380e7241a1c3408582d528c23b4c0cd8f25203e404c081810102da33ec67e834f0d8641ec3398640a8c31dbc67d8cfd0fb24a2c83d543ba0464a2e33594968edf0e5417a90211cf203e400c801302ae1dbc80c83d125163b4c021943b202e5184aa2807f1b7602ec06994871c261c0c05981a104de3c94809816d069551861ef90152bae00c407c94610dfa40740c681811b763c940429546a877407ca1bc3d902ae121c25b528b82ae4a2c80b83d922d54a2e17a90210ede40641ca8e79004e4a2c80a942f87be0e4a945c04701f63c941e8803101f257246dd8c99810a03249439546872b39e4099813f027a3b4c80d8395200d1dbe1f19588872b33ec67e95ac85eb39e400c82f5072a04ec09f8f5504da406a255c14902aa4ba21cac2f51cf2009c1ca876f003212aa1cac2f500320e5480d84ab84da562a1cac0e71cf2043438887a7004e326480a83e1072a12c425583c508ee50bc80b4395993240541f082f52ba239e407c80e7004e4a2caac90192a3a15a41ca528ba86e0bd264cce7901ce043438887a70e1a0bd4ae880f919324a2ca1bd01d036606347aa42f59cf2574c6dd82f51cf2039c00c8013021a50ec05d8057018a032405e8f552032384c1f2958900fe406c0a494371da61c443d38479095950ee17a80e71cf2574407c80270de60efca1d83cb2b4150ee73c82f52ba2039c07c86f3077e009c80d95a1077e0f041e4901720325624ade54378822405a17ace79004e0bd43b7d01b08ce4054387c3e107250bd617a8fbf1cf233ec67e870f293a3b4a387c3e701f2039c0128119026619ec33a900705be042c386870f0e9a0c64ac792e920f6571ca299589202e0f0c80c426d87ce4d52131c2630b2a09b217ace7905ea3b4c3b7802719f633f4a1d943720291dbe73c82f51da6574cae895bb1eaa05243b780f901ce006400986f3017601fc1f290192baf0324aead5c91b75574e09f813d203619ec80355d1804a5742ae2c0470de556ee01395bb1cf20bd4769813b0ede03e4073801f0032004c0128cfb19fa574cae2901907ca01fc0a6901b08ce574437980c5017e36ec70982610172102c2f2825984b216a2ae8c047008a405cae38fd8ab8b1dbc73c95d12b8a406aae8c0cd027603e407395d0aba739e409d876f01f2039c05d95c52036574623395cf8de6011c02090171c265736210901eab8b0bd4adfced319f633f4a4e543788ce527480d476f85ea3b4c1df9437202e1dbc80a83cb203605348b5c48b096d0bd617a90170ede40548b583c92b7d56260ab80e12b0145ae17a90170ede40541ed8e790266010c01880f9003256248b5807301761bc437e95a71eaa551407080d31b764064aaa8e12a2d7004c8b581572b7b3d54ad3d01f0842569aac4c2f5202e1dbc80a8e790266010c08c80f901ce004c80d84672b7a57148b5815b0de65624ae4c18d203956266dd80c9017a5622ae2c4670266010c07c80e701761bcaadec133008603e407386f3002602ec8b581551eaa033405f9589a03220062088e1285eb39e4013943705ea406cadd8479026600941b584672b12524416a81eb0a160e3c4008768ab1311e438388018eea0e8217ad43705ea0094ac481eb059a2002ac7c1190032004c01280bb00fe05640ab92e91eaa080405f958eab130464012855d040a19ec974543787821dbc80a42f59cf204cc01882f520360f9c33d9437096e055cac455ab819a02fc80c947f882a384aa1bc3e7008603e40738019002611dc0928717241a02ec25a807e900319ec8bf476f804e50ea17ac025004e56eca2887150e1204cc3b794910a160b540f540f981f2401c10f9021042e3efc67d8cfd05ea03e480382111fb2082c012880104091dbe233836b28a21dbc1c7480181f2401c10b8fbf043e4084012820b100215740f5535582ae5512400c0f9059a45fa179c4ad286e1e8207cd5ab1da6009c400901726aa0b54166947f01f239e4ae482ff28764054ade867b203503e69aa82cd19f633f407c82f2ab7b11e402e80592922119c38887a7095951fe01288012b894d56400820b004a5724a3f90210432084c7df8fd903d64d54102547fab92))) (q (ReplayFast.packedGroup 6 0xdc41cb56098b9617ba70fce1f1eee067c76f41e383c600aab03c371072558168e68760a6934d2419b5603ab3e14a21d3c3d1074d58060a981168773013c1dc802aabff152460747c18f821faaafec5e505254ce62ce85a10b4e4ce2afdc14d025557e622884c0abef0de423055f5a306467c24e50358d1611443fd4e7ba06a39ec233902aa4e353842299271103d4b362de86108e9708e416181f5060e09d439c874aa533174c30792cd2531364e1228d92abe73df4798819d1c4557c62ec82ad0b7a183413285472bdf072caf555ed8cc244148a086b50b06468aaf5c5b30c8a14528e5c63f059a472c26e42998b960a6226bd5e91c1e135c26c845f07ee00aaaf4c45d07ea13529c3c3eb270e4cc2ae9c02906ee574aaf3c1df03915796af2863f09a9579626c84d50c62117417c81df1c1d5776aee869aabc716f4af0c24704c9577e1a0823922ae577691291a2abb70d0434d880d228219848d1858326a1576612185bd0b51130e0b286bb0d72160c2c086210985484e1509212a3df16f41f891eea62f0fac98b55d78b6a16b45a15351a6a21ad29e5d4a5244a4f2aaeac5492545099e2c78266a3d314148f453a58d2a4e920bcc69502f1445e27e9116813b168c04e533b8b5e4ceaae4c5af2b910bce09f82f285d705441754c2980ce30a2914c503245111160a18444a72b1a249ca52f18d2a4bc2979c04f25e543c61f590f08dcb174437247598cc21d629aec64726b90a662d78298ab071a54ac1461f8afa187a929c64b24a5574e2ed9502aba317248a655a9827256a292fc04b24bd452e09e914aaaaf0f34aab555581865552ab7c20d2add49be2de926eab9f04ec086438b878a0e2aa48c139292150c61f09430837714040dd558b845a562aa42c3e52909510e1169442aaf308acabc5587828e561aae3c2272b8d4eae10693aa89f3163c27c548182a25202059c0bd01651fce32e87f28fd319743f442038446080a8d0c68d234152260689488a96b0884a5a453b808214ea489c3d512254dfe32d937e8eb31d648d1409d820602740bd55cd833e3862ae5c34505424b04a2d533ba6764532a1dc2cd287557269a8914cab87570c5cc85b11679570eadd95c299ef04fc67b55c5855a4ef2ae1cb9b0b6e2cf2ae0d23310321a72adfc4df1c3556f6acf853cab771b54887432ba4820caaad9c5750af650b2072c17d03060392ad7c5691bb9493e117924eab5b177c2a055ab8ff61d1c18355a988f203bc09255a7808604e437841d3842614440db81d2ab4b175c15b55a38b2610b2acdc5e5085550861f09420ab1714840f55545828a1bc2a91c5bd0c1d547606a932aa8ff0a342d454618b1a16741324ca584623292a25c09d013616a2a24c0e1089550ee165802aa4d716dc1f583fca4bf0524935430d85860c3492f8324a40f1b4c90353698d2a4da2974c2cb059a47728b5d12322fa44fe0b8816d2379406e13d901781aa025a80ad1b70be10a6615085ee85230a642ce829084ef172c13b500789fa171c3ef46ad8ca21ab270dc5bf1c353f6641386ba9f7f207c88d91c49eab46f43e9836f0c820b3c0154ed38f9a2f2c39088249c2716bca524cfd8492027a67dc239227d1c560999448872b124c09542f58726567c1b8842681f333ec67e83951da603e4a1d901a81f30e5476980f31cf20bd403e80270e2a568c07c4715878a3d5480b40f9a02a0e5476980f31cf20bd403c807501f2039c38a9017008e407c37995ab2b951c5680a83951da603cc73c80f901ce1c54ae68e1300821bca7aac3951da60bd403c807d1eaa40841e9916b20353d561ca8ed3202a03cc73c82f501f2039c113822d04663f647df900705be4ba480d8f55021e1c3439593aaa5d30e54adf5015872a3b4c0798e7919f633f409f813d203656b48034733817209bc39943a7aa46155a1cac39508ee0bd403e8079074e12dc80d4f25aada0ef2081c10328950e9e1ca8479202e407c2108e13202a3c94ad283a6a02b0e5480f8479202e1084ae14f5585ea01f4ad44395872a3d5417a880180f201d40da44ab86d6565a1d3cf55030240721cac04302320bd403a80f901ce009c09a819b1e4a040c08080f51cf200c4a8e9019019a12ac90686df0e2e1dd409295a5203e404c709932b051e10847ec92e9202e08cc1ca83a68edf06dc0fb43958a62408217ac2f501ea03cc7928ed3072a56ba28ec3d900fd12ae1df83d1204233ec67e83c9202a14743204395ab360bd607c80e70032004c73c82f520420e543b7901b07a612aca308801029251fc80c80e12b6601fc80a83d708ce571480b547f895620040a4876f203639e4a3f8467202a55140238041202e384c1ea80d32b01551673c84ab01f63c94400876f203640741ca82f520420f4c07c946100621bb437d818d2ac236eaa3fc4ab10020524a3082f520421dbc80d83d3072a39e407c80e70032004c379810d008e0104000870d202e384c37f80d300fe0f5480a95472ba92006a3082f520421dbc80d83951cf2039c7aa8801203213b4a3f928f202951fe1e980f901ce573c276803101f2007c0138cfb19fa56a403b83d5202e44542f390232b4a404c80f8e13072e1b0c05c841d0dae179414685bf0b51200673c946105ea40843b7901b07a60e5407c80e70a5a405423386f3008e01044009016a8c302ec25580190026) (q (ReplayFast.packedGroup 6 0x17b28c1c6910c8212748c1814d2a195cde1be854725f94d0e1a093430d395cd6156834cae670ab414a5731855a548ab97c33f05c54e2688d91cd27114a862de92a0ae5b175c215572b8c4a228ab94c4390b6217c2b93c5c90bd95c962de8264a753175c9d457238efa0e8aa5bcddd296e52bab90c4fb0b6a1a342e882390fb95bfe161868d08a25bfab83c68f2e0d5c7e0918bb68f57170c9e244c38f564474261571d8486176415682928eaf48cc4138757239e114c35a858109815c6e121927aae33169c14a410fa702043aa26c1b7289a0752b8bc3bb09395afe16196beae2b090c14a571384aa09742d4544f8ba615022b0c4fd289e4a8a1d9c5610ba60ecc29e4cfb8ba233eaa6fc24729bd5ac6b5896ac8cb716e40f1c65b03c55c46ad9935082f3134c0bc570f84724892b83c5e524594e5615d9394a2730064b83473785861a2c0b291390e6e4e22b86c5bd0c19489619292250d3536262708d88ae17063c13155c98b925722b84c5af0d315c1e0328116ae0b08bc8c05395a72a12f219bc3b506f505de1688177066d5016a028812a3a32f9cacf91d0ab2f563cacb526f84565184937475383ea1d4c3a48306975f11442278baea743204c40687fd23ee4e82b81d497025d4cee2e4933aae03090ca575389a7120cb2b7fd23f2d8220842be87fcadfb0eeca7196fb99e21272b7cc227040d44e616181652c651f963f2913929c15b0634586b510425b0440f542d8ba208e4a1656f78ba2471ab7ac7fd2de31eb425d510982ca44243ab9233239e2064b7856f38bc21b22b78c69b0af257e2b77d12103024402b76c59d04d15bae0b983f709b95ba62de82688fe30d0c3f856e7a32a4ed2b72c1950332023c0bd56e382ea448aaf8c2432be15b861c48f92adbf035c99556dd8b4e0fd41fb92bf00555b6e26f9454ad63166cb6b46d1ad6245d4b5646a98b761b4435441e3885e078ab6cc3dd084d5b5e22b84e509b95b560ba9100ada700ec01c82feada3137c89056cf87761774a81530ba6161ae2adec5d32b79471e8e39126ad9b1144b6555bd8ab656f45f356cb82ca4f3425e56c9aca6299ab63d1cf224d5ae6b5c8a27068a2c82b62cea521ce119c86556c3859205d49a456c18ffa47349d0461f8d12187ab5fd5b32bb55af69b287e4a9ab174435a462b8ea6535230fc61f0c561ff491994d59042535230fc5870c3d5aee89c93b48fe357043f856b986820cfc53251fd8bb247f2b5bd08920f2119c74855d98bb25762b5ac3db0935593e24b849b0c6e18ec22d8459009e593ab59c6910bc647f2b58c4e50d95517e03b945ead5f139c8cd50f382ea43cab56c4e50d8d5aae2279148ac9f593c2d456a9a4824ed2b53c2c926315a967138ee9033e3e1ab51c3dd07315a868fb96968e8b1d143af43b98772540ab4fc1af06c5512e081944b02f54c661a49318ad3b176c29e53d1a7a24ab2916c5c3022248b29e8c7b9239a4f42b04c2a12c115a6e1ef8398ad331f1c3de43298dd20ca2295c2a10a555a5e0b290088a57172c2f8442f807a00ec29541e383c610bab4ac0d3012d494e2289252a3c70a842e591e29b5736ac7ba83fb1ee55a4e0a88116ad2305d41269678ad1f17641a94491809e4bbc2488104ad1b0d4c9b7568b81925542b44c29d0c1d5a1e1378352a2930d0434382c30cce45228e5d1cb2d0b167c32048118586191c408568387a65142978c65505924bc4b3c51cb8596472ab40d43b0c8120462278810acff0fc426c567d8a8e0c3c341567b8c621a0ab3cc2c906753b7e0918edeacef1794216567586a64612a9fd53f1a9559ce1a99164ace318cc341566f86220d7ab36c1a11c7559a61a086472cd21a72408c667102159ae18882e4acd32034b23d14123ee0d048a95403809a013c2a243298542172c19496472805599eb25880caccb090c1a5566387d61002b30c43d018a17c4b2fc581080159761ae8f86acb703ac0855659806200d42395657a2824ee2b2ac7310dc1594e0b290092ca349049fc564f849e092c0155223a446145a2f4c3890c9613ec1f585b10f921e143ee879b0bd20ff2a65c3f707ea50ec01581df05f1401e80387ea865308e41944fab88ce3eaa3c9d4cb14151cd63c98734ac9b115c320564ba3ee45048a9564983360d82b23c19d06c559161c3838122a1590e2f283f10b5159061ab835d1ef558fe2f28426ac7b1f142f6432b8656402239bc753098216143fe453584ea1cdc29a54bb84720a84a5d8324ac77151c6ee55e78596579ab1cc5db0a7d58de07a8116ac6b048c76c56338d1a1eb43d987fd2466161c1965631827e51428d2c68d02ca0fac8d255e7848a579a95dc593257558be1b9962aac1b140c2e0937f2c1a58aa387c24b03fe0722293c03b006e098a217c42f0e1e149ab16c3730e1d58ae9bf870f1bb958a62d885ad16d9589e013817aa763196c9d8562586b63e1ab11c353222146968d29008ac43060c135561f83be09aab0ec18305de098ab0dcad905422702b0cc3591c433b840cf8e20ab9b3dac3add5cd1db10d1e3ad8346ac2f0d241268338a9fb53f48e4833a9fb707d47ed539786924e5ab0ac4fd0cca07d4ad556118c960e24b08900988a2402295ac7c90f0a4ad2804c3eb09813d96820900906b63d92b09c6f70f855846a678516ac1f26fc094811505f558361b885a8ac17) (ReplayFast.packedGroup 6 0x19ec282850326525fc4569915b2a3d60161a986771ab1600e1ad8d26b0030cfc59b57ff868a0d0451757fd806e02a408991bcaff7165c2c797fb0c1d45ae2cb859f0c7a163c517888722d55dce2d99772aa5754ac63757fb8cee1842638c0e10c2130de6388c37033e324abfcc1570d015fde31786830c061a02bfac03b0b42163c13481e501ba01fa92cc03b04524962bf9c5050a0e122c1de4ccb999614446744845a4762112aadc58f0b420992a9cc503130e26142cb859f0c7a163c1a0916b16554b069609156995754e46554cb5aab632d2affd5ff1811442e28485072215316662c846719fd5fc6281850500ee01d42b9510b9c1e442abf7c5eb1a155fb631797eb8dae19fabf4cc95196a32c41ab8caeafcf165c2cf863d0b1e45aabf2c1110dad5f8e66c85111ac55b4e34083e724f121ee07d887aa75b1954b6993aca4ab0f8c92a57e19f6e439c27690e0ab471634ad157df8b821574a1f57dda80a1a6abedc3410d3d5f662b7857100fd38f671e8f0d033e3edabebc4572f895ede1f897b6ae775f4cb9d57d5a3ae232abe9d1cd0dc6228c30d9128afa301a403284b6af9f176ca0157cd8bba500abe5c5d70b26102430557c987b20f8c21357c78abe14f2ac2c03b2b094ace33092b2af8b012c027849c84f709ec04b423b8d72447411d524386b641ca8d5c0f324851476027851ca35346ac8d457c382ea4442b7ec4572df95f0683a8e8d08ce4212bdfc64f27b15ef60d79132ae475c8c02f57bb861248cc1ac8326a55f173c957474f8ba21d3abdcc19d1c515ede2f084308eaf114c3ab9389065a207c2c186b4a383475c8e087f2af135e2441157b587ae0ef2912c2bd0c924892186c12306195a0632a86930b3e0fdcb4056858d265a1426e51cb8caa1a4c22b84e523965b5abd9c44f0cbe187a3a9c6650ea54d7e228935eac630324b18516f81aa0ada202c0dd22dd0ffe202857907fd5ec62db9662af5f02ac13157ada33a4a4472b542b8c8a576a3a7c74f2f5a1874a1557ad8d6a185c3a757ab8b5e1a6abd4c5b50c8a1a6a957d2d103ea4abc13a57a78caa52d4100822505f15e9608a81b4af473b8c0cf8e22a37f47dc88291beaf43023c0155365a6ca12fab26c6932c995e7e32a803b00720bf2bcec4390b6214aabcdc1230f293e7638586dd00a2042a103cf9d040d5e560e5979483a300140e85261808a49829eec16527b93c263618f08a53b4a7496257999f0e5e5e7db86c31f655e5614e9460af27173c29955c58b7a5712a0cc5b328324cc2bc6d78d0f355e461a08afeaf1f13cc90d9330a6bb0d049a8534b871246749a5935caf1b4a448ce578b8bae109a9b0d1f726c15e263e4879aaf0f0ed4213578582ca0692bc1c34111955e0688691cf27c1188e35d86b90b06188a9eec4bd0c524f72963c451071211ca7e4d2c71f9146662d6838907d6449c21c9198adff1984b7f577f8cbe11eabbec5c90d755deea509779a4364fca3cec44f09421e72bbac6e723e9440e90d91028f3b1a3416181230cce1e72bb1d76322515dce3cd92910d355d9e2a49738aa070edca81575d89ce5b42a0bc341282d5b9e1a084c2ada30fc426e5689902e200a9b9c5af29412cc6804919523392cbeb7394a0965b0ed424e4b2588665a2258ec1af27e52c4e229816509812c1e1c490c295d3194c5744af98cce15da574c5d5246d232e4658b1c950b06bc9b948cb835e2ba44658b3115f21f345424af995f22c942508b072ece2cbc40f91cd224e5b445894b2589e21eec3db878f220a232c5988af90d721aec31086170b9211b4bae8b2c91975d9c59786cf11965abc58948cb95d25d9c59786512ee62c1c57c8b1d09425dd42f088c91196449c92991f7164a1edc91b84ef08722cb2bbbd127299e395abbad7670d9e2cbabb9d767165e5dc636792d2aedf0d2cacc576d8bc2109abb3cae915f2467440691f72ece449c589576b884e5da61ec83bcaecf2be48ce88170dce0fc458e81af27e62c1c89084e322025bbc0c384f31b6610cc21c83fb165a3e542eb959f084d5d961f884e709a9104e2db86210c2e104c451558da3664f8435c91cf0c42228a970c7b90f6e473488288a30c421ae291bc5b90ad2563497085250c1648dc33f52698b7a49a2bb1d1b70a555d8604a817aab2b0f94aca4e419c82067c788575f8b9249c2baec37d0712485c592575b8d9e466abacc65f23615d5e15d864f0ff55d5633091c6aea70a841b15751875e10a2ae5c5470fda4bf43c094c2ab4b0c44ae55261841a498280bc0d52b4a405aba7d0371cfa119c8164e6d9f323ec42338e6cae9b0b4419e410f827e03ac08747938f360e243c947cf8f9e4a8a879d73d09be43caba5c117032138160618e04a6ef09349bb565facbe17b2ba4c5472e8f57ac9489330ae8b1f1c3aa53bf86824efaa57c243055a52baba1c3eb0fb94efe88d86e3277e468a937c2b324dd5136106944ca3fb1a548fe53b38c964ecab21c6932c85395e3258e56a45b1a3c916479b8c961e6ab14c5af2c5155e60e09578ae7b137c0ba833b0c665cf43ff480f8d2a203a7aac04f1ea91cce1098732a74304ec379475385861d4c96846f5a7221bd22bbc45127421a6c2bb85790ffa1eb488646cb8d8e45d4365566181965982ba0c451089e2ee2b9fc5bf085d5cf62c990f4ae771ee427757398b8e))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc97a557f8bd619dc6b35571aa721bb2aa6c0c90dd954e610991891acd36466c881b52a6331140cf8cb89b2306d465c80cb0dda10546af84211b2154a6a948c4501aa0a0c9958ca10336456c65c5529833e546ea118cb8a5eb011410986eca31319dc6b441f783ee48ec187862f22d7055c34141f781be07dc13782311ad2181415b400b8016028a6aec3c71aba10346b24d91878635726c0c5030a0a0efc6888c551acd34461df8ad3078e5fcc6ae42fb8c7a18bc17d94268e4f03a497a41f78422344466981b71ab21c9c65c872f164a07dc64083111b0203cc07d8c631942452c386872b27553606181937b19011c9e3938d1119a64eac16d8d269ab30d646934d4385065002688cd1119fe344e1ab8d269a230c3c31e862f284e349c17d8359197232560a7923a98ab08c43028572987f0d7467f4c35a5e63572592c211060607da456c0bf019630fa306cc550336067461a401b8c1a350c306801b115622b42c7862f0d56344456e460d8c1a006c6ac85470a0a2b5c2818ad10c8a5d1c0e5955b053a181456d8a8b8b8e46e2306c50500362b5c2818ad11a26152456d86d51596006c45588ad2fce006c56e850315a216cc322869910321ba440b86e70c1a18bc2828ad70d06127c2a48adb15160d046918b25069a0ab464a4b258b2e163c27b8b2506c5344e00d8d131ab3044456e4d13803622ac4568d3f1a230d04bf38a8a991b140c282862f2da619fa641c5050a12088c1024c7d82ae48ea62acc73034230e24c9c0390a12141c04a80f50055221e0b291888d6f089c102401b8036348c3068d11110e0d3c4c986b72fcd264e30689931a22221c44297e6932718f468885050c5e3152443c04b009a31f200dc60d0a06264c641801900ca006c443811718b5320e4c981111906269453b833f2fce2cda641c3451b0131de63b8c8d0a62320a63fd7490c1d264e282862f0c1a18f417c8f8b1326165c2d0850318fe01a40248853052a044415692792fd931fe306863d0c5e0becbcf89930b42163c6c8833b18fe1a5c1a097fd13aa571413494a925d60a0c36b8d5898ff264c6c881110c1a18f4bcf862f295246f428282f91f160bec4c985a10b1e283405492eb04d20a0c8d58d1319ce0c0c63f4d918a0a18bc306863d05f23e2c17d979f0b2e16842c780f5237a02548b58d910642061487a834f053628326c8c60d0c7a5e7c31782fb01ea46f428282f91f1636428b5c60d0c7a5e7c31782fb01ea46f428282f91f160d046c8c0950b2e168489f89d519cb0d3c14d4c5585f20bec7c591ab18f9264e282850904de08244c9834d19ce07d46c88d230682044460749938c7a448c282850904de082462a826f0a0a546c0fa8993227d31f663e830319c9364646581f513a9342633285cf0e9533d603d807d063d316662c8cba8c1b140c3068c5f8a0e0e5a62cccad0a62331262ac35319cd2b4e1e683d31ac125de28285092a11202623c94508c1b25dc317860d0cfa2b4ca9b8ad31012183468485a10b1e3154304826498ab140c698818f03125f8c660953117e92b4e40486d50c1a342431e85030c5e2b4c17f8c5918be33d462a8cd318c60b8453b8d81910a0d048b54c558a22315267acc09068a29aa62accd708ce315262cc503175a2e8452583452ae2349a569c60d10121b5468489770a0a3e2ca9e82d518b2182412d82ad1af22b4c5d38aa913d62d1c0fa8d9119d92b4e6178cf515a6318a67ad54d15a633a46b08d5f008a084c09f968a95a733d431e83892d1a2b4a617cc2b185e119c60b4c598b2e163c4bb88090c1e08ac2d0826901ba54f418e803b1b0216842cb858f12ee2024307826901ba183462c4d819256111c03f4c5998be31641ad915b108933d62818c09174254e462f4ad396f62d1c577834118bd183633c81591a1220244bb85970b1e141428485070c5e182c30686ab15a608bc07182052b0255fc030802b0a3a265c67a85311ae134264bb8d950cf23424b99807b063e01c4034952912ee36046b38d3f2ee60bbcbc85773863e168431e858f22c65ff41354d0992ee01d41178d091a7e0d6c8ad8cc4ae6725dc6b38d81101254a42828509040a25dc67997330b42163c69f92bf2ee60544bc8cc6d08ce2eb4bf39790aee75dcc18f57338b2e168428280492e66546abb9c58f0b424afc2cb807f056a548cbfa8264aa5325dc6ca86d51011546e456899703ea214a404c11112ee202436b8d9490132024088803b0a0a546c36b95291a860d04a9c8549132e5f9c46555298a061414aff551b8a060444a94951b180e0e245bc55298dae35a2404d7e510112116a948c52901320244bb85031b2a35a466e851125c62fd40ac8844901325dc2cb85a10a06163c2828d951ad233746858511130a301c60185eb05424b8c6bd8a0302b22b4c404917719ea0a5429884111ae134c62d0858f04d5317e6988d2708ce317a681c64b2ee5316662c8d029b2333a41fd8c1e92ef19dc2828509046608142d0858f300a36444bb89792fe2601cbec831d2a5e0ab413258078b2e16842c782b1052a035c30857f19b2214145fc8bfd0b8e140cbf88bf50cee151c0888bff300e456c663980986b6350ac03c64523713646c0285a10b2e14142848233040a601cc048607052a19dc20a8d90b017052cac089beb013601c33b867b2a3e508cbfd58078cee) (ReplayFast.packedGroup 6 0x312e1f49706987b194c61e4c498c964be2621c6d50d5d30f62e0842e9877195cb9f4c33857a0d0cb884c2f8486170c95f4c2d8d6a1d449e34c2184fe088c8b74c1fa86a452a60ed18f2776080260cc4e929c5305e0d793588ac319942b04bc58b6a53e20e9c05703a62f14639818d19112f160e98057178a06240c78cc0978b074c02b8bc502fe061c6604bc583a6015c31d863d020a080c456863b0c7a04140e9818d178a06846534bc5831a080c62548ad8c1a324a101c0370a12141c67f41d38b42163c13488ad040654d461f81d3017a015c05d81f706fa140c2828d53182e320c8ad8c73187232fc6628c59197611e465b8bc5050632ac99595370321305e4568d530406357a456c20303a6031c05e80c900ae02ec0fb863d0c5e32f46428c491a0235cc2228ced22b6345c18181b5029e319c17d82fd08ce335416f8a12840722b40e980c900ae32f40ab8202915b02eca3888ac982b07dc1be85111996545c1818c74915b074c05e80571872105402b8cc283a7074c02b8c1b115a30546198c2d019e30842228c1f1876305c60c81f706fa18f4317815502ae0bec6118c2f183a0bf416f955e9877015c1018c1a986730cc4568415182922b602b8c1b0176030c0608c2d184206d46a9862f02aa45aa101c0bb0369074e02b8c1b031630c202bc057018a02fc60a9553082a30ca02bc0cd00ae22b462f80bb1a86352202bc509115a02fc2828d0700ae080c6214057817e341c6278c4703ee22b46a98c4d04b630ec288805700aa30f4298855703a61f5a6c0c05700aa1f6c2ab41d38e52074a627c8ad017e341c1eb95150c12313a3abc66105861d5a683c08d082a341a6acc2830171341e45680bb1a0d354e1f28d589a0f02e41418d5287430dac1d048ad819622b40668d01082a341a6b4d3ff014935961e1920c99b7548412d8cda9a230354688497792ee33aa6b1c0eb0de5346628185051a31358611992109a335fdc2b94ce9809633a2675c047008a33aa66fc1411a31317e0668cde83ef317c0fb4c558a06141462a4d5f8c5e1a0a6acc5030a0a35626aec3c52a89356630392789a8f113c2394d278bce15ca62fc50318bd34562d9864523b132e66ca97ef1af53206322941898c7012c07d887a93272d7c0b28aec83ef07dc63191ab1902358c0fb8c630316264c65c4cff80924e72650c3e3096d31163049476932707dc631819b033e32844c98c4499d303cc8de4cd381e6451a4c9c049132530fe28285072f6930ae37d956090f7142428380372f411116111827f21f907de2228d1503ee32e461f887b194203ac2228d15027a30ac085870d0e56041c17d8cd30a0a14246a38203275633a20fbc4451a2a33fc0fb8c8319d1344e0a481b499ff33fc2228d131a2930ae2228d1505ba349a43dc445020e18f4317887b18560bf427c4c2b90f6111408385a10b1e0bec134487b90f605fc65c487b888a356468a47058b6a5332222c705088a32e4c018cfe888b35742224705888a1c14384887b185600dc047825b19a6349c170817f197204ec08580e701d246f40258c8090f7357c43d8705284632e409d94409abf0314a8d4d1185064caa43dc2d52a7a334c1708d26888b21ec65c87050df632842228c2b186a508c67f4c35818e5582222cca11a22111469380eb0e0a1c2408582d505c254f4669444582aa111406e80370e0a1ca409f81331ac232041f1917724be33a41158c349a2332e443dcca11b22111420a8d64888b21ec67f897719d200c4022820f1a2232e46af8d81088a358433c8d689b2306746224d81aafe35a2688c7050e5225dc6748d110df63604615818d1ac53606ab08ca11abb06046b1487b8e0a1ca44bb8ce91a221bec43d8c451aba30ac6b3c0830145357612d8d5c90f725dc67487050e52344461a80490e0a1bec01d953d04b60b5461594412ac204cc650887b19013576382872912ee30d46744d119abe033c0648cff1856096c61acd272ade334a382c9771a2230ac01b8ce90e0a320409995390062011461a86ed020e18ec31e8d472a5233fc06580c119723114024808d02fe4aaa61acd81186a19ec6ae8d66986b0efc31e86350a0a18bc61a8d609a2333a43828c81026654e402280310c7a18d4282862f1b22344403d815902aa358465c80c50dda360461ac3c52a6a30d26c8c0bb0dda360406b80e12a613606ac08d5e9a2333a43828c81026654e402280311a2233fc6c88d649a231c1464095291a8d1cee1178283063e0d2c99593228e0b1c140a58d471b021cec67f8d1122c630ac8c48c45050602e400f8128a2c71cec67f822f0296041c31e825b22c546263828d810e7633fc8c483bf029633a40228031017a04b42598d61027e55c28c4cd11045e602a688c0d501b631140598c2a8e77165c2d0829d23120a5405a814b25ea33a41078d81008a1cec0189687197204ec68886ecad0f052c0da52f58176032c0da8cb8a313462405d80c7018230aca008c449a23140c28283bf1a22359c99485e7054d46266748d47029600c42cb91891ace344497a813f1ac219e4096835309121b1a6c0c14b19d20114018826f1b0233fc1078271188a04a400f80b90176034c06b8cb91abe04ec3769581879e35e433d8d609b0309bc6a396871b021b0c6b44d81845e33a401885970d8e481c33b8d810cf20adc6b38d610176)) (q (ReplayFast.packedGroup 6 0x484c8da91d68e970af4a1640618e9e56ec29385bd053a018495f86050c121d2c12388d28e9756ec41785d10e9e004401c8015007601bc41a887f05ee0804453830f1f7a19843a5898e906b20bc11c85d10e9e0af419f9483285a1d5432e87392532263a417c74f002221344178855106120be3a78011109a20bc42f88490b7620e400892bf048e0cfc41a48398022217c424874f109a30ec421803d107a1b5483c838910711d3e3a7885f8bce20c242cc341113120c600888a08e9f217c01c803b10b219548988859007a4dfc2de88bf0b6e20c400888650e9e20d446285d10c8a4d4433088888e9f22fc2db803d26fe004495f888d046a1d3c4214865868222da42cc8bf0b6e20c44648865282e16f443792bf048e0d1442c486f9062219446488bf0b6e1a6c406886f117521963248864919320c4008883c917f20c446f48b18ba65f1a44dc5bd00c1226611c874e90bf246c418c8b110be191c00888310ba201bc00a8201007a485c7de8899113616cc32e8d1526ba0d1496c8888917744148eb85d129aa197c45d82390682189a45dc8c9245622ea458c011109217449a7919d11e5217e008885f114301ac0378891856e149a42fc85f0c8e0044232883510df091c2de92be90bf191c8f0881f0dc64674437885f0caa00e401d8465226222c2437d1e110421d242e8806f002200541008661112216cc437889383ea4aca448c647068a4d42437c03d242e3ef44be442f857622fa01bd141220a188a016c8230f8e5c9a008c891002200e4016803b007a00dc16a91ed26fe49dc617842f114e266c4c088d30cc257442e485ad0586208c41088270f921f1c3a486e90a4e0bdc47b829d061e4ecc3cd85f106ca0c1c1848551087a04d4930442f806e49dc8f6865511220044323842f10de233caed88a090df00dc0089277007a4dfc448886f101a4414ae8888911320d04446c0390076149c17b829d061e4b02437c6472f5646741a088b090ab1b54a7944658cc20d04b5f403790aa21bc036806f063e241444988231042207c3e487c70e92223448880110cc216b42e488910c9613ec344826f006e00ec01e831125665d5c4b5846502123f0c2898dc30a9a0b84063925092d716b401c803b007a39bc740851112a20a74293489380225744446cc2f114d2156448886f0c9600442d99331101a44148f6896b2ba221541a2888d23b2226a446c88d2662204c3c788910c9613ec008868907125eb4bc6854727aa224c32f844f1a8e0b643fe496b802222844acc661274d25462e485ee922330bc43f48958b76310a437c895187a21ba44acc3d112a24446178980922300442e4934f28b52246448803b007a319c48849438abe19f2490c6452251224644889431242254445b4921985e49dc4908865068a455a4a8c01123da246c2d6942b185e24824a1c011101a44143e688909277119c864493987d649c2485c043260124168f68c2f1335240e31091b091cb10e4a7348bf89f649f244ad1ed12fd21ae91e92e4885f16ac2d985af085e25fa3cec5af0d3d1e662db93168a53068476240139e2e37f475d4011930a1e6429489050f3a474c45b8165002600440bd806d00d606d4627890a8f3b1e6429489050da61b3c48d890b124216bc0d7879d116e20a69ee91952fb51e76b53886528ba2242294c7990f3a1b3c49086d3123601b4035890b035e06d4009803b007a139c448812928ba219432a94eb1206507c33a952d11be14a421c89111e8a3e9c2888f908f3b01b403587990bc6242c0d781b500265ab444881292962240a3ccc5e300da01ac01c803d00e221ac0da87990f3a474cb5688bf096e31323cec06d00d606d436986cf105222fc3ce88d290530d24be1479d80da004c3ce91fb0252233c0d79373102e1b9c9f988bb283e127c458843909ed1e7601c8037258605d40c8479990d609bc3cc86d30d9e2254273879d0da601b403581b5006e00f4038882906824f1c40b86e7035e4fcc2258dab11c920a6036801302521b4c035941f093e19d4a96802d007a0d040d793c71f2e205c40c86e70dd213dc1b083630436033c49c882911420c5439f49398bd63dea3cec06d002604a436786d300d606d401d803d133606bc3ce84e5283e19d4335952d11ee14a421c898107123e423cec06d00e212dc3ce489592d625c42d7864706821a6c4069141068201b403581b5007200dc44a8c8323891e66190806d00d61e62498c6472d551e76453879d12751e660da92c30f3121ae435879923a601b403581b5258524b671884bc90d71b4c367892d128625ac4b8868b0c8e5c2440691f72c8e22fcb53939b10d624c41a293b502ba4e5c15c8af9112924b6036806b036a1b3c3698039007a24b44a8899b035e489c98f8c87127124b6367806d00d606d401c803d190a25649b981af102e1b9c9f984f1125a321e2748e6908ce3e52642cc85035e321c3dc91cd224e23da643c4f3087223da642c06d00d606d401c80370b5e2cbc641c15d032131d6250929a98bf3e4c7d58e66930b30bc4c28885134a01b4035803b007a01bc0388c5f24ae319e329937c98bf22ac1a2803700760c44960829d04c526164c28c2f23da1b5a4c2c9850f5626924c2c927187a261493b88d9068200f483c838911f91e760918039007a12846438e4f1de611ac3ce4c4f835e3c8a626c1af1cd9) (q (ReplayFast.packedGroup 6 0x18e6008863905a20b3c12393a8988713ec32682bb0ff530f631d86370c625c0a61dc01107c648d2617c07d03ce0e62614c0311f392be62db97628aef1a1c2bb49a58b625982139c04704e5266e345935e915722aca5a498f808e35724c2c2c927591cee06a873a93030d0c912497f8c7e57d24bec03324c120b62d2882c905716b441549718d2a4dda4b6c3e51a3125ae2d9942a92c7138cb7e495f8c964b1a3c9c5b50f2524de2da9610924f19548af439d82660e7248dc0eb2aed0e861e083a092230b2417c407187e601c2482c0d51ab11dbe106876e91fb1394a0f433788b20cda47bc4e72f6d23ce32a9382919319549b448c58caa52a2461c4e52fad22e632a9442911b1954b074733878e1cca431c647221120b62ca93389057171c90947ff8caa45723f8c2bd2e5d1c6632487f08dcb164cb6e46bd8b7256f22f4c68b0bd1161eb2e9026813b167c04e4543809a30a2255c65529ad11ee33086e488d700441f3823124e50e76074810a84e703346b240a587f602920f7c6e322360af4a52857b064904862c485870d1611449af96f0823b0124027842911b204840f784eb07e210acacd85d70bba04744258a6d0d7a207c371827311be267a139c2730c8e247a139d12911e9047609081ef009e012421484eb07e210ac2ee85c50b3a566c032806300ce01a408e8273108225a435e88230f921f1c1ce89750b5e11ac4b185490a2a5e544a8446b8b5e11ac46193cb296e21b21cec6bd10461f241ce8e1b12c90e762a488ed0f36243a139c049009e2364090842903de13ac1f8842b0b3a171408e839d23ae207c371847b104a1b9c32e84fd04e623a447c88e12e7a196422788b5266e218a23dd37322522382235c1750ffd0e76090804f009210a40f784eb07e210ac2ee89372eb2208c3e3959b108e5e74478411d824207bc0278049085213ac1f8842b0bba23643218617023a46c440f86e3073a43d44c8439da6e6245a08ec04f0092236408e839d12ea191c487439d8c8643d208ec617024207bc8d888250dce047413988e8823b013c0248429024207bc27583f12b36185c8d888250dce207c371811d26e62384139c43911910476321811d21ee213a08ec64321ee23e44158439023907be09081ef0092013c46c9121120e23ac46f895d0c8e4794be6894c83df44840908049009e236400c801703de05ec139839d003a01a41c988df08d50e761f59379073a22e2235c3eb11aa248c0b292211e7246fc8e7880d104a150a0f7c1ef0242012402788d900ca018c358847b036a11aa23dc8e1095611ec47c46b18ca21ac2255c04d0cba4754478446b803a01a41c988c508ee0124027804b105a06bc7d18f1d1f363b0c0ae81830956399c3bb877d01d204cc38487190e2a042c092845108d64e52416c8c5035e3e8c1fd8db08a870e248ce8983242e150c8d8899e873f06746f4439d82ca4f349104273916a07ce0b296cb279a4e2c44641efa24204844a388ed03de25b42eb940312d219742e681f283df44844a385c903de1794a0189690cba07ce8e3890e83df44844a3804d108207bc8ea896883df1974b7b890e8243240447985dd132e175c4d185e510a620b44bc843904e6448449f811d809e013401f804900963bfc7fe90d11c6a047409081f303de0e741cf80b1249509ce47985d7134616c44bc84390bba265c2f288530b8a0124027804d12c21a2c1f58ffd21a238d42988273200e17b2479c049009e236421583f11202258446f89a926f224aa46fc65121e923662c685930855234e1c490bc919f18c424c48c98092012c77f8e35033e13ca462c04900963e4c716819f1de922fe6d88fa307f63e4a2a1c04f009a19744c8855d0a8522ee0328063036922de89394cf0f351d469b987512eb122ae7c5855f2541229e212841d0b510bf632a82fc9143122455e489f8cda525a44dc0d322b522460a5950c911b188431493cf0d71158e2b192c891130044aca48858cc2172481a881f0d6921fe1b583c1071d21be01780c90ddd219611582ef29ee520242fc3c9006a03340a086ec90a3011c25384a12b2d21360d791252ef921263368102907b0f8c62240a5818a029241cc3c907a242da418c6cd051e450a3fbc5bd04d2098c2ce81cb18fd0be632a82f88a4f004431f97c5066e00aa23ac14b0fb21954a86446f80664eda17fc655059a0bfa038c24f016e027a037c4750c3611ba036c24d052501ae008807f249e08c433f40618022038c652924f0cfd00f62dc8569287d00ee323889f2bf100e62c6859d04d500562269148802320c441e8061107201b4035803d00de01c49bf9257002a00e403088d900222144aef88aa807349dc41c40158a4e01844d28839007a4dfc00a883d133500562938011109a0a842f3801100d601bc15b8527130216b400a85470a4e004442689712c121fdc3748039061e1e3201cc839007200ec17b40158a4e229c0378011002a08044268061134a58e44c7854903ea3f7241cc83100c220e441e888490870af4a41953b2e5d20e62938061108620e44d2484380c220f449388fd068a0184037806d00d601c401e921724ae16cc00888510036192434d880d2282520c46c937923de257a41ec52710731b4c44d483587d64882417c239255d149e008806b00de149cadd82b680c30044035806f00c222423a7c5ad0ba2) (ReplayFast.packedGroup 6 0x4bd6249812ea5e317045f3c65317cd4bbe0c38268a5d7055cace52e9831209a264cc3c9193142f61e4836b21794b6e08884e0a5b33dac7ae83571ef10bb632a82ed0c81148e29183989fcb418436190649fbb45a423a4fd79fba3f5c10e820f1fc93f5e7ee8fd70426403a7eec211043e086c7ee4fe79fce083c8084f498426087c7a452cb8b52134ca2552c9891e30f278fc14d0a39381e11182009bdf0b444bf4deb88a240c26f1cea71e2e067c6f74013802606740cd8de28a530034294819b1bd5003678f85291c0d002694784670012003485e52c7a2b65fe40da52c3ac5a1902960d0e11ba60fec86550c79c2e3ca40d08ed69b9f373c1fd90c6a57f085c10d8fc0a55f17842749786a5571e6c3b9862aa54f15f4b60529b87ba112a6e1c6531b85310e3e686611886207a94cc5b10f8e1e141fe97370bd92ba63698ae88eaf05943ab430b8246199c185529182aa038444452878a064c0a736d39323c1075e345843907d617c43f691cd2e561f8202ac0491cd9002e1ce870d0dfe1cac0ec81d700aa002a93ec59f0b2e10aa14bc01f0171026e04a809b052d49de0189550a4e701340e2924f04020aac2b2807e8e030f041b5955507461df43804281837a0a041f085212af65c4a930c47924bf03a4179525782ae12da92ad22102ca5942928d69909e514a60ce8528a27b128489e9758a49f07141024df582323c740cd819f1be9492e9798eaf07792abe330865d0cbe2aba91bc0d500fd48d60b296a927714896026822700fd351e48996d907311cd622787351a8d47b68f692da910b0b0c442512f8c9644bc8045213a27a5df2908c64b0c9e29aa8f6c49b23da19f41dd9328a0ef192c28a4e8fa0ee3a3c2339086a41f114439251edad6a19f28f4c661060d3abe013802905a537de757819f1bed477614692a6a3b30facb9051cb8af2186c25d51c98bae543a8e1c895239e228a8dec311258946ee22b9166a3132684776517b857a0cfc1924dfd87ea37f28bbc4f324361a7a7dfcfbf2ba145be039831e8ff70aec345845302461fec3a393e2a2d72b6c54e84391595458e48089a3087225e28afc5b1087217d28aec201044a089c33f513f87124bdc72b51318cc20d0416195ed2b662034bed51258c9e0af4bd9511d80f64e126d2cf0307f63692885c449056202d4884c8d90c21441e5778b2b0c8a206a87ec5b108725ce2614c5b729824b92003cbdb11462d9a002c6b5223a4fe2001c22f0456098a000c007000a000c0008c29287943ee0749576a1ef02f4ab050f3a20e1f32868c33b291618f41688db083df0d0c0f7496392c644022bec5810afa5bd285ed54707f651ea85bc5030ca61902818d353112940aeb638894a00f225435c86bb239e4f9a7fec8b726ae494a7f5c5c1287d3f0e018813b01961b7a7d5c1532b393e760c391209f37198444a91cf0d12114425d85810b0a1ad4bab881e912b209435c88252efa4f849cc8f9d112a20947cd4f9d912a20948eb87cd15a93e6e35c87cd0cbe3e7244acf9b11293e9e328855f259653d4a0192930cfa0f8c0ac80609f3b48ac5594f9b904a5df43e684b909c256ec11b42d789f60b8416b96130a2d3e4e489928d2d3612527c8c3eb29e244a2194c34106513d561f2844a8edf0114b2a876e9e734c8c12382c9276217040f49620865316bc34f8815101a206439c914106513bfe2dc85690c1d3bd63459742931b3fac84648ef805e00d4477498984560c7a405c3410d6a207c88d861d8dc61a7430e880a92cf448c8be82d1190d252eb8c959a922b461cb0048ef88720ffa43ac8ef129621d43b2898c91df21d44c6802f006a23bc4b3891507fe10e44c44915922a23bc779c77f23ee449a4c4d5bb131125ee2289658926b16cc8ab92911e7121d601780351dfe23bc2db88751de6252a43ac91507e223bc2db8eff1dea26242eb802f006600d401886470d36205440987c90f0a1e3c3a1851707fe11cc6a3897b086618a449a82e709c621d4213959f26fd3bfe77f894b122a23bc32384512cb21e443c2802f006a16dc5054f39806600d432285169dff3bd44c4803503ee47bcbc14ef591de24548ce88150f0a23bc017803507fe10e44b34ef387d61a7c8dd84029d870d141a08a1e9d0308ac23a4c35a50e30d2737d56f05c21cac674c70d073900460088ce89cdb004492a4e35802244fa718c0112fcd38b6008910a9c370044bec4e0f8022472a6fec0112d011476008851c9bd300449074ae980222ba26e1c011246d36fe00890f29b6300449d443b980220ee26d5c01129f905e60088178892300442484d958022593a6c8c01125e1359600894ca89af004426b4d5d802257926acc01124bd352600892e89a870044a1d4d198022493a68bc0111ea934560088e0e994b00446524d078022529a680c011239133fe00891e899db00449d24ccb80224bba407c011101d331600892ea998700448e14cab802249ca3f3c0110fcd324e00890fa990f00448ee4c85802246f2402c0111009320e008917698ff00448bd402b802200aa03fc01100fd319e00885bd294d31360be8c4c989f36fc81883fb2055313662680d9189e57141a94c4f988a313407086d32a49313632a8c4d189e1b4c8ad867e989f0d4c0bf95c4989b004432a8c4d2fb20c740ab88f3069e1b4c3404c4d80ca06d2622c5d52d1d)))) (q (q (ReplayFast.packedGroup 6 0x5949a24df1a1c240ec2f590ee9bcb37fc6f8819d033637926f1ce0b1bc637e40cf8eb09bdb0a8413b4de3833a066c6f64db981aa01aa6d0ce771e510e7e7568df5073e3c722b3c56700fd348e79e819b1e153216a87809d085924561f884e08eb7411480e835d1eed1c9e98b8e3e8b0f132427043bd80863bea12bcd4322fd024e1a08a208003000434885e70cea19e466894752a5a5f441de818904ae161c36081530a3a19ac21384290b26167c04983ef2a9224548c38d930055161e367818f0306179c36692470bc6469c793425780021b3c1de818f19a20624a3a81530a3a5f442f3952d0cf219d434886c30d7e139c793825b04ae097c2c39369114d161e33586791afe10ac48a8d4905f10ef6be885e719a254b4a3a866b0cf219d400086910b0e5444360872725e24cdc642818724fa1a44bf48103077a4cac14791fb2c721d6a1dec42d077a164ca2b8c872c72364c1804c858002179c668952d0b0e544499b86cf0d82348c33a9475190a1a44335867906960a3c0ca84e107e2150cbe48fb52ed9348ea8784e1032932168fd948b2ac6414c9274c59943e10e451345878bce3344a9686cf0cd619e433a80010d861a44be894750bce31640c3817f09ce161c12f91a7190a4da47284c859c6a05b419a8c872d65316666884e709c251c40ca475ba6a65b94bb494dc8e4f5a6c9ab92288a8745fc17b863d04b100062f3854319a251d464286cd0002054c33c875b2a922af40da8c59030a1c9a62cc00102a633442a185e728ea1d6c0da8abd190a1b34aa486791a451d6e2a18cd10002054c25b83e30cea19ac33c92f918b206d43ad81851cfe398c80785eb20711d6e73183d91ea63d72000ccd10bce54b400047278eb63eca17acf5b1eee0d5c7b440018a86179c6689475190a1b34367866b0cf219d434893370322066427084cd27d617d417a92f11b42543caa4932b04c636a41478c511fae0b5473187271bc6403c1e885eb000236e2393cf971cb23ad4021872685eb150c2f38cd128ea32141ef82f49a471d6c006427d84fa0ada65bd07f1f460d6482c4c858bc60adc6dd45438bce1b0c35f8cd128ea19d433c86cf26ba141431e85a125f213e42a182b722fe054c61d88c5036a3214824817300e131966918c65196d4da664b8cc0a6bb33442f3952d26ba054c33a947519a21474b4e866b0d22245436191870d9e19e435f81b509ce41268b285e709c2065cbb08f27056e090c14d8f8b20920be29aec6cf19a24d74270935fa6ba1324a388190a6bb51c40cc51438506450a9abc3df2c0d3ab66fa8eaca6a757a48314f3b80520802793c4e10b0f161c73f43d99e760f642f58ed503363c9a99bccd128e149f615b827d0506493eb1c83bc9d530094afb4e7389ce13822c3c5871ce6416273fcea91f45378e6f1835d06b639fa805c2311bb135fe6bf927c9cc7402c7314e5b9cb63e0a824c223249d408612b825f0b51403e810904906b6403a97cc58f0b4209a290ec593243936ee2c696ec8beb17d46dd4c59829a4cda380c1f718b230e465e8cbb0e02306a846c4fb09fa300a829d61704014136643842aa08728f421c8a64a03317ac8464fcb936e10e44dd425984c20962744d6990be1396e72d904c9ce7409c2f590529cd739cc7358e8905be3f2a739ce6b05ba0b6c7394fc58b5e539c7414d638276358a741c6492f5539ae7e28e8305c2410a6d7c021203136860188035005e3682628cc51288a39aa6d4cda91b5d396e1ac90689c4b067c7124dbb9b76391c09b8e5aa0a70d74829523785060d2a6d4c0cb1b5136be6d480cf018e36ba831c0232c4d3cfe1978640838b071416943d99e7e066c78743bd88520f641de4fd382f6027404a842c90730f0c41c4fc79f8e085c10f8fd2a03300940bd4fb58d2258e49254f3b9e76066c7804eb59d6a17ac7634ea99eb617ac7da4de1808637826f8cdf1033e3aa27a9c5eb2c823d4a805d01920860d6c8054f59838a00aa731cf5925f23d9a1dec5e1085a10a41f783bc9cb339647314f6d83363cd22fac13b0be939ae28486409cb339642f58e6a9ea73d4c2f58f6ca0330d641ae9018a04359041ac90209bc301140208de09f8f3f1c10c90629bbf010c6ef4f23809a088c03f475bac321d6a75bc0d31a2539e67b08e17033e3b5a73bcf6103363b5a734ce2b1f1a067c7764dd787c2244ca474dd59baa375a6efc0411bbd39462f0944a9b7704f409d81331d6d36e66dc83591b75378e73b83591cf1376602492369bab37640ce819b1ba9376672381a11bb12c960db8b248027004c6f14e499ec2408c1ac90109c0745d4a3f834a9b7b195418d86829b5336a406280cd1b7936a66d480c91eb1366e64391429b33366c70180c901863662701cdaf017a380a6cdc0c5019a02fc6cd4e0b9e46382c0d08ec89c2b067c70a4e379c6e067c7814ddb9cd239446ed45f5828204d472440d18092034403f45f38bea15d42f9507b8bc24f6a7b7c29d20f63b061ad83571edd395687e957325c9391609d8ec09baf375c72a819f1c894ce69278f8b22c14cde34894988003000493b5303809a4c0a2a8c55124ed04960748124a62f067c78753039a8600ac0de91609ca3067c7284da3833e368a760c13f02663b02727c1350286393a980c0d725354be61ab8f74a5ef0a3ca5a528ba51604aa42fc70910bd) (q (ReplayFast.packedGroup 6 0xa2685290a109da3e1a0fec24b03f9006e2ca8294800f0a247188e2d00360a24317858f21ea001c69a401b851238c4144862f0b1e43d47168d350c2a141400d92df131a2c5c576930b15f938b67168288974717243f2428997460a227aec1af1ee10a261448de91eba1b5c1a790aca3bf424c206907c9ebb0a246f48f5ca3bb078401e4f5da3ba3d745818b23164247fc40f86e326622c6cad796b926e2289a7aec28923be16f48ee82890d260d045ff83f10bae5764649815d1eb93d6618e8f58a41359c417c5107a20e3eca902ce1b0cf947761448de9051247748efd1df20d9477614491dd215a477e1a8824321094776144869307e257641a896251f0e429481384ed0c1242828e5c2450055441e86f84ed21c93d5e7b283571ead4216349920485130a2436b91b495334f4c98e4289a3960a2427585bd0c724dbc34a824721a23ecc1ad83592072418468893091c750a261448a99162e2c2c59b8aed1a6f4b948e788949533477414491cb131b26345db8b91094213ac872498d931a2f4c5c2902b16a526368da86d7067e263453b95af175a3024250925316f52636229833f0cbe225481891cf06461f8c97285812d8228f45a2864b2b5e2db2144d1dd23be185469b90851eee423c27686d7211641fc20686030c121024458901d2122232c1ae898d20da41141448a988c2b477c1a291b50dae18545808b19144a197cad78b110c8a16cc9d34615a3be46d436b83450c2a2c3451795af220d18561a28615144656bc5829331101a44148034615868a1854bbf8645241256bc57b5209aefe28828efc3412395477600391cb89d6422a003c00716062c8c5908b0f2efe2bd2003c34117822f6c5ff84530cbe1ae440f91cd000d46d627590eca12317e4848510b8b7a477a877c5930b361842859c451254d3cf6785966d1e7942462ff85a8a0a70f0c1e490b2a093175c21841fd83fa0a526b7c1f7079a0f046b7501583de1d848994965921e25941c488eca01f36e402a8610a00b1324beb4fed89ca481a7ecd2331fb13fae024804f08513f960d78f889faf1b3c8e942af855e0ac403f4fd5a456232a7e3c2b3056a01fa7dcc6d325a53ed615e892c9f4706bc7d14fa7900e5e0440f935a9f4713c437393e09f3b1a7c8e5869c9f2f19245214f6f8d12197499a91d69ebb2c844fe8cfb15913d6e5ad838917bd3d6618d807e9ea70c448794f518aba4bc278dd7b91e6936e60248db89d7f16bc904427984f20a142d44eabae0e4f4a71dcfb31e16067c71d4e018b5e40543ce4df79c563bb40d08f369be70dac1e083a49bcf440427045298a52380475f81a11e3514a62948df3033e3aaa294c19d0336379a006c5291bee0032496c16512593d06150882e9c8339047dd46398c7a18e2710ce211ef139c654c8e7084fb088c13e452982ba14a2793cf9d22013c862dd8fa69e3b17648854efb841a50ca6bfcd7f1df5049609981249c9f0fbc9574e0f8276393a461c149247515b64618e0e83cf15b40f3433787de0cda407c32f101d1246012849080c30f8c0304f118b62597a087c031021d30ce3248c329e1f1924bee4d658caa359268bc6951a2d3bf64658549165138467a88ed1033e38421dec047077916662cc85a3086112769b6959f09393bee2cf859708593b3e77e8f0f0a623b3a6b4c0c91ad13be62d381c9190d3b1eb1e85149ba3437c6e883fb21913b068d891b512a13ad67dc8f5d0bd63e92758d08120b60d647d24ead85560aa403f4e85a03e42442f590809cff05d42754e71a96a082416582f89cb304ec7424e3987e633f20f3c1e71fd50e7e027956d076e3d62000c001073e466a691cd231f6538567dd8f4103363c42393c7271f7138168ee80969be3031c06490329b4b369477c492d88a224b220cc4191eb932e61f5803a8833385476a439f873e106407a800119720254273976119a2474c05c4cb988320e7c07a8153022e195400086910bce1784273947519a212dca96851d07ce35fc21595f71ced32debd18f7c986f350c8b04839922655ec21545f582b212da20cc5e708323344a9644198bea0e7c20c85e707ce12dc71c80012de6139c362866f0d22040c04783e702f6474c19788392ac6526c97995f708552c9621f97228beb139c00084190cde17d499084e0907319bc348810323a60cbca4d8673aba611822fac41907ce495c0cc441989ce4cdc5928c370d8a000472c839f19a2061c35694752ace1a442f38df11a220adc12d827d04f2097c6bf826f23a639c496585a90ce610642fa8cb71bc220e40668e04964b33449af8cd128ea30dc3629337073e0004348819909c2194435592931972164c0ac91d30a3a4cac21548399f8e20e436f872f1fca3c348028b251fa932e633f809d02b214742158d112ec232e40814e379c6e3ea261bc0012de51dbe03a831e86e70dcc23045778c8e15da306c60d186d06de0db876e9c9308447f6439f8002443c66894711c9251d40008abd09ce0e7a704ce091e4206847634e778cfe461c175439f89c20e7a724c001221e139c7244e5987be0e6425b865324c939262f38cd12a5a51c400084e11c9137c62708df09ca30d648324e499be219ec8478ec1207538fe0e282d3038e0a5271acf6f1c9101ae06d806a9c173e346ffd3331e6d09ee20e827a9bf30674715439f8bce5bccaa4839e9beb) (ReplayFast.packedGroup 6 0x290c5318a650c962a2a004c0092a6e080c133819704ce00246608ca701520044a674267801208ce0c78d74820b335c2768cd4801308cc6608233033208cc6188009020a099c02b867703ee00d41be863b0c6a140c28285090c5e318ca9a8c3f12ee35ac3ec822b18a2096c16a95092a42167a3ecc00904ce18f48b0955b0c121dba2cfc6ed0e1207dc6be8c6b29223222133cd8b0467167c11987d903ee32fc1e5884518a6041400481870c1213e4133831d1976438c9308c728fb3331c119c111046619dc0828009030e18f428285090b3e038c11792cb0c120adc27c826726320c74a8490e32a6a1f646458d3b283a315c6b647d98b2e168420a93c28b3f1f6408242338c5e19f40048d53021f60246854105832a0444004863b0c7a18bc0c884e12d0a04146a992e309ce4b2a082c63d0c5e18ecb42800901ba041433b84e7021e015c20a8c39195d043e2d0863d067607dc1be863b0c6a140c28285090c5e556c1158c5105aa54241a78cdb2a7e355c6738d4b193e31845698045021d041631e862f0c765a14004867d24da342c11984153016602445640099ae60414a99859f001207dc281896510f6039c6588d7c8b3f391c082c1050b3e35dc08885868fb316842c792ee8b3f04140fb85030a12141c4b28d1525b504162cf822f0322096c31e916103221f640824c8f892604b2634c1f72ac255f465146d184b606422cfc6d12ff6167c6bb81111ce61b5a082c63d0c7604122cfc6d10b3e18ec2d0863d0676064464784dd2ab631a436784e0991f06442d0863d0676556c63486c31ae11b46bfd85030a0a18bc33e93292a3e168431e858f191e0cec0c892fb2ab631a427086d129d1080e0c18d30820b0414101860c9ad735ac0fb4d75aa6e34c2658d28f18d531a62cb85a10a0a142412d950918d132b665682111961337ea668cdf197d311e0238041188d35ce0fb83c9079635ca634d27b069a35c2618cc691f1d00260fb8d7d1aea31ac0048c30908b07dc1be88449ae307dc6a58c612a82327a647d33d077e07dc1be8d832a5635c46379261191d30e60608c38a99f066c64454cd828a050c658494b8bca252aa35c06900c6112a877c5bb29b531e663c8cb1026e31ca63cc135028231e21c5d49128d60e2a80dd0ef2e59184620e85d7082a406c3085377a14613b48545203a4ea480a7f3d3771fcd532e6dd8263243a46440f55203a40613aaa62c5d70b5253062048610a9631a5412386010b5152a60108017003e09246d854a79ee23b6c0cd8f2c9ad70f041e58d6aa937387496ecedb03423cb280cd01920fd4ac66dd921d08550a3614688a6a1b717ac84a50c5a0823b6c1818fe8a1834b748145087a5aa12622b1c56304013da62ca92b09ccf175cad186108ac7158c1044e49843e392272cce6702823962733cf69027a399a60ec2251839125e24b8e650c7e33b2840d22d22fa0d32722d081210d383e7078e44965b00ac6658b2c9ccb18c424b493b9d4624ec8724e4783ee31ac65395411af939167228e650272391a85dd0c52182436c1e690baa8ff03a448550c5879e0f241e890c4a8f7159c29f50c187960f4c860427d84b609f40e45469843a5a0aa21cac5158e1d3c561543f896a12cc03f543d8aba2f9a940c661250245322b3c5650acd50ee33b92fd2af150ce0889432a31f08948c75435879e12baa19c2470b8636ec90e85a8a2df01d48b74e4b827e392a435c43910d550ae21c8e88a833446c8bd4e899d1213ca790c6d50ba63c82840d08109da3de2a0bcfd925793b1e2d68ec6a73f2c649cf8ac0a09301240279048a7ff27d45f581f515814f9e3e38950a7bb5c1c19a8c8695af198c3338ad6a7b713f415d81f5062256aa217c667085d4f3e1888f0e9edf13f47b753b9ae8a14aa9dbc27d046258e29d8c65527614ece9e98ca4876317741d885650a7937b611c8dec9a8f582c6a353b19eb21a029d6c14b29314eae2a38be6a753151c97853a583d25f7a9cfd2d113e94e76323864515ed4e663f79608a72f19243cc4f978c8e3e5a9cac65329894e4e18882bb2c294e2e33382c30ff94b662ec82ad2599403680692d8a70b57b41889468a707164c2cd860aa6fb5f2cb964ea79d4e3e22806d00d208e0d7480f4e659c1e391473253778422086c7ef536998561bb29afd11d29554be697c82ed04c5367e018802f1b3d1dbe67a911d0ede112a828c60925353cce813906d06ae4142713ce271dd20684799535dac4a409a38dd3050486544a0b5c71b02d54d6e1ee9606a6af164c2cd860e9e6b03848ad4e299c523cd40d08eeaa09f0f849124e4d827204fc7265025a09e3e141ae9024a54f09e41a8500d86b60d648064f6d91be1b5a753d2a71eda3a9a9a9c5af273d3d5607186071ea94cd63388640a66716542ce860ea62f29242508a4e9eaf3d5c7b85243a48640a296fc2eb01ee5402965c6090dad4abe849835b20794a9e0cd8eeaa52741ac1ac904e9b472634a8a4d9d9b66368c6ce527d9c523bac0cf8f88a1cf1a14340865329913d1e1f295149b1f0e641cb807d1b1d3b2e8738f0d08f2435a706ce0d1d96067c7a3462d8c5a1a0a932c5e52609493e3348640805b00b4bbe5229955e1ad287ac5472819429655984a1154d38b655786b8948b191c3228649148926361ee83d706f507760ee82f88c2b2e945b98e571801))) (q (ReplayFast.packedGroup 6 0x1624b2b4c9fa39e2094bbe4c9d82ba3afa3e7cccb1191162e27e85cf0b150a3627e82390f9d0026004828c8c2300243084c99801252a264bc009240532560049694991b0024a584c8b80125312644c009210131e600493ac98ef002499a4c7380124a9a176c00905d931be004924e98db00248104c6b80124242634c00921093196004910a98c70024a804c6180124b7a13cc00904f1316e0048e0484f7002413d4c57801239da62ac00929310966004825898a700249454c5180124b0a623c0091c05310e0048fdc987f00248dd428180120a0261cc0091d01259e004896688eb002423a489180122242424c0091091227e004889e914f00244534971801225c2618c0092e25309e004916698470024b264c1b8012543260ac009202d2c96004944a95af00248c14ad3801236c2545c00923f91246004849094c30024b214977801257624b6c00923dd232600488c892cb0024ac140918012024220bc009082d040e0048102850f002414342f180120bc2175c00905d522b6004949689570024255487b80125272407c009101d025e004809690e700248c34869801245c242fc0091f5d215e004917c8b5300242d44641801219021b5c36b07492146b258afe908b2034882977c907b16542ce860a90631764b9847fb9bba07a433b82f68fb3008c01483f510091c261f8963e8e0300243488f3e83a316f412381d08c7b37542338de48c7719243228a388c73048c8f58ec48c6b4c0caf3462fa6462a62306c3f12ced0f66006954b07b23ad2303c467217d17d678d8f888b430fc489b82cf0a4d167e31986808ac7381c2b1459780ea4eda2c7c5d1282d15fe9be84288afb181c9d9450981c64142283c2c3065914161a091188a07172c8cb44f98b7a18e2222c65f15ad104e8d9841323610bf62208b2485f70f0c42842d78d16310a0ebc5b103ad099e73291ec8467193416b41b7836e5b02101c031193107de33387fa83a7088c93941d18d2a43420dbc57f0af904462f08830821f192c89f40a5806606da01fc1492955004607183e31a31002600888bb0011004601f8009295a004201fc0090022038401f8d5f28ca25b201fc0091e6a0046004810f014a004464a82fa80230024008810f08d6029401f858f11be38c431e82f903ee0df42818d351a36361c66c97e305b6499c534410f807e0294087403f801200440ab803e8023002431780a50d02357c088801118a904462c78d5f0012168431e811122fe54bc13241118b42163c974410f9a6a346c1ab8d04820b292451e838914d102960048155014a041491d86770b1e165c3078f6d1a9e1b0c6c241059b1602960048155007f48ec2c780090b420634134401180f648ea004c009021e004441e810f046618f410182f904b60024008867502220134222804f1ade07dc01a803f0096074c63c86ed0e1207440248701014a061408240a583ee00d40e98c790dda1bec63480a506b2308a101c10f04660024008867502220134222804f1ade07dc01a803f0096074c63c86ed0e1244e40e8c04f009a012c31e85030a0a0bec17e8c5b10ae21cc43c8c1518ee347469f90fb18d90446088823303a104460888233021e18f40c2818f04060be4462822904ce3312222c445043e084c67044459a3a08446794267821e168431e833b0466099caa58c6484cf043c11980110da65cd463242038222063c27c40a583ee34b461380a5193904460048011021e20f4119810f05f6316c00480110cea07dc1be85a10b1e14142848d79022206540cc8c632ad2336472c8cef03a625f2088c11109c2043c004863d0c5e18ec28485071a2a5a147188011046601ac3698c6506a20a0c6bf406b89ce1b5a008c10f0c5e08cc33f8d53001200440248d7e8023043c31782330cfe00241f38c8d00d600446c5406b8c7a45fc17c815324b1004608794270c5e08cc33f8d530b1e1aac00485050a12141c03584b502a61384bb48d15002101ae087862f046619fc118800907ce32342c786ab0b2e403c0358203030a46343064233801219e46c58233021e18f4222916104b606642c7862f001219e4355810f0c7a11148b0825b0b3e099c2fa459f80d2080a222c009021e056498e440587c651da087c009021e19e4bf4426789c2080c8028190821f043c66342038a12141c2708d150321015e0d78b988023015c0fb8cc71af633746378ca91a3e085c42f914a801300240e88203030a0042101c0091abe080c13395331aa65fa2133c0091abe18f48bf952f0022061c69842038012357c0fb863d0a0645fca978c5b14be290c1c48a368023004400481d19982041668d83591a6900460048d5f0c5e1a042d0858f0022354c202826880af311c2228cea802300240088057031e357c31786810c0a546411884f9022633142228105195a552c64b41058012357c317868100ae31541ed86052a3200440c784f9022633142228ceb1ae6337c0fb8105197a306c06490fe820b00246af862f0d02015c30295190022168431e833b031e13e40898cc5246e325a02bc0092fd100460048d5f0c5e1a0400884050321004600497e90c5e00243408d5f0c0a0a7431e917f2a5e316c2d0833b0a8e337c0888011196a015c42280931491015e6b981f7006a015caa18869020a03ac085870d0e121cac0e8821724c507460e886ec8023140c2828a5f14c2) (q (ReplayFast.packedGroup 6 0x2d24193923310324b4c367879d17352d2e1728a43068234d45cd4b4985ca290c0ae81650ada2e2244cd4550b8656da00ac6cf002914162408000898714145ce86d30a0a2e749698aa116fe130c1a082e51486048c3aa8ee28a0b130c1a095c30a09130e1728a4310aa2e6a172c4c316922e74172910f17350b961728b9928b622644064b4985ca2e6419f84c327e22e6ca2d8813101a1d248a08aa1238a4ff4b25815d16fe5ac45c442e5ab762e6c16a8f970bce0cfc15e95c3294a204c40688190e86450437492bd15420c4489991c5284a0b941af821501960a9ca23956a8987130c00ac0151735130e3b28b8902ca570c19f84c327f22e749198819294a1b3c5cd4899868257b455040158682570c00a8b9d0a0b226428284c313ce05745c491010d260fc45bf91ff103e1b8c8ab92651729005600a95c309ce20a45c440158682570c5a48aa105862d2c5ca8645268a05740b28b8922025b4400a8b7e96972a8416183410bc21a44ae1824324ca58341f88f971bea2e225a4c5e10d9a0c841a54b2f95ea11445874ae18c8a5eaa547c1031fa528ce15e833f0b92218618895ed1f7e4a043af96488fc70b0c27d864b0ffa20848d845858b0a09dc549458584ee057c32f88612362207c8e685c90fc6091cb9e8585264605745ab93b51679161632f8689167a113c51b97570b0a49c45ab42778b8609da42ed3fd146109de51987e311d2057c32f88612362208c39c85c90d662e8c938815d07d213ac42e86b3243e21344eb8433054209dc9f24a338fc623a40af865f10ba2cea474d73d09be165435847e38fc621860af87e52b76501c5b2485d89422a123f2d5bb16851f8e474885d02be197c2e491b110461ce43f185470fca5b6c6ee8b3b167e49c42a483e9168255b4b8381ed0a06275a3f2c85d02be2184b6d85c916ae05943f24861a80e057a3f1c15f11d2217432f91b1103e47343d596db10c228cc59d8c4b0fc528ce40f91cd089e501c5ab89d9989612ea430c6b30cbe46c441187c70b922184b0485790b5a49c45ac8b3b16ae37749ba84a1069a19dc33a929290c3275c51989da90bb057c32f89d92b7628ec8d88823103e1f1c8e6865110ba43e451a87e30af20fa4b049707135921764ec815f2b7628ec328865f2362207c8e688212472208c39c85c910ba218487c8a31146a28dc3f183ed26ea06c489e91450b120fa42f59707135a09d4109853105f928ce22796ca93b3057c19f865f0e9644944eb865121f256ec59d8b430b92312c93848e982be2b940d7937515bd239e0ae8dea91c719241a2869d101a44143e64755825e03f466c4513868600dc0f7880d103e447a0afc8e302be144c5aa88e716a62ce4b6d8b4908a237acb65875491cf2d544738b492d222b841a08037101a34c2473cb552dce401c3df875595c205749c7451382be2d5447189d92792207c8e68b4f15c2144c5a9932526462d240ae92148a27238c5a5815f16aa2d3c57089d92792209437388230e7206bc47495bb1b7e2d445a484eb05422ce46f584f302ba10cc13b967882bf238c32a815f16a61b3c990415f8a262b8447186970eaa178c1a08691048658345a68a8f02be455a289c8e32d4e144c4ec48e39696238c5a98a33068a2a3c18892c50ec21b8c69848e3946623a44718ae11b7e2d249f88b5516723e6c54748e38ca20cfc15e8d2d125a2ce2289cd3b1696238c36981af253e09bc1a58a8f11d22ba45a692070baa1a442de8247114e144c5198345226647c48ab451385924c8c66c8c4d0a2632da471c26f16962d449f88b530eaa2cbc51988e311cd2cbe5a882a1068a516c40c86e92d3d239e1648b530b5e23a46f48b3916924fa459748e3a64a13823aacb5315c20d044ec823911ce23a44718a8f0586468c3aa923322821ce43e388270ebe34fc5a691e116aa2ba45a882a10b9616bca5d8f412ea637b414c85f10626050405f83a69a7f2a3c4ec95df15c134ee9f88b529a6b1b3c3d5451391d216f41a0834515c228cc4b681d110ae23240b695f682bf2d2c0af96671691057e406914125a227648e291a3047e08f42bd815f10321ba496283111466195418a830f2d3e086c12185e3102a1f2434888e711d2238c59c86472c1a23145a68d6512ee2d4400082a50d06151cb228512969f2d3c5474d31a78e2ce25a7cb3922622d4c3288b4f14663e6c6964b4fa2622d4c3288b4f1a5b43e45a44b4fa2622d4cadd8b512ba2207c8e6868f2dfe114432584bb169a0fa49328ddd274a27642a38e6d169d347e32886950056321c66583b51d56306c24c4d1d83be1f3a186c2390cc607d4186458b8b16473c9724d1b8cbe2a1268cd45f28ed342e27390ea99630b2c6584d05857a19241a194051c2533ce12491ca99df11e482b4ceb9ed20a52673c5d70859338611295fc99bf59e408b4cdda6da42da049c3450125336e4488e6899b346aca74917e99af16f442b46a3868a4ff4498874715c61b8c3514cd589f619340fb4cc7990e5e1c0154cc5868a28d2660d0a72132119c74a4cbfa5b225dc205924c997b4e3c51f4cbb89f25a3265ac66115751bd627e86f49963077c17c4277846a16742d391e704ed32be329855d0b824742656c341068a28aa654cd0317c9329eb65816507d618849b24ca3815201c264fcc9f224d00ee0b28647057a0d0c34d803b101a) (ReplayFast.packedGroup 6 0x32e228fc0fb26f503ce079851f02552d3e1ab800a969b0adc005490b84220c0c485420d85c20e72053c3cf028a1bba005c0a700163d845a6820d218e034c0a781b4969b002c7b0820d014e431c76b8f292052226c808903d1cfa2d346e084212ac6408c817828f21f63f7c38383030e2656a4ac99036969b39f40058f61041a029c8638ed71136404481190fb0e0e1c343898b4d00163d841068ed7014e3ca481e90c72b2640dcad48b50969b002c7b0820d014e431c76b90291136404481e83031fbe0a3c20a94b5206637c47e08b9528a5029e00580a71ec11c2e06c94708dff2d2ca8a420d841a029c794420d9d6e344c70b80d91b82083437e90f6841b1bfc73e8d0d100211d4808813d0e160834811491b84c636ec90e871a8dff062c81d451f890a0baa109c3e524490836686965b12360b848088c391f81029e0c0903a801706a428f8da10016061481d400b969a37040d4851f1b4239e45cb8ed7207a10548198b9516fe010c5a78e7d00161bc490686fd0e1a0e7416a903b0992408c1708fc12afa40b42118d8e8017147c76b8e7d01d22d346e08b53035239e481e841520662dfc8148b4f042640fc37f95cf0e1a029c1fd902d1746084c81f9023041637047e082e1041a002c7ef850b051e3ceca6346ff842640fc73e80e91b822e6c085870d014e0fec5d1902d1f820f841cc850b0015029e37f80a697470feca10902c842708641098ba31f812e6e8118e7d05c23f045cd903f04262e8e97b8fde9737408c73e82e11f8219eca10974e969b147c0d48b4d1b412e5e018802f1cfa060c6e04b9587862d46210902e8a3f40f40d78b51206e2e5c23b8493205e46ac73e8031172a0f140238b4f0a3e51425cac0cd017e40cc20a8e168a3f2d445ca90111fce087c95f903f0a3e1a025cacb95137d2e5e5ca812b02962d4a5cacb51206e03ec794819d1c2e105481984ed172a53a407980271a1a22b400a974f0ca6531c3424b95a06e0f3c0798e7d01ce009c686847719ee22b4ba78b898ca60e5a5bfc0cd082a40ca5a8cb5116a706a471a4b51a9d2122481e4b4f826a04ec76b91ab1cf92d360c3903a9697558c2058976969316f464c4b3d99de417257ac25f29161a546438c6d243e17841a942b381c630ec159952c954349e4b38498385a205b4891485190a22e4a4a4ca4111c62a7a483c353188a0a5235bc5b7148a1a6a355c949129a241cbc491d68b27199429a44839306248c4ae88b711f10ef6480892b12c222dc4c343a18d6e542434140d1890a120c22c845b08ae120425984b51b7211dc21385930d560e4c27090e12076435c8658f0d077a414c06783a1006a1ddc3be86fb01a2082c02f8133026e3a94832831b2c01034625a84b301a255f46e94a439f1606f4ada45358b9e07d429a49e79e02416c1818ffe921f13246f1490d82ba378a484c8ad233d134eb7284d303292076a3b83e507ae5a72407c2ad0d2225dc36992070baa53023d5d2c701be31c2356c9bf2ce118961f585e9046a4ad2172d59f093a12cc24d429990261e3c40a87850f9211442db86470712395c3cd895f24d6282c236821907a258c2120c8ad025d06de9bc801482f30df4acf83fd07d210c49808426802b06dc5ce93f10029047e2e182470caa0b248c293230f56515440781df1039005608f89e7002a2bd45cd817922ca290c1208b992b4a2a82120c1b7173a4a7c0bcc1b7173a047c4f38179053a0a845cc85d504825c3436192068483005457a81b7173a243c08f8179053a279c1508b990482290c5508547256e157c5cb42418d2a175412385bd0b5219549918d9319861c020bcc1b7173a2a845cd8241102a203440c91f70dd20a645cc85d50b7a481c0bc8a43068a59ba0bcc01515ea1a5412385a907d2243c99188c902ba05e422684c117110a663e3922f036e2e7400a8af515422e6c08f89e70d2a569414c8a430a8e19549918f391192040c5ca95d5172e4c949ea867284832e6c00a8af504823ce49988b948483570c12041b7836e2e6c08f89e70ba21acc00a8af52b86588c0ae817523f22e22120ca431f2e51620dbc6b3023e005457a890f1b7e2e240db881f239a2cf41f5962302ba12fa0dbc1b72efa2e620dbd1d71e422e5a08fcb49173656ec5a48b9b05ca290c00a8af515420c4415d84c3173a0934b9e8b8917321724ae892811046208440f811f0e9247349598b4b036d06e67b686ac836f130c5ce801515ea2d245cd8aa10cc20b9452182bb049a5cf45c4826f2b86242448681b7167a189422a83eb1dea4d940dc808b04812d2e30d88a316792d2655084c3173a0b944718a428987005457a84c31fae2e6a261c01515ea2d240ba84c317112d2600a961715e9130e1728a43068a3e5c0ae879916790b9600a8af515420b2498c8b9d0cc24c8c0ae932517122cf41f59364802b2a8400a8b9d09862e64ae195d110461ce43e382e513ce140cb0481ed03ea151cab68b9685cb0b945cd85e516910b965508015173a130c5cc95d10486208c3e385c905ca290cae1896b296e2e525a4c015173a130c5cc85c9245a0fa45a48b7f24e20fc45c44b498b860b9452194550d1e090c32a890f1a920fcc1f786411996116caf381bd28c64c0a00acaa10d22130c5cc82e5148619545a58b4916fe000409180150d0222447714b4996962a8416184c31732)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20ee42580170d2e23d241bc8370c7b212c13b83bd002e04742e48067108220fc41d843907d618f4481484b84ee0ef400b811d1096019c027804910760fc4acd484b84ee0ef400b811d00ce013c02483f12b3630e44204837809e0134024894a823b012402788d9023a4bec4cf411d93460194031804d0092012c7f5811d23aa138c4c581b512aa475c6868de2823b3fac03280630092012c0da811d121e13aa355c837109d005e1de827700ca018c0da86ab0032005c024804b1fd6139c0bd8de2906f26440fa88a88d575bcc35597cf069220dc4c5884b03ea0194031804d0092012c0da8e10906f018c1a486ab00ca01240258067108206d48cd81af1c6e3b2421c812309d2057a355c8a52de60d2403388328aff060485644839196222c0fa8836877b09dc3558049009e5cb41f8857f0a8e15a41de8049009e09dc24186970bae44247f58065009648ec5a685871c79120e024804f2e5a0fc42bf85470ad256ec24148e192ba0194024804b247624349b246ab809e22c413b80490afe5cb42a3856907e256ec24186ab11e223ac97388e08d571aac8d9937923ae245a13bcfeb04ee1a5c48f86d711ea013c024811d098e5cb248fcfeb0d8609dc0328063036a1a5c024804b0026161cb5248f589c2047213bc923127a1b3c13b89a319be255447a902b123d09de367827712f2337c4a388ed1933327c00a42778d9e09dc4268feb19be13ac64c890099bf137c08e4c9989c624ac4b088b58dd6449a31ec5b1009e01243c287c708025ca4050829d256109de3678feb08720194031804f00320074024804b00d2240413b977d09c6207c41288e1072623ac0da91cd0dce11446f584bb255a5b2c0ae83e9116a18f466f842a927b248c7f5899f12ea1b5c361893d00ca018c024804b036a326249ec43911f1248e7f586d50da6248c4d4804f1162264469d893d009e22c44c885cd0cba23e48e384e312b934ee2e6804f00925cb41f483f124e2257266fc59d19bd34c634786d51a6134d68ea84ea8a53013c024804b0a512d36024804b0da6378a033c5e700c6019c13782a1169913561f884d503025b42337cdbb243a10b2242c6cf27810f9e36793f481a317749ea91d5044e0344b8b814d0cde0f9c02a859912110f9e21385a3183503469ea83e723aa089c2ee8d350cea157c24280d100aa51247204d35890a3af2068c63101a210a22c5c3eb0b15346eb17937e8a8702ac7ac917f1a92150a18cd17b23460c62649c2a10a6a59f468445978b2e0ada4d5c6551a8619020eec0211a863d640ee488387764e8a415c2cb2bce077c17c8e710cee4f5229ac66505424a8c29a87d10af64e623e0d5d50f8220aa3ecd3d500021a0a31cc5b108720cb69dc9482820b5ae4057c87d016202bc44181050c721f642e4843327ed041643e80b1015e220c4d580af10fa02c44418c9302de057419f8a3d0b6206bc3498a4909e6344c3de87bb0f721edc4d987852472446c38e85e3034a4a0c50d80ad065a4c9c2c18589149e3a241fe8457053a041471f90b6992706bc058833f10fa02bc44184e71356440498b80011f5a4d7c86c47dd8d864372057c0b1067e216c05747d990fa02c43ee89ab0fb2220a4d5c33f2085220e19f8a729103511463747dd81621f6436b834f21451f6619f80ae8c730fe453b40b190fa2bb443e96b9035e28b43ec80b1166e139c57e86392242492458584a12f2e4cdc872463989ce05bc0d7818503021f74585863915111f7657e864f0bc2139c1f888d50d26258c46587dd166610e42e3976f260a351c5948efd07123b1c1708e608fbb0fc43498c6912ee1f7467940b1ad721f6443e81af07e21a4c3598afd26ea30e45858b33224225dc05847d990fa06bc516910116161f641fc937515f91f668808b0b07e2235434984e70bc21f64b688afd08be4fcc67987bb250e1e3c9868b2890fb0d041a28a1f10fa5ffc1a083452d7230e40578a2a90fb0d041a2888110fa288a440c34510b634d42d783411442191c2f083f10d26258c62c8ec311964dcc57c85c7102a26ac3e393050bda1524933487d868a0d0451085e107e21a4c43e89ab260a3b0c933934b09425ae243ec34510b634d4b5c81af1a263b0a42dc4e7240d1f7672783b52dbe23da1fcd7ff30010b1ebff8a76858b16f41569715037a0992057c0af04773b0c51e40af8d260fc44bb80af058a08ec1a089aa858b02bc11d85b701265ffca5085d1269d08eeb5c869307e225dc53b80b12202293c98b8d1a81635ae4264818106a23f92057cc69048a08d434983f112ee175c2de912107f228b44d9887d1102220c5278c9309ae5ae40ae8d1509ce0d441b48a77035e174432f94e10476209416382c50e42069405780b10dba1bf40518f8702fe37221fcc3f10d0e0d042db885b1356324c26b96b909ce0d440d797ff279235347c385d110461f740bf93ef07f2372269accad14e534c696c840912ed344e2d88d129a5b11441f5933e9a27172c150942a92071ebc4118903097534360ae87be99df059466cd15522a6473cb444cb99f2a38bc0cf8ef699333e0c7128ee498e3449c5f84c4b9f061b0c7d44c3ba6ee3e3261cc43910992e8e7c68df91e6d02460488070973703640da441f883e12625cbcee103363de25cac65512ca1a0a5bfc4e500012d4e9bf8ddd07c219d4a684b518b6e) (ReplayFast.packedGroup 6 0x25c44eb82a12c1259f41b247e98b7e17243599271097612fc910815f089a18840ae8adf0d6a2a3441088250e921b9c9c78883255a28c45a0849f27c64cb41cd959f27561fa24aac3eb08724a624a6d6e7125d203e94f85bd101e0d2a497c955172625344aa8b930b2e2bccadd892e929b2e3c4a6801492ab165c57993f117220d044aa86d3128d25569f88b910b2e2bcc1a0895510822e2c8ab88150f9257c44f295df153d25562cb8af30682251a4a5c2432c19165e2cb95bb1267165c49993f1172524ce49989e5171e0a842e5801516765ca43f591052791047e49982c92d1a047c2cb49498ec61e322cbca9f1676252416489332d1a4c8c0b88f3922ca260c12388c9251a252c33995d311f2223c17c89272c3a06140c1826b0b7a165c07188bf035e00524a5c949059224cc4c1888d264605c44f28b8d1ce207d4af387cf16fa048c2708ecc9293290454f8b91126627941a295a512922e3c5c984e10da6423a499c933171e252c7eb80151726253661c8b3a929724cc5c7894b153e2e441a28a412d4e3ce45c98b8b0c8a4cea499c94b2b762e441a28a412d4e24cc5c9494b92962e4c54f824d002a06bc3e68f53104a43cc5208721061e0b24b3c88f305f205740b8817d1da6068c5be83030f9e06f47a5494b953e0d24b538a41062241048b7915b1eba00524a3c015035e00545c785af22ee10e459d493f8cbe4e9a499cb911e722e2c499893d903e1b8c99849338f9a2a7a497cb91125e00dc40693ed167524be1a08b9092571d841b040d187760342491c14d18a5247e15e833f0b1d245e150800a8a8721ccb494017802e150a487c0171355077600b81dc8567005c159490d802e2bd208fc017023d242e00b8cf29203005c66347cf802e1f3a47cc0171a3923de00b8d1e91eb005c65d41d1802e0742008c017002123c600b93b091db005c94848eb802e4132470c01728f5159e00b856691bb005ca1f48d9802e2cb224bc017092d235600b93dc8afb005c2be48c7802e5c1245dc017240922a600b8f58800f005c00342af802e0aba452c0171f8d227600b8eac912f005c77c4257802e095a447c017186d222e00b8dc29113005c4b34879802e358227cc01709f121b600b8c6690b3005c9aa446b802e11aa030c01700c1214e00b8888909f005c70d484b802e37f2423c0171bd1210600b8ae8907f005c569465b802e196a41dc0171b55078e00b81e28dcb005c3724837802e3642419c0171ac9135e00b84d6900b005c6ae426d802e09b23f3c0171a291aae00b8ca48c7b005c6834545802e3402294c01719fd133e00b8cec8947005c6654485802e330a241c01719550ef600b87e680ff005c6434065802e2012031c017230100ae00b802a809f005c03f404d802e2612025c01723aa4f541dd828f03fe19d424a845b1b35012625181b109e100662d69766802f006431e801680335f3400c8975002e01944c894ab009900660278019009221b447188968093019400b94ab077a006403186b3002e012402588e31bc6013436b848511390ef603280172956013c00c80630d6601240258de3009a1b5c2428878809b006403186b3002e0134024804b1bc614a40d786d70c0638242988eb31bf6068478a404f809e005c2eb946a809f133c1de80190d6601340248ce5077a006402788d52806120a027c5450cc20b0c0279131109d013e11c942d0682013a2a2c8a9106621642db888e899f0ef400c86b3002e013402482350b3a090c1a6804f099e222c419834120e63fa470e92cb04e2404a267c0190cc20ef411a859d0486013ca01848306820b0c3ac942d0b9a211a241c0190906232c64891c12c76231a027c04f009a235442788a9058619848f0942d1046208439c874904ea151435542758ba209d41ab91e8877b018c00c86b3271d019e9578fba80c7019403181b500ce0064359804900960ef42648175069e5a921dec06702ba0064359804d1a6a0ef44a389690cba4d941f588ec877b00643598017009a34d421993f7035e1734279894d25c223c2033c15d0092012c45d8e3b00ce012c00c80170866013c267849b077a197c13b86b9104a5dd44a344cf80960124720801700321acc267863dab7651aa267d2cb0cf240321dec019002e10cc49791bf0f6e47d44994067802e133c03342778cbe5af200cc3bd0032005c13b86d5135225e42199219120216dc37197d32fb625844b688dc890b013c0268603289d0ef61de801887cf060cb7443bd8da609da08ec5d519ad00762da8d2c803300641de8065009e012496988f704ee1384be885bb278a121472183e680330ef400c801d09c101a609b890a803b00644b08979002e10cc027804d003a01a4480946b072624ac1f585bb278a453c4c3921107124d045e28ffb217224fc29891d5132d00660328019003a01a408e84e304ee18f44d485bb09be4f141c9892b2fa2045cb62463d802e240408e84e3127e25e4219892b220646721dec049002e019402594ab1c7909dea358016823b0fc400b806780c601a4824844a802f005c13b83bd023a019c31e885300920194027804d0096252c8b1923b1c6d18f631e884b04ee0ef400b811d106e20ec027804911b2566c1f4977d10461f1c42085b1107d210697d88f8907f0a742e4804f009a17c44a885472b5a20fc478843912d120fe32e910f11c1)) (q (ReplayFast.packedGroup 6 0x2c120d2c1a52b762e6432893f121f22ff45b28bd926161984563446384c60994a2b80ab01520914485804f09462632214c4070b51107e731902509da3d5a0d2d5bb03490c8e1c487c90f0a395c89683fe834b4fc488781b909be06942e1868f0d4a2fbc0d7892f26ea2ed420f8429162a0c8c0c587fb14b20cfc7a9823686472fbc0d7892f26ea2ed420f84290b7e2c540f386af0156063c46e834f1ee2397c78b8f85067e11a4191846314b23dbc9d28a6c8d5f2c540c88873069e06bc7b8833f14b24dfc6ee8d1b03d258ac08a92f92b3e14242b5900b007200a447545bf962a02748318181030e2c94b158dbb14b231cc19f8f708853091c353842902e206040c38f8904d60cbc0f084a3216d10a6123833b1bde32bc1cd959f14da43d4978441f97de2d7449781af26ea2ed45f08389083e10a458a86a71f263e540c0818d285110a65f78429247e08da214c8231042207c41287c90e92446c3738e570f3645ec27884f30396151c52c849f094a129c21d920912fa0c3c11b82c323d1107e11a85830b121aec95a88228373170c0dc41a58b7e10a422885c30d1e194488793f1034a2bac0b286ae834b40ac1f58b35035e594cb4b93d102ca29d43d787b323ee127c250872324661edc5e881a5034613cc05681190866107c11a859d0b4e1fe4216842b057221a220fd2b5180e583468d841f16a516fe21484510b861a3c4c1824727e21ac42df815d02e2061ca19826b03961abc804893723ee1edc8158c07035e4ab40f093f3093e23dc5e846afa0622de22dfd3f1048e10a42e19323046e16fc5bc8f9b147516fe11b84510d160fac8158a750c9e228c3d787ad256a4f646038caf181910a62e188df0b7e2bec34786a7085206040c693232866291ca1188c318fa2a9424b83112c6a2e0a214c5bf15f61a9c02b86af130610a49918a47154a0c447b589bf0cf253ac24b8b82885307cc1f585bf15f61a9c123898300ae170c347815d030e12fca198db304d647dc11487b709e610cc1fd8f952b3e10a4aa588d518291abe2e186af1b6a1a9c8f945bf82ca07cc41a93cd27e22eaa2dcc873022d07ce2dc8b4701225df432b8b450b722d1c3f289d701220a842f388230f8e07cc59f95d70e9e254435e8b4083e707cc56f8657168a02442dc8b470b7e00520f9c5b9168e195c0f98b448fcb195c5a285b9168e1f9404885b9168e2a34ae8881f239a195c5a285c3100709344b88a6107d20fcc1f7892f097e260c0ae948b00551f960f98ade8caf02442dc8b470b92195c518945b101a44148a68a8c8caf16e45a3865715be4c9404885b90d2e179c3f284eb0dae138487647e58b722d1c32b8adf012224bc1648655193a133a2dcc5b927e22d122dcc015012216bc2f387e515be0d042dc8829128d16e63f28adf035e16e45189015151916e632a80910fca2b7c19489d70bc60d040d785b90b5e0004348894b167e2b84322881510321f24374836306c20a7418786830a8e14540e584e705ee098c0c48f788fcb1f943f4c17509ce20ea3f2c1af0b722ce404885af0fca1a7c40988190e921ba4ba989d72d4e217454647e5812216e41a28a3113063ce446496a7151a19cc59f89d70f822d022dcc0150b72275c0d7939b09d22b7c54682c32eb62d141a09015110e28c449787bf8caa15b422b8c2315ae0b2c354c3b50fcd16e6969809104de1b3c5a2832915be2a34ad28a31106e05c441587ce83c7035c62d40919686078c3698a8d002a078c9698b39035e048c04892d31dc626847be40918fd22d0c0f192d316722a340918b410122275c0fa85b9168a0d1451887551ce23b422dcc5bb25f5078e3f4809113ae2d1c3f28b410b9e19745a286b5103e1b8c0f18a310cae2b7c79c9331167d078e5a2834526e1024604881e3168a1aa40f18b45168634c490341e39686078c13bc24318d1078e0f18a31151a19240488b390fd22d0427e893e83c709dc56f85b9168a195c5a381e310b62d0a2dcc1e30caa02442dc8b428d5316145a345b98b0a2d1c26f86a884ef5a440f1c1e304ee5a9c5a3427783c609340488b39125e59e40ae827683c7024456f81e3168e25342c28b4483c719545a181e321de2d120f1cb43125e210459f85b3105102465a1880310aa2d144b0892f01222b7c4a68fb9168d02465a18855168a1a54464844d08b61164048895d168d02465a185d90fd22d0432e911323ae19143df8b3f02ba16e404881e292c321545a286551fda308c5a382c90cae2b7a4aec6d323a5200e4018b471f722d0a401ca3116862a3447188028fd31fa45a1493f83ee24ba441cee71e123c123f4c7e9168e481c3698f21168a22c4acf9217167e157c4418adf127e28c42d993cb2542275a49fc8b10abe19544a1867f090e51d4668831d0a39220e3f48b47240e1b4c2af85d32f96335a3f4cf21168a22c4acf9217167e16cc322922b127e057a32bc8831686195c3f48b3e9107220c40f95d11519220e1a086e303de455c5188b3f2b5e1e745a141f38ca243e40f9892e900756ec5a247e992d62a3235ec54727aa161232bc6530cae1af45a046578cae24bc8eb881f22361b8cadd88031689195e32b881f23ae2d0432986bc8caf56fc5a281ef2b5e28c22dfc5bf11d224ba2dfc5bf0cae17240d786bb112a208c41391cf0dce48bc3e386e9255a1fa424f857907d2) (q (ReplayFast.packedGroup 6 0x1a244fb8fcb13e213ec32586250cc2483a357c5e70d5e4754a2146af85421724ae8928119f6209c0cd95748833058c96b857d0b865b6c32a81a50bce1a3c357945f234e0ef401c84188d5f058c8b082ff063a04ac9f892d7059615f410083530b864f1433b86790c7e5b6c32a81a50bce5184131826528ae14fc05080ab121622a46d186a50d5e10e42d886b10b9248a41d5882306f61e141be8a0b161e2adc4f88c9317ad1ac62f38b2322d627fc6498bf88d5f179c2c28b7513c245ac6498aee8d4b3a4c77290691fe639bc7e7457d82c607942be831b05ed15f60b185c30cb201f40f280790caa063c089826b04c6000c48582311bba1a0c1cc8337096d10665928190850b09241f985a882c74fc40b141e1a23a441a0b1c5c302c6237a0dcd4452af208b4a3a967082c7058c0dc81e1030e588a0f0c1b9050a058c123898311d206942f385c30d1e50cc135829d28be4f4c1148117009e037c0c8815d02e210640f0968d153232bc35285850b6215f2352c5e711ee127cbbe8821103e20943a491cd0dce12fc9568ab717ae27c44498a52897f4ed425f83eb03e515f62e48cd1245259c4411854727cd10660b181b90d1e50cc12385c304d608a4a22968c85af0e245ea42bf883257341ab8e208373058c4c181b929160aae03f9706837306942f381b902c60a14123898311d2170c347815d030e50cc13588d5053a09e41f482ab002a172415f96bb0d750afe1f48b57156e574441192b50fca2f52155c5c92efa208c40f88270f8e47343749729097e28d454883110f190a1688781a50bce058c0dc82bf048e23a42e1868f0d4a15f40e583010d5e4dbcb46833b02ba06040c39433053a08a41558279050a0fa437a86b1223a238416b83ed0dd612fa37ac5e722d61bd41f68439097e28fc3d983110dd21e3237acb6108722f72358c24706760574358830f0cee318c29f844d0de90b5e499921105ad1bd637a92110eca0b5e5b08be505ae2faa3b2c3ed098258143c646f58b2e292c5548ba110062e9c345864d29d91ac635884eb1d611ac6123833b02ba23743208683089a151c2f987ed239a200c25e921116c22f145f246af857e058c2be8d8f034a179c0dc86a513061a3c16794452af208a411694330d0602a4a3a8337005515f60d285e702c606e412385c32bc209ac0c39111130624321f6c01517ea24dc5b442bf857e1a2c657857d07da07cc54e8a3f16ea114432782bb0cca4e449ed87ad13b227822bec1a5195e0afc00a8b6914ce2b2c5fc81218576193c22883eb0b621a2c2e3866502421bd21f6c1a502c6453c15f83eb08720fb42f3968d195e1abc2d881e7048e260c2e1868f0d62598c1fe80a106fa50cc13592fd28764f4c15b857d022e037c0c8832f1cb51ac634587830f0e1fd429589eb1386281c22897be8d5f16c44da8a1d14e214acae5853487db069421c82bf07da22d452546398dd6228a1f6c1a508720fb215fc163034a23a452e8b6117ba10e456082bb06220afc1f6c163048e260cb8386b100fe078435742bf95822d842d889f50a5632bc3f78beb27fe1d24332830682c74fc415f8163034a179c0dc84df16c22c6452e8bdd0c7227d41f68be5034a179c0dc84df16322f745b0863913ea10e4b8386b116320cfc1a7906887db090c0d285e70372137c4978a5d0c9e2f745b084390b860c8c3c8930d17725c1c1f48bc505ae151c9ea8bea857f058c0d293f1057e2e740f982c18af22bfa15fd3f102c6069415f8a2f14ce15e451f42bfa7e20afc0b181a507da0b0457786bda3322caa1f6c33f1f690afe9f881630d7a0afc1608a672ca62da215fc2bf27e2058c3b28aef147e0fb4b8347658d7a1d9415f47e583c201fa3b2c1a5087216c42288765014243c23b2c1a5087216c41f585c3277a1d9497e837d1de60ff23b2c29d0a8e457c94b87ec8d6306942f385c30d611af69f8816303e6292c57f83eb24a91ac69ad92fd1eaa3d1c9de46af8b86237c88791af04d619dc0c78e6a8b7f08646b14579887247d42a7d13b106911a6439810303210fb61f49254857f0afc0b183ed27e228fc4f081f3057a0cfc11c923487db0afc0b193f115dd0afe0b181a5057e0b049f889d5035e344a160d3f116450afe0b181a527e20afc16089b52ca627aa16bc54917890b062e582a10472075a15fd6c90029058e0d2876502c60afc1f682c105ae00b62d885c924e210e4815802c87db0fac16041b38f8e1e142d884010be2028414e93bc805b225490993ef036600b2196d193112906ce8e7878702860f4c25681b3097e598c61587a085af5b3400a42c1ad9a07ca15fc1a50b8624bc15f82c116ae28d4327977d067e090c41088270e861ba4b4f829d04ca072ca128a908583069461c8a53067e0af40d285c910c22ada15fc1a505820afc21c8a53123e27c2160ca35123e276a15fc1a50b622134529832d13e1058e3b281a502c62b8c61c8b0e82c7170c0d285c902c607cc00a83eb0b6210e448187850f8e1004b94852b01420a749de89c682c711a422881a50b920b5c46584fd0cba475c8e393611042207c4578ae51166287c3f5899b239a21345428deb057e0b0425d843f0882129c0b1857907d20fb4b8386d9138a1b7c2a7960885af11449ea855d193e287c57382d714f111a62e181a50b9216141f5912724e21ebc581862512aa) (ReplayFast.packedGroup 6 0xbce0b185c30cb2005c0c2932327e25b6c0d2858505fa0bca1c0c16327e25b6c23181a485831a3c2e18163002e044c03f8659030a063c2be802b0c7a305467e42498646242c2944017a7e2170c0b196db034a005c47982f7039607a412482c10b0a0bcc17e846286471774a8142fd88720bf489e8e572eee1f0c55591052ba10bf621c85c9125e0fac938890315e25c840d989e285e716142e4846305e624bc49c8b8085e710e42e4913d17625d5455642c18492058c00b917f05720bdc0f481cb034a4fc4b6d804905822f945d08bf517924b9421c8c74858306940b196db27e2005c17b81cb03d245fc15c8249009223cc1798439021e2e1ca0883d6809307cc5aa86b1153a23ec47f8b6f16c25d04250866709f616b4325868b095a40d437b83810f2e1ee43e19145009213bc83b85490aa60bf2124c163002e0bdc0ef88c527e209241608a9d07161994191438b82c609240f996db27e20b045b084510d16005c17b81e916de192c0d285ad09f645fc15c81df0396231437b87c320ee1524191c32316e90b060b1824903e65b6c0d2801711e645fc17b81e905820ae40e5838b14f25b34548438b8c9616b434486612166574441187c920ee145c2a3854927aa3d6a160c1f315ce2a545ac84510f6109260d281632db6005c47982f703d209241608c39002a2f54b668b1a858306941248163002e0bdc0ef81cb118a170cb6d82c1002a395c3e1910523ae5744562832385565b3a160c4fb0b9216c421c82c1125e0fac48187850f8e3bd4b319729046a5022160c4390b92192c72b83892eee3b1c3e187cb0ee6152488287870fde0ffcb9480a1053a14c49de8dbb077232d48d84249834a058c00b82f703d2072c47993f12db6092416081a502c65b6c9f8801711e60bdc0e581e9049210e42d881df118a0c8c5f28e570ee61fbc29582ab13e90c8e0e586a484932c8c5ee816507d9005e0d281630b864f149f896db0d1e0c3c20c81cb03d2077cabc801708820e2c2348c63094602a4298829d049200545ee83ed17ea18940ae8763032206a41b2424984920b06160892e849310e412486a517ca0c8c4a446a5aeee15e459545318046007c054863c88d306942e485c302c64f14b6d868f0cee318c22684a308b2116c054863d053a11a4b9487ef0fda1fac3b991cd220a228c4978e572ba22ae2234c0150a6211a4330865d27aa2b12298c5c916362c3c540862510464532234d1b110461f2472b8ac30f622f521c5c1a502c6170c9e28419002e11040f4957903be5b6c347838b18c61134251845908b602a431e8677063a11a4330865d27aa2a5a234c68903e611a45488ae30fc62d62234c0a92362207c8e684bf02ba48ec0c84441848e59e421fc17111f10e2e34781630b864f149f886590832077c0f49579002e5b6c5b08b6903e60b545778679063a318c94684a308b2116c054863d069e04a491d8cc1032206bc9e8848d275e3aec7c0838b1efd043eba09777021e12845dc42f389f600545918acb17862ebc72b864b0d1a199c1619612802f058cb6d93f1002e0bca0f8c92f25ca2e1a00bc4690b8606940b196db278a4fc42f38419039607a423186792af2077c2be865505aa1a3c21c8441087e161433b831d22d623ec47f8b6f18aa005c99c8b750a923c1c8018e9f073a04cc0f89380802f55b41d885dd2f4e005c44e93bc895b192c911846c88d306940b196db27e210640e581e908c612b42344463802a1ac435785b108c60facbbb86a4895b10e4256446982c65b6c9f882f389d60bca231cbdd17aa2adc325851725721f321ebc1a50b62058c0ef93f12db61954347892f114643c43d791cf23ee02843e387b709e606a423482ab112a14ac4f542f38b86058c9e28679083207a4abc857d27e25b6c32a82d5034a1a3c33b831d18c6315417983d7148614c435784631d3a43a47829001073a1c343b6955721a51abe00a86af0d6114c62e18163278a19dc20c857d03d255e43478c63034a1954b6d831d05e60f5c521956d251a315433c90c3219a3bdc85a8ff908c611e42988bbc87af058c0ef93f10b861a3c20783d70822101c1bb8c311912307479246af87121abc5ea46b18b0a2da2357c38907d61a965fa975f1775118e0b1841903d255e42e193c50d1e318c946844d063a195462a81df27e25b6c0d284ad0b62118c74c86a5114643c48fb80a10f6e13cc0d4846905560d4c74a46a5925e12841c48bb088c7058c9f884ad2db60694231892f094221345dc44ad83e616142508b5488c704fc22693f102c65b6c32a82d5034a1a3c2d883eb114643c43d791f701421e143db83fd09e6119c1e581a9018a11a4a2082ab08c21e841a98377095a3bac23c909c85e74a343478c550cf23a6c86c8f01217642fc23180e908ce0bcc49781f30c0f06bc4354463802a19e463190d9251a181a20cc16322c20bfc16582ab02c60c742e193c50cf21fec8b082cb05724b5c17f830f0afa4fc40d285e706a6080420c86af0d4a346423146a58d1e11d435246afa7e215f410081632db619540d285e70d5e10e40f986b122d62bbc4f091d519262dd2358c4390d622b9c37589c48d6310e4b668a9113b647546498b5a8d5f4fc42e181632db619540d280150d621abc5ab8b6315262b9427d864b11091ac68ea86b08d5f1aec3578b1b0dd747543a788ca8d77)))) (q (q (ReplayFast.packedGroup 6 0x193421c87052e125d1cb9d93872fa60e1440a81cf0f721fb43c284f30be63c444d281431869042600e864d021207cc2da8017175a0d1434d88150f9257ac0e583450d3620345d581f309722144af182ad2c4605743cc4109916e2de4084811708ce3204160c01716f5045e00b801d09722dec27085b300762bbc2de8695048e260c1a28e8d2116463408b88a7029e387a084c8b716d223ec47f8451003a193400b8b7b26625d1c6409227100e204c0e783870f721e3c2778471019a042492d42ab88a20e244af813f08d900765258a3f14ce007424f88b72332151c53a937914ee194436a867c803b28fc228850b2422007462484330532151c9bc8a7514ee16ec2eb86d50c150a665338439147d00b61f5802c8223057425f40b184a605c419c4093a7ae2252004c09305562a240048b0b0cce044409181af0f2a2bf2004c2ab0126044414c81af0bc61b3400482c10096232c1768b172dde3de43df80b085db10e42d883eb23ea1ef43c287c707fa5d9c87e837d27522ca2160c0930582002214cc09300120a64160c6d30d9e2cca14cc4e705310aae3678008853300243678093162e0a642748b0a8533181c088c09300121b3c5904093801204440498b0305560b042f186cd150222f446086870d22012c4658015233a2054409922f05da113422b93d9161e289c14c894b16350bb654088cb0cca481c58f85c709fa0bb433a866b184e2b5c15c839b076a1ff42998b2f0a922dc458d87e70382580a176d207163e171c24a839b2b3e14cc2a3854925e22c6a160c64709850aae088809309d22c0a088c0090da6024c08884e709d22c245808179887247d4be987b88223024c2db8691035e04440bc93ed22ee203440b8819086610ec21a843923ee1b9c3748b0911a2233427883612266393c18a831314564fec893828d162905e60d780930bc61a440bc8b09195a19544a58b2726625e3c406843323ee393c1468b15151e0fac25d8ca3089a243a146c4572dd6243a0bcc345035e16dc34b843923ea5e3c3de87b90f0a1b8cbe9919d051a2bc40bc8af7066e58aa146c0b1144904462db85e30d222a1c21c91772f1e0d14541894b141d024e2f18691022230a440d9379273a252c04941118bc61a44088919d124224bc57b83f12609044600486d30222205c373828d163a2bea146c8170dce044421c91f482230a340888b0e851b4de4261411180121b4c23b85e30d22139c1f88015233a113c54088130cce048c3a4923927c611fc513839b0caa1c24a4f811104820ec41f28ecf1195002600485e30d8e139c969828d16022c141558ffd15e10aae3288b0b26f22bc2146c0090bc61b1c273828d14fe2c3c5888123035e13ec16086430caa19441558a250d4624ba160d2d30bc61a441208ec9258e036403b80b501c220e46d2428d8bc61b1c27382c1051a00243038b1b1ffa0052160c6511b120b02146d2d305da0e0414686910482114c4a1867d0d02232c2b78e43061e198c92581551f3e0ee409183d705760c2417e874687af06bc51343b9835e2a021c0d2d30bc60a3433e86810ade0c741c0428d893e0a321c0c2af0702184c33f838b889222a21c0c84f089202d478e917319d50a3622980090bc61b1c273828d24161e5c17ed1cd11450bce478807b11750b0632186550ca2206c15540098bc61b1c27392d30d921a44420865304820bcc160867d0aba0f8428c9245164a00246f1935f2c0e566a179d2f10a8e3d4446586910ca6090442082f316122c0c0d7843924a243f2179c84105e629fc5878b15024606bc21c8ec926be3c0a179c8410d16114c1768e5525ca2a0409187ad08fa4f649bf8a2685db2a1c97281230f5a11f49f8881b16650b0624f8001150e2c2458a920b26364b92155ca89145a07dc58b428d94fe29ec9298a82849305740d4819d1bfe38ac55e8415187507c60f889d50492272400b89d3139a06bc9b189c6849307c44ea824909c6272c14689c6849307c41a88d55138e07c44ea82ab12c6440446585cd0cba092432a8c2302060b2c354897e855707c44ea89cb051b40ac4e24249a242137c4e98105185907c60b189cb03e25dc44e989c726f227120f8c9c503e227440b189cb139a181c4e441f19082273c0b189cb139a27244e384a124a627120d2d77926e5058e1a59248821f01e403d948f0a81008e1a88f8c802f170c0b18659002e063c02481130556170c0b18659002e063c0118049848a587a011c1630b86196400b81852646044c0c78115020e15f49f896db278a06942f3868f00fe09241608023009208d42ce82ed03e2043c17981cb051a0ddc1d582eb0ae612dc904428d84c60bf4a3b828c85e70bcc1c042fda8be098a0f8c337076a0e64b5180771059043e08780150d622f740f88bf485db37740f4937f0ad6098cacf8509051b3764475410f851a07ccba0810e851b0a3457f86bd16310a362d8908d0d1a0bb41468aa903e22b02176cbe51792300c2c58a02851b0b0c346828d125e2ee43258389088a1cd2146c68d0b620fac0f88ba713d6171c2a4828c83e317a43c8895e821f07cc54e8b6f16c22bbc5ba89e10c960b0c34585490ac101260b185c30cb2005c0c29323031e4fc4b6d81a50d1e226413585a9053a072c0f482ed0b8a128c1c082f3021e2a7457782c30091043eb9487ed239a07c4087912717c9) (q (ReplayFast.packedGroup 6 0x317401882311a1e21e46418d3d19c60f4c02282331882030404491508467140420887331a5108c662e801f041613f427d82311a7a08b41098ccf19c60b7ca26826f04e202e4620423198ba007c23b83dd182613fc27e83d302821f543eb87750e520e940ea8d29199e148c248412ba3563172093c4111881014e02985091a81030e117823280b70144257405380a6016c0618477024e32cc6958d2f09da0f3c697805109fe13f4257879f0eea0e9469492f51a7102360468904824f304c01381271712306a061c0531966030c620812f01f6067464d40c38186309404689051a41030eac38053025e0284ac4405b80a632cc16c8d0f1a56304c0a683df00b634f4061887b0255030e2448d3880b7053406680510a0213fc10f83d100b6333c114804f1bb2036c6208c25008200bca43808300b21b64073812a80b7087c019805927d6561c64d8c5d183e0752029c2d91a1e030c69783df08d6120c02d8d3d1c9208a46678abd006613f427d805300b236043bd40c381be052416c8d0f1a56014428084fd079e0b8c791804f19c6082c1188229008a34f4667814100661f543da87db00be1cbc43780c303f23094620826f28010b8e1e7814909fe13f41f083d51a7a34a40a095b10fa90b66609822f08e908fe4508d3884670f74071980a84470f2c09d41d58a0213ec16f81d4828313f427d821f07a6155a09dc4ff09f6119c1c741378db6021461280f3831a34ca02dc223090501662458d29008e014402983c72b1d014e27f84fd08ee122c69483c7074901460288cb3026a31ec09d8c5d0282343c0a18d2f0262304c079405180a2147c63d813302fa3172028c0511a1e04f409b8c5d235631ea028cc9b05b231740998c7b027e34bc075805300a20164098850109fe0b8c61280d900b61f5439786d901123104119823f19c5016e33d8d3d00b6016427e84fb0aad0b8e64d82d918ba04fc697867b1a7a03ac029805100b6016428084ff09fa13ec04286db0fae155a16cc18b1a650b1e0c48c2484d705f464d423f8a0213f40fc826f0172007c8cf423381a60894a498c7f0a3a54248c7853c839f09fca8e41cd826600c402183c5101106ee8d581890025059e87195cc822f00745d0410991920d3a076c45711221262043c45f005500ee1fc82c6803b021c0f9803b15fe042400e8aa90576005c5d685b507d624a4326834506223c3cbd488151026203440c87850e8647dc37482e3271a03b40e581cf08060ff41e880c9022e2eac2f593a106cd045e0508247014716f41354087839a007422880870212005c2a3868b0972045c0518add27aa2f4c21787ad18e1028e043801d08a2028c8934117803a1934043810902ce06ec4bd8017181e265408b41cd88a2021c00e864d071204240b381bb08e6091c00b85b507d613ec3458549039a08cc11f87c9256a395c2de82d91822266c40997a8847f193428584fb102a1c9435b82bb15b90736084854902ce005c0438451003a4a1433280a315b640240ae81d08377091c00b83890b6a0fac22885470c9a13ec34587910f161e3c3e48785256a47dc4098e57141616342de9009039602840ae826322464444a4582b90dee462c29f81bb0a92199456d41bba33a303a0b3c087003a005c01d8b370212235c46d811681470e24326850b0f5e1eb48e787c90f1e205c72b847305c21ada043c109003a021c288850d002e2dec32683450d36204c3a194251539021e01d8aef0212007432680870f1e204c051801728b22dea051c5b30581021e326801716f616cc04385170ee6204ca2c4087802e11443268473048e1a542a384b905c2021c1f48c6516f215245ba85dd0a7a567c2709074810f005c5bd85b30d3620348fb910c8077042400e864d0076143c0b3880d010e005ca518b7a810f059c406878b0efe042401d8511003a073c2878033057a193428583eb070a0e042288a0b12be0aac23683fd01920b841e981690dda1becab080a3010e0caa0b4c017134d059e084803b0a2200740e6850f0066142c8fb81bb07d608fc494838106860e149cb88a3102a059c0b484550f0a1b741fe84030dfa0324051423f803a042401d96a10377005c5a3850f05d900ee00e803b0af606ec17e8b46837706ec8fb803b047a08fc2c4857b003a0af4326850b2eee24a4492838106860e1440a88130f921d0c28b82e705c60dfc09e800f01db03b407584c0801f003cab2403b807611440f985b5003a26041c0403b803a0af432684fb0d1606ec01d86f68377007428587c3101a06ec72b8381070b0d0c35b41bb85820d0c350403b803a00ec8fb810909f61a2c1f585b50fbe14bc0dd96970703005c5d641bb8b6a1a2c27d83eb0fbe171400e91f7057a04242a3864d0a160d0c35b84c1126a2054409816702d21f243a18e570a2e0b9c1718929174e0dfc09e810d0a7e1c1c0f681bb0db100ee5a3801716f616cc01d4117871216d41f5864d068a1a6c5a8881510261f243c2878f1cae100c93582ab039e02141e880c92511042608b81090b5a00743268381101a005c34c8b7a8703045c00e810907022bbc8fb8b4708a2193428584fb0d162a7415d94ef0dee2d543328b75076247541cc8337070a5b3ca45815d27690e164c181ff005605c46514381968e16b417ec01705db00ec5bd4117916e042400e8017175a24944948b9d07d6) (ReplayFast.packedGroup 6 0x4dc0618f31030e423a061c0c31a8a22448d58e9109124224249907d078a011c7be814308ee020c0758cf72d6e195425787a30ce2194c84a8d8f08de3f32061c137029646ac74884892112124c83e83c5008e3df404192ed01ba423c4298187212a3cc407580c3001608749d089bf0a5a5ada061c14b01ba214c84a8e910186096cb5b85bf1f9904de8d59309032104ae1e78127881a420a079c3c523bd03be18192f71fdd032e8258d450422086c10f8fef20460a0484a40bf808e14ec210907c81133a440e5904b10ee514c6744083819a02fc84184151c4501a60c08f3080c70f141e5907d06de41e202fc07f24c9016e0de918b20e5016609f8031079e5532029cd69287101462f3911c806b34cc028805f196600d4697806300a631ec0348c5d01d2016c021850109fe13f40c68c2501de34a41d487770db602140c08c9a806b014402c80ef1a520224612805318f601a462e80e900b6014401a8d250086140427f84fd01061b8436d87310eee0ea406583a300be048c69e805d196607ec0ab80e1209e338a077c051081a34e2065c4ff09fa0f1c1d14089806a349402883dd0732017c65981e710b101a60298c7b1a66062c659819b024d018e028805318f611e469c840d1a51016e01a8d2500a200c462e8033199e00bc612805b01ba13f443a83dd185e0e64031939480b703741ee8153185e013a028c05318f60144659805b006200bc62e8c25030604aa02dcd4100a232cc69c80691a66132469080891a5613fc27e86c309d6108423b8d2907860ea43be805a811301446598053011231ea034c0511966014c0958c7a80a300d469280691a5e0f7c695805318f6010c028850109fe055c0658c9b01de03cc612802f0192021436d81371882034c027820b0dda0f0cacf8d28826f014c0d08c7a819701a4697817d18ba00c4695805318f6010c02884fd09f605fc6128d41019219e433a813b1a1d01a60298c7b019632cc03480e901de09ac62e40699a56032c65981370282067c0298c7b0342348469c8c411a660f3c6a0889b1a1e014c63d86c3031a3094064806919c60a3c1a9419f806200bc1638c5c826f032c659805318f604dc62081a10283326c0c08d32826f04dc69c40cb9a560f3c27680cb18ba34e40298c7b0062016c0cf8c41026e01443d384ae819734ac0298c7b0336067c64d8c411a72060c61280cb026f014c63d8479084234a2065c4ed079e0144017805b0f4e50d201ac4ff09f600d409b8d2f0796088c1c68c5d019604dc69780351a66088c62e818b00be32ca09bc1371a560f8c0a08cb302ae512425b8d332b7606046f34141826e017c695413b9a7a087c1d3413789fe13ec01a83c9071a0fec6128d33026e0634659413789fe13ec01a83c9071a0fec6128d3300a631ec0c3812b8336326a093c1851935032e69583fb184a063c699405f80a631ec0cf80599882105469c403580b232cc01a83c9078234ac02f8d288113067c620405f80a631ec0cf8126806b0164659875d006a016e0298c7b008601440cd819f193631046908d1119f2032c02f820f043a08546718d3d199e06f4147930e80b31da401a805b011234bc233805918b902263b386fd011234aca3880d301b23104aaa8c248113055c3b8873102561da43ba87db00a631ec27e84fb01c20f8c0279257041611dc2ab8df31a7a34a44769225011104ae0298c7b09fa0f2c1e483cd078234bc6958d3d1a52055c070821311da0226ac28ce31a1e3bec667405b8eba1c440298c7b00b61c5462e405b8ed200d402cc05318f6010c28084ff031205f46128c9b010a03bc36c40538256016428f8c9b01d6014c692805109fa268423b805b0eee37cc694848b1a5e119ca39822280b7016428f8c9b01d6014c69280350a0213fc3b582231a5e122c6948047026d016665991ab18ba014c69284fd047e34bc1e58467027634e43b4875d0eea1c44ab595cf1936039c8f592f508ee0dac6944053811234ac02c8053196613b411f8d2e80a7016c64d91ab18ba014c67c8c1313424dec0138025003e03f40a08d3d0462075468782570e56562c38682708283268423b814900a633e40448d2b09fe13f427d821d07a217ac2aa87d50eea34e41d28c8f1a5101668d580891a56014c67c84fd09f605044d0937b01fa01643bc872b03aa34f410e83d10bd615520eac01f004a009c62e8c130462343c12b821b03aa562c667405982824dec07e801f004a009c4d0805b193646ac62e8c130e1a016469e82311a1e095cac58271a296333a118c45b18ed01663d18141134211dc8d58c5d0062014c67c80891a56033c028821d07a201642578d2e8283014c67c8c1319660d746878d41113e26fa02dd1ab18ba00c40298cf9011234ac06780510a3e4c2467891eb1966343c697847709da086c1e7805b0f4a1e8c39687db04e648340ea81411a5201146678d3d19c606f4ae34089811234bc296919e81130f740298cf904e232cc04482d9029608c216cd1ab009e438c06e819084670dbc20794852b8e070c214423186ba343a044c20b00f201d41388cb307ba014c67c850109fe438c094812d2356326c00f80e701fa11dc62e82310062343c43c8c831a7a338c1e9804504663f0c62080890db109c61ee805319f2014428084ff0292356428f80e10416326c4d0937b235611dc00f80e701fa))) (q (ReplayFast.packedGroup 6 0x374a6f82630dae167c19d817d030223cc6c781dc8407091cb74935f042a080c123868504025ba406e86d68407080412396e929be098c34a957906764c241018221109252040cc422184ce001a101c24729be098cabc833b01ba080a10ac201048e5ba406e921d1b76537c1318695045a0f942b982150dae527c1dd8007044255e463b8213067508862cf82030675085e11686951192220210ac3e5289108460c281710f9e001a105cb4f008d08066dd820b243a091cb748211048e098ca6f8dbb01ba1b34100833b0416000c10a82030331085617792fe8423226c1084213899a1382105cdbb048e098ca6f921d01ba1b34100833b041623cc0ef91ab04061a5432a8103119223cc8fd817102fa00ac1bb8e3b2dbe5db2105cdbb048e098ca6f921d2dd21b34100833b23f6082ca7f8211a6be10b2105cdbb04c6537c06e86cd0402091c19d91fb040606648d5963700e64cac71d420382ea1382100c32f05a20b24a22807910025d2a0fdc1512c6d078e71e8d1121590776b6292c103e5075627d84fd16d50736452970c837b005c5db419f8866445a0a2c03d18623bfa0a1d3e11f4e473c0f988a30b6e186c31093a682831314032413f87120e0ca0a413d8bae025a09dc37b005504de22e837a825718cc33f40ed8d2603b2093c65505e50496346938a821b1a4c146410b8bb20b1207fc02903b9030e21280c281df192c15540eb8d2e21f2073c0290645038e1108a4281bb1a54a1940db81a2538a06ad3d523aa089c1dd80d10bba10c414782011b2e01cc66640cd81b609f2065cc310e35030e06a827a817f01fc29340bd9ec63ae41818f4a811305c40154083832201a62c3819880c7302400e8bf080bb167c319846b0cfd014e094812d08b603f4613404780a6011c7be80832125011e02980471dc6017471180bd034203fc6e3405da12603740298dc7019204aa029c0531c46011c7718cb7034202fa029d0930112422409b805d0112108483e841521064bb4847818101a63cc40c68dc700c6014c02e80892112030c74880471dc601a407481330062010c379839306d20bea034c20b01960554027406381a651b2029c089008e3b8c0618e91026641e4b5b83fb00a50176044908901c641f40618e91008e3b8c02e8f7d03363cc465b90731a22002c06681cc80bb423c03480e320fa022484480c31d22017403196b7008e3b8c0e681a10196226c71140e380ba030c044810b00c7022484480471dc6030c74880e90266351467b810d079e0f2c1e983c500c61c1c8419079212a41f4a428713081e04941198fef060641cc82581e311da32da02ec0892112011c77180c31d2203a4021909308f241f4071805d2ab2049a02ec0471dc6030c74880e90266038c08687110f4e0224844805d0961038e0449089008e3b8c23c907d08ee030c07196b6819b083c10a8fef25ee3f32044c0eb2106011c77180c31d2204cc01880891efa32dc0cd8f31212641cc688800b019a3344243907d01ce09cc386839d05aa45bc71a40e7843a086c0739094819b011c7718f7d20e632dc0cd8f311a22002c995828f1fde083c849842120fa03340618e91026600c40d78e35222a19ec86d40e78cf6412a044d08f02ae03ac84180471dc6030c74881330062010c0c0818d1e62371c0d080c92126388c83994372476226c83e800b20960f0c10d8089241a039c7e6871708ee03bc09240eba95a011c65b84152125030e06180ea826f0f3c09540ff82fe3cc2075c0471dc63df4847818503363cc2071d2450fa650c4a83956c8187062c84740bf81c63cc202dc2a326d1011e84980c301fe412c0758f31017e12246698e91027a50dc83e80472aba420c02d80e70e16371a02dd04b0422086c10b8fef00b6408a073c20325d641e205fc0c3017e039c6e380c9007e420a095c415210502fe05f8dc701cf030c06ec18d211d02fe07f904b211205140758f310186052406e907d092604ac1ca958701ce3a4420690830216014c1fd9079017e032c379410bab3e5ada06ec0eb1e6200bc07f904b211203744c786fd2ac103760758f31010a03fc82580c30292086c10f91ab0196408c84a80dd0d56420a07fc0c320e6200462140f3912218cc07f8225137e323c63b95a081d7030c071c181211d037683c96b72179030e06194e902163cc48258f7d01ba03ac976908901e6050c06180832b0e3a4420a853b06ba408c0718f550942425410f8d628217030c8f540ebaace03ac669810b20963df46a28191291210741ae8c6d204503aeab395f281bb030ca7480eb20fa1084075907d026e42240958f7d0186020c29d958701b904de075907d2ace3cc47be819d0842388a075cf7d01d6559c798810b209606748a38e2320e6007c482835d0015042e06194e881d7030cac39089078a3df402380c3010653a406ece9121120374b5b80eb0197412c10b80ca81d7422474880dd2d6e00c47be8143241a1c34075887728421a12075c10b01ce04ba06ecf7d0062412c1ae9023028649748258211042e3fbc02dc05b1f99030e7be808308ee1224249908920fa050c02383c523563a4401880c3209603ac06e853709521e8418b954e8197032c7e640eba1120f140238f7d02864bb471a80e3a0963a4401890891eaa038c84a821f0dde4fec3ed96b72d464a6c28585e70ab1037687396b68187) (q (ReplayFast.packedGroup 6 0x5c5344251802e2f1a111c0171651087600b8c008423005c55341c9802e2e7a0e3c0171751068600b8ba48327005c5c24177802e29220a5c01715f904e6063928882032624ac881c881ff166cb8a40fd88ba117c48587e701fe00ac05481931136027a07bc2d1005501ae00b80f700d603f4082908a81ef005c3368693020203f408280f709921b0c44894a71136526a07bc66d01fa04e433c80f722de456c00b876f0d26150c0828e451d1e005209cc0fd0d2633d41c98eaf0445040600b80f70dad01ae00b80f700d503f600b80f70dae05d441d86c3222103e607c8edd02663a2a07cc1391c9503b61d680ec81ef03dc33b80f901fa05d49998339188a548a07ec5fb07e2323207cc0f70da61a4c33686790cee03f44398103115a005c0828cf501f20ef4b9a94a681f3005c012810519ea179c9ab80f902020d34834907120d63b6c74383cf019e087472680430062504c285950507323f22080c69312ed03f607b8677106203dc33b80fd0bae548a07ec0170da60d34082867920d603dc83480fd19ea45bc349931d0bf6180446383bd029616a47438f711db61b9407484ed23ba52cc947906681fb040412280fc8203005c07b867726664c740a58cf5077a041436986930cda040c080834d294d04062d3859504f2529a07ec69305a6318c22e890a81ef005c2ff85f907e203dc42b810481ef19e407e86d31e6a001c336869318f217fc2fc83f10b520c8c0bb834f1db603dc63184c5099a084207bc34f0d26071c16980f702021bfc79681a11c3905de07e86d31e6a19b43498c790bfe17e41f885a91516094c128835302ee00ac22e8c630666529a07ec5ff0d2617e41f885a90da619b433c8c2301da071c195841110ae0b4c1a78e1d020203f496e432b802e0414199910081ef0b4c07b810103210c8e3698017088e1b5a145c0170dad084600b85f51d4e46ac0c895111aaa084436b90ae8423558c108828b049652549008f8b2e490a2e10894892ac60c8c1458b4b0b7a0994307883f117222b2191d71d2ac50c5e00b824702561b0c36b8b9b2dd103fe1bc845f01fd0c0e00b84e085fb195408683b515ad0abe0d784f3243646720fec5d9055e07f217dc18b02fa136a179c01702462b720cfc5c9033e17b2176d7e100290b9e69b892e85c708a4a2242679eae3d94133835d20250b868b7915a85bf437c36190a085b3132c42542c786a625c41a742c589c6507a158cc6322fd0496227864b02490aae16181f50b9e46a2149c1af04e50a4642396e302ea131c2a2428d9eee0d748224281829a315213ed59f287909ee1cf853c803315243cd87c50031007e012801f0206019213bd1a1248253ea139c2c308a605949c4871f179509c61f280e1009d09b682386c3208109ae00481f084cf0c3c1ac8f5684c3178c8d6423f967a3b62119cf2b1c3206747b54067aac65474033422b879e569a108c2ad2ac5049e018947e81ff0fdc01540dd824e03fc1158ab904222ab406e8fed159908c60b2834119b108ae54a9379154503fe07f8ad084232a8c56181af1586084456784a1244e4d6455c8341068a2a0c9928a16824f005c56740dd81ba049c568822b09ce2ae2115c12715a203742748ac3155a06bc4358a948423049c9f88ad081bb2b0c0938ad1233603743678ace81bb049c56885af035e03748fd8a8306822a5421c917681bb084455c812715a2544406e834a8423049c56881af0b5e20a454191fb137a344c54a4127802e2b3c07fc0ff1506049c55c817522022ab4551875112da2b32093d58d152903fe54a80ff2252203488296e727925df455c89bd04ee2b3207fc647154503d62fb85fd0b5101a60308069259a01840348f69188a4612034c2c9224603d403480ff02ea06148da40f580d203fc0ba80f50caa175494f870108c20de466b40ffa5a6013408a812709660abc1a9406981fe175416482110d8e458412d94f300d10846164916104aa0cea07fc2c922c21b44164916101fe09548c240ff81fe049e1a982b1024d03fe164917f01fe1a5432a8d1110be4c2472040ff859245fc73f93091a223902060c0c11acd035e34a840b01ae2a2c09e406180c201d618e811511e50186115831b00c215c434286d3059201f403a80ff269223cc0be821084571124223804e80c30b241f1806122fe45840ac822b0892013a030c1530caa08c4304806084630b24891824707cd089e74b82e11fa103ce0a580f2844b4a54aa582830b7a3052111ccdd0731006e2c6801a84430cd4a65420b852252241494203848609a42c8891a8257019c06c915b025657842e095e30442522c123833b05a2019c054802b031a005c31980d9040651c434180d9036a1b5c71991fb01cd080e1059064825704ac1109323048e0cec10a806729160b44054802b0c6618fc101807902ae5114341852107de0dea101cb9b00cd04ae1109323048e0cec10a806704c2522c16880a900560634101869506ea0964622812b0d823db210ac155131104ae12382210676019c2cf8215025508860bf80668407080c0334215845a09b2101c17f222103760ba883a80cf091c06e96e90402080c90e8dbb0dae019ca5695930859080e90e8dbb04060854110889b0859088612394df04c60854abc833b01ba05d4432927e842b091cb7482150402037436b8e34842b080c10082472dd2) (ReplayFast.packedGroup 6 0x394c0c58f0c89bf08e42e88626801f45ec1b0823d0362003a26ed1cd0dc63e72110d3092e9a26fa001d1650006088226dd40f1cf6005226ccba3134237da075c0eb1449116632486451451100e2a490fd236e2482197c34f1ee10bce9b382f307a20bcc410878f05b24c340a542f3903e1b8c49082d985b229e2076c32f1d862b940d780ed02be4d640f940ed81da2bbc1798aeb0806475c7ea4403865e3b0c201881f0dc61a72201c23b065d0bce0f9832f0c8e03b457788452e110b6616c8ae701da2bbc197893d0f990b660768aef065e0bcc50f86491d865724575803d039650943a08743220a204c16c42f3a74a03b45778661065e232c6ee95af0a8e2bac2d78e6d23823b040f881ed053a1794b8d42d98d3615d48a6423b8c8e07ca076cae501da057c19781af04760b64575423b835e03b40af832f10822b9c2d9977b03e503b611d8ae309d203b211dcfed15d6139422b82fd047503b6076920715d508ee1978a1f28b62064374823b15c90b660d281f281db2b9419780ed143e516c40c86e904775ef453c40ed865e2b9425c81f306064dcc406881723ee1b9c2f081af23ea4ab498f910d0866127c0af83e909d25db421691072b3e034cbd2893a819b1a0c01c867c817324bc1c7809916320d049e38815101a4504560838f01da026458c8341017229748d1939f046a16240668b6081db0e3c04c8b190682058204cc0b914ba59cc5b080b914ba0264030838f295e20c45f285472f1a24ba04cc0b914ba2fbc14580991e722d845f2892f071e5e34989854907320ec45f540b9871e0d140b0838f16c216dc1a286490d36205c3738bdd01722ee458e892e817302e41c78345008e0c0c83680ed0cf212d425988a5062e1d6a05cc38f01720d140b0c28b008d02e64978b1902c208e44fa838f068a19242bd869b102a1e142c4823b03962d842de838f2f5a02e45f2883117ce10cca61423b9632058411c89f5055a16f411a826482c32c648bd838f068a1924ae040ed81da24ba07ec2bb2cd503b65b08bdd035e03b458c80fd14ba232441b845b08b205c4026865b189a2f9494696e081fb2d841c7919d10321ba48998ac081db0e3c8ce88190dd220348a088150f0a16dc2f3834101720d841b1830f0d0619543298a5d17ca1c6498889812f1a0e240b0858929b2100a066c5bd295e4ad45f240b9871e151c2b48ca8813f3c2c86a90e48133011c1c7809906820d140c28b1914ba4b5c79c81cb17ca24bcbd68b6081330d041a28b1926462972043c08701325e2a043c0b92402169cbc5406b85e60ee2013d5fb18aa009c2d1976a807319b4035803901fa19e404384e7000e08ec6118199032a0b2c05587e701da22a2043c06b007203f4349867705b213141788c61010602ac05488a9121e2634043828b0b7a132c2618264810f139c01cc0fd00d60c6c349866d0cf219dc26c86d3010e0b6400f9325019a31e401c863f099a3a9c360809f09b60bbc12c819089b75c2c8b0409f8d261b04aa58c6d013e45e4af340398cda01ac34986770cf2136407e86d3010e0b6400f80cd18f24c9418e82d518c60bc463084dd2dd60b2c0c3890f0072098c366918b1a220d2c44e83bf131a36646f08e0f1bb61c9c6ce8e0d09af086493b40cd98461ab447e408786360c7499284d7010e523412281df2bce458426d8197019a491a26dc18322f200e436644d981fa01ac33c84d92bd2043400344d98cf201ac07e86930cda19dc16c801f09b2308c356941e89b34c94145869305b225dc1a98c7909b20bc426e81870072098c257951d190913662668ea6899717ec63644c38b3a31b4999438b888e0e2a127cb971e5d08ee349887305d6115c003408789ae52340ef945722c2587426c40258d26021c48740218042009431a40fd87e201ac07e831d173648ec0ef826281fb01ac18e869301fa2e6c91d889b0302098c67e814105e1027e1a7834b0d860194127809e81fb01ac18e8693173648ec13182ef01fa0bc200bc0170475084e00b82128977005cbf54063802e018a041c017010500ee00b803a820b005c08244b1802e2452057c017015d12be00b92ca895b005caff44a9802e185224cc0172149124600b8efc8917005c2c34489802e410a241c017132511fe00b971e88f3005cb144473802e586a238c017283511be00b928288db005c942446b802e2fca234c01712b5119e00b895688c7005c4cc445f802e302222ac01715a9113e00b8a88888b005c55f4441802e2aca21ac01713e510c600b8a04885f005c4d94429802e27ba212c01717f5107600b8bda8833005c4b943ff802e25ba1fdc01716150fe600b8a2c87ef005c58b43ed802e2fa21f3c01714e50f9600b89e887c7005c56443e1802e29921efc01717ed0f7600b8bfe87af005c4e043d5802e2b721e8c01716410f2600b8bc0878f005c5b343c5802e27f21e1c01714190f0600b8bcc8773005c5e943ad802e2cda1d4c017181d0e9e00b8bce874b005c56c43a3802e30121cfc01714110e5600b8c108727005c599438f802e2fc21c6c01717d90e1e00b8c0a870b005c4ce4383802e286a1bfc01714ed0de600b8a4e86df005c52d436b802e29ba1b4c01716ed0d9e00b89de8687005c5af4339802e2a6a199c01714790cbe00b8aec8657005c5b94323802e2f8a169c017140109e600b8b6c84a7))))) (q (q (q (ReplayFast.packedGroup 6 0x91c04f80f528e2456c08f812b055a18140e9d6712d1903d62de80111306091c075869501ea19d40e9883101ae042c41f41d380220094b4684f9002103d6012808101ea0c0c00340f580220094075811f01ea074415695c50d2a047c2de8983048e060c0c3883f00524774085839701ae136c883835b18be005207ac983048e1a54b11968d02e20b3ca0586ad1bde00ac1ba80f4836f111cba8411f848e16f44c1869509f220fc453810b2d1903ae012801101d6175c66b84f908124b64b4640eb8102028e18190ec813f0ad493440258022027c94f8025066203ac0be817f03024a7c2ea92070da606dc66b80a32dd2085463e90e708120772075c0250022027c2ea92070da64a7c0db811f09164c1a012c011013e020407585d50da64a7c0db8303004a065493792fe81d7004404f85d50da603ac19d86330b7a1eaa0dbc65500d231343d585952cf1047e040834514a606dc51b409f813e0204181409f813e004404083451306047c5298a3703b2074c8d5819502ba2cc400a41d3868a004404f8983023e02045298a1503b2074c033d1fb1c76019c69141d9942a4dec0e991fb28ce04aa0e9ca3709d22934972881b02461eb477486c308f9047e04f80111306047a0b5c2df21c1047e0408345023e05ac6628a5908720aba0b5c11f068a05ac9bc8a3a82d7047c2288011068a4dcc409880d102e48e48fb86e702d610e450881af255a4c9c25e9799093e057c0ae937b09d2125a0b5d3732eea205a08fc08100220d142cb865702f2291a04fc01103b205b40b8815d03a6195403a80532d4e027c3e788f92bce4b5c0b58e7103065474a2f94770bb64aec274842c813f00448b28f3911921134b53808122da19cc08f823701ba000432281e71d961b0c04f41e795563e440af411f8102047c0f3815f16623e443228b8083cf2ecc5da89ed0f822ec208fc0810022199c0f3811f035e5e6a0f3d5270f661c8c9ef41d9a64600420e9c0112646004479c8655002201d402996a70102074c8b286c303b248eca8e8e3a83b31b0c18b82012ac638ea0e9c15d11920054323928d26a61a64865880d23ee12fc16b8b5682d74c8c488961d25ad04fe0f1800a81d7091c00840e98ad60e445f34081802205d441d834501d2020407597c3027e28dc51f81f309ca1b0c0af84a11a1504fe07580810022211c0ba883b098a0d1409f975d149504fe2db801102ea448c31980eb010203a4423883b098e0d14323919d102a1f2409f8a67019a151c3cd8a6b232215a42e284ed0d4d04fe3f4801081d74c94008408180224c943598011108e05d441d84c70d2a0d14b11897701021f3440f86e301d6467400a8c39148d03ae0f99373147503a624f8011108e05d441d84c7068a5f0c99180e901d604fc3538c4519ad04fe24f8b7f14960a6453387a9233903ae0ba93232f86131c51f84e50d8a000466b86a681d300440ba9323068a020433087cd103e1b8c0748a85146d03a68ce8a85002902069918a130066074450c401183ce03ac1a08011010202e457f937905b10206040892f2b1a0b62040c6471f4e00cc58a95af162216cc64893a71196197c9158b00806721149b940259ca23eda008c1e7068200cc591834101d6079c0088025006656bc59585b30d261954a5088130f1e0b649868b0d169231a488084e3184609140b78f93017d00ce0128647002203ac1a082d90b6e476c46588b10d262d2463483b70a11009600881e701d60d0457f95af15ee4e7416c82f323ca3f54578401183ce03ac008828b0d26143c18d84748023079c1a780eb03ce14342878693068a3bb400880250066044c17540338d260bc474b831d0caa45847e882cb1cde19f47fb950903a65ebc2b340258caa19ec6ee8c5721620bc474b8fd1073a0864386872b03b21444895909a8023010c07581e70682143c1a2845708ba009417785171fa24cdca17867b05b2346c0198f8d213642c49218135043214440088b2715ee428c21e813e804b117431f84b922c23a5c0ef839d01d21f9c01287071e6e02040b5451781d6195433e831d0682079c16c8d1b251a4e7428b8f8d24861aac9bb8b23163e4cec540451791da062c0c492c08a1f19544628833069e41541ac83571f1a002c02e8c2322fe0bec99b92d48a1b0a2c0f3c80f03ce0d0458f81af0a1a2c7c58482d915f65de48ce450d83ce0d040758459162a0b649bc8afa88b31954185cc3f09ca0b344bf82b7876a04320f3c34105b2079c15b80eb0caa0d0413584390b960a8400a919d2372204c2a387491bba2c6c2a488cb27aa58e43ec8a81160607b4187830a83cf03ac1a0864703ce104e13582d8856f0d0416c80eb0b5e0d04135852b0fda1b8c8ce970903cf4e749d28ddd1196151c29a8a7a81d70d141a0868701d6143465685af05b20fac20981f10b960a8462c85f115f21fbc3f6861b0c2e186422c86450c8e1f448e687810fc2170426097b124d608d40f380a106fa09a45f3943d056e151c46580bb2f265584a3c887e88270d041a280eb05b214346568009082600ea286c341068a287c286803b06820d14ac680ea8a1b0d041a28a2706820d1407581af14424c7c7dc8a228a1705d4181412589f60492284c245004914060d2892e89ff011c76d86c31dc1137e1a085d109be202c40686170d3913be23b8123231113b6472912889c3) (ReplayFast.packedGroup 6 0x115c271897f226e345c2d040a781c606bc06380110c8e1a7440c86e9014e0d8418788170dce0d8c14e84f1093e046c0a98691018e004402386c3201a062c0c08e8f02c25d7418141618c6218fc628967a82a7046c05380c70022054602386c32115046e063801102c1029e08d80c701c6191c008869d102e1b9c0d784f109e641bc0b080c701c6191c008869d10321ba40d78363019e0d8410d84a5094e20348a0924912a6253c053874d02a22c54353906c82a3086c18c82390e7d046e06380e301d7191c008869d102e1b9c0d784f1094e13cc40c86e906c60d8410d80cf01d5046600880c681df00449e340e38236046407180ef02c5046e5ec80ef163e04644fd8239018e0044431411981de2c7c07180c700224f1c40681192282178c08d8bbf2d5a00e456391c502ba15b4531831104d9046e0778b1f018e00444088ac68233031c00880ef163e592c5ec40ef81c6031c5b2919d101a47dc3f4912717b1038e0638b65233a20348828bfd0f9a2b1a06dc0fd018f03bc06d838d01c60e4c0b2811b084a031c0e38deb276a0e543d986910e4648cc0d794bf03460f9c08c937f05ca1b144a5834a81df036c1c680e307260594212838507460da41f588350b6a1ebc3d687850f1e49540e38451225e22dcbbb838912be03bc25286390432282c21d927682370544071839301b60e3408d828b02ca3cda0a8c15d01b60e3406381c71bd656641ca40e382a6038c1a4839f074a05441f3842501b60e3434580c7038e11443279393070e073e27480d082a7038c08dd599018d038e08d815d01b6038c1c641518236057406d838d02a2038e071839482a30b2432a811b02e2031cb538c27094613a4415919a8237031c08d883707cd046e888811b06920e7c1d28425035e031c18881510d86260c891948b12fe5b3c1da8387041200ac0fa8fe301523d3c44d8e3882a3046c96980c68237444421281af01b60e342318385072a225437383a506a64e3c3e6866104de0f9c410882705760c443a486e923d20c243c6820f02360da495684f3079e10ec39f4135867e4c5206dc0c709c604d41ca80c708ae036c1c381530726475c40f911b10461e140a8839f0bca44040ae83f10d2608dc8e285070af6162493283a3039e10b438480b7076a243c08241cf86d210cc1fe8389038d054eb6a80c682a3031c880815d02a205d41c94151826a0e5467d83a4826b109406381af25a600e41f891012b32139422b84d502ea0d2c7bc900d015e0adc8a140f389aa3de2071cdeb038d031e06383a481ab12849e840c7874e10940d781230cce1e540e340c59ece3d1416d8f748167197c220405982a61472014c02f016615fc7c6835920aa00a40c3818300b20314b72825b05fd03160c181871ab605bc4df8e69215e52242698c6c805315fc0148199018a132485740c5818a02540148059016600bc6ad9063111e42bc12e80c2818b15fc7c6835920aa02cc32a8d5b19b500a62bf8f8d1b9603141ac90550166195416a802f02260bbc7e88029077e031c0e78ff7235625f409a8eec818f26fc734402982a208bc6ad8dd919b500860148020816703540be8059018e02ca06acf8d06b2415406a81fb0165035619a80c7820a36ba059ce97005e02cc06a82dd045209740f59055018e14941de40c780b202cc008833f1f1a03060d783d0816715fc7c68011035e0f8202ec57f1f190166017805920aa0d647c6805d26dd0166017916502ea0c8474b801126de091c1108eed00b23f4406a83470419016698e815504b60b8c2118198805f002c14a8dcb049a490c7c680e32152356c8ad8f3501a6428c71580c10dfa1be437d8703053214ec00580c7005e02cc14f90c100b208ac07984e0853319bc14ad2431f1a0634856424d969e4152122d1eb187a5b42113d6c505d908567ce892e81c752b499b959302ae2e6c33c923b01c636ec90e90af090e10aa100c011078d079e1d483d5078634241d641e1a476184a0ecc3b127aa12da0d3c0e1034d038e33c8157036a076403b80df01b219ec07181e10d961a440f382f104c5079e240933683c308044b2925681c7037c06c865511360d3c1a9869511924e3c164824d02fa040c0b889271b760a540718377260507668b7947081db00e44249760802f005c19f80ec834f037c0698e66827f004460b411f87e22a2a07ec011008d0356113804681a3036c1dd80d101aa116c24d812909624dec0f0400f8622003c07e40f580221374b73881f2fa9010640c86e9102e1b9c406871d220a204c3c78647002206bc7d1977d279247d41b08363094e129435c80cf0436188415396590e7a010439f40eb89ba1ee427983cf01021c8c32393c726f2204c221878f0f1225ec3788041ab4e01040d340999032209c88f40818f6620647ce4025802200949b8405fa20205749a1402590321ba4bde4011823e03ac1a2802502ba004402f8ebf2b1a28ea02fc3450102047c00880eb01e9009602f8011823e0094075808100220d1404c8a67147e05e453a405f823e03ac040834500be03d66628a591872294a02fc011004a588c4c1948b023e1a541a2805f01e9047e0128011271e0094075828b0102047c18191b4823f0044040802501d60a2c03a816d0252047c21f92d6823f0c0c0be8fb706b604fa07ad58d0c7628e450885b312b103ae07580250022)) (q (ReplayFast.packedGroup 6 0x15a0d3c1a700ad0e1e2658056870b130c02b4087810e015a1bac38b00ad06de0db805680d301a402b409f813e015a08ec11d00ad01f603e805686e720c402b43698bce3082030c06100ad0d96483805681af035c02b41cd839a015a1b0c85b00ad04f609e805686b7179c25d4349907a015a0a2c14500ad0d1eaf18056868b203c02b410f8bce043a1a0ccd700ad033e0678056866b179c40e4331a036015a18fccbf00ad0c669008056862f339c02b430991ea015a0e8c1d100ad0bfe96c805685e7179c1ec42f18c22015a177ceff00ad0bb664b805685cb179c20242e39916015a16fcf6900ad0b6e2b1805685af5ba402b42d1a706015a167c94300ad0ae68e48056856f5cb402b42b58bce1dba159c5e726bd0abe6358056855b31a402b42a998ca015a153d5af00ad0a7e45280568537222c02b42998bce38ca14bc8ab00ad0a5627c805685171fdc02b403d807a015a13fc86d00ad09ee626805684c30ecc02b425f909e015a12ec8b100ad0936be5805684974a8402b4249ab8a015a11bc84100ad08be41f805684575c7402b42298bce11ca110c97700ad086e4b680568433481c02b4217aa46015a107d4f500ad0836a858056841748ac02b4209a54a015a101d21700ad07f694f805683f74b3c02b41dd9f7a015a0e3c55b00ad068e2b480568323179c145416d8abe015a0b5c6d300ad054630280568283180c02b413b8c02015a099c5ff00ad04c62fe8056825717ec02b41298bf2015a07bc5f700ad039e2ec80568197175c02b40c78baa015a062c5d300ad02c62de8056812b179c225408d855a015a036c60900ad019e2248056806b111c02b40038bc2000c036803527a6260c094945f28ee519c03387e900ae0234a8e809b078a06bc04a409b81fa00443618e20812b0d9c21c8c4b1f490236a2f947700ae4c8c3179123291602c415c88890b56097412f8191020e02340d780c51f9610e40128366811b0f144dd8011279d01fe16780f680db1fa401a83030006054403680031306019c02b979702564d7c9bd86c302d63c347e5812309d203f4214406d86b6000c00586c3207100d61a48003806a023402b8067222205748b297c30d2a178436486cd01ce4dbc168863f0c66091c19a84e900fe499400091eb0196000c14e82a918da0254341831f28464bfc098809b035e01b47d0827f1ebe3d0c6d68e5f1bbe366426b409b87c2294c51b938714bd01b60d78f431ee23aec72f8e6f1e99000e00180c6806b023402b8067222205748b297c30bc21b24073936f05a218cc19a8035027619dc33c8133013601b413d83a082674dbc168833500ae44448b2869500ce5f0c2f0815d0d9a039c0468035027645bc8ad807f048e04cc97f8c6d010504ee366936f05a218fc3199165048e0cd434a805709d201fc93280010d06025420f817f0405025603f82a902820a6c6eb8095084204ea0a0c27f22e6566a046c05700ce44440ae91652f86178436680e7048e10543b7911d018e0a6c159808c826f3dc49af9068806b5f0c2f086c900ae00d420e8ab7128225140088e83062209b4409881928ba19dc33c87490dd206ac0d6907120d64ff4a34835e806b015c033911102ba4594be186950bc21b34073936f05a20cd401a83e309d201fc93283c919aa11aa01ac0110c9200d49cb8a9303ee56640af40e78162039c1e289f113ba00449cb40e781ce26e4012843481cf06bc0738367087248f478940e782f200944db40b1936210bc4d781791359000e9b7863f0162108419a82d1005601fc1bd8633048e000cab1820b07425324b4e4003a6de18fc31982630006085c341408d866a4dbc3199671074215949879225113a02d49dd406780ce5444137813700ce050404680e70d7e459454c833526de260ca2f805709d201fc00091911541019e1378141011a04dc361946727a6260c094850b00cd02360a0826f27a6260c094813728ce1a54991912322221b0c0068633011a16e40c840e782da0cd40b880e70055050602b82a1028105863358908825f04b40978073052d05063f481410606409a0a0c1370fd21b0c1819038826f466c02b826f026e0a8400592d30c5e015c000859f224504de1378057026e195446485050d0219f4187854705424b4c0a08057054206bc1b287631e721f1c23c960882a70c0c71e4141ade6195402b88c90a0a1a0418e84d125921a5408186c52bee45b41b98303028210ac9af8e3c82831cecab18415189e080480e413784de015c48b93d31532517c02b817528ee13a4000946f21ce02ac181963703b904ce1178ce0824f0cfc9c241198266049a03ec07d03f9007e349801e821713340a040cf8496042a063c34904c1029e0088ae081230fd409b40578232024425c80a7018e247448c8153002a015c11b84dd004a1d843dc8363148e4b1495684f305920c3c1898315079e033c8bf93fb23560c0c76f4153814e046404880c719de2bea06dc01118510246048815301b61fa4145411ba7fa1d14bde4091814e2bec11b811b02a61a4c04880a7018e2e0c008812300ae40545238655048213fa08dc0a7069e00541458091046e029c5c1812309de3bb48578f8d23d6092479b4091814e24bc11b80c7014e005408d8091004a291a048c0a7018e004422b856d1192057457d91c5246620649f6809082a7029c49740e385a2) (q (ReplayFast.packedGroup 6 0x1c61b086930866178427383f12eda543c08c947d26d6258c1db800100e25d74bb296eb121e34440c38039272a04f40dc826280e30d84001843309ce046408080bd00e204141f8976d12c60004b3f959f187a093c0c58e8e80e3139c1f8976d0c620d844b18001019a14e49b580392cfe18fc2f080030d260be4af38259021601c40b140bd89ce0fc49b584cd007220141b0800309ce4dac2f0950f12c61334082800107e25db4acf83b70072047c8838631019a14e4a3e8d112f82561c0c1901f017a0d7413640bd917e02f4549411f82e605f412b81052f81046608f86310231047e08f84e708661784a87975d026218cc92496af1a2204f6273836100061a4c2198c6f020a3a12098d76509ce10cc2f0950f2eba061c0b796eb02624924688813d12020704131413d823e04c421984e706c2000c1f8976d0002033475795b882631a4c320411f86c2000c27384330bc2543c32a81192eca5d740c283f12dd65db4acf869324925abc48783370756000401c80cd188e0bdc28d822c823310cc273836107e25db422b845d000256e40664101802a10e40f940fba292007a07bc197032a558c0dd4041802201049e340f38322011a06ad51d24f9033e1c483fc816f0d841818f76814f0c0c07d409b81da226c00d82f2803f1a4407b8003019e004406a816309ce5abc08081af013619a47bc83f1003e151cb7784d50c7e117493282b301ba183438480a7016e0f6c979881500561f24af7870e8137033c06a84e7020200440d7809b0c6203ca04dc5e101ee000c06780d502c6139c9248101002206bcb57803907e2007c06680012f92467c23b912122021274b7783370726308c7bd8f731d72026c0c28187021a07147a483cd08220a0c72e8da90231040600a810101ee033c06a800302c6139c9248a932d5e00e41f880110d22499406e978d0a922b144b187d92c720914318828f09aa3882080c0f7019e035400181631526467440a87c907e21a442a3879b24ca037206ac0f7019e000c06a8a81156e59a400a40d5819e004407b80030d220354acc811f0696040455d85c7152210e4201879d01ba205493285c107d206ca080c17904620b6206ac1af01aa08c42808aaa81ab29f40d28a7a819f03dc00183e3089e033c1a581632b320352067c0f70006113c1f18691027a11141f89265019e0f8c19c843912c60402067c69101ee0f8c001844f027a11141f8813109ce49942f080cf01ba0ce41088d4709322c1a09ec579067104c607b83e30006113c96996af01ab110406a844481ef07f40b582190d2202c407b82e3048e599207bc16b016207ec11b80dd043213a41b0808d053e41ec08e82950812093407b85472df204c409e85b500ea50a495d815d039605c49c3844125ca0e0c3d7864d29a505c60b884452e8e03720b8c17103a60dbcba38a5483a70aec1889231086a00944f8417187da5d1c5ef413182d602c40fd829f011a41ec10c81fd046e04748ac8295027a01d4126854706c207540988a9113b628d495b8b5a82630864274815f00ea05ac08e824d0a8e02c411b8171067204c40fb833282e30fa42298075285218ec95d815d039613043d787c92bd603740fb8a38827b096c4c188968263048c23e87ad046e4b9413c864b03e5035606a821081ff0234b8a40f78162083a06bc7ad10264f1c10a40cf80020642043ce291d4e033c06990af28e206d40c8807b01fe0544334816d01ee04c406b8637027a021c24d841b1b29021e31f863701a64bcc04384270e123aa41d040ff81a6456ca38967b01af5b4418190aa819f034c85794710816456c0c88141026618b4110813c811f04cc06b407f811e001e0b580b1048e1a544c181d304260b5c0c3807f01fe001c0b888a7052a08bc067968c82e3126c1438e3a81ff091c109834703a6027c0ba898302d619e407f84eb201903fe05882470d2a03fc46e407f8d2a05841238213068e260c058869500fe03fe0ed822e80ff05c4109834703a601fc47c898301fe1ab40d1944481ff084c12382d7030e074c03f817102d61a5498480ff18de123c7d9906106ba40e207fc34711f21a54b3d90b7060203fcb46407f82d601fa109c295011a05acb4641d3848e027c0b580b11e32456ca38808d02a2074a07fc221011a03fc2058372833302c434a813d01ae0bfa081c695027a229c8fd40fb8002448400084e9000603ec71d8691000603ec69197610cd6040a07dd1ab032a03ecb72417b8d86064200dc01b21da006c8cd8e150a160d3a03fc50b000d006e8b4807f0036023e00181908037006c01c8f35011e04a61818d22811f3cd401c884920c605ec047846105d60c0c0cc401b8cf2126c2078407075e104403f867727aa00e40c880031e6a0d2c0068d951b5e542400d80511139040606e845506720064108407f82d60d3c123866d025204cc033803506ea01b420b85a907e60fbc03f86410202055400682131c7504061f783f300fe05ac6418101090a0d9419e422d845a349a1cac1c71bb90e4e22b96fb29c9015e0ba80b100ae588a1c8c24305590cee12388e706750dde0f681dc83ff4404271817311b1022634a865502060b2432085df269a14fc1bb81ff01110e3612195fc87170ce41888332839f0dbc18884448007179c00141378bce04da08fc5e7039d03462f380d080af047c02b41e183c2) (ReplayFast.packedGroup 6 0x10e41dc8381094252f4993401787ba002600c83e300120f24091801700021a442f084e707e209140b1919b0d9a00e401982b300360e6c11f91431daa0d7476240338bc2139c00a83f100e21a44005976d2b3e3bc41c4930508d5006e1599265002a002c2358d47071232e42088eee8033005c03880090d22006c1f88051056604b42f084e702c6007c00581af29d6064c98282511a8e00641c483c119720ec405a80948037005c038800924920d2c8ba96af09ce543c00f8039048a0a3c4f340178012005c20e8445037a11fc0198051025a006c0008882806710740058439000200cc86c87dd213d00ce0de801b894224ba00bc009002e0fec00585790791005e00f800b002e09ac161866708a6002c1f5812302ca2c4c13993890f661d1cbdd40178016005c1f5801b07a2059413b401b8b6210e48f192e4802f172c137844f07c608e411481d680135dbc00b8691001600242f192d309d256640258033009a1954181806100fe0acc0288c1b0036418203fc65520b219dc18d88910136321479e40618d22002c2d8843902020f7c00f841d08a213f42e38665234a1cdc11a864b2c1a11aa026c01709d200cc96985e30016002402680610872122420e9653020101361598051009a029c6cb4061806613a4969869100c245bc336915b112204a40768c8480c30c0c82c404d8566014415a841102ce08ca019c4e925a6440401c8393076a0434082826c802f007c23b800b0622005c1f083d10caa00cc185841c80670c441f08015058610641ff8315062616c40b296970f5e1ecc3e39233238a1fe41ab82350b0652dc2f885ef08d610f4b41912e802f0c440d780170066002c21c8137069611640bb896304860dac00c82530b822982019c4e508ae0bf40574017835e002c21c8311061e16c400b8357006609ac2e58e88806706bc00584390b6215e41b78033274a0fb42e38e8880670c0c49781af001610e4191801907da00cc46990e1214205ec7c9403385660cd417a4017835e002c21c83031eee0acc83f400b801600cc160869100c2057c00f8017009a0b64161807f06ce178c05b838b129607cc2748d47066e04344968342816f00cc1e3804d05b2002c160801f002e01840af92c50ec2446c8e2815d09060fc4b6b404d8066002c160804d0716000c1b08017078e06bc18180b705c24112026c00b00660b040018017078e06bc030815f0caa0b2402684cf04f602da00bc03300160b04030815f002e0b64001816b25a5005e019800b0582007c030815f078e1a4419082c3002e01fc1b385e3129609e407481f30c9613a4acc80d11a8e0cac19b8665021a0d0c24184512c6612fa074c00b00660b04030815f0d2202c404682211b2614c425183ef121d01fe190803300160b04030815f04de5dba030c00b00660b04030800305b211dc1e3801f035e048c149834300e201fc0748ec51f4a014409640e980fe002c01982c100c2000c16c83c7003e0a4c1a18071024611dc15989a11e0101fe00580330582018400182d9078e007c14984e70685018601983c700160b041b08343003e0a4c16c823703fa05ac13c8cd5066601a403a8061247601fa019c0e9006603ec16c801101e6015a019c0e900162a74074800b16d2046440691f716c204440af8033004a28fa019c0fb00660b62088c0e900162d8407d82d9101a47dca93815d02220aec65e41118cce03a40058b61002215dc0f940fb81f6057c074800b022103ee074800b01f62d840f9864701d2002c02f82c3153904465b4813f03e503a600880e902d6011a074c00305b203a41a580fb24920ca44ed40e980060b6407480fbacd207ca074c23b00060b6400f82c30b5e00449df93450ec2057465180e90222017cbae815f089a03ea088cb572f7a28d2074c011008e03a427386c3060641b2074c15d00220194181908a80cb0fc401c8cb100c901fe13d82df2cf100ce32a82c90222133a005c03301d21acc005813b00fe074209dc08d0d2a0884a2b8247013e0c7c0cc829706c9002e35980e90066002cb11800701f9046600893c703e500ce0f98033001503a616c800b0133004404c92330c46187440f400b80161acc08c80e900c2091c991967500fe0bfa074c00b02320ce433086b305b20a9c13c86b9104203a41b3811f02be04940f9411f848602c4046826503ca364c04f88dd023e08141a7822a823f1954130816d11521a0a074c3390cc21ae440f911b10421d24411873900164b4423d82ab01d1046619c8333078e046416c81af024d0466005833306721acc02b83431f3607ca074c1ed0231002e19c95d110421d24359819101e6002c14e802f069e03a419993fd02be07ccb6a8f9b068503a699282c9023d002e35980f306720f1cae888270dd20644005878d061e0e2c46280e905b20b24b61934911e62234181817d03c5047e1a1833b03e504660ee832a81d30c84008801702320ce408f85c103d258ac9d280e9065614d41b39701113a04c608a831d05ed047e19c95d110461f2440f88210cc20b0c0f9847904f23b0427d864b024a41dc14e903502be072c1a18f2704c5046600883392ba2209c37488250dce207c33082c30642005c0f986550a8e377413c84fb0c9640d41a180cd093e151c32a86b3040206440d7867f09ea0c3c2f5878c818704ec061410b84b60bda05ec34d1ee1)))) (q (q (ReplayFast.packedGroup 6 0x8240fd825f039901160fa82c30ba208e48eb87591046208439c874904e900a60008027804e000c00a801b00520f740308bdc805301143238028808b10741e483d10eae0f8a013c015004e011420e8003009a082c1ef404d87a2059422891d7103e473425e40458c8e000c014cfa7161e119455b4027803600541ee8bdd2cd2000c5914013a7da4654451400d8b6e29149d340098cea0004065947519a24cdc0068013004e00a410b80010012021c93e932b0822102c047825d0442169434995fd1b5e0812013c01300023344a3a866b029a3c7c140802700aa1662014c013001a000499b80090052011409982bf08160b1a022c001001a032c33a82168027003400080cb0cea085c33a8001266e003400484eb24ea248c06583f1008a004c09982c6808b3eacb4d803d04b2020a009c3f10002032c02282af082a1034009809102de242a022c001042d0036000933719a251d4065800900da0034275927501860fc463682b700b2020a006c00100da4cdca3a80090cea19ac0138045044a0c5c15c800d00060272013c0cb0cea19ac0a681d9004d0116000808706e60352017c001005b086c00140298cf2056465080010cf60b441a48d8d0551007e1a7800102d6007c8e98344803f00041b080030695006e0008009868a00041b08002800f45740ee4003800202c40018219023a031c0b5823700161024106957b000e07440bf81812581001e00180010432031c08e816b081202c410682372af6260c003919f23560c0c113400780060004123809f02d602c408181528007000414a800122465a34003813a8003000c00880010d6603ca001c00b00021acc004834f0006006c1e883e114660f8a00dc0010d6606440d784391f1a0acc851400980120004bbe88210e92000cb71800b18720f841f193fd01c60f22004c0090002002c61c841c80130004004800a802f073c962841c801300b464c40038caa0004359977d104620843e480090a8e377400185490016006c00b8455034212a464f812503960fb41e0869318460d6c25582cb063611d40ff401780021acc00b834f0012151c6ee85dd27aa1d540c880f3005e42bc0148df71c160da4210810f2475006e00b800b0012151c6ee80012efa208491c86550296113c2488c9f0cc24f541fb80cd07f6127c0918da6802f002c00480030a92151c0009325002e0fb464f81a0802f0004359916506a6022499140038016000400485471bba037433081c92efa207c88d88210e92208c3e387390caa17243598c9f06464c941a782230586005c169801b053a0e340f68003060d006eb94846a802f0b0c33092bd0556140c10e81ed2ad90026000977d10461f1c004829d0542005c00d937f03d25c04005959f04c6515ca3085b12746558c0cf84308037002ca5c846a802f002c000977d10461f1c3e494b90f360052004c00112a216c40054003861e0d6a000c01700060004004841304de058a004c0090002005c00180450036005458793c7101a47dc893800a8037000c0d7879d10321ba4ba984128013005c00180088003005c0018001001300440044001802e000c348801b0002011c01c831b08ea0024187801f0b5e01340b2892f09fe191c0cd93bf1255013616191c5268a4504323875f258a0052000c01b0caa005c0008683008e1a440268053048246ac8bf863f0ff6306414c404d8036195400086830036151c00b801f00061a44658804d0bc6090cb06847900160024414879d102a20343e391412346160c2f6843900e204046818bd4809b4c3c1a590c48003005c02380030d22000433a8161009a002400d801700a2191c6778459125d014600d80170b5e007c16193bf268a1d840ae83630ada0c0c14682b32031013600b801f058606bc00a80450c8e4d0c0cd84fe808b005c0018008802f014400b4031964604fc5864017802e0f7421c800a802f0f7400d83810016005cb6188b50171006e00d801f00d60b0c02685af0022016c324945b279607bc188945d268e577440987470ec234140d581ad0336160c11e874306be00c418293e30fe20a8c02286650a9a07e47e2872f001610dc36f405b802216bc00f82c300161a7c414880d2282468c19385830b12016c00a8f9714a624c402f8a4c80b700442d7869f10321ba440b86e7102a1f1c3c281af087223bc962969f09ee17b420083fd062a0a942a383d306fa016c9788871019e219a026c04d002d01ae00d804d002e002c008801f04d6172c15095a518b2380200dc04d00350186b348b22809b000c0268051802203ca026c0030702002c001837f07aa01340ba83dd035e10e427987bb0e924ff488083b8809b0dfc1ea800b0172018c0908caf0751012e228832c806716042c482bd067e3f64192401987720e041ea806b035e199c3ca40178012005c00c8033001610e40258191035e43741598fb080970ee42508380806700240c8803309c60d3c85740338012005c00583ad0af20e3a00cc00b002e10e400483ad093e00640d48033071e153c27b403380325bbc99b401b832200ec0234019803200240c84019801200641c08017096612d424f800b087205a4023803b05aa00cc33d88a91bba02ec055845f2d36006c1c487911f323734867806f0362154c2a840339c6a0b9444e83551cb5006e3e4845f0f36151c9ea84ac803300241ea800b002e) (q (ReplayFast.packedGroup 6 0x24ba00cc32307da173432e86b510461f24497879b0015001600080050cee05440a1800300160c0c00091c31e6600c40718094801f449c0a540058002151c0d1816d000a000c07a800f06d6232c019804b0341003e000816d0a8e068c002800301ea475c411922f0fe607b400780190002007c1154019800603d40f88e6d089d003e00091d7104619742e681a3001e04d4217825323b2002a007c0010a8e00548eb8823245e1fcc0f688250e42011405681af2f09001600180150042119c234832307da0dbc1fb85cd0cba47048eb940d0c9a0cfc15e874b000a187c315881f104e56cc1b680f10ee61d0c88d86e90a2a0c9404580a50032003a010c02b0042475c648857b103e2954a0c8b108057295c28988ca804319742e6801126a23244558401986460fb41b7865d00060fdc005833f057a4aaa009c01500260064181802b005a06d424d83af01c2034c06f8f3d01ca0082016c00100560054009801906063adc0db800b29a200b407080d91ba100b60158013036900ae00a801300320c0c01590ec80335bbc00c402b8002004c00a80072242441c05c803500ce050400594d1009e080c6de9379019d0066000869308ae138cb6a910122421254b75816f075e0ed4015890f007639140338411009e016403e8094802701ec03c80730032004c22b84e3058a5b5424a96eb028e602c1da8257003e00ec83740138016000400385b7005a24bc00880d70d3e004c3a1880d0c3618a402680cf00be00f432981a303964aa4341404d800e004403a80c4805b02e49bc8006804311dca6890e51e163a8c49d90c90796497a00cc00b00320004058800100420fc434980cb0b5200b4000869300e6032c04b821b02620254082906d1c3a0164a4d8f2d029206747b84049812a0414a4d8f2d1c3a05240ce80bc805b000403d8021005a0e641f88693001601e4065800704aa06fc0f5821b04b20c7408a88c5012a09fc3aa815b08ba0dec26a840d002244d2016c0010ca6068c06640218002002c1c88019800e02e49bc80db00ad001e0038caf0002001c0378019054e008404140198002001c01e8f8b04060064073808d05de4d6c18c9191003d008605f806b010e0c44038803b0ea50066123824301060064035800100e2001c04380890c9e00f40e583111085006600082a7000f0004016800700d601c401d8015010e0c4400c929d22f50066003807100c608e40138082800f00040748015000e038c00c40078002001c05380890c96021c074807105861a34041809500420124028829d1c0e01340ee806f01aa07d441783591fea062c7a640518002020c05880a709f6021c1318269296a16940ee806f016a07d47ed8fe906ae56ac7f0844d05d2318a026c001014e03a40448007012a00840248071010608e416a8087015e0a740958e0702a202dc29f806f01aa07d42c98315062639d47f98db70a96032493b40498152002c1c48049009a0c0c0c680390216099a026c0010162354484b928d2c165324b4d96a305620e1c1c2967105d20992024c0010226063c0c4802b20da354484b935d06e20e1a010c001002a02c40ef82cb009200846588d930ffe063c33c80b70511001e00080a7011203a432a80b1009a01b403f80072bce070c0108207022a05b40ec82ce800f000404a8083010e001c16d805080ff000412582490016151c050879280a34cbc037404d800203a46c6808900e21954053808700a2013431f82cb10960884041809522ba001c03781f522563fc2026c001014e0144325808705861a3432a84fb184601fc3338735020e45fc18e804c81d30b24b718002816719840594031897211c422881928037006c018401980360062071c01b023d02f600d80bc81ab006c0f340d180360cba05cc01b0171018e00d8062819f006c08b40c78036042200ec01b0039008e00d80228077006c01d40c58036214205fc01b061102ee00d82ec816f006c25740b5803611b2057c01b02d1029e00d845e813f006c554409d8036294204dc01b06a5025600d83508123006c275408f80362ad2044c01b0701021e00d83d48107006c1e1407f80360ee2038c01b075901be00d83a880db006c1c7406b80360dfa030c01b1655017e00d8a4a80b7006c57f405780362e1a02ac1af002901461c4800a804f00041c840158002009c1c88014808b039c07f402981621a4c065828509c6351c05f40158036015400a804500520004028805b00ae232a02dc01b09be2fe2028c01b00aa0114008802900b60144591823900be2fd432285b32bba2b2a02fc01b00020e54533800b0c920af42db970e80a30004062805080b700042e884df018a0044058805100b62c6c0e3827d0a79016e32285b326a2197c4b18b0280ab006c00a8045000227fc4fc805503e2016c4d8839513ee25ac4dd405b8036144c4ff4055800200544fc80c500a200a200ac01b0052000400a805500ae07c202ac01b002a01144ff8c9113ee19742e6800118660a9c4d8401580520114008805500290166264906e80ab006cb6a84e306a241ba00ac01b0052000402b801b0b9e0114008801517862c8c1868aca802b197435a881f0dc603bc00a4045805201141e880538036000402b405185220d02022c01b07ba0f142e8800104720f8c16191e10eb20114411882107be1ce43a481dd03da09d2026c0b10196) (ReplayFast.packedGroup 5 0xe400940098002000c01c8693000a005400d80cb07e200249ca81451c5a10ccbba882480370004002801f02da2abc2a38007002a38b4411882100161f2491c800d0f36006a00fc001000e008c082800300721a4c00a801f07e2002401282fb09aa268483684c9031a03e483590711e5a526c76d90411b8a367c252821f010a030c0218139202500961f8801f000e0094082906d20de1324a53402580021a4c110812d23d6001c09780488047000c01c96e32ce200860048002803b005400280b30d722084413878f24721ba400d930d06f246f4220400780060054003800b0caa00e4002800900321ae44118821103e1f2491c86e3233a006c72b879b0396151c904401b81ba4c9c128401980022abc0b680cc802700040d1820308ba50bcb3d400780020a9a002c007002a0014009809f00ae006408d805e80330054002801300ae027c0038011003202e404082310e46016c9ef815d26450066002801300ae027c091800700224c9400f87551db5004e0008015035e00140038011000604fc9e3808f101a2064075802522821ba405c809d06c64c9414e801b238a468c058815d046a14c405d8064800b00040038015003202e40018005002208c404084dd0dd21ee4956849f002603ac0038011002a027c02d8025258a017c1878b948033001c0088015035e5bbcb6a80d0800703f400080190196008c14d820b0016007424f8007002a0c0c87681af1f6e000c19183ed125e17341c493f7219610cc489912b0042233a001c007194e40ac001814a8047006404880a2803b006400e8007002a06bc01580231f6200c4016809306dd00c600080cb00ee019c06f80d301b2437417788391b9e002a016d15b036a417c0a78ea105ba011a011c015035e00b4a3880310006000466480230162090c1714031800206bc001808d004500b60008208805700048758fbb034e51c200ec001003a01a402a801f1f19003e41a800e803b0074015815502ae1a12015c00129560782010c0010059007600c801d004242bc0488001005600b646184931d6e0cc2015c1a900ba37dc21080d32b26456c8434021804200040da923b034e034c1988091091a031a010c11502aa23cc00f401d900206a413888ed007e0454479801f00ba42bc20a8df6803300041f880cb0682000400a81af07e21a4c00c96ef003a42bc02e84d901620bc200ec0010d26088404a4019800200540d783f10d2608840114005800205440a08547000a001c00e80192e8e072c098828b0156097a00cc001000a001c05c81a3003100760008005000e02e40d1801d0033000c1188060800b0004002801502da068c2a380190082))) (q (ReplayFast.packedGroup 3 0x113a004c0050286001444a91cf001e002a003c0090016001400893ed101a44148ff8009000a050c0048007001600449f6880d220a00143e68aaa8013002c0038005001206f481581928013002c003800500120b9a003c00b00a60034003800500224fb44069105006e4d9c578400d800e064c0069325001a001432f8007000600e49b3882310421ce43a480010d26052c10882c3118a32c4372822107ca163c155847b06ee0682006c001000a014c9b3881f22360414003814b02ee0af419282350559002600294070029001e003801b020a00240098631000a008400c800b001a007200dc0090c7e5b8a009c0090006) (q (ReplayFast.packedGroup 2 0x35441428b25094603dc3208c95059a4dec7134005800a0054004800b001a0104510400d802a0014471804114f5002e004809900090026002800b0012003401b875f08de163c00b8011002a00140d7800e802311bc2c78027085d003e093802707ad0036082833f06dd002e004800507ee03041fc81051ea6) (ReplayFast.packedGroup 1 0x2f0002001432a8003000e0a9c071882b001200e461188c5005100260008003000e0014071809b105602c406586550606)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37002 : (runProg 6 (evenMask 217) (s37002,get4 s37002 0) p37002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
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
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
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
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h46 h47 h64 h78 h86 h91 h94 h96 h102 h103 h106 h112 h123 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37002 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3840,(R Z7624 u47 47),(R u1 Z8 1)⟩,⟨(R Z964 u91 91),Z5301,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1948 u46 46),Z5855,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2900,Z6939,Z2900,Z2900⟩⟩,⟨⟨Z175,Z4307,(R (R Z7756 u47 47) u94 94),Z175⟩,⟨Z1162,(R (R Z5424 u91 91) u112 112),Z1162,Z1162⟩,⟨Z2216,Z6202,Z2216,Z2216⟩,⟨(R u124 (R Z3101 u123 123) 124),Z7120,(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4512 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1340 u94 94),Z5551,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6470,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3380,(R Z7280 u47 47),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z682 78),Z4686,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1720,(R Z5755 u106 106),Z1720,Z1720⟩,⟨(R u53 Z2728 53),Z6682,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3672,(R Z7454 u31 31),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R Z7650 u94 94),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R Z5330 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2021 103),Z5982,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z2921 57),(R (R Z6998 u47 47) u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z228,(R Z4354 u91 91),(R (R Z7783 u31 31) u46 46),Z228⟩,⟨(R u32 Z1191 32),(R (R (R Z5466 u91 91) u106 106) u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2243,Z6262,Z2243,Z2243⟩,⟨(R Z3183 u46 46),(R Z7166 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4582 u106 106),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1447,(R Z5570 u112 112),Z1447,Z1447⟩,⟨Z2602,(R (R Z6533 u31 31) u94 94),Z2602,Z2602⟩,⟨Z3465,Z7305,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z716 15),Z4718,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1787 u39 39),(R Z5778 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2748 117),Z6740,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3726,Z7474,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4228 u112 112),(R (R Z7688 u31 31) u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1044 u22 22),(R Z5374 u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2050,(R Z6061 u94 94),Z2050,Z2050⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7035 u47 47) u64 64),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4395 u112 112),Z7806,(R u4 Z340 4)⟩,⟨(R u57 Z1245 57),(R Z5487 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2320 u46 46),(R Z6334 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3246,Z7197,Z3246,Z3246⟩⟩,⟨⟨(R u4 Z563 4),(R Z4621 u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1504 32),(R (R Z5667 u102 102) u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2662,(R (R Z6565 u64 64) u94 94),Z2662,Z2662⟩,⟨Z3563,(R (R Z7396 u47 47) u64 64),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z845 65),(R Z5220 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),(R Z5800 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6828 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3763,(R Z7511 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4267 u102 102),(R (R Z7727 u46 46) u47 47),(R u68 Z159 68)⟩,⟨(R u86 Z1121 86),(R Z5398 u112 112),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2131 u106 106),(R Z6134 u31 31),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3012 57),Z7074,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4476 u102 102) u106 106),(R (R Z7839 u46 46) u64 64),(R u68 Z378 68)⟩,⟨Z1305,(R Z5523 u102 102),Z1305,Z1305⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6406,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3325,(R (R Z7254 u47 47) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z613 15),Z4648,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z5686 u102 102),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2698,Z6610,Z2698,Z2698⟩,⟨Z3615,(R Z7433 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u86 Z897 86),(R Z5257 u102 102),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1860 68),Z5824,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6904,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,⟨Z3803,(R Z7579 u31 31),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R Z7634 u31 31),(R u1 Z12 1)⟩,⟨(R Z969 u91 91),Z5308,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u103 Z2005 103),Z5862,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2905,Z6944,Z2905,Z2905⟩⟩,⟨⟨(R u1 Z186 1),(R Z4314 u91 91),(R (R Z7762 u64 64) u94 94),(R u1 Z186 1)⟩,⟨Z1166,(R Z5429 u91 91),Z1166,Z1166⟩,⟨Z2222,(R Z6218 u46 46),Z2222,Z2222⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7131 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z456,(R (R Z4561 u106 106) u112 112),Z456,Z456⟩,⟨(R Z1364 u31 31),Z5555,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6486,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3413,(R Z7286 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z689 78),Z4693,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1729,(R (R Z5761 u106 106) u112 112),Z1729,Z1729⟩,⟨(R u53 Z2735 53),(R (R Z6697 u46 46) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3691,(R (R Z7458 u31 31) u47 47),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3959,(R (R Z7659 u31 31) u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z5334,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2025 103),(R Z5994 u31 31),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u57 Z2928 57),(R (R Z7006 u31 31) u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z4364 u91 91),(R (R Z7790 u31 31) u64 64),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1209 86),(R (R Z5472 u91 91) u106 106),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2264,(R Z6290 u64 64),Z2264,Z2264⟩,⟨Z3205,Z7180,Z3205,Z3205⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4587 u106 106),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1471 u31 31),Z5575,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2610,(R Z6541 u94 94),Z2610,Z2610⟩,⟨Z3489,(R Z7342 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z758,Z4732,Z758,Z758⟩,⟨(R Z1791 u39 39),(R Z5784 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u117 Z2752 117),Z6781,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3733,(R Z7478 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4238,(R Z7695 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5380 u106 106),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u103 Z2066 103),Z6078,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2953 57),Z7042,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4402,(R (R Z7812 u46 46) u47 47),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),(R (R Z5492 u91 91) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2325,(R Z6348 u64 64),Z2325,Z2325⟩,⟨(R Z3259 u123 123),(R Z7201 u64 64),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u68 Z577 68),Z4628,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1594,(R Z5672 u102 102),Z1594,Z1594⟩,⟨Z2667,(R Z6578 u31 31),Z2667,Z2667⟩,⟨Z3575,Z7412,Z3575,Z3575⟩⟩,⟨⟨Z859,Z5226,Z859,Z859⟩,⟨(R u4 Z1831 4),Z5806,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2808 53),(R (R Z6852 u31 31) u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3780,(R (R Z7522 u31 31) u94 94),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4276 u106 106),(R (R Z7735 u31 31) u94 94),(R u68 Z163 68)⟩,⟨(R (R u86 Z1126 86) u94 94),Z5406,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2152,Z6150,Z2152,Z2152⟩,⟨(R u124 Z3089 124),(R Z7079 u47 47),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4480 u102 102),(R Z7846 u47 47),(R u1 Z389 1)⟩,⟨Z1316,(R Z5527 u102 102),Z1316,Z1316⟩,⟨(R u103 Z2444 103),Z6418,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3339,(R (R Z7261 u31 31) u46 46),Z3339,Z3339⟩⟩,⟨⟨Z619,(R Z4656 u112 112),Z619,Z619⟩,⟨Z1659,(R (R Z5692 u102 102) u112 112),Z1659,Z1659⟩,⟨(R u124 Z2703 124),(R Z6626 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3632,(R Z7440 u46 46),Z3632,Z3632⟩⟩,⟨⟨(R u86 Z908 86),(R Z5275 u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1871,Z5830,Z1871,Z1871⟩,⟨Z2865,(R Z6913 u46 46),Z2865,Z2865⟩,⟨Z3823,(R (R Z7588 u31 31) u94 94),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R Z7642 u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R (R Z5315 u91 91) u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2010 103),Z5871,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2909,(R Z6970 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4330 u91 91) u106 106),(R (R Z7766 u47 47) u94 94),(R u65 Z207 65)⟩,⟨Z1176,(R (R Z5446 u91 91) u102 102),Z1176,Z1176⟩,⟨Z2230,(R Z6232 u64 64),Z2230,Z2230⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7136 u64 64) u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4566 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u32 Z1395 32),Z5560,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2576,(R Z6494 u94 94),Z2576,Z2576⟩,⟨Z3420,(R (R Z7291 u47 47) u64 64),Z3420,Z3420⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4704,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1741,(R Z5766 u106 106),Z1741,Z1741⟩,⟨(R u117 Z2739 117),(R (R Z6706 u47 47) u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3712,Z7462,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4194 u91 91),(R Z7674 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5353 u102 102) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2029 103),(R Z6014 u46 46),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u121 Z2933 121),(R Z7015 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4374 u102 102),(R (R Z7796 u31 31) u64 64),(R u15 Z295 15)⟩,⟨Z1218,(R Z5477 u91 91),Z1218,Z1218⟩,⟨(R Z2268 u60 60),Z6306,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3209 u94 94),(R Z7187 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z546,(R Z4594 u112 112),Z546,Z546⟩,⟨Z1487,Z5580,Z1487,Z1487⟩,⟨Z2623,(R Z6550 u94 94),Z2623,Z2623⟩,⟨Z3505,(R (R Z7361 u64 64) u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u32 Z777 32),(R Z5201 u112 112),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u103 Z1797 103),Z5790,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u53 Z2756 53),(R Z6789 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3739,(R Z7482 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4250,(R (R Z7701 u31 31) u46 46),(R u4 Z145 4)⟩,⟨(R u117 Z1067 117),Z5389,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2089 57),(R Z6100 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7050 u47 47),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z361 68),Z4407,(R Z7819 u46 46),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),(R Z5498 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,(R Z6362 u94 94),Z2334,Z2334⟩,⟨Z3292,(R Z7226 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u68 Z586 68),Z4634,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5676 u102 102),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2678,(R (R Z6588 u31 31) u46 46),Z2678,Z2678⟩,⟨Z3591,(R Z7422 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R Z885 u22 22),Z5231,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1837 4),Z5813,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2821 53),(R (R Z6878 u46 46) u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3787,(R (R Z7538 u31 31) u64 64),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4291,(R (R Z7739 u31 31) u94 94),(R u68 Z167 68)⟩,⟨Z1135,Z5411,Z1135,Z1135⟩,⟨(R Z2159 u46 46),Z6170,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3093 124),Z7087,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4496 u102 102),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1329,(R Z5542 u106 106),Z1329,Z1329⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6438 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3353,Z7266,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z633 78),(R Z4666 u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1692 65),(R Z5698 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2710 124),(R Z6650 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3639,(R (R Z7444 u31 31) u94 94),Z3639,Z3639⟩⟩,⟨⟨Z926,(R Z5285 u112 112),Z926,Z926⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5837,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R Z2883 u64 64),Z6924,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3829,(R Z7597 u31 31),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R Z7646 u94 94),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R Z5323 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2014 103),Z5962,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u57 Z2916 57),(R Z6989 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4346 u91 91),(R (R Z7773 u31 31) u47 47),(R u65 Z214 65)⟩,⟨Z1180,(R (R Z5450 u91 91) u102 102),Z1180,Z1180⟩,⟨(R Z2239 u123 123),Z6246,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7149 u47 47),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z493,(R Z4573 u106 106),Z493,Z493⟩,⟨(R Z1418 u60 60),Z5565,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2598,Z6514,Z2598,Z2598⟩,⟨Z3430,Z7299,Z3430,Z3430⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4713,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5770 u106 106) u112 112),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u117 Z2743 117),Z6716,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3719,(R Z7467 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4206 u102 102),(R (R Z7682 u46 46) u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5357 u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2044,Z6042,Z2044,Z2044⟩,⟨(R u121 Z2941 121),(R Z7030 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4384 u106 106),(R Z7802 u64 64),(R Z328 u79 79)⟩,⟨Z1235,(R Z5482 u91 91),Z1235,Z1235⟩,⟨Z2295,Z6318,Z2295,Z2295⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z7192 u94 94),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4606,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1497 u94 94),(R (R Z5663 u102 102) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2649,(R (R Z6557 u47 47) u94 94),Z2649,Z2649⟩,⟨Z3540,(R Z7373 u46 46),Z3540,Z3540⟩⟩,⟨⟨(R u1 Z823 1),(R Z5214 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,Z5795,Z1805,Z1805⟩,⟨(R u117 Z2780 117),Z6818,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3759,(R Z7486 u47 47),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4258,(R Z7719 u46 46),(R u4 Z155 4)⟩,⟨(R u86 Z1108 86),Z5393,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u121 Z2123 121),Z6122,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2979 121),Z7070,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4418,(R Z7834 u47 47),(R u68 Z371 68)⟩,⟨Z1296,(R Z5504 u91 91),Z1296,Z1296⟩,⟨Z2345,(R Z6386 u46 46),Z2345,Z2345⟩,⟨Z3317,(R Z7245 u47 47),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z592 68),Z4642,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1618 32),(R Z5681 u102 102),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2692 u60 60),(R (R Z6598 u31 31) u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3596,Z7428,Z3596,Z3596⟩⟩,⟨⟨(R Z890 u22 22),(R Z5249 u102 102),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u68 Z1853 68),(R Z5819 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2836 117),Z6886,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3797,(R Z7568 u94 94),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4296,(R (R Z7747 u64 64) u94 94),(R u68 Z171 68)⟩,⟨Z1157,(R (R Z5419 u91 91) u102 102),Z1157,Z1157⟩,⟨Z2198,Z6190,Z2198,Z2198⟩,⟨(R u124 Z3097 124),(R Z7108 u94 94),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4508 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1336 u94 94),(R Z5546 u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2507,(R Z6453 u94 94),Z2507,Z2507⟩,⟨Z3372,(R Z7271 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z645,(R Z4672 u112 112),Z645,Z645⟩,⟨(R u65 Z1703 65),(R Z5704 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2724 53),Z6666,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3647,(R (R Z7450 u47 47) u94 94),Z3647,Z3647⟩⟩,⟨⟨Z940,(R Z5293 u112 112),Z940,Z940⟩,⟨Z1928,(R Z5846 u112 112),Z1928,Z1928⟩,⟨Z2893,(R Z6931 u64 64),Z2893,Z2893⟩,⟨Z3833,(R Z7609 u47 47),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3841,Z7625,(R u1 Z9 1)⟩,⟨Z966,Z5302,Z966,Z966⟩,⟨(R Z1949 u46 46),Z5856,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2902,Z6940,Z2902,Z2902⟩⟩,⟨⟨(R u1 Z176 1),Z4308,(R (R Z7758 u64 64) u94 94),(R u1 Z176 1)⟩,⟨Z1163,(R Z5425 u91 91),Z1163,Z1163⟩,⟨Z2217,Z6206,Z2217,Z2217⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7122,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4554 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1349,(R Z5552 u112 112),Z1349,Z1349⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6474,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3382,(R Z7282 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z683 78),Z4688,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1723,(R Z5757 u106 106),Z1723,Z1723⟩,⟨(R u53 Z2729 53),(R Z6686 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3674,(R Z7455 u31 31),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R (R Z7651 u64 64) u94 94),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),Z5331,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2022 103),Z5986,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u57 Z2922 57),(R (R Z7000 u64 64) u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4355 u91 91),(R (R Z7786 u31 31) u64 64),(R (R Z249 u14 14) u22 22)⟩,⟨(R u32 Z1200 32),(R (R Z5467 u91 91) u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2249,Z6270,Z2249,Z2249⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7167 u46 46) u47 47),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4584 u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1453,(R Z5571 u112 112),Z1453,Z1453⟩,⟨Z2606,(R (R Z6534 u31 31) u94 94),Z2606,Z2606⟩,⟨Z3467,(R Z7306 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4720,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R Z1788 u39 39),(R Z5779 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2749 117),(R Z6761 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3729,(R Z7475 u46 46),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4230,(R Z7691 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5375 u106 106) u112 112),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z2053 u39 39),(R Z6066 u31 31),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2946,(R Z7036 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z341 4),(R Z4396 u112 112),(R Z7809 u47 47),(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),(R (R Z5488 u91 91) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2321 u47 47),(R Z6338 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3247,(R Z7198 u46 46),Z3247,Z3247⟩⟩,⟨⟨(R u4 Z564 4),(R Z4622 u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1507,(R (R Z5668 u102 102) u106 106),Z1507,Z1507⟩,⟨(R Z2663 u123 123),(R (R Z6566 u64 64) u94 94),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3566,(R Z7402 u31 31),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z849 65),(R Z5221 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),(R Z5801 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6831,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,⟨Z3775,Z7514,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4268 u102 102),(R Z7728 u46 46),(R u68 Z160 68)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z5399 u112 112),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2140,Z6138,Z2140,Z2140⟩,⟨(R u57 Z3013 57),Z7076,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4477 u102 102),(R Z7842 u64 64),(R u68 Z379 68)⟩,⟨Z1310,(R Z5524 u102 102),Z1310,Z1310⟩,⟨(R u103 Z2438 103),(R Z6409 u94 94),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3331,(R (R Z7256 u64 64) u94 94),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z614 15),(R Z4650 u112 112),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z5687 u102 102) u112 112),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2699,(R Z6614 u46 46),Z2699,Z2699⟩,⟨Z3617,(R Z7434 u94 94),Z3617,Z3617⟩⟩,⟨⟨Z899,(R Z5268 u106 106),Z899,Z899⟩,⟨(R u68 Z1862 68),Z5826,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2847 117),(R Z6908 u31 31),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3805,(R Z7585 u47 47),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,Z7637,(R u1 Z13 1)⟩,⟨Z970,Z5309,Z970,Z970⟩,⟨(R u103 Z2007 103),Z5864,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2906,(R Z6945 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u1 Z192 1),(R Z4316 u91 91),(R (R (R Z7763 u46 46) u47 47) u94 94),(R u1 Z192 1)⟩,⟨Z1167,(R Z5430 u91 91),Z1167,Z1167⟩,⟨Z2224,(R Z6222 u47 47),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7132 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4562 u106 106) u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1366 u31 31),Z5557,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2560,(R Z6490 u64 64),Z2560,Z2560⟩,⟨Z3415,(R (R Z7287 u46 46) u47 47),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z691 78),Z4696,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1734,(R Z5762 u106 106),Z1734,Z1734⟩,⟨(R u53 Z2736 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3707,(R Z7459 u31 31),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3966,(R Z7663 u46 46),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),Z5336,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2026 103),Z5998,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2929 57),(R (R Z7008 u31 31) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4366 u91 91),(R (R (R Z7791 u31 31) u46 46) u47 47),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1211 86),(R Z5473 u91 91),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2265 u60 60),Z6294,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R Z3206 u94 94),Z7181,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4588 u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1472,Z5576,Z1472,Z1472⟩,⟨Z2611,(R Z6545 u94 94),Z2611,Z2611⟩,⟨Z3493,(R Z7350 u47 47),Z3493,Z3493⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5194,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u103 Z1792 103),(R Z5785 u106 106),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2753,(R Z6783 u94 94),Z2753,Z2753⟩,⟨Z3735,(R Z7479 u46 46),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4240,(R (R Z7696 u64 64) u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5381 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z6086 u46 46),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u57 Z2954 57),(R Z7043 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4404,(R (R Z7814 u46 46) u64 64),(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),(R (R Z5493 u91 91) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2326,Z6350,Z2326,Z2326⟩,⟨(R Z3260 u123 123),(R Z7212 u47 47),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u68 Z580 68),Z4629,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z5673 u102 102) u112 112),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2669,(R Z6582 u31 31),Z2669,Z2669⟩,⟨Z3577,(R Z7413 u94 94),Z3577,Z3577⟩⟩,⟨⟨Z864,Z5227,Z864,Z864⟩,⟨(R u4 Z1833 4),Z5807,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2810 53),(R (R Z6855 u31 31) u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3782,(R Z7525 u94 94),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4286 u112 112),(R (R Z7736 u31 31) u94 94),(R u68 Z164 68)⟩,⟨(R (R u86 Z1127 86) u94 94),Z5407,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2156,(R Z6154 u46 46),Z2156,Z2156⟩,⟨(R u124 Z3090 124),Z7080,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4484 u102 102),(R (R Z7847 u47 47) u64 64),(R u1 Z392 1)⟩,⟨Z1317,(R Z5528 u102 102),Z1317,Z1317⟩,⟨(R (R Z2450 u79 79) u112 112),Z6422,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3341,(R (R Z7262 u31 31) u47 47),Z3341,Z3341⟩⟩,⟨⟨(R Z624 u14 14),(R Z4658 u112 112),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u1 Z1663 1),(R Z5693 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2706 124),Z6634,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3633,(R Z7441 u47 47),Z3633,Z3633⟩⟩,⟨⟨Z914,(R Z5276 u106 106),Z914,Z914⟩,⟨(R u53 Z1879 53),Z5831,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2878,(R Z6914 u47 47),Z2878,Z2878⟩,⟨Z3826,(R (R Z7593 u46 46) u94 94),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R (R Z7643 u31 31) u94 94),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R (R Z5317 u91 91) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2011 103),(R Z5914 u94 94),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2910,(R Z6972 u94 94),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z208 65),(R Z4334 u91 91),(R (R (R Z7767 u47 47) u64 64) u94 94),(R u65 Z208 65)⟩,⟨Z1177,(R (R (R Z5447 u91 91) u102 102) u112 112),Z1177,Z1177⟩,⟨Z2233,Z6234,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7139 u31 31),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4567 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 Z1399 32),Z5561,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2581,(R Z6498 u31 31),Z2581,Z2581⟩,⟨Z3422,(R Z7292 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z700 78),Z4706,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5767 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u117 Z2740 117),(R (R Z6708 u47 47) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3713,(R Z7464 u46 46),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4196 u91 91),(R Z7677 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5354 u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2030,(R Z6018 u47 47),Z2030,Z2030⟩,⟨(R u121 Z2934 121),(R Z7021 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4375 u102 102),(R Z7799 u46 46),(R Z304 u39 39)⟩,⟨(R u86 Z1221 86),(R Z5479 u91 91),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u124 Z2276 124),(R Z6309 u94 94),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3211,Z7189,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z548 4),(R Z4596 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1490,Z5582,Z1490,Z1490⟩,⟨Z2634,(R (R Z6553 u46 46) u94 94),Z2634,Z2634⟩,⟨Z3506,(R (R Z7366 u31 31) u46 46),Z3506,Z3506⟩⟩,⟨⟨(R u32 Z778 32),Z5206,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1799,Z5791,Z1799,Z1799⟩,⟨(R u53 Z2758 53),(R Z6790 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3741,(R (R Z7483 u46 46) u47 47),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4252,(R Z7703 u31 31),(R u4 Z149 4)⟩,⟨(R u117 Z1069 117),(R Z5390 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2095 57),Z6110,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7052 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z365 68),Z4414,(R Z7824 u47 47),(R u68 Z365 68)⟩,⟨(R Z1282 u91 91),(R Z5499 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2336,Z6370,Z2336,Z2336⟩,⟨(R u124 Z3295 124),(R Z7228 u94 94),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4635,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5678 u102 102),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2679,(R (R Z6590 u31 31) u47 47),Z2679,Z2679⟩,⟨Z3593,Z7423,Z3593,Z3593⟩⟩,⟨⟨(R Z887 u22 22),Z5233,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1838 4),Z5816,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2833 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3789,(R Z7562 u46 46),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4292,(R (R (R Z7740 u31 31) u64 64) u94 94),(R u68 Z168 68)⟩,⟨Z1141,Z5413,Z1141,Z1141⟩,⟨(R Z2161 u46 46),Z6174,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3094 124),Z7089,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4498 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1330,(R Z5543 u106 106),Z1330,Z1330⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6442,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3355,Z7267,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z634 78),(R Z4667 u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1694 65),(R Z5700 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2715,Z6654,Z2715,Z2715⟩,⟨Z3641,(R Z7445 u94 94),Z3641,Z3641⟩⟩,⟨⟨Z930,Z5290,Z930,Z930⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5841 u112 112),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R Z2884 u64 64),Z6925,(R Z2884 u64 64),(R Z2884 u64 64)⟩,⟨Z3830,(R Z7599 u31 31),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R Z7647 u94 94),(R u65 Z26 65)⟩,⟨(R u4 Z987 4),(R Z5325 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2016 103),Z5970,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u57 Z2917 57),(R Z6991 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4350 u91 91),(R (R Z7775 u31 31) u64 64),(R u65 Z218 65)⟩,⟨Z1181,(R (R Z5452 u91 91) u102 102),Z1181,Z1181⟩,⟨(R Z2240 u123 123),(R Z6253 u94 94),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3180 u64 64),(R Z7160 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4574 u106 106),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u124 Z1435 124),(R Z5566 u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2599,(R Z6518 u46 46),Z2599,Z2599⟩,⟨Z3441,Z7300,Z3441,Z3441⟩⟩,⟨⟨(R u15 Z706 15),Z4714,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1765,(R (R Z5772 u106 106) u112 112),Z1765,Z1765⟩,⟨(R u117 Z2744 117),Z6725,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3721,(R Z7470 u46 46),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4208 u102 102),(R (R Z7684 u46 46) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1039 53),(R Z5359 u102 102),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2045,Z6046,Z2045,Z2045⟩,⟨(R u121 Z2942 121),(R (R Z7031 u46 46) u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z334,Z4386,Z7803,Z334⟩,⟨(R u57 Z1239 57),(R Z5483 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6322,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z7193 u31 31),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4614,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1498 u94 94),(R (R Z5664 u102 102) u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2658,(R (R Z6558 u47 47) u94 94),Z2658,Z2658⟩,⟨Z3546,(R Z7385 u47 47),Z3546,Z3546⟩⟩,⟨⟨Z833,(R (R Z5215 u91 91) u112 112),Z833,Z833⟩,⟨(R u103 Z1808 103),(R Z5796 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2781 117),(R Z6819 u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3760,(R (R Z7487 u47 47) u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4260,(R Z7720 u47 47),(R u4 Z156 4)⟩,⟨(R u86 Z1114 86),Z5395,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u121 Z2125 121),Z6126,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2981 121),Z7071,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4419,Z7835,(R u68 Z372 68)⟩,⟨Z1299,(R Z5505 u91 91),Z1299,Z1299⟩,⟨Z2346,Z6394,Z2346,Z2346⟩,⟨Z3319,(R (R Z7248 u31 31) u94 94),Z3319,Z3319⟩⟩,⟨⟨Z595,Z4643,Z595,Z595⟩,⟨(R u32 Z1620 32),(R Z5682 u102 102),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2693,(R (R Z6600 u31 31) u64 64),Z2693,Z2693⟩,⟨Z3601,(R Z7430 u46 46),Z3601,Z3601⟩⟩,⟨⟨(R u86 Z891 86),(R Z5250 u102 102),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u68 Z1854 68),(R Z5821 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2843 117),(R Z6898 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3799,(R Z7569 u31 31),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4300,(R (R Z7750 u46 46) u94 94),(R u68 Z172 68)⟩,⟨Z1158,(R (R Z5421 u91 91) u106 106),Z1158,Z1158⟩,⟨(R Z2210 u47 47),(R Z6193 u94 94),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 Z3098 124),(R Z7114 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4509 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1337 u94 94),(R Z5547 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6454 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,(R Z7274 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R Z651 u79 79),Z4673,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1706,(R Z5707 u102 102),Z1706,Z1706⟩,⟨(R u53 Z2725 53),(R Z6670 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3649,(R Z7451 u94 94),Z3649,Z3649⟩⟩,⟨⟨Z941,(R Z5294 u112 112),Z941,Z941⟩,⟨Z1937,(R Z5848 u112 112),Z1937,Z1937⟩,⟨Z2894,Z6933,Z2894,Z2894⟩,⟨Z3835,(R Z7611 u64 64),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R (R Z7629 u46 46) u64 64),(R u1 Z10 1)⟩,⟨(R Z967 u91 91),Z5305,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1950 u46 46),Z5858,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2903,(R Z6942 u46 46),Z2903,Z2903⟩⟩,⟨⟨(R u1 Z180 1),Z4310,(R (R Z7759 u46 46) u94 94),(R u1 Z180 1)⟩,⟨Z1164,(R Z5426 u91 91),Z1164,Z1164⟩,⟨Z2219,Z6210,Z2219,Z2219⟩,⟨(R u124 (R Z3103 u123 123) 124),(R Z7124 u46 46),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨Z436,(R Z4558 u106 106),Z436,Z436⟩,⟨(R Z1362 u31 31),Z5553,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6478 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3384,(R Z7284 u47 47),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z685 78),Z4690,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1724,(R Z5759 u106 106),Z1724,Z1724⟩,⟨(R u53 Z2731 53),(R (R Z6690 u46 46) u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3675,(R Z7456 u31 31),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R Z7655 u31 31),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),Z5332,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2023 103),(R Z5989 u94 94),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u57 Z2926 57),(R Z7003 u31 31),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4356 u91 91),(R (R Z7787 u31 31) u46 46),(R Z250 u14 14)⟩,⟨(R u32 Z1202 32),(R (R Z5469 u91 91) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2253,Z6274,Z2253,Z2253⟩,⟨Z3196,(R (R Z7169 u46 46) u64 64),Z3196,Z3196⟩⟩,⟨⟨Z517,(R Z4585 u106 106),Z517,Z517⟩,⟨(R Z1469 u31 31),Z5572,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2607,(R Z6537 u94 94),Z2607,Z2607⟩,⟨Z3483,(R Z7333 u94 94),Z3483,Z3483⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4730,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1789,(R Z5781 u106 106),Z1789,Z1789⟩,⟨(R u117 Z2750 117),(R Z6763 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3730,(R Z7476 u47 47),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4234,(R (R Z7693 u46 46) u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5376 u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z2055 u39 39),Z6070,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u57 Z2951 57),Z7037,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4398,Z7810,(R u4 Z345 4)⟩,⟨(R u57 Z1253 57),(R (R Z5489 u91 91) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2322,Z6342,Z2322,Z2322⟩,⟨Z3257,(R Z7199 u47 47),Z3257,Z3257⟩⟩,⟨⟨(R u4 Z566 4),(R Z4623 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1513 32),(R (R Z5670 u102 102) u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2665 u123 123),(R (R Z6568 u64 64) u94 94),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3572,Z7405,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z851 65),(R Z5223 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1827 4),Z5802,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2806,(R (R Z6839 u31 31) u94 94),Z2806,Z2806⟩,⟨Z3776,Z7516,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4274 u106 106),(R (R Z7729 u46 46) u64 64),(R u68 Z161 68)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5401 u112 112),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2145,Z6142,Z2145,Z2145⟩,⟨(R u57 Z3014 57),Z7077,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z384,(R Z4478 u102 102),(R (R Z7843 u46 46) u47 47),Z384⟩,⟨Z1311,(R (R Z5525 u102 102) u112 112),Z1311,Z1311⟩,⟨Z2439,(R Z6410 u94 94),Z2439,Z2439⟩,⟨Z3333,(R Z7259 u31 31),Z3333,Z3333⟩⟩,⟨⟨(R u15 Z615 15),(R Z4652 u112 112),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z5689 u102 102) u112 112),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u124 Z2700 124),(R Z6618 u47 47),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3619,(R Z7435 u31 31),Z3619,Z3619⟩⟩,⟨⟨(R u86 Z901 86),(R Z5269 u106 106),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1863 68),Z5827,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6909,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,⟨Z3806,Z7586,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3873,(R Z7640 u47 47),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),Z5312,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2008 103),Z5865,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2907,(R Z6956 u47 47),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4322 u91 91) u102 102),(R (R Z7764 u46 46) u94 94),(R u65 Z202 65)⟩,⟨Z1169,(R (R (R Z5444 u91 91) u102 102) u106 106),Z1169,Z1169⟩,⟨Z2226,Z6226,Z2226,Z2226⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7133 u46 46) u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4563 u106 106) u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1367 u31 31),Z5558,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2572,(R Z6492 u64 64),Z2572,Z2572⟩,⟨Z3417,(R (R Z7289 u46 46) u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z693 78),Z4701,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1735,(R Z5763 u106 106),Z1735,Z1735⟩,⟨(R u117 Z2737 117),(R (R Z6700 u46 46) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3708,(R (R Z7460 u31 31) u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z35,Z3970,(R Z7666 u64 64),Z35⟩,⟨(R u68 Z1012 68),Z5338,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2027 103),Z6006,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u121 Z2931 121),(R Z7012 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z281,(R Z4368 u91 91),(R (R (R Z7793 u31 31) u46 46) u64 64),Z281⟩,⟨(R u86 Z1212 86),(R Z5475 u91 91),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R Z2266 u60 60),Z6298,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3207 u94 94),(R Z7184 u46 46),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4590,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1473 u31 31),Z5577,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2613,(R Z6546 u94 94),Z2613,Z2613⟩,⟨Z3495,(R (R Z7353 u31 31) u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5196 u102 102),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1793,(R Z5788 u106 106),Z1793,Z1793⟩,⟨(R u53 Z2754 53),(R Z6784 u31 31),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3737,(R Z7480 u47 47),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4246,(R Z7699 u31 31),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5383 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2083,Z6094,Z2083,Z2083⟩,⟨(R u57 Z2955 57),(R Z7044 u31 31),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4405,(R Z7815 u47 47),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),(R Z5495 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2328,Z6358,Z2328,Z2328⟩,⟨(R Z3263 u123 123),(R Z7223 u46 46),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u68 Z581 68),Z4632,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5674 u102 102),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2672,(R (R Z6585 u31 31) u46 46),Z2672,Z2672⟩,⟨Z3586,(R Z7414 u31 31),Z3586,Z3586⟩⟩,⟨⟨Z873,(R Z5228 u112 112),Z873,Z873⟩,⟨(R u4 Z1834 4),Z5809,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2817 53),(R Z6862 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3784,(R (R Z7530 u64 64) u94 94),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4288 u112 112),(R (R (R Z7737 u31 31) u46 46) u94 94),(R u68 Z165 68)⟩,⟨(R (R u86 Z1128 86) u94 94),Z5408,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R Z2157 u46 46),Z6162,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3091 124),(R Z7081 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4488 u102 102) u112 112),(R (R (R Z7850 u46 46) u47 47) u64 64),(R u1 Z396 1)⟩,⟨Z1322,(R Z5530 u102 102),Z1322,Z1322⟩,⟨Z2472,Z6426,Z2472,Z2472⟩,⟨Z3351,(R (R Z7264 u31 31) u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z631 78),(R Z4660 u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u1 Z1674 1),(R Z5696 u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u124 Z2707 124),(R Z6642 u47 47),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3635,Z7442,Z3635,Z3635⟩⟩,⟨⟨Z917,Z5277,Z917,Z917⟩,⟨(R u53 Z1888 53),Z5833,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2880 u64 64),(R Z6916 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3827,(R Z7595 u94 94),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R Z7644 u94 94),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R (R Z5320 u91 91) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2012 103),Z5954,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2911,(R Z6979 u47 47),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4342 u91 91) u112 112),(R (R Z7768 u64 64) u94 94),(R u65 Z212 65)⟩,⟨Z1178,(R (R Z5448 u91 91) u102 102),Z1178,Z1178⟩,⟨(R Z2236 u123 123),Z6238,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7142 u31 31) u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4569 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1400 32),Z5562,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2582,Z6502,Z2582,Z2582⟩,⟨Z3424,Z7294,Z3424,Z3424⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4707,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1762 u106 106),(R (R Z5768 u106 106) u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2741 117),(R Z6710 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3716,(R Z7465 u47 47),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4198,(R Z7678 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R Z5355 u102 102),Z1023,Z1023⟩,⟨Z2041,Z6034,Z2041,Z2041⟩,⟨(R u121 Z2939 121),(R Z7023 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4376 u102 102),(R Z7800 u47 47),(R u103 Z317 103)⟩,⟨(R u86 Z1224 86),(R Z5480 u91 91),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u124 Z2278 124),(R Z6310 u94 94),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7190,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4601,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1495 u94 94),Z5583,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2635,(R (R Z6554 u46 46) u94 94),Z2635,Z2635⟩,⟨Z3524,(R (R Z7367 u31 31) u47 47),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z5207,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u103 Z1802 103),Z5792,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2759 53),(R Z6792 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3756,(R Z7484 u46 46),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4254 u91 91),(R (R Z7704 u31 31) u64 64),(R u4 Z153 4)⟩,⟨(R u86 Z1103 86),Z5391,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u57 Z2100 57),Z6114,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7053,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z366 68),Z4416,(R (R Z7827 u46 46) u47 47),(R u68 Z366 68)⟩,⟨Z1288,(R Z5501 u91 91),Z1288,Z1288⟩,⟨Z2342,Z6378,Z2342,Z2342⟩,⟨(R u124 Z3301 124),(R Z7235 u47 47),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4636,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5679 u102 102),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2689,(R (R Z6592 u31 31) u47 47),Z2689,Z2689⟩,⟨Z3594,(R Z7424 u94 94),Z3594,Z3594⟩⟩,⟨⟨Z888,Z5234,Z888,Z888⟩,⟨(R u68 Z1848 68),(R Z5817 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2834 117),Z6884,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3793,(R (R Z7563 u46 46) u64 64),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4293,(R (R Z7744 u46 46) u94 94),(R u68 Z169 68)⟩,⟨(R Z1151 u31 31),Z5414,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2162 u46 46),Z6178,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 Z3095 124),(R Z7098 u31 31),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4500 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1334,(R (R Z5544 u106 106) u112 112),Z1334,Z1334⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6446 u64 64),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3357,(R Z7268 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z635 78),(R Z4668 u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1698 65),(R Z5701 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2721 53),(R Z6658 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3642,(R Z7447 u94 94),Z3642,Z3642⟩⟩,⟨⟨Z935,Z5291,Z935,Z935⟩,⟨(R u117 Z1914 117),(R Z5842 u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2885 u64 64),(R Z6928 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨Z3831,(R (R Z7601 u31 31) u46 46),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R (R Z7648 u46 46) u94 94),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),(R Z5326 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2018 103),Z5974,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u57 Z2918 57),(R (R Z6992 u31 31) u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4352 u91 91),(R (R Z7779 u31 31) u47 47),(R u65 Z219 65)⟩,⟨Z1182,(R (R Z5453 u91 91) u102 102),Z1182,Z1182⟩,⟨(R Z2241 u123 123),(R Z6254 u94 94),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7164 u47 47),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4575 u106 106),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u124 Z1436 124),(R Z5567 u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2600,Z6526,Z2600,Z2600⟩,⟨Z3460,(R Z7303 u46 46),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z707 15),Z4715,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1773,(R (R Z5773 u106 106) u112 112),Z1773,Z1773⟩,⟨(R u117 Z2745 117),(R Z6728 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3722,Z7472,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4214 u106 106),(R (R Z7686 u47 47) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5361 u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2046,Z6050,Z2046,Z2046⟩,⟨(R u121 Z2943 121),(R (R Z7033 u46 46) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4393 u112 112),(R Z7804 u46 46),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),(R Z5484 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6326,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R (R Z3237 u31 31) u47 47),Z7194,(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u4 Z560 4),Z4616,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1499,(R (R (R Z5665 u102 102) u106 106) u112 112),Z1499,Z1499⟩,⟨(R Z2660 u123 123),(R Z6561 u94 94),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3547,(R (R Z7392 u46 46) u47 47),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z840 65),(R Z5216 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,(R Z5797 u112 112),Z1815,Z1815⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6823,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,⟨Z3761,(R Z7492 u31 31),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4265 u102 102),(R Z7724 u47 47),(R u4 Z157 4)⟩,⟨(R u86 Z1115 86),Z5396,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u121 Z2126 121),(R Z6129 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3010 57),(R Z7072 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4420,(R Z7836 u64 64),(R u68 Z373 68)⟩,⟨Z1300,(R Z5508 u91 91),Z1300,Z1300⟩,⟨Z2347,(R Z6398 u64 64),Z2347,Z2347⟩,⟨Z3321,(R Z7252 u94 94),Z3321,Z3321⟩⟩,⟨⟨Z599,Z4644,Z599,Z599⟩,⟨(R u32 Z1623 32),(R Z5683 u102 102),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u124 Z2694 124),Z6602,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3613,(R Z7431 u47 47),Z3613,Z3613⟩⟩,⟨⟨Z892,(R (R Z5251 u102 102) u112 112),Z892,Z892⟩,⟨(R u68 Z1857 68),(R Z5822 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6900 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,⟨Z3800,Z7576,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4305,(R (R Z7753 u64 64) u94 94),(R u68 Z173 68)⟩,⟨Z1160,(R Z5422 u91 91),Z1160,Z1160⟩,⟨(R Z2212 u47 47),(R Z6194 u94 94),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 (R Z3099 u123 123) 124),(R Z7117 u64 64),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4510 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,(R Z5549 u106 106),Z1338,Z1338⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6456 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,(R Z7275 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z679 78),Z4674,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1712,(R Z5753 u106 106),Z1712,Z1712⟩,⟨(R u53 Z2726 53),(R Z6674 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3651,(R (R Z7452 u64 64) u94 94),Z3651,Z3651⟩⟩,⟨⟨Z944,(R Z5296 u112 112),Z944,Z944⟩,⟨(R Z1945 u46 46),(R Z5849 u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2896,(R Z6937 u31 31),Z2896,Z2896⟩,⟨Z3837,(R Z7619 u46 46),Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3861,(R Z7633 u94 94),(R u1 Z11 1)⟩,⟨(R Z968 u91 91),Z5306,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u103 Z2004 103),Z5859,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2904,(R Z6943 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z181 1),Z4312,(R (R Z7760 u47 47) u94 94),(R u1 Z181 1)⟩,⟨Z1165,(R Z5427 u91 91),Z1165,Z1165⟩,⟨Z2220,Z6213,Z2220,Z2220⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7128 u31 31) u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z440,(R Z4560 u106 106),Z440,Z440⟩,⟨(R Z1363 u31 31),Z5554,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6482 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3412,Z7285,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z687 78),Z4692,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1726,(R Z5760 u106 106),Z1726,Z1726⟩,⟨(R u53 Z2732 53),(R Z6694 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3677,(R (R Z7457 u31 31) u46 46),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R (R Z7656 u31 31) u46 46),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R Z5333 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2024 103),(R Z5990 u94 94),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z2927 57),(R (R Z7005 u31 31) u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z4362 u91 91),(R (R Z7788 u31 31) u47 47),(R (R Z254 u14 14) u22 22)⟩,⟨(R Z1205 u22 22),(R (R Z5471 u91 91) u106 106),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2255,(R Z6278 u46 46),Z2255,Z2255⟩,⟨Z3198,(R Z7179 u31 31),Z3198,Z3198⟩⟩,⟨⟨Z523,(R Z4586 u106 106),Z523,Z523⟩,⟨(R Z1470 u31 31),Z5573,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2608,(R Z6538 u94 94),Z2608,Z2608⟩,⟨Z3488,(R Z7340 u47 47),Z3488,Z3488⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4731,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R Z1790 u39 39),(R Z5782 u106 106),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2751 117),(R Z6770 u31 31),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3732,Z7477,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4236,(R (R Z7694 u47 47) u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5378 u106 106),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u103 Z2062 103),Z6074,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2952 57),Z7038,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4400,(R Z7811 u64 64),(R u4 Z346 4)⟩,⟨(R u57 Z1254 57),(R (R Z5490 u91 91) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2323,(R Z6346 u64 64),Z2323,Z2323⟩,⟨(R Z3258 u123 123),Z7200,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4624 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1525 u14 14) u22 22),(R (R Z5671 u102 102) u106 106),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2666,(R Z6570 u31 31),Z2666,Z2666⟩,⟨Z3574,(R Z7408 u47 47),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z854 65),(R Z5225 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1828 4),Z5805,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2807 53),(R (R Z6847 u64 64) u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3778,(R Z7518 u46 46),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4275 u106 106),(R (R Z7733 u31 31) u94 94),(R u68 Z162 68)⟩,⟨(R u86 Z1125 86),(R Z5402 u112 112),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2151,Z6146,Z2151,Z2151⟩,⟨(R u57 Z3015 57),(R Z7078 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z387,(R Z4479 u102 102),(R (R Z7845 u46 46) u64 64),Z387⟩,⟨Z1313,(R Z5526 u102 102),Z1313,Z1313⟩,⟨(R u103 Z2441 103),(R Z6414 u31 31),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3337,(R Z7260 u31 31),Z3337,Z3337⟩⟩,⟨⟨Z618,(R Z4653 u112 112),Z618,Z618⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5691 u102 102) u112 112),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u124 Z2701 124),Z6622,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3620,Z7438,Z3620,Z3620⟩⟩,⟨⟨(R u86 Z903 86),(R (R Z5270 u106 106) u112 112),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1864 68),Z5828,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2859,Z6910,Z2859,Z2859⟩,⟨Z3808,(R Z7587 u64 64),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,Z7641,(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R Z5313 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2009 103),Z5868,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2908,(R Z6958 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4324 u91 91) u102 102),(R (R (R Z7765 u46 46) u64 64) u94 94),(R u65 Z206 65)⟩,⟨Z1172,(R (R Z5445 u91 91) u102 102),Z1172,Z1172⟩,⟨Z2228,(R Z6230 u64 64),Z2228,Z2228⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7134 u47 47) u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z464,(R (R Z4564 u106 106) u112 112),Z464,Z464⟩,⟨Z1394,(R Z5559 u112 112),Z1394,Z1394⟩,⟨Z2573,(R Z6493 u94 94),Z2573,Z2573⟩,⟨Z3418,(R Z7290 u47 47),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z696 78),Z4702,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1736,(R Z5764 u106 106),Z1736,Z1736⟩,⟨(R u117 Z2738 117),(R Z6702 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3710,Z7461,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4190,(R Z7672 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),Z5339,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2028 103),Z6010,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u121 Z2932 121),(R Z7013 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4373 u102 102),(R (R (R Z7795 u31 31) u47 47) u64 64),(R u15 Z289 15)⟩,⟨Z1215,(R Z5476 u91 91),Z1215,Z1215⟩,⟨(R Z2267 u60 60),Z6302,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3208 u94 94),(R Z7185 u47 47),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4592,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1485,Z5579,Z1485,Z1485⟩,⟨Z2618,(R Z6549 u94 94),Z2618,Z2618⟩,⟨Z3498,(R (R Z7359 u47 47) u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5200,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u103 Z1796 103),(R Z5789 u112 112),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2755 53),Z6787,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3738,Z7481,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4248,(R Z7700 u31 31),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),Z5388,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2086 57),(R Z6098 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2956 57),Z7048,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4406,(R Z7817 u64 64),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),(R Z5497 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2330,(R Z6361 u94 94),Z2330,Z2330⟩,⟨(R u124 Z3291 124),(R Z7224 u47 47),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u68 Z583 68),Z4633,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5675 u102 102),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2673,(R (R Z6586 u31 31) u46 46),Z2673,Z2673⟩,⟨Z3589,(R Z7420 u47 47),Z3589,Z3589⟩⟩,⟨⟨Z879,Z5229,Z879,Z879⟩,⟨(R u4 Z1836 4),Z5812,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2819 53),(R Z6877 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3786,(R Z7533 u31 31),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4290,(R (R (R Z7738 u31 31) u47 47) u94 94),(R u68 Z166 68)⟩,⟨Z1129,Z5410,Z1129,Z1129⟩,⟨(R Z2158 u46 46),(R Z6166 u64 64),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3092 124),Z7084,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4493 u102 102),(R (R Z7851 u46 46) u64 64),(R u1 Z398 1)⟩,⟨Z1328,(R Z5531 u102 102),Z1328,Z1328⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6434 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3352,Z7265,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z632 78),(R Z4665 u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1689 65),(R Z5697 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2709 124),Z6646,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3637,(R Z7443 u64 64),Z3637,Z3637⟩⟩,⟨⟨Z924,Z5283,Z924,Z924⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5834,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R Z2881 u64 64),(R Z6923 u31 31),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3828,(R (R Z7596 u64 64) u94 94),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R Z7645 u94 94),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R Z5321 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2013 103),Z5958,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u57 Z2914 57),(R Z6981 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4344 u91 91) u112 112),(R (R Z7772 u31 31) u46 46),(R u65 Z213 65)⟩,⟨Z1179,(R (R Z5449 u91 91) u102 102),Z1179,Z1179⟩,⟨(R Z2238 u123 123),Z6242,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3158,(R (R Z7144 u31 31) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z490 u106 106),(R Z4572 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1405 32),Z5564,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2585,Z6510,Z2585,Z2585⟩,⟨Z3427,(R Z7298 u31 31),Z3427,Z3427⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4708,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5769 u106 106) u112 112),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u117 Z2742 117),(R Z6712 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3718,Z7466,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4200,(R Z7681 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1036 53),(R (R Z5356 u102 102) u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2042,Z6038,Z2042,Z2042⟩,⟨(R u121 Z2940 121),(R Z7026 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4382 u106 106),Z7801,(R u103 Z323 103)⟩,⟨(R Z1233 u96 96),(R (R Z5481 u91 91) u112 112),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6314 u31 31),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R (R Z3233 u31 31) u64 64),Z7191,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4604,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1496 u94 94),Z5586,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2646,(R (R Z6556 u46 46) u94 94),Z2646,Z2646⟩,⟨Z3539,(R (R Z7369 u31 31) u64 64),Z3539,Z3539⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5210 u91 91) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z1803 103),Z5794,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2761 53),(R Z6809 u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3758,(R (R Z7485 u46 46) u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4256 u91 91),(R Z7715 u47 47),(R u4 Z154 4)⟩,⟨(R u86 Z1105 86),Z5392,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u121 Z2121 121),Z6118,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2977 121),(R Z7059 u31 31),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4417,(R (R Z7829 u46 46) u64 64),(R u68 Z367 68)⟩,⟨Z1294,(R Z5502 u91 91),Z1294,Z1294⟩,⟨Z2344,Z6382,Z2344,Z2344⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7237 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u68 Z590 68),Z4641,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1617 32),(R (R Z5680 u102 102) u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2690 u60 60),(R Z6594 u31 31),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3595,(R Z7425 u31 31),Z3595,Z3595⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z5248 u102 102) u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u68 Z1851 68),(R Z5818 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6885,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,⟨Z3794,Z7567,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4294,(R (R Z7745 u47 47) u94 94),(R u68 Z170 68)⟩,⟨(R Z1153 u31 31),Z5417,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨(R u124 Z3096 124),Z7107,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4506 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1335 u94 94),(R Z5545 u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6450,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3359,(R Z7269 u47 47),Z3359,Z3359⟩⟩,⟨⟨Z644,(R Z4670 u112 112),Z644,Z644⟩,⟨(R u65 Z1700 65),(R Z5703 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2722 53),(R Z6662 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3644,(R (R Z7449 u46 46) u94 94),Z3644,Z3644⟩⟩,⟨⟨Z938,(R Z5292 u112 112),Z938,Z938⟩,⟨(R u117 Z1917 117),(R Z5845 u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2890,(R Z6929 u47 47),Z2890,Z2890⟩,⟨Z3832,(R (R Z7604 u31 31) u64 64),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R (R Z7649 u47 47) u94 94),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R Z5328 u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2020 103),Z5978,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u57 Z2920 57),(R (R Z6997 u46 46) u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z225,(R Z4353 u91 91),(R Z7782 u31 31),Z225⟩,⟨(R u32 Z1187 32),(R (R Z5465 u91 91) u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2242,(R Z6258 u31 31),Z2242,Z2242⟩,⟨(R (R Z3182 u46 46) u64 64),Z7165,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4576 u106 106),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5568 u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2601,(R Z6530 u64 64),Z2601,Z2601⟩,⟨Z3462,(R Z7304 u47 47),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z710 15),Z4716,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1779,(R Z5777 u106 106),Z1779,Z1779⟩,⟨(R u117 Z2747 117),(R Z6738 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3725,(R Z7473 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z88,Z4224,(R Z7687 u64 64),Z88⟩,⟨(R u53 Z1043 53),(R Z5362 u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2047,Z6054,Z2047,Z2047⟩,⟨(R u121 Z2944 121),(R Z7034 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4394 u112 112),(R Z7805 u47 47),(R u4 Z339 4)⟩,⟨(R u57 Z1244 57),(R Z5486 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6330,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3245,Z7195,Z3245,Z3245⟩⟩,⟨⟨(R u4 Z561 4),Z4620,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1501 32),(R (R Z5666 u102 102) u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2661 u123 123),(R Z6562 u94 94),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3550,(R Z7395 u47 47),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z843 65),(R Z5218 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z5798 u112 112),Z1818,Z1818⟩,⟨(R u117 Z2784 117),(R Z6825 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3762,(R Z7502 u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4266 u102 102),(R Z7726 u64 64),(R u4 Z158 4)⟩,⟨(R u86 Z1118 86),(R Z5397 u112 112),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u121 Z2128 121),(R Z6130 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3011 57),(R Z7073 u31 31),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4474 u102 102) u106 106),(R (R Z7837 u46 46) u47 47),(R u68 Z377 68)⟩,⟨Z1302,(R (R Z5522 u102 102) u106 106),Z1302,Z1302⟩,⟨(R u78 Z2384 78),Z6402,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3323,(R (R Z7253 u46 46) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z611 15),Z4646,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z5685 u102 102),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u124 Z2697 124),Z6606,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3614,Z7432,Z3614,Z3614⟩⟩,⟨⟨(R u86 Z895 86),(R Z5256 u102 102),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1859 68),Z5823,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2845 117),Z6902,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3801,(R Z7577 u64 64),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4306,(R (R Z7755 u46 46) u94 94),(R u68 Z174 68)⟩,⟨Z1161,(R Z5423 u91 91),Z1161,Z1161⟩,⟨(R Z2215 u47 47),(R Z6198 u31 31),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 (R Z3100 u123 123) 124),(R Z7118 u94 94),(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4511 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1339 u94 94),(R Z5550 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6462,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3376,(R Z7279 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z680 78),Z4678,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1718,(R (R Z5754 u106 106) u112 112),Z1718,Z1718⟩,⟨(R u53 Z2727 53),(R Z6678 u47 47),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3671,(R Z7453 u31 31),Z3671,Z3671⟩⟩,⟨⟨Z956,(R Z5297 u112 112),Z956,Z956⟩,⟨(R Z1946 u46 46),(R Z5852 u112 112),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2899,Z6938,Z2899,Z2899⟩,⟨Z3839,(R Z7620 u47 47),Z3839,Z3839⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37002 ok37002)
