import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s33660 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211625) (lf 855774099891585056) (lf 90117)) (node (lf 11476983971) (lf 125351036895276) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 1135033558256975974) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 1044938477039058956) (lf 8389533805) (lf 8389533805))) (node (node (lf 1384593) (lf 126452897726508) (lf 1153040262600785952) (lf 1384593)) (node (lf 3959808043) (lf 7896044228741662457902) (lf 3959808043) (lf 3959808043)) (node (lf 122609439695047) (lf 1022435872735952918) (lf 122609439695047) (lf 122609439695047)) (node (lf 7986798647) (lf 1153022669206519822) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027202705) (lf 8926396470) (lf 8560118009296671146032) (lf 14027202705)) (node (lf 12550840499) (lf 8486529193584326639668) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 124806381666352) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3416479) (lf 1153018271562596372) (lf 3416479) (lf 3416479))) (node (node (lf 1270046982567772170) (lf 1135024762163740679) (lf 1153049060304551992) (lf 1270046982567772170)) (node (lf 16980091061) (lf 963872582355566650) (lf 16980091061) (lf 16980091061)) (node (lf 1062977070778040484) (lf 6789041407241773760524) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3211577) (lf 936845489583030294) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1204359) (lf 3424627) (lf 846773497706709024) (lf 1204359)) (node (lf 125906229436579) (lf 981896874993221676) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107521091) (lf 1022435872064864268) (lf 6107521091) (lf 6107521091)) (node (lf 7584210991) (lf 140752387670028) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403045515) (lf 918829990421299246) (lf 8560081973902582349860) (lf 10403045515)) (node (lf 1433647) (lf 9298086850338686091310) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 124807187529760) (lf 6107619411) (lf 6107619411)) (node (lf 15638143161) (lf 1153040261392826382) (lf 15638143161) (lf 15638143161))) (node (node (lf 7748434236364146507923) (lf 1026922978548154426) (lf 1044939578966605872) (lf 7748434236364146507923)) (node (lf 103916265447603) (lf 927853678659469366) (lf 103916265447603) (lf 103916265447603)) (node (lf 12765696388745191374874) (lf 140752723574840) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3326221) (lf 1044939577087557652) (lf 3326221) (lf 3326221))) (node (node (lf 10403094669) (lf 1035953267681312868) (lf 17181573308) (lf 10403094669)) (node (lf 13624713411) (lf 8043708269816829296716) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 7305586270103599759372) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178821) (lf 1044938477710147606) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1351813) (lf 3441023) (lf 8560118000500578123808) (lf 1351813)) (node (lf 127005338427555) (lf 1144031961552699436) (lf 127005338427555) (lf 127005338427555)) (node (lf 12249052438445024641036) (lf 124808529559566) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1657386792662171696) (lf 1153006176531857422) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 918813498284261508) (lf 1144009971790233646) (lf 936857585150640164) (lf 918813498284261508)) (node (lf 96218744414351) (lf 1035926877187260468) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564237461) (lf 124807321780260) (lf 14564237461) (lf 14564237461)) (node (lf 14020088513050675347548) (lf 6125039689778361270292) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10256777027746147745798) (lf 981896877879017548) (lf 8560262124484747264048) (lf 10256777027746147745798)) (node (lf 31339772698647) (lf 1135024762163740726) (lf 31339772698647) (lf 31339772698647)) (node (lf 140202699612367) (lf 127558584090728) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326231) (lf 1044957169273602068) (lf 3326231) (lf 3326231))) (node (node (lf 14966595739) (lf 139646903238768) (lf 17181573310) (lf 14966595739)) (node (lf 125907840311491) (lf 9371972922318135263308) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257833) (lf 936836692818788364) (lf 15638257833) (lf 15638257833)) (node (lf 3457359) (lf 122055857766422) (lf 3457359) (lf 3457359)))) (node (node (node (lf 335889) (lf 112159112134700) (lf 140750240350240) (lf 335889)) (node (lf 7046897705) (lf 7527082325669036064814) (lf 7046897705) (lf 7046897705)) (node (lf 1062963875027648652) (lf 1022424877485293588) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023603) (lf 936839991487938574) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 98965107114036) (lf 104466222465062) (lf 1187857)) (node (lf 7583703057) (lf 8486421107193269551156) (lf 7583703057) (lf 7583703057)) (node (lf 119311441748119) (lf 114360350171174) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304358953183) (lf 7969732111551181389844) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 3825475609) (lf 113258624057422) (lf 140750240546872) (lf 3825475609)) (node (lf 1414197357163462682) (lf 7600977394952135344186) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 811075) (lf 14899871843) (lf 811075) (lf 811075)) (node (lf 3391789) (lf 7969714098252183502870) (lf 3391789) (lf 3391789))) (node (node (lf 14966841487) (lf 98959670804524) (lf 122060287901784) (lf 14966841487)) (node (lf 127008023060679) (lf 9371927891819419615318) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958125) (lf 7231916387398939181068) (lf 1958125) (lf 1958125)) (node (lf 3318163) (lf 8560117997202043240474) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3391851) (lf 7969732118148251156512) (lf 548871)) (node (lf 1351717) (lf 139646432886828) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 1022398488668962828) (lf 14027399365) (lf 14027399365)) (node (lf 7315693613) (lf 140750240186380) (lf 7315693613) (lf 7315693613))) (node (node (lf 1646761) (lf 138547391594540) (lf 140752387833888) (lf 1646761)) (node (lf 11745452195) (lf 837765195719196718) (lf 11745452195) (lf 11745452195)) (node (lf 8781587041621250719886) (lf 140752723296278) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023639) (lf 1044938477173276686) (lf 2023639) (lf 2023639))) (node (node (lf 1812111379) (lf 138546787041287) (lf 891816092124102704) (lf 1812111379)) (node (lf 12550824083) (lf 9298194940028278063156) (lf 12550824083) (lf 12550824083)) (node (lf 5973401673) (lf 140749300326448) (lf 5973401673) (lf 5973401673)) (node (lf 3383707) (lf 7969822183543728963604) (lf 3383707) (lf 3383707))) (node (node (lf 1532059) (lf 1026940570734198874) (lf 12752224348) (lf 1532059)) (node (lf 17114325179) (lf 981886980865081402) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 8559928838321111941132) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 8560081966206000955414) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3187075) (lf 7969786161343779700768) (lf 1335435)) (node (lf 8412526037914533249156) (lf 1135019264605519916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698520779) (lf 140752723214348) (lf 14698520779) (lf 14698520779)) (node (lf 8523735119) (lf 8559955861018387841038) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624369291) (lf 981880385204600878) (lf 936849888569131044) (lf 13624369291)) (node (lf 25841409253391) (lf 9298140893534214635566) (lf 25841409253391) (lf 25841409253391)) (node (lf 6107586579) (lf 1022425977802244128) (lf 6107586579) (lf 6107586579)) (node (lf 135255501242552) (lf 1153049057485979662) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1243022085866012676) (lf 102263507779642) (lf 8560172052492199690288) (lf 1243022085866012676)) (node (lf 103915996995733) (lf 1135019264605519926) (lf 103915996995733) (lf 103915996995733)) (node (lf 1126021967331868874) (lf 124807858847814) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260687) (lf 8560181044298291658772) (lf 3260687) (lf 3260687))) (node (node (lf 12684894357) (lf 1144039658604183652) (lf 14899707996) (lf 12684894357)) (node (lf 8338874188302428700867) (lf 8043744298613848326220) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 1153003977374351372) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293509) (lf 1044939577221775382) (lf 3293509) (lf 3293509)))) (node (node (node (lf 188423) (lf 95666437472300) (lf 114361827065888) (lf 188423)) (node (lf 1035923583082487942) (lf 1135026961187029036) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12249124504285601103884) (lf 1044959917650018318) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 958563) (lf 855771899660337166) (lf 958563) (lf 958563))) (node (node (lf 9961593089371192508422) (lf 837768495663366196) (lf 1044949473765949476) (lf 9961593089371192508422)) (node (lf 7010555477762724118670) (lf 7527109350565335220276) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14094467220) (lf 124808529739812) (lf 14094467220) (lf 14094467220)) (node (lf 14020088513050675347548) (lf 855771900062990356) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 118207768879251) (lf 112159246647372) (lf 140749300269104) (lf 118207768879251)) (node (lf 11437512780695877238806) (lf 119854284357686) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967038159) (lf 124807723843652) (lf 14967038159) (lf 14967038159)) (node (lf 3277083) (lf 7305604289999667413014) (lf 3277083) (lf 3277083))) (node (node (lf 12819112079) (lf 810743593928343596) (lf 17181687998) (lf 12819112079)) (node (lf 15369576645) (lf 9372081008709192351820) (lf 15369576645) (lf 15369576645)) (node (lf 909421) (lf 1153009474932572172) (lf 909421) (lf 909421)) (node (lf 3473751) (lf 855771900465643546) (lf 3473751) (lf 3473751)))) (node (node (node (lf 598057) (lf 113258757996588) (lf 8560172043696106668064) (lf 598057)) (node (lf 15637749927) (lf 810743597954924590) (lf 15637749927) (lf 15637749927)) (node (lf 12322920480632667160590) (lf 1044959918052671508) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1859795) (lf 855780695753490446) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 1144013270459334708) (lf 1044939578295517222) (lf 2214731789)) (node (lf 97318457376912) (lf 8043708256622689763380) (lf 97318457376912) (lf 97318457376912)) (node (lf 119311441649815) (lf 140752723427366) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310257855) (lf 936839991890591764) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10805780631) (lf 1144027563976278094) (lf 936857586492817464) (lf 10805780631)) (node (lf 105016045559963) (lf 918836586081779770) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859747) (lf 17181925584) (lf 1859747) (lf 1859747)) (node (lf 3408175) (lf 6789140491931134230550) (lf 3408175) (lf 3408175))) (node (node (lf 999903581619568782) (lf 963869282075574316) (lf 127557308317788) (lf 999903581619568782)) (node (lf 7896134315035445444742) (lf 1135024762163953750) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941675) (lf 999895883695128588) (lf 1941675) (lf 1941675)) (node (lf 3473761) (lf 140750106083354) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 286739) (lf 3408241) (lf 846768000148488224) (lf 286739)) (node (lf 55528894308389) (lf 981886979388424236) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638077641) (lf 1022407284762116108) (lf 15638077641) (lf 15638077641)) (node (lf 16980484325) (lf 972891878117277708) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812045835) (lf 139646432804871) (lf 6789194542823244169252) (lf 1812045835)) (node (lf 12550758539) (lf 7896125293534955274286) (lf 12550758539) (lf 12550758539)) (node (lf 114912858316945) (lf 124809469181978) (lf 114912858316945) (lf 114912858316945)) (node (lf 17249001705) (lf 140750240202766) (lf 17249001705) (lf 17249001705))) (node (node (lf 10403094675) (lf 918836583665713157) (lf 122058408591408) (lf 10403094675)) (node (lf 31339638464533) (lf 918836583665713206) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777879) (lf 124807321944120) (lf 1777879) (lf 1777879)) (node (lf 3260681) (lf 104466222317588) (lf 3260681) (lf 3260681))) (node (node (lf 14698111115) (lf 119855693824090) (lf 114362364166212) (lf 14698111115)) (node (lf 21475295280) (lf 1026922977138868282) (lf 21475295280) (lf 21475295280)) (node (lf 108203214782563847118798918) (lf 936830095748923404) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3350935) (lf 936849887629606934) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3416479) (lf 1153018272367902752) (lf 1597603)) (node (lf 30239724216359) (lf 1026933971449659436) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893197963) (lf 1022405085873045518) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 6789077437138304417806) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887652990688889487364) (lf 1035923580733145134) (lf 114361827098660) (lf 9887652990688889487364)) (node (lf 11142328842871013425166) (lf 1135002771931398190) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1728659) (lf 124809469231136) (lf 1728659) (lf 1728659)) (node (lf 1007707) (lf 936831195797438484) (lf 1007707) (lf 1007707))) (node (node (lf 12147925139) (lf 1135009369739460666) (lf 8560181059691454447664) (lf 12147925139)) (node (lf 101716973625493) (lf 1035941170838618166) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956382669815962) (lf 127558584074344) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277077) (lf 122059750539284) (lf 3277077) (lf 3277077))) (node (node (lf 87971266199692) (lf 126452897808486) (lf 114362364182596) (lf 87971266199692)) (node (lf 55530505183301) (lf 9371909871923351961676) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498697) (lf 6789095450437302304780) (lf 57731273498697) (lf 57731273498697)) (node (lf 3260743) (lf 936857584211116054) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 98959536521223) (lf 140750106132512) (lf 1237127)) (node (lf 3288670247) (lf 1144039658134208556) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323589) (lf 140754333843470) (lf 130306155323589) (lf 130306155323589)) (node (lf 974931) (lf 1153009475066789902) (lf 974931) (lf 974931))) (node (node (lf 11745239183) (lf 918833289090400308) (lf 140748494962724) (lf 11745239183)) (node (lf 8781505959783715618958) (lf 8412553066105004310580) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 47834326425623) (lf 140752723410980) (lf 47834326425623) (lf 47834326425623)) (node (lf 140754468946108) (lf 7969714097152671875092) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1253401) (lf 1135019265344110668) (lf 104466222612536) (lf 1253401)) (node (lf 3825639449) (lf 125351842578486) (lf 3825639449) (lf 3825639449)) (node (lf 6241853473) (lf 1022435875957178438) (lf 6241853473) (lf 6241853473)) (node (lf 3260709) (lf 6125039690877872898070) (lf 3260709) (lf 3260709))) (node (node (lf 12819062935) (lf 927837185984806956) (lf 972891882009591878) (lf 12819062935)) (node (lf 47834058006599) (lf 9298140911126400680014) (lf 47834058006599) (lf 47834058006599)) (node (lf 892971) (lf 936838891842076684) (lf 892971) (lf 892971)) (node (lf 3277145) (lf 8560036932408750424090) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1253511) (lf 117656804573228) (lf 8560181050895361425440) (lf 1253511)) (node (lf 12416589993) (lf 927837185984872494) (lf 12416589993) (lf 12416589993)) (node (lf 122609573945547) (lf 1022405086409916438) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389566565) (lf 792711605917188110) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805715087) (lf 113258757996598) (lf 122056931508262) (lf 10805715087)) (node (lf 1466419) (lf 9371873829932193398836) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 124807187660848) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099197104318) (lf 846773496901402644) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12416393365) (lf 1026938371710943318) (lf 122059750834232) (lf 12416393365)) (node (lf 9224227824150620029098) (lf 8043708259921224646714) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280644) (lf 17180680284) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375413) (lf 7305658333195195957270) (lf 3375413) (lf 3375413))) (node (node (lf 270353) (lf 98963563118636) (lf 140753059315816) (lf 270353)) (node (lf 8486466157489704943750) (lf 9371972930014716657754) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958059) (lf 7231952416195958210572) (lf 1958059) (lf 1958059)) (node (lf 3391845) (lf 122059750588442) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 936839992695898144) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 1135009369000722476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107537483) (lf 124807321583628) (lf 6107537483) (lf 6107537483)) (node (lf 1957999) (lf 140751448145932) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 95666437537838) (lf 936845490522554404) (lf 9597722763)) (node (lf 26941055082509) (lf 9371864819434403758126) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912791199888) (lf 140754333941786) (lf 114912791199888) (lf 114912791199888)) (node (lf 16577667257) (lf 972891878251495438) (lf 16577667257) (lf 16577667257))) (node (node (lf 12013723795) (lf 927843786880041018) (lf 891817191635730480) (lf 12013723795)) (node (lf 11363716797751741530148) (lf 1035930175722176566) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1777817) (lf 1022435875017654328) (lf 1777817) (lf 1777817)) (node (lf 3195149) (lf 140750106034196) (lf 3195149) (lf 3195149))) (node (node (lf 14698373275) (lf 1135026961187028999) (lf 118761215983704) (lf 14698373275)) (node (lf 1597507) (lf 9371981919621785370682) (lf 1597507) (lf 1597507)) (node (lf 135805324288199) (lf 5682272791614206427148) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473729) (lf 104466222333974) (lf 3473729) (lf 3473729)))) (node (node (node (lf 303109) (lf 3539325) (lf 7305739403486046912544) (lf 303109)) (node (lf 88859811084653856798556166) (lf 981902372551442476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 1022418280012775438) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040714415) (lf 1153003977508569102) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887797121270329483268) (lf 1135002771930857477) (lf 114361961316388) (lf 9887797121270329483268)) (node (lf 97318524477583) (lf 918833285130797108) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569923) (lf 1022408385884373028) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 936833394820726804) (lf 2056411) (lf 2056411))) (node (node (lf 1237015) (lf 927853682484691020) (lf 122059750768688) (lf 1237015)) (node (lf 828761849185206420) (lf 981902372551442486) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8389369933) (lf 124807858864198) (lf 8389369933) (lf 8389369933)) (node (lf 3211543) (lf 8560262109091584475156) (lf 3211543) (lf 3211543))) (node (node (lf 103364831641740) (lf 138546787516421) (lf 118761216000088) (lf 103364831641740)) (node (lf 11953940561512599404548) (lf 9371927886321861476428) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282128667113555558440) (lf 846764700271378444) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490125) (lf 122059750555670) (lf 3490125) (lf 3490125)))) (node (node (node (lf 204807) (lf 102258474057733) (lf 972881983854805024) (lf 204807)) (node (lf 3825541157) (lf 139646433361964) (lf 3825541157) (lf 3825541157)) (node (lf 1062963875027697860) (lf 1022408384810631188) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 679987) (lf 8560027918612425900046) (lf 679987) (lf 679987))) (node (node (lf 13892706443) (lf 1035926879268028468) (lf 936845490656772134) (lf 13892706443)) (node (lf 62125695688749) (lf 9371783757939645825076) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104419557713788950) (lf 124807187578918) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1720444884832141422) (lf 6493992585651732906004) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 5972893719) (lf 1144026464598868044) (lf 140750106329144) (lf 5972893719)) (node (lf 101716906541208) (lf 1135033558256894006) (lf 101716906541208) (lf 101716906541208)) (node (lf 23623041056) (lf 140752723689542) (lf 23623041056) (lf 23623041056)) (node (lf 3227943) (lf 855771900197208086) (lf 3227943) (lf 3227943))) (node (node (lf 14966841499) (lf 1035923578652311596) (lf 999917877820325958) (lf 14966841499)) (node (lf 98531217785703672605851654) (lf 1135020364117442638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811083) (lf 8560036924712169029644) (lf 811083) (lf 811083)) (node (lf 3440987) (lf 8560081968405024210970) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1253509) (lf 119855827861548) (lf 122059750637600) (lf 1253509)) (node (lf 1400875) (lf 1135002771930923054) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 1022418280549646358) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523800679) (lf 7231952417295469838350) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456909) (lf 119855827861558) (lf 7231952435987167510576) (lf 11879456909)) (node (lf 3691405347) (lf 8412697181293080428596) (lf 3691405347) (lf 3691405347)) (node (lf 135804116066455) (lf 114361021259824) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 7969786154746709934100) (lf 3162371) (lf 3162371))) (node (node (lf 14564139161) (lf 117655261069319) (lf 1044936275599786040) (lf 14564139161)) (node (lf 9224227823600260169882) (lf 9371873833230728282170) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 130307766132901) (lf 17181925598) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408183) (lf 846773497035620374) (lf 3408183) (lf 3408183))) (node (node (lf 2617548835) (lf 112155286749228) (lf 140753059430504) (lf 2617548835)) (node (lf 7047028807) (lf 9372081016405773746266) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 8560117989505461846028) (lf 1663147) (lf 1663147)) (node (lf 3408231) (lf 6125057710773940551712) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 90119) (lf 3260777) (lf 7231862355198526914592) (lf 90119)) (node (lf 12013854883) (lf 126450682740780) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 1144040757645934694) (lf 14027399367) (lf 14027399367)) (node (lf 7584194637) (lf 140750105968652) (lf 7584194637) (lf 7584194637))) (node (node (lf 1646737) (lf 7516553221) (lf 122056528855072) (lf 1646737)) (node (lf 3154468875) (lf 8043618181331607306286) (lf 3154468875) (lf 3154468875)) (node (lf 122609439662223) (lf 124809469149206) (lf 122609439662223) (lf 122609439662223)) (node (lf 7986667575) (lf 104466222268430) (lf 7986667575) (lf 7986667575))) (node (node (lf 7674638256168252850316) (lf 9060614198) (lf 1153022671488221232) (lf 7674638256168252850316)) (node (lf 12148170915) (lf 1026919678603984948) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061472918) (lf 122057602654256) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3482023) (lf 855785094202720276) (lf 3482023) (lf 3482023))) (node (node (lf 1270064574753816586) (lf 1135024762902249558) (lf 108864403374150) (lf 1270064574753816586)) (node (lf 138551150198964) (lf 9298122885732774887482) (lf 138551150198964) (lf 138551150198964)) (node (lf 8707908163813707907236) (lf 846754804666581004) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309881) (lf 7969786155846221561878) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1335431) (lf 3539315) (lf 855780696961450016) (lf 1335431)) (node (lf 125906229469349) (lf 1026932871938015276) (lf 125906229469349) (lf 125906229469349)) (node (lf 6107521035) (lf 124803965747212) (lf 6107521035) (lf 6107521035)) (node (lf 8523735143) (lf 1153049057351761932) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476787339) (lf 918829990555516974) (lf 1153018272636338212) (lf 11476787339)) (node (lf 26941189349415) (lf 963865985285799982) (lf 26941189349415) (lf 26941189349415)) (node (lf 5839151171) (lf 124807321747488) (lf 5839151171) (lf 5839151171)) (node (lf 140753999036632) (lf 122055320895502) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 1220629) (lf 1026922978682372154) (lf 140750240481328) (lf 1220629)) (node (lf 101716973740197) (lf 963882476215304246) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765696388745191309338) (lf 140754334187576) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3162383) (lf 8560172037099036901396) (lf 3162383) (lf 3162383))) (node (node (lf 12684845205) (lf 125353251962980) (lf 118759873019992) (lf 12684845205)) (node (lf 14161584323) (lf 927853680941187148) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394310) (lf 936831195260567564) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195205) (lf 140750106050582) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1613957) (lf 3473791) (lf 1153022670414479392) (lf 1613957)) (node (lf 783718705347707014) (lf 1026940568519524396) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12249124496039062568972) (lf 1022435872199081998) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1657386792662138928) (lf 6051252710184853962766) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1171471) (lf 1144009971924451374) (lf 1153030367264423972) (lf 1171471)) (node (lf 105015105904783) (lf 98963563135028) (lf 105015105904783) (lf 105015105904783)) (node (lf 14497235140) (lf 1022424878559035428) (lf 14497235140) (lf 14497235140)) (node (lf 1711436586065756268) (lf 6493974571253223391252) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 84023517546404981246148614) (lf 981896878013235276) (lf 1153040263674527792) (lf 84023517546404981246148614)) (node (lf 11437233557518980268054) (lf 1144031961552699446) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 14967070927) (lf 1022425980218163268) (lf 14967070927) (lf 14967070927)) (node (lf 3162395) (lf 1153049057888632852) (lf 3162395) (lf 3162395))) (node (node (lf 10805764239) (lf 139647037456496) (lf 140751985426520) (lf 10805764239)) (node (lf 15369543875) (lf 1035940071998275660) (lf 15369543875) (lf 15369543875)) (node (lf 15638241481) (lf 7969714092754625363980) (lf 15638241481) (lf 15638241481)) (node (lf 3490127) (lf 1044957169407819798) (lf 3490127) (lf 3490127)))) (node (node (node (lf 598033) (lf 112155286667271) (lf 7305793446681575456800) (lf 598033)) (node (lf 11342766245) (lf 7600869301964008489006) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 1022425976996937748) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 1153012773601722382) (lf 2056419) (lf 2056419))) (node (node (lf 1140973581) (lf 1135006071070359604) (lf 1044938478783889446) (lf 1140973581)) (node (lf 91882494582086001678942224) (lf 918833287546896436) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881991) (lf 124808529756198) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304358953151) (lf 738671708923527188) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 5972959257) (lf 113258758275150) (lf 936856486981173304) (lf 5972959257)) (node (lf 1414197357163397146) (lf 7896125300132025040954) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1876195) (lf 15235530960) (lf 1876195) (lf 1876195)) (node (lf 3440941) (lf 720658409925640214) (lf 3440941) (lf 3440941))) (node (node (lf 855771900466610318) (lf 837768490630152236) (lf 1044953874765250648) (lf 855771900466610318)) (node (lf 127007486173379) (lf 1026938370301657174) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941731) (lf 7305703363693911605260) (lf 1941731) (lf 1941731)) (node (lf 3375457) (lf 1153022670011826202) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 155659) (lf 3457387) (lf 8560027928508030550048) (lf 155659)) (node (lf 29140078338083) (lf 918836583665713196) (lf 29140078338083) (lf 29140078338083)) (node (lf 14564270277) (lf 1022399588180606988) (lf 14564270277) (lf 14564270277)) (node (lf 8389501005) (lf 1153029266142167052) (lf 8389501005) (lf 8389501005))) (node (node (lf 7379454317793767374980) (lf 138547525812268) (lf 1153049058693939232) (lf 7379454317793767374980)) (node (lf 12550791339) (lf 9297996778346138517550) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092566125297806) (lf 1022424877887946778) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114783975) (lf 140750105985038) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812127763) (lf 138547525812278) (lf 114361827196976) (lf 1812127763)) (node (lf 837768498751226002) (lf 9371981916323250487348) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5973401625) (lf 140752723509296) (lf 5973401625) (lf 5973401625)) (node (lf 3178761) (lf 999900282278576148) (lf 3178761) (lf 3178761))) (node (node (lf 1794203) (lf 1026940570868416602) (lf 14899724476) (lf 1794203)) (node (lf 17114325167) (lf 9298140900131284402234) (lf 17114325167) (lf 17114325167)) (node (lf 57731273252903) (lf 1152999579327774732) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473723) (lf 1153018271696814102) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597579) (lf 3219847) (lf 792721501521838112) (lf 1597579)) (node (lf 1026919682161262724) (lf 1144026463994478636) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13758980235) (lf 140754333827084) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 1153002877996924942) (lf 8523735087) (lf 8523735087))) (node (node (lf 7453250302387237781643) (lf 981880385338818606) (lf 828752497564123172) (lf 7453250302387237781643)) (node (lf 11142049619144025096206) (lf 1026916380069101614) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 1761491) (lf 124808529707040) (lf 1761491) (lf 1761491)) (node (lf 140753059381432) (lf 5903633724897170210836) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 1243022086067363844) (lf 102262098051079) (lf 1153029268558086192) (lf 1243022086067363844)) (node (lf 99517816152213) (lf 1144026463994478646) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126021967331868826) (lf 15235416252) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178773) (lf 1153030366190682132) (lf 3178773) (lf 3178773))) (node (node (lf 12684894349) (lf 1144039658738401380) (lf 17181409372) (lf 12684894349)) (node (lf 1613893) (lf 8412679180088710447180) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 5903651734897633214476) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342661) (lf 140750240268310) (lf 3342661) (lf 3342661)))) (node (node (node (lf 319495) (lf 95666571690028) (lf 103364831182880) (lf 319495)) (node (lf 1035923583015338118) (lf 1144034160575987756) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 140747018625038) (lf 114912724082885) (lf 114912724082885)) (node (lf 958547) (lf 7231844330904412749838) (lf 958547) (lf 958547))) (node (node (lf 81605370723237347941498886) (lf 837768495797583924) (lf 140751448342564) (lf 81605370723237347941498886)) (node (lf 8781505959783715651750) (lf 7600896326860307644468) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14497120404) (lf 124805576359972) (lf 14497120404) (lf 14497120404)) (node (lf 141304224653501) (lf 7231844334202947633172) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14429659287) (lf 1135019264605519877) (lf 1044957171152650288) (lf 14429659287)) (node (lf 1515577) (lf 1135026961187029046) (lf 1515577) (lf 1515577)) (node (lf 17114587351) (lf 124809469526084) (lf 17114587351) (lf 17114587351)) (node (lf 3178789) (lf 936833394954944534) (lf 3178789) (lf 3178789))) (node (node (lf 14966595727) (lf 95661135872044) (lf 1153030369411907652) (lf 14966595727)) (node (lf 15369609413) (lf 963883577471844430) (lf 15369609413) (lf 15369609413)) (node (lf 893027) (lf 6493992581253686394892) (lf 893027) (lf 893027)) (node (lf 3178841) (lf 936838892781600794) (lf 3178841) (lf 3178841)))) (node (node (node (lf 79791760605869320014184452) (lf 117653515894789) (lf 1153029267484344352) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 9297969756748374245422) (lf 11879653541) (lf 11879653541)) (node (lf 1504262753983479822) (lf 1130531059751780372) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 1859763) (lf 7231916388498450808846) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 102263507337270) (lf 140750240399398) (lf 3288473613)) (node (lf 11879694480) (lf 8486430114392524308532) (lf 11879694480) (lf 11879694480)) (node (lf 135804250415255) (lf 140754334040102) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445881521099734106334) (lf 7969741118750436147220) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12416393367) (lf 1144027564110495822) (lf 8560181064089500958776) (lf 12416393367)) (node (lf 103916399648923) (lf 9298077849736501100602) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876069) (lf 124809469689944) (lf 1876069) (lf 1876069)) (node (lf 3440943) (lf 936838892513165334) (lf 3440943) (lf 3440943))) (node (node (lf 999903581619536014) (lf 981883680853491756) (lf 17181573212) (lf 999903581619536014)) (node (lf 8486430125394151096454) (lf 1144031961552912470) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958115) (lf 8560081960708442816524) (lf 1958115) (lf 1958115)) (node (lf 3490145) (lf 1044939577490210842) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548883) (lf 3441009) (lf 855775199403229216) (lf 548883)) (node (lf 55528894341157) (lf 1026922976333217836) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638143177) (lf 1022408384273760268) (lf 15638143177) (lf 15638143177)) (node (lf 15906676941) (lf 114358605283340) (lf 15906676941) (lf 15906676941))) (node (node (lf 5033271307) (lf 139647037456428) (lf 846773497975144484) (lf 5033271307)) (node (lf 837765199679471754) (lf 8043699246124900122670) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912791199944) (lf 1044959918455324698) (lf 114912791199944) (lf 114912791199944)) (node (lf 17249001689) (lf 1153029266276384782) (lf 17249001689) (lf 17249001689))) (node (node (lf 12013707411) (lf 918836587491065914) (lf 1044938479454978096) (lf 12013707411)) (node (lf 64325255864357) (lf 927843783054671926) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564384969) (lf 1022424879901212728) (lf 14564384969) (lf 14564384969)) (node (lf 3293449) (lf 114361826967572) (lf 3293449) (lf 3293449))) (node (node (lf 14698373275) (lf 119855828041818) (lf 140750643232836) (lf 14698373275)) (node (lf 21475295264) (lf 9371972912422530613306) (lf 21475295264) (lf 21475295264)) (node (lf 108203214782563847118798886) (lf 7969660049559096819724) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375425) (lf 828744800982728726) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 846777895753285664) (lf 7158066364012550996100)) (node (lf 30239724199971) (lf 113257214492716) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698504387) (lf 1022407284896333838) (lf 14698504387) (lf 14698504387)) (node (lf 16040911023) (lf 7231799294908138962958) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797105876965343236) (lf 1035923580867362862) (lf 103365099618340) (lf 9887797105876965343236)) (node (lf 97318524510375) (lf 1144009971320356910) (lf 97318524510375) (lf 97318524510375)) (node (lf 14698602707) (lf 1044959918857977888) (lf 14698602707) (lf 14698602707)) (node (lf 1007675) (lf 7969669061156398088212) (lf 1007675) (lf 1007675))) (node (node (lf 1253525) (lf 1144016568860000314) (lf 1153030368069730352) (lf 1253525)) (node (lf 103915996881045) (lf 113257214492726) (lf 103915996881045) (lf 103915996881045)) (node (lf 6241869901) (lf 17181728956) (lf 6241869901) (lf 6241869901)) (node (lf 3293461) (lf 1044949472692207636) (lf 3293461) (lf 3293461))) (node (node (lf 103364831690900) (lf 1135033558861054054) (lf 114362498400326) (lf 103364831690900)) (node (lf 11953832472922519257092) (lf 8412697194487219961932) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454243913) (lf 6051252709085342334988) (lf 62129454243913) (lf 62129454243913)) (node (lf 3342663) (lf 999907978994302998) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1368199) (lf 98965106622508) (lf 882809991307231264) (lf 1368199)) (node (lf 3825541159) (lf 126451354222636) (lf 3825541159) (lf 3825541159)) (node (lf 114912724033677) (lf 1022399588717477908) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 6789140487533087719438) (lf 974899) (lf 974899))) (node (node (lf 13892722831) (lf 981883683873701940) (lf 1153049058962374692) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 8486340042399976734772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426780905495) (lf 140754334023716) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105000063164) (lf 999887088138846228) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1677910037) (lf 1144026463994478597) (lf 882808893406216248) (lf 1677910037)) (node (lf 11511025036863824265240) (lf 1135032458745249846) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 23623073880) (lf 124807858061382) (lf 23623073880) (lf 23623073880)) (node (lf 3309861) (lf 6493974572352735019030) (lf 3309861) (lf 3309861))) (node (node (lf 14966546583) (lf 963865983540641836) (lf 114362497597510) (lf 14966546583)) (node (lf 56630687899719) (lf 1026933972255146062) (lf 56630687899719) (lf 56630687899719)) (node (lf 909411) (lf 999889286625263628) (lf 909411) (lf 909411)) (node (lf 3342681) (lf 846773497304055834) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1384583) (lf 119852807585797) (lf 1153030366995988512) (lf 1384583)) (node (lf 15637815465) (lf 1026916379263418414) (lf 15637815465) (lf 15637815465)) (node (lf 114912858300559) (lf 1022407285433204758) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389566517) (lf 999895883829346318) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879456911) (lf 117656670355510) (lf 140752387883046) (lf 11879456911)) (node (lf 3691421747) (lf 963869283820683316) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068487) (lf 138001327194160) (lf 135804653068487) (lf 135804653068487)) (node (lf 9408965512754617893054) (lf 855780696156143636) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14563877013) (lf 1035945570965700694) (lf 1044949475108126776) (lf 14563877013)) (node (lf 9224227824150620029082) (lf 8486430117691059191866) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076773038304280612) (lf 17181728860) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424565) (lf 999890386807996438) (lf 3424565) (lf 3424565))) (node (node (lf 1319065) (lf 1135006070465789996) (lf 140752388292696) (lf 1319065)) (node (lf 1646665) (lf 1035947768579670106) (lf 1646665) (lf 1646665)) (node (lf 1859787) (lf 7305739392490930634764) (lf 1859787) (lf 1859787)) (node (lf 3424613) (lf 1044949473094860826) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 8560036935707285307424) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 1144016568389681196) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302214723) (lf 1022424876948422668) (lf 5302214723) (lf 5302214723)) (node (lf 7584211047) (lf 8560262104693537964044) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403029131) (lf 95666571755566) (lf 7969786163542802956324) (lf 10403029131)) (node (lf 11068532859376786292772) (lf 7896134300734210031662) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912791167120) (lf 1022407286104293408) (lf 114912791167120) (lf 114912791167120)) (node (lf 17248887001) (lf 114358739501070) (lf 17248887001) (lf 17248887001))) (node (node (lf 14161207443) (lf 963872583899070522) (lf 114361961414704) (lf 14161207443)) (node (lf 11363716797751741530132) (lf 102262098051126) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1794139) (lf 124806918537272) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 114361961185300) (lf 3244301) (lf 3244301))) (node (node (lf 10805797013) (lf 1135026961925505114) (lf 13960183900) (lf 10805797013)) (node (lf 4765294659) (lf 1135009369001164858) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288167) (lf 5903633720499123699724) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522881) (lf 114361826983958) (lf 3522881) (lf 3522881)))) (node (node (node (lf 565253) (lf 3359103) (lf 936849888300695584) (lf 565253)) (node (lf 88859811120682653817520134) (lf 1026938369496236076) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458688525) (lf 1022424877082640398) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129722695729) (lf 6125012664882062114830) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9731940491) (lf 1135002772535476270) (lf 936856485638996004) (lf 9731940491)) (node (lf 105015240155279) (lf 963869282075590708) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569875) (lf 1022413883442593828) (lf 14698569875) (lf 14698569875)) (node (lf 2056379) (lf 8559982885914686996500) (lf 2056379) (lf 2056379))) (node (node (lf 47832447000599) (lf 963882476215304197) (lf 1044949474571255856) (lf 47832447000599)) (node (lf 846776247694688404) (lf 1026938369496236086) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122610245099727) (lf 13960200291) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227927) (lf 1153040261795479572) (lf 3227927) (lf 3227927))) (node (node (lf 10805797015) (lf 138547391594608) (lf 13960200284) (lf 10805797015)) (node (lf 11953940561512800755716) (lf 8486529206778466173004) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 13282160193960214593576) (lf 855771899526119436) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3359055) (lf 140751448227862) (lf 3359055) (lf 3359055)))) (node (node (node (lf 598023) (lf 102263507337260) (lf 104464342810656) (lf 598023)) (node (lf 7046766629) (lf 1144052852273938476) (lf 7046766629) (lf 7046766629)) (node (lf 936861435992506508) (lf 1022413882368851988) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 111830139851395718072385586) (lf 1153011674090078222) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 113811198697611) (lf 1035926879402246196) (lf 8560081975002093977638) (lf 113811198697611)) (node (lf 7583703087) (lf 7896125296833490157620) (lf 7583703087) (lf 7583703087)) (node (lf 12618104419007622332438) (lf 124807321796646) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 210015244730486) (lf 6789140490831622602772) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 2214797333) (lf 963883579015348302) (lf 114361961480248) (lf 2214797333)) (node (lf 1531963) (lf 1144040757645852726) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 124809066971224) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 7231844335302459260950) (lf 3260711) (lf 3260711))) (node (node (lf 12819030159) (lf 95665028186156) (lf 1153040265150922822) (lf 12819030159)) (node (lf 98531217821732469624815622) (lf 1144027563506401358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811051) (lf 6789194529629104635916) (lf 811051) (lf 811051)) (node (lf 3473755) (lf 1153018271965249562) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1384581) (lf 125351036813317) (lf 1044949473497514016) (lf 1384581)) (node (lf 3154485291) (lf 1144009971319881774) (lf 3154485291) (lf 3154485291)) (node (lf 131406606508239) (lf 1022424877619511318) (lf 131406606508239) (lf 131406606508239)) (node (lf 8523800663) (lf 828740402936217614) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940557) (lf 125353251864630) (lf 936849889374437424) (lf 14026940557)) (node (lf 3691405331) (lf 981883682330198068) (lf 3691405331) (lf 3691405331)) (node (lf 9076798002144061571270) (lf 124808529838128) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195139) (lf 792714904452071444) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 117656804786262) (lf 140749837140024) (lf 1269787)) (node (lf 12685107381) (lf 8043744288718243676218) (lf 12685107381) (lf 12685107381)) (node (lf 128108474179749) (lf 140753059471464) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424567) (lf 855780696290361366) (lf 3424567) (lf 3424567))) (node (node (lf 11208532131) (lf 113254932594732) (lf 11208532131) (lf 11208532131)) (node (lf 5973286981) (lf 9371981942711529554020) (lf 5973286981) (lf 5973286981)) (node (lf 9224444023323630321834) (lf 1153022669072302092) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3424615) (lf 6493992592248802672672) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 155655) (lf 3309929) (lf 7305649331493499338784) (lf 155655)) (node (lf 12013887651) (lf 7516635180) (lf 12013887651) (lf 12013887651)) (node (lf 14564270279) (lf 1144052852273938544) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 114361961119756) (lf 7584194605) (lf 7584194605))) (node (node (lf 1384601) (lf 8926396460) (lf 140748226527264) (lf 1384601)) (node (lf 3959775267) (lf 8412553062806469427246) (lf 3959775267) (lf 3959775267)) (node (lf 8781650092566125297862) (lf 138003608682518) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2089207) (lf 114361826918414) (lf 2089207) (lf 2089207))) (node (node (lf 1204243) (lf 138546787041285) (lf 104466222546992) (lf 1204243)) (node (lf 12148170899) (lf 9371972909123995729972) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 124809469362224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3514795) (lf 7231952420594004721684) (lf 3514795) (lf 3514795))) (node (node (lf 1269907) (lf 1144031962022789206) (lf 13960200380) (lf 1269907)) (node (lf 12819325103) (lf 9371909862027747311674) (lf 12819325103) (lf 12819325103)) (node (lf 1044961022799544484) (lf 936826797213990924) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3359035) (lf 792716003963699222) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3252619) (lf 7231916398394055458848) (lf 1597575)) (node (lf 810740302977712260) (lf 1035940071326973996) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13893214411) (lf 124809469067276) (lf 13893214411) (lf 13893214411)) (node (lf 7449927759) (lf 5903624714399380570126) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624270987) (lf 927837189676056622) (lf 846777896021721124) (lf 13624270987)) (node (lf 26941189349391) (lf 9298122879135705120814) (lf 26941189349391) (lf 26941189349391)) (node (lf 5839151123) (lf 138001461280800) (lf 5839151123) (lf 5839151123)) (node (lf 140753999036600) (lf 140747018567694) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1243006692703223812) (lf 1035930177802911802) (lf 7305793455477668479024) (lf 1243006692703223812)) (node (lf 101716973740181) (lf 1026932871938015286) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765696388194831515674) (lf 16845881532) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211535) (lf 1153029266679037972) (lf 3211535) (lf 3211535))) (node (node (lf 12684845197) (lf 1135032459349426276) (lf 122060287737944) (lf 12684845197)) (node (lf 13624729795) (lf 9298086866831360507980) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 999881590043754508) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227973) (lf 114361961201686) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3506559) (lf 104466222415904) (lf 1105927)) (node (lf 8486285992611741450374) (lf 1035947767908483116) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124504285601153036) (lf 124804099964942) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657386792527921200) (lf 6493974567954688507918) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 43433863553039) (lf 98964972421172) (lf 972891879727890468) (lf 43433863553039)) (node (lf 105015105872015) (lf 1135006070465806388) (lf 105015105872015) (lf 105015105872015)) (node (lf 14497235092) (lf 1022425978070679588) (lf 14497235092) (lf 14497235092)) (node (lf 1711436586065756252) (lf 6789122476433113088020) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10256777044238889312262) (lf 1026932874152804428) (lf 122057602596912) (lf 10256777044238889312262)) (node (lf 11437512781245968695334) (lf 1026940568519524406) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 17114587355) (lf 124808530001988) (lf 17114587355) (lf 17114587355)) (node (lf 3195163) (lf 6051225692985136201750) (lf 3195163) (lf 3195163))) (node (node (lf 12819112087) (lf 1144052852743716988) (lf 14899724380) (lf 12819112087)) (node (lf 13758963909) (lf 1135019264605814860) (lf 13758963909) (lf 13758963909)) (node (lf 15638241449) (lf 999887087601975308) (lf 15638241449) (lf 15638241449)) (node (lf 3408215) (lf 140752387751958) (lf 3408215) (lf 3408215)))) (node (node (node (lf 335897) (lf 112159246352428) (lf 936856485370560544) (lf 335897)) (node (lf 11879653543) (lf 8043591159733843034158) (lf 11879653543) (lf 11879653543)) (node (lf 43435743043599) (lf 124808529608724) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056403) (lf 6789194530728616263694) (lf 2056403) (lf 2056403))) (node (node (lf 2214731791) (lf 1135006071204577332) (lf 140750106181670) (lf 2214731791)) (node (lf 97318457376912) (lf 9298077846437966217268) (lf 97318457376912) (lf 97318457376912)) (node (lf 135804653084887) (lf 124809469280294) (lf 135804653084887) (lf 135804653084887)) (node (lf 141304358887647) (lf 8560027921910960783380) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 5973155865) (lf 1135020364721520718) (lf 8560172056890246201400) (lf 5973155865)) (node (lf 11585104749883086422042) (lf 8043699252721969889338) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1892579) (lf 127558584238184) (lf 1892579) (lf 1892579)) (node (lf 3457325) (lf 8560009908611962896406) (lf 3457325) (lf 3457325))) (node (node (lf 999887088542466190) (lf 918833285130780716) (lf 140751985573976) (lf 999887088542466190)) (node (lf 127008023044291) (lf 9371972927815693402198) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056429) (lf 936845488911941644) (lf 2056429) (lf 2056429)) (node (lf 3408225) (lf 104466222366746) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 1153011675298037792) (lf 286731)) (node (lf 55528894275619) (lf 927843783054671916) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638012101) (lf 1022401787203895308) (lf 15638012101) (lf 15638012101)) (node (lf 8389500973) (lf 8560181039900245147660) (lf 8389500973) (lf 8389500973))) (node (node (lf 1138699) (lf 139646432804869) (lf 6789149506826970382372) (lf 1138699)) (node (lf 11745452171) (lf 9371783754641110941742) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125265038) (lf 1022425977399590938) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114783959) (lf 114361961136142) (lf 17114783959) (lf 17114783959))) (node (node (lf 5570256915) (lf 139646903238710) (lf 972880885416919088) (lf 5570256915)) (node (lf 1482805) (lf 1135006070466281524) (lf 1482805) (lf 1482805)) (node (lf 1549287205854838808) (lf 140754334122032) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3211529) (lf 8560117993903508357140) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 1035947769988956250) (lf 127556101046376) (lf 14698111123)) (node (lf 139650796044462) (lf 9371927876426256826426) (lf 139650796044462) (lf 139650796044462)) (node (lf 61029808136231) (lf 5903624713299868942348) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506491) (lf 846777895082197014) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 3375485) (lf 999895885037305888) (lf 1335443)) (node (lf 1026919682362613892) (lf 963883575726948396) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13893198019) (lf 1022398488803180558) (lf 13893198019) (lf 13893198019)) (node (lf 7449731119) (lf 5903633721598635327502) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 1026916381478387758) (lf 8560118002699601379364) (lf 1155085)) (node (lf 11142328842871013457958) (lf 9371972905825460846638) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1794259) (lf 1022435873407041568) (lf 1794259) (lf 1794259)) (node (lf 1024123) (lf 6493929535256949604372) (lf 1024123) (lf 1024123))) (node (node (lf 12147925139) (lf 102263641997370) (lf 936857585955946544) (lf 12147925139)) (node (lf 103916265447589) (lf 981897974504865846) (lf 103916265447589) (lf 103916265447589)) (node (lf 1126021967331803290) (lf 15235252316) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195157) (lf 972891878654148628) (lf 3195157) (lf 3195157))) (node (node (lf 12684796045) (lf 126452763590758) (lf 17181687996) (lf 12684796045)) (node (lf 42336097181763) (lf 963882477960216652) (lf 42336097181763) (lf 42336097181763)) (node (lf 1908841) (lf 6125012663782550487052) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 936856484699471894) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 98959536521221) (lf 122058408460320) (lf 581639)) (node (lf 1384489) (lf 125351842578476) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 140752723230734) (lf 114912724082829) (lf 114912724082829)) (node (lf 958515) (lf 936836692953006094) (lf 958515) (lf 958515))) (node (node (lf 9961593105863934074886) (lf 918833288956182580) (lf 1153040262869221412) (lf 9961593105863934074886)) (node (lf 8781442908838841073806) (lf 7896044232040197341236) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761367) (lf 124809469263908) (lf 1761367) (lf 1761367)) (node (lf 140754468946156) (lf 7305631310497920057364) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 14429642899) (lf 1135019265209892940) (lf 140752387964976) (lf 14429642899)) (node (lf 3825655861) (lf 1144034160575987766) (lf 3825655861) (lf 3825655861)) (node (lf 17114587343) (lf 140752723673156) (lf 17114587343) (lf 17114587343)) (node (lf 3195173) (lf 8559982887014198624278) (lf 3195173) (lf 3195173))) (node (node (lf 14966841505) (lf 837765192095219756) (lf 140751448604740) (lf 14966841505)) (node (lf 8412634141899923931268) (lf 9298122896727891165262) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1007725) (lf 6789140486433576091660) (lf 1007725) (lf 1007725)) (node (lf 3211609) (lf 8560027925209495666714) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1106053) (lf 117656670355500) (lf 936857584882204704) (lf 1106053)) (node (lf 12416524453) (lf 9371756733043346669614) (lf 12416524453) (lf 12416524453)) (node (lf 12322920480632667160590) (lf 140754333892628) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1728691) (lf 936845489046159374) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 102263641554998) (lf 122059750686758) (lf 3288604689)) (node (lf 97318457376912) (lf 927840486801653812) (lf 97318457376912) (lf 97318457376912)) (node (lf 122609976631495) (lf 1022418282294476848) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445881521099734106302) (lf 8560036929110215540756) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14563877015) (lf 981902375437156438) (lf 972891881070067768) (lf 14563877015)) (node (lf 103916399583387) (lf 9371864826031473524794) (lf 103916399583387) (lf 103916399583387)) (node (lf 64328745951333) (lf 1044959922616074328) (lf 64328745951333) (lf 64328745951333)) (node (lf 3457327) (lf 999889287296352278) (lf 3457327) (lf 3457327))) (node (node (lf 1318945) (lf 1026919677798285356) (lf 127558248693864) (lf 1318945)) (node (lf 8486466154191170060422) (lf 8486529214475047567450) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056431) (lf 1153018271025725452) (lf 2056431) (lf 2056431)) (node (lf 3514795) (lf 936856484967907354) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 7231871362397781671968) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 1035930175722176556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 1022413881831981068) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 122059750473740) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812062219) (lf 810743599364210734) (lf 855780697229885476) (lf 1812062219)) (node (lf 26941055131661) (lf 918829989012013102) (lf 26941055131661) (lf 26941055131661)) (node (lf 941365585509941392) (lf 1130531060154433562) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577798361) (lf 936857583674245134) (lf 16577798361) (lf 16577798361))) (node (node (lf 14161191059) (lf 918836583665713159) (lf 140750106263600) (lf 14161191059)) (node (lf 64324987297813) (lf 963872580610506806) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384921) (lf 124808529903672) (lf 14564384921) (lf 14564384921)) (node (lf 3326217) (lf 122058408362004) (lf 3326217) (lf 3326217))) (node (node (lf 12550627475) (lf 1135026961187028997) (lf 108864268369990) (lf 12550627475)) (node (lf 21475229728) (lf 1035930176393625658) (lf 21475229728) (lf 21475229728)) (node (lf 108203214782563297027211302) (lf 8559955859918876213260) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408193) (lf 8560117995003019984918) (lf 3408193) (lf 3408193)))) (node (node (node (lf 106501) (lf 3473789) (lf 855785095008026656) (lf 106501)) (node (lf 56628540203047) (lf 1135020364117164076) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504331) (lf 1022408384407977998) (lf 14698504331) (lf 14698504331)) (node (lf 17114718415) (lf 999881590177972238) (lf 17114718415) (lf 17114718415))) (node (node (lf 81000834017446539126980612) (lf 95666438012974) (lf 122058408493092) (lf 81000834017446539126980612)) (node (lf 97318524510351) (lf 9372080992216517935150) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134467) (lf 140752723378208) (lf 14430134467) (lf 14430134467)) (node (lf 2072827) (lf 8559964871516177481748) (lf 2072827) (lf 2072827))) (node (node (lf 12147957909) (lf 1144016568994218042) (lf 972891880533196848) (lf 12147957909)) (node (lf 846777897163571364) (lf 1135020364117164086) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8389369947) (lf 17181925564) (lf 8389369947) (lf 8389369947)) (node (lf 3326229) (lf 140751448211476) (lf 3326229) (lf 3326229))) (node (node (lf 103364831690892) (lf 1135033558995271782) (lf 972886383914582086) (lf 103364831690892)) (node (lf 97926681079912863791333380) (lf 8486484170782192386124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227529) (lf 6493974566855176880140) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375437) (lf 972891878788366358) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1630343) (lf 8925921324) (lf 891817190561988640) (lf 1630343)) (node (lf 7046766631) (lf 1144040757645852716) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323533) (lf 1022405086275698708) (lf 130306155323533) (lf 130306155323533)) (node (lf 811091) (lf 7969732108252646506510) (lf 811091) (lf 811091))) (node (node (lf 113811198713999) (lf 1026919680013271092) (lf 6789194543922755797030) (lf 113811198713999)) (node (lf 1450033) (lf 837768494254080052) (lf 1450033) (lf 1450033)) (node (lf 12618104419557713788998) (lf 1022413883576811558) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2089087) (lf 8560009907512451268628) (lf 2089087) (lf 2089087))) (node (node (lf 2214797335) (lf 1144026464464650316) (lf 114361827262520) (lf 2214797335)) (node (lf 12416622761) (lf 1144039658134208566) (lf 12416622761) (lf 12416622761)) (node (lf 193520221224992) (lf 124809469542470) (lf 193520221224992) (lf 193520221224992)) (node (lf 3162407) (lf 6789122477532624715798) (lf 3162407) (lf 3162407))) (node (node (lf 12819062927) (lf 981880382318559276) (lf 122059750948934) (lf 12819062927)) (node (lf 56630687948871) (lf 1035941171509903438) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 6494001588452941152268) (lf 909387) (lf 909387)) (node (lf 3359067) (lf 7231916395095520575514) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1646727) (lf 119855693643820) (lf 972891879459455008) (lf 1646727)) (node (lf 15637881001) (lf 1035923578652377134) (lf 15637881001) (lf 15637881001)) (node (lf 122609573945543) (lf 1022408384944848918) (lf 122609573945543) (lf 122609573945543)) (node (lf 7852564533) (lf 8560081961807954444302) (lf 7852564533) (lf 7852564533))) (node (node (lf 14026940559) (lf 117656804573238) (lf 846777896827027504) (lf 14026940559)) (node (lf 3959857203) (lf 9298122882434240004148) (lf 3959857203) (lf 3959857203)) (node (lf 122609976533143) (lf 104465416609840) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249067261) (lf 7231916391796985692180) (lf 17249067261) (lf 17249067261))) (node (node (lf 12416458905) (lf 117655261069317) (lf 140751448506424) (lf 12416458905)) (node (lf 9224227824150619963546) (lf 927843785336537146) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076771388835266596) (lf 127558584352872) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473717) (lf 8560036930209727168534) (lf 3473717) (lf 3473717))) (node (node (lf 1319057) (lf 1144013269854748716) (lf 1153049062452035672) (lf 1319057)) (node (lf 4899528773) (lf 1135026961187209306) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 936849886958518284) (lf 1859755) (lf 1859755)) (node (lf 3457381) (lf 140751448260634) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1153012774809681952) (lf 1597573)) (node (lf 88255274414894044227608580) (lf 927853678659469356) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 6107553867) (lf 1022425976460066828) (lf 6107553867) (lf 6107553867)) (node (lf 8523751535) (lf 140746884349964) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476770955) (lf 837765197128482862) (lf 792723700545093668) (lf 11476770955)) (node (lf 11068532859376786292748) (lf 8043708253324154880046) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912656949392) (lf 1022413883174158368) (lf 114912656949392) (lf 114912656949392)) (node (lf 17248886969) (lf 122059750490126) (lf 17248886969) (lf 17248886969))) (node (node (lf 12013756563) (lf 981886982274367546) (lf 104465416552496) (lf 12013756563)) (node (lf 11363716796102272647188) (lf 1135009369000722486) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 51133398212635) (lf 124809469427768) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260685) (lf 972881983049498644) (lf 3260685) (lf 3260685))) (node (node (lf 10805797005) (lf 1144034161046044762) (lf 14899871932) (lf 10805797005)) (node (lf 97322144410151951708749891) (lf 1144016568390123578) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 128108608413863) (lf 6493929530858903093260) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 103364160094230) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155205) (lf 3383707) (lf 7969822190140798730272) (lf 1155205)) (node (lf 127004935774371) (lf 117655261069356) (lf 127004935774371) (lf 127004935774371)) (node (lf 51132458639373) (lf 1022425976594284558) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657386792662171752) (lf 6789095451536813932558) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13758472331) (lf 1135002771930857479) (lf 999906880422182948) (lf 13758472331)) (node (lf 131403519221903) (lf 981883680853508148) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564352197) (lf 1022418281489170468) (lf 14564352197) (lf 14564352197)) (node (lf 2072701) (lf 1153006176934510612) (lf 2072701) (lf 2072701))) (node (node (lf 47832446984211) (lf 963882479369502796) (lf 140751448440880) (lf 47832446984211)) (node (lf 846777897163456660) (lf 1035945568885194806) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 140202699612375) (lf 15235416254) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277079) (lf 1044916484390486036) (lf 3277079) (lf 3277079))) (node (node (lf 10805797007) (lf 138546787516423) (lf 14899871934) (lf 10805797007)) (node (lf 13490495683) (lf 1026932872743518284) (lf 13490495683) (lf 13490495683)) (node (lf 15638257893) (lf 7231844329804901122060) (lf 15638257893) (lf 15638257893)) (node (lf 3408207) (lf 8560262110191096102934) (lf 3408207) (lf 3408207)))) (node (node (node (lf 598021) (lf 102263641554988) (lf 122058542678048) (lf 598021)) (node (lf 3825606697) (lf 810743594062610478) (lf 3825606697) (lf 3825606697)) (node (lf 1062963875027697804) (lf 1022418280415428628) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023651) (lf 6494001589552452780046) (lf 2023651) (lf 2023651))) (node (node (lf 13892968591) (lf 98963563118597) (lf 1153018272770555942) (lf 13892968591)) (node (lf 7583703085) (lf 8043699249423435006004) (lf 7583703085) (lf 7583703085)) (node (lf 122610110882003) (lf 1022424878693253158) (lf 122610110882003) (lf 122610110882003)) (node (lf 210015244730478) (lf 7231862348601457147924) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 3825410069) (lf 981897977390645326) (lf 972881985465417784) (lf 3825410069)) (node (lf 32439015923739) (lf 138546787516470) (lf 32439015923739) (lf 32439015923739)) (node (lf 827491) (lf 13959454812) (lf 827491) (lf 827491)) (node (lf 3309863) (lf 7305631311597431685142) (lf 3309863) (lf 3309863))) (node (node (lf 14966513807) (lf 1135002771930857516) (lf 140752388145222) (lf 14966513807)) (node (lf 118211393167559) (lf 8412697199984778100822) (lf 118211393167559) (lf 118211393167559)) (node (lf 614443) (lf 846773496364531724) (lf 614443) (lf 614443)) (node (lf 3490139) (lf 7231952423892539605018) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1646725) (lf 125353251864620) (lf 140751448309792) (lf 1646725)) (node (lf 3959791659) (lf 7527109347266800336942) (lf 3959791659) (lf 3959791659)) (node (lf 122609573945487) (lf 1022425977131155478) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523800631) (lf 999900281875922958) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879587985) (lf 125353386082358) (lf 828759094633889840) (lf 11879587985)) (node (lf 3959840803) (lf 9298140896832749518900) (lf 3959840803) (lf 3959840803)) (node (lf 8191327264458147414166) (lf 114361021456432) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227907) (lf 999895884231999508) (lf 3227907) (lf 3227907))) (node (node (lf 50031738707987) (lf 1135024762163740677) (lf 1044957171689521208) (lf 50031738707987)) (node (lf 139100906021045) (lf 8412679170193105797178) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307497435301) (lf 5903597691702104670220) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473719) (lf 7231916392896497319958) (lf 3473719) (lf 3473719))) (node (node (lf 11476967587) (lf 117653515976748) (lf 11476967587) (lf 11476967587)) (node (lf 7047028805) (lf 1135032458745348196) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 104466222252044) (lf 1941613) (lf 1941613)) (node (lf 3457383) (lf 6789140497428692369440) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 286727) (lf 3359083) (lf 936838893184253984) (lf 286727)) (node (lf 8338730055520019054755) (lf 138546787041324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 1022395190134030348) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 1044939576550686732) (lf 8389501029) (lf 8389501029))) (node (node (lf 1646745) (lf 9060614188) (lf 1044957170078908448) (lf 1646745)) (node (lf 3959775243) (lf 8486340039101441851438) (lf 3959775243) (lf 3959775243)) (node (lf 8191291231262545068174) (lf 1044959918186889238) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023655) (lf 103363623223310) (lf 2023655) (lf 2023655))) (node (node (lf 1543675923) (lf 138547391594550) (lf 882808892869345328) (lf 1543675923)) (node (lf 12550824099) (lf 1035926877858742324) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 1044959919931719728) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 936849887495389204) (lf 3547567) (lf 3547567))) (node (node (lf 1269899) (lf 1144031962157006934) (lf 118760008024152) (lf 1269899)) (node (lf 140200551866543) (lf 8486484160886587736122) (lf 140200551866543) (lf 140200551866543)) (node (lf 1062975421309026468) (lf 639588119074684940) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3391803) (lf 999895884366217238) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3449251) (lf 936845490254118944) (lf 1204363)) (node (lf 1026913085091496068) (lf 112157702848556) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13758980291) (lf 1044959917515800588) (lf 13758980291) (lf 13758980291)) (node (lf 7449927727) (lf 6493920524759159963662) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476885643) (lf 963865986829303854) (lf 7305739405685070168100) (lf 11476885643)) (node (lf 26941189316623) (lf 981880383795314734) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107586627) (lf 1022424878290599968) (lf 6107586627) (lf 6107586627)) (node (lf 140753998905528) (lf 140752387686414) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 10182836929063844724740) (lf 102262098051077) (lf 936856486444302384) (lf 10182836929063844724740)) (node (lf 103915996995749) (lf 112157702848566) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610245066955) (lf 124807724630084) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 7969885233938512265236) (lf 3244303) (lf 3244303))) (node (node (lf 10805747853) (lf 1135032459483644004) (lf 140751985410136) (lf 10805747853)) (node (lf 14161600707) (lf 9371873843126332932172) (lf 14161600707) (lf 14161600707)) (node (lf 8781695141208057757862) (lf 8559964867118130970636) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260741) (lf 122058542596118) (lf 3260741) (lf 3260741)))) (node (node (node (lf 122887) (lf 3539327) (lf 882808891795603488) (lf 122887)) (node (lf 1035920284480454790) (lf 119854284357676) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939107644646129676) (lf 124809469083662) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974965) (lf 6789122473134578204686) (lf 974965) (lf 974965))) (node (node (lf 9961448974183116652550) (lf 98965106638900) (lf 114360215896100) (lf 9961448974183116652550)) (node (lf 131404458745999) (lf 1144013269854765108) (lf 131404458745999) (lf 131404458745999)) (node (lf 118761350267028) (lf 114360215953444) (lf 118761350267028) (lf 118761350267028)) (node (lf 1711436586065690716) (lf 846764700808249364) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10268893331) (lf 112159112429644) (lf 1044931877553274928) (lf 10268893331)) (node (lf 11437512781245968695318) (lf 1035947767908483126) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 140202699579599) (lf 1022435875822960708) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244315) (lf 6789095455934860443670) (lf 3244315) (lf 3244315))) (node (node (lf 14966595735) (lf 1144052852877934716) (lf 17181425756) (lf 14966595735)) (node (lf 125907840344261) (lf 1144026463994773580) (lf 125907840344261) (lf 125907840344261)) (node (lf 1049465172316979368) (lf 8560009903114404757516) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3424599) (lf 1153049058022850582) (lf 3424599) (lf 3424599)))) (node (node (node (lf 598041) (lf 113254932512775) (lf 999906880153747488) (lf 598041)) (node (lf 12416524455) (lf 8412526041208705155118) (lf 12416524455) (lf 12416524455)) (node (lf 1504262753983479878) (lf 124809469132820) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 2056371) (lf 846773496498749454) (lf 2056371) (lf 2056371))) (node (node (lf 3288473615) (lf 1144013270325116980) (lf 114361961332774) (lf 3288473615)) (node (lf 11879694504) (lf 9371864822732938641460) (lf 11879694504) (lf 11879694504)) (node (lf 122610110881943) (lf 1044959919260631078) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304358756543) (lf 1153011674492731412) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10268893333) (lf 1135020364855738446) (lf 1153029269094957112) (lf 10268893333)) (node (lf 105016045559987) (lf 8486421110491804434490) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859779) (lf 17181728976) (lf 1859779) (lf 1859779)) (node (lf 3522861) (lf 1153009475603660822) (lf 3522861) (lf 3522861))) (node (node (lf 999903581619568790) (lf 927840484519739436) (lf 14899871836) (lf 999903581619568790)) (node (lf 127008023109831) (lf 1035945569556414550) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941707) (lf 7969786150348663422988) (lf 1941707) (lf 1941707)) (node (lf 3440993) (lf 114361827016730) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548875) (lf 3375473) (lf 6789149504627947126816) (lf 548875)) (node (lf 55528357437477) (lf 963872580610506796) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564335817) (lf 1022405085738827788) (lf 14564335817) (lf 14564335817)) (node (lf 7315497005) (lf 1153030365653811212) (lf 7315497005) (lf 7315497005))) (node (node (lf 1006739467) (lf 139646903238700) (lf 8560036937906308562980) (lf 1006739467)) (node (lf 12550758563) (lf 7600977388355065577518) (lf 12550758563) (lf 12550758563)) (node (lf 8781650092016033906830) (lf 124808529657882) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781975) (lf 1044939576684904462) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 139647037456438) (lf 103365904924720) (lf 10134659219)) (node (lf 31339638579237) (lf 1144013269855240244) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564384969) (lf 124807187726392) (lf 14564384969) (lf 14564384969)) (node (lf 3227913) (lf 1153022669609173012) (lf 3227913) (lf 3227913))) (node (node (lf 12550627467) (lf 1035947770123173978) (lf 17181425852) (lf 12550627467)) (node (lf 3825606689) (lf 8486529196882861523002) (lf 3825606689) (lf 3825606689)) (node (lf 65427854647335) (lf 6493920523659648335884) (lf 65427854647335) (lf 65427854647335)) (node (lf 3522875) (lf 7231952421693516349462) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 3391869) (lf 8560081971703559094304) (lf 1597587)) (node (lf 1368103) (lf 981897974504865836) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 1022399588314824718) (lf 14698537163) (lf 14698537163)) (node (lf 17114718439) (lf 6493929531958414721038) (lf 17114718439) (lf 17114718439))) (node (node (lf 42334217674763) (lf 1026916381612605486) (lf 104466222448676) (lf 42334217674763)) (node (lf 11142328842871013457934) (lf 1035923579323858990) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1728707) (lf 124805307924512) (lf 1728707) (lf 1728707)) (node (lf 1040507) (lf 6789077440436839301140) (lf 1040507) (lf 1040507))) (node (node (lf 1220755) (lf 1135009369605242938) (lf 7969885249331675054128) (lf 1220755)) (node (lf 103916265447573) (lf 1026933971449659446) (lf 103916265447573) (lf 103916265447573)) (node (lf 1126020317460381850) (lf 15235530940) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227925) (lf 114359142154260) (lf 3227925) (lf 3227925))) (node (node (lf 846764701211852940) (lf 126451354222599) (lf 140753059151976) (lf 846764701211852940)) (node (lf 55530236715075) (lf 9298122895628379537484) (lf 55530236715075) (lf 55530236715075)) (node (lf 62129454243941) (lf 6493947545257412608012) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211591) (lf 999906879482658838) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1171591) (lf 98964972404780) (lf 1044938478381236256) (lf 1171591)) (node (lf 2751782949) (lf 1135032458745249836) (lf 2751782949) (lf 2751782949)) (node (lf 112713566560397) (lf 140747018821646) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 720654011879129102) (lf 974947) (lf 974947))) (node (node (lf 96216999387275) (lf 918833285130780679) (lf 122056797290532) (lf 96216999387275)) (node (lf 8781505959783715651726) (lf 8043618184630142189620) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106488855) (lf 1044959919126413348) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153060609606910140) (lf 936836693355659284) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 963853893275631750) (lf 1135019264605519879) (lf 1153049059767681072) (lf 963853893275631750)) (node (lf 3825655849) (lf 1035953265466703926) (lf 3825655849) (lf 3825655849)) (node (lf 1144036915530088654) (lf 124808530018374) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3227941) (lf 6051252714582900473878) (lf 3227941) (lf 3227941))) (node (node (lf 10403111055) (lf 918829986595848236) (lf 140752388128836) (lf 10403111055)) (node (lf 1630279) (lf 981897975981359182) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 7231862344203410636812) (lf 893003) (lf 893003)) (node (lf 3227993) (lf 1153011674895384602) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1187975) (lf 117653515894791) (lf 7969885240535582031904) (lf 1187975)) (node (lf 15637749925) (lf 837765192095285294) (lf 15637749925) (lf 15637749925)) (node (lf 114912858300615) (lf 1022401787874983958) (lf 114912858300615) (lf 114912858300615)) (node (lf 1126035161941164210) (lf 7969786151448175050766) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 9731956877) (lf 112159112134710) (lf 140751448358950) (lf 9731956877)) (node (lf 11879645328) (lf 9298086853637220974644) (lf 11879645328) (lf 11879645328)) (node (lf 122609976631447) (lf 103365904982064) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445881521099733975230) (lf 6789194534027151147028) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10805780629) (lf 981902375571374166) (lf 114361558073400) (lf 10805780629)) (node (lf 105015911211163) (lf 7896134307331279798330) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731139018789) (lf 140752723837016) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309873) (lf 1153011674626949142) (lf 3309873) (lf 3309873))) (node (node (lf 270361) (lf 1035926877187244076) (lf 17181688016) (lf 270361)) (node (lf 8486466157489772093574) (lf 1026940569324912730) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958091) (lf 855785093665849356) (lf 1958091) (lf 1958091)) (node (lf 3375461) (lf 114359544807450) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 7305658338692754096160) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 102262098051116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 1022418279878557708) (lf 5302231115) (lf 5302231115)) (node (lf 138554371768524) (lf 1044949472155336716) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 2885902347) (lf 810743599498428462) (lf 7231916400593078714404) (lf 2885902347)) (node (lf 24741897609229) (lf 9298077843139431333934) (lf 24741897609229) (lf 24741897609229)) (node (lf 941365585509941392) (lf 140752723329050) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577798329) (lf 1153030365788028942) (lf 16577798329) (lf 16577798329))) (node (node (lf 10403111059) (lf 918836587625283642) (lf 882809992380973104) (lf 10403111059)) (node (lf 11363446580124630417428) (lf 1026922976333217846) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1777865) (lf 138002669436984) (lf 1777865) (lf 1777865)) (node (lf 3178765) (lf 1044938477575929876) (lf 3178765) (lf 3178765))) (node (node (lf 12550627467) (lf 1135026961791287386) (lf 140750777450566) (lf 12550627467)) (node (lf 175925618933792) (lf 9298194943326812946490) (lf 175925618933792) (lf 175925618933792)) (node (lf 131407277777095) (lf 1153002877862707212) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440961) (lf 1153022669743390742) (lf 3440961) (lf 3440961)))) (node (node (node (lf 172037) (lf 3506557) (lf 7231952427191074488352) (lf 172037)) (node (lf 88858040197222780681601030) (lf 1144027563506122796) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 1022413881966198798) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 8559964868217642598414) (lf 17114718383) (lf 17114718383))) (node (node (lf 9887797121270128132100) (lf 95666572230702) (lf 140750106165284) (lf 9887797121270128132100)) (node (lf 105015240155303) (lf 837768490630168628) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 140754333990944) (lf 14430134419) (lf 14430134419)) (node (lf 2089211) (lf 1153003977911222292) (lf 2089211) (lf 2089211))) (node (node (lf 1482901) (lf 927853682350473292) (lf 114361021202480) (lf 1482901)) (node (lf 846777897163571348) (lf 1144027563506122806) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 68725718605901) (lf 124807724646468) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162391) (lf 999917874464882708) (lf 3162391) (lf 3162391))) (node (node (lf 103364428988556) (lf 1144040758250029158) (lf 140750777466950) (lf 103364428988556)) (node (lf 11953940559313576148996) (lf 981896876469731404) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454227497) (lf 6789122472035066576908) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457357) (lf 114359276371990) (lf 3457357) (lf 3457357)))) (node (node (node (lf 139271) (lf 9060139052) (lf 114361961283616) (lf 139271)) (node (lf 3288670245) (lf 138546787516460) (lf 3288670245) (lf 3288670245)) (node (lf 130305886822541) (lf 1022407285298987028) (lf 130305886822541) (lf 130305886822541)) (node (lf 811059) (lf 999889286759481358) (lf 811059) (lf 811059))) (node (node (lf 11745222795) (lf 1026919680147488820) (lf 846773498109362214) (lf 11745222795)) (node (lf 3288719405) (lf 9297996781644673400884) (lf 3288719405) (lf 3288719405)) (node (lf 12617969311018801217558) (lf 1022418281623388198) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1720444884832141422) (lf 1153009475469443092) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3825410071) (lf 1144026463994478599) (lf 1044938479991849016) (lf 3825410071)) (node (lf 12416622745) (lf 126451354222646) (lf 12416622745) (lf 12416622745)) (node (lf 23623073824) (lf 1044959921408114758) (lf 23623073824) (lf 23623073824)) (node (lf 3211559) (lf 846764700942467094) (lf 3211559) (lf 3211559))) (node (node (lf 14966546575) (lf 1026916379263352876) (lf 140751448621126) (lf 14966546575)) (node (lf 98530627489893313900199942) (lf 9371981930616901648462) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 936839991353720844) (lf 909355) (lf 909355)) (node (lf 3391835) (lf 936845489851465754) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1187973) (lf 119852807585799) (lf 114359947460640) (lf 1187973)) (node (lf 8560118009301034123428) (lf 95665028251694) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 131405666967751) (lf 1022413882503069718) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023543) (lf 1153018271159943182) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 119855693643830) (lf 855785096081768496) (lf 10805715085)) (node (lf 3959873587) (lf 9371909858729212428340) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068439) (lf 1022424879364341808) (lf 135804653068439) (lf 135804653068439)) (node (lf 17249059068) (lf 936845489448812564) (lf 17249059068) (lf 17249059068))) (node (node (lf 14563942553) (lf 117656670568534) (lf 1153040264211398712) (lf 14563942553)) (node (lf 9224218816401005428890) (lf 9298086856935755857978) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 130307766132933) (lf 17181728990) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522869) (lf 6789194535126662774806) (lf 3522869) (lf 3522869))) (node (node (lf 1335331) (lf 102258474139692) (lf 17181687900) (lf 1335331)) (node (lf 5973286983) (lf 1144034160576168026) (lf 5973286983) (lf 5973286983)) (node (lf 2056395) (lf 999900281741705228) (lf 2056395) (lf 2056395)) (node (lf 3359079) (lf 1153049058291286042) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 6789194540624220913696) (lf 1138823)) (node (lf 99517145063587) (lf 963882476215304236) (lf 99517145063587) (lf 99517145063587)) (node (lf 5302214667) (lf 124808529543180) (lf 5302214667) (lf 5302214667)) (node (lf 7584211023) (lf 1044957168736731148) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 837765197262700590) (lf 999895885305741348) (lf 13624254603)) (node (lf 11068532857727317475340) (lf 927837188266770478) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 1022418281220735008) (lf 1728595) (lf 1728595)) (node (lf 17248755897) (lf 140751448162318) (lf 17248755897) (lf 17248755897))) (node (node (lf 14161240211) (lf 981886982408585274) (lf 122058542809136) (lf 14161240211)) (node (lf 11363716797751741415444) (lf 1144016568389681206) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12765696388745191374922) (lf 1044959920468590648) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3293453) (lf 104463537504276) (lf 3293453) (lf 3293453))) (node (node (lf 12684894363) (lf 1144034161180262490) (lf 127557309005928) (lf 12684894363)) (node (lf 13356277955) (lf 7896134317226884448332) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 6789077436038792790028) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424579) (lf 122058408378390) (lf 3424579) (lf 3424579)))) (node (node (node (lf 1220741) (lf 3408255) (lf 828750298540867616) (lf 1220741)) (node (lf 127005338443943) (lf 1135024762163740716) (lf 127005338443943) (lf 127005338443943)) (node (lf 12249124504285601153092) (lf 114358739558414) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13577312605488510992432) (lf 936833394418073614) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13758505101) (lf 1135002772669693998) (lf 1153029267752779812) (lf 13758505101)) (node (lf 105015105904807) (lf 1026919677798301748) (lf 105015105904807) (lf 105015105904807)) (node (lf 14564352149) (lf 124807187562532) (lf 14564352149) (lf 14564352149)) (node (lf 68727329366109) (lf 6051252713483388846100) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10256632912558071889926) (lf 963882476215304199) (lf 999917876343930928) (lf 10256632912558071889926)) (node (lf 31339772796951) (lf 117655261069366) (lf 31339772796951) (lf 31339772796951)) (node (lf 14967070935) (lf 124809066823768) (lf 14967070935) (lf 14967070935)) (node (lf 3293463) (lf 140747421220884) (lf 3293463) (lf 3293463))) (node (node (lf 12819112091) (lf 138547525812336) (lf 127557309022312) (lf 12819112091)) (node (lf 13758931139) (lf 9298185946023162839116) (lf 13758931139) (lf 13758931139)) (node (lf 15638257865) (lf 7305631306099873546252) (lf 15638257865) (lf 15638257865)) (node (lf 3440975) (lf 1153040261929697302) (lf 3440975) (lf 3440975)))) (node (node (node (lf 204817) (lf 112155286667269) (lf 1044939577892864032) (lf 204817)) (node (lf 7046832169) (lf 6862999539014284247086) (lf 7046832169) (lf 7046832169)) (node (lf 1062962225558880396) (lf 124807187431444) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023635) (lf 6789149494732342476814) (lf 2023635) (lf 2023635))) (node (node (lf 7600842263877932630150) (lf 98964972896308) (lf 8560118003799113007142) (lf 7600842263877932630150)) (node (lf 7583703081) (lf 8412634130898297126964) (lf 7583703081) (lf 7583703081)) (node (lf 119311441748167) (lf 1022425978204897318) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720444884832141422) (lf 936838892378947604) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 5972893717) (lf 1035941173053407310) (lf 1044939579503476792) (lf 5972893717)) (node (lf 1414197357163462698) (lf 139646433361974) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 843875) (lf 15235416156) (lf 843875) (lf 843875)) (node (lf 3375405) (lf 936836693489877014) (lf 3375405) (lf 3375405))) (node (node (lf 14966841495) (lf 1144009971319816236) (lf 1153049061244076102) (lf 14966841495)) (node (lf 127007486189767) (lf 981902374027870294) (lf 127007486189767) (lf 127007486189767)) (node (lf 109412288176133264657432618) (lf 855780695619272716) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3539291) (lf 936849887898042394) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1253521) (lf 125351036813319) (lf 8560262115688654241824) (lf 1253521)) (node (lf 3154468899) (lf 7600896323561772761134) (lf 3154468899) (lf 3154468899)) (node (lf 131405666967695) (lf 124808529625110) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986798679) (lf 8560117990604973473806) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027071633) (lf 126452897726518) (lf 999900284157624368) (lf 14027071633)) (node (lf 3959840787) (lf 9371927873127721943092) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061571222) (lf 1022435874480783408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260675) (lf 8560081965106489327636) (lf 3260675) (lf 3260675))) (node (node (lf 50031738707979) (lf 1135024762768031830) (lf 140752388030520) (lf 50031738707979)) (node (lf 16980091067) (lf 8486466146488078221370) (lf 16980091067) (lf 16980091067)) (node (lf 1062977070778040516) (lf 6493893502061884063756) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3522871) (lf 7305703369191469744150) (lf 3522871) (lf 3522871))) (node (node (lf 12013838499) (lf 119852807667756) (lf 12013838499) (lf 12013838499)) (node (lf 7047159881) (lf 1144039658134306916) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 114361826902028) (lf 7584194661) (lf 7584194661)) (node (lf 3539303) (lf 846766900636844064) (lf 3539303) (lf 3539303)))))))
set_option maxRecDepth 524288 in
private def p33660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bfe2f986690a5d4bf61ea8590a5f71f5c95a52f9860e130c97bc3bf00654bd616b8394a5e7109422c52f1881a022a977c6bb09720ddc8ff830706124aea918c37f0d7648c23a1c8290e854a06940806a89731aec2fc828f052212e2404c80910621ef23c1c7e10f054bb625084d88e131c243af480b9016177a975c68d0dd51b6e356867b0db51c06380882ea54f1ac420c860b254d4ba614585faa5cf1aec14583870c6e1bcc3308378a5cb037424552e387961162970c66d09894b7e41e87d4a56b1ac429185210baa4ad296ec6af0db94b6e1bf86bb0da126be35d89aea48b0e543f5c82f10621e523ebc6ad107620fc3848701105a1f5c92247058e0a1faa96cc61d24854b2630692c90dad4b5e25784b100650bae35d83890de50b9e175808105cd4b563ea87090a07203c32044fd8a06197c27e52d38c56490a968c431085a00ca967d299259b1abc33c86230db116562af8594a597159431883e70d1e16aa964d2990d8d4b1e1c386eca58b09a41318580a58715942b48244900f1c2440385de8fbb1c143ee46d38d761b4a360c6af257e1b04960c82d0e121f5441d9234a57f107431486af0c8e192c36b84990a3d4af641887d6a57710d42198032884f10ac2138032893312643eb52b98c0a20ec384880f256f0b7431f5297a52e210295ac6510dad4ace2b3856900654ac633d86d68f6f205c3db52af8c7e4ab6417883110214aae904880ea55312ac28046d386fe1b4a953c83f0e021f5c41d8709105a14dc360864b0a3d4a8e2b292a2a54b187436b52a38bce1602950c2dd0c814a7e2b186110b014a7606e828b070a0b3a94dc28b059d4a66944883a8dbf1abc36f5297904e1fea94ac28105594a4e13d82d90559483e90785dea5230f542ca476d8ffa205c3e446df84f61b7a381c5df0fb6205c40546df8dbe210c381876d05ae0ab2947c2f706bd1b5e35786d6a51b147c22287d5107a1ed2945c7d5251320f44165287902e1db2942c2430c66091a941c053048618cc9275281901a1c4293fc39f07d549f6020826303f608a208ac4b30a55044e08a81130cdd49ee330866d09f5137626e84e50cdd49e693c901f04c240ba93cc25d04be410293bd07507fe41ea93ac03f02e2022a939c59d080e13ca2cfc5650b3e17ea938c1fb044d49be02a83a5084a0fa2936c5630ace0f32935d05507f2417a931d26320f549a630985c6a4cf499c83883f520d1499e1fc83fd20c5120624083a507d1499615f836f04020a4a931c3fd20c9498631884250bf53fe67fc901b049e402a7fcc25504b63fe2279c05309e5497e12f825b1ff54976029826701150006006800104b20852279c24700620fb2276c4f309da19ba92dc40324b311d424d525780aa101c0455255a10e1b9c8454ed39dae1b9c76952538aca1adc345866ea4a3066c0cf833a8e9b20ac3a6524980a64922927c26300a607ec123524d81f203ec813524ba0f61a7483e5249848e006c04547ad90521eb2923c6ad0f0a1e343848705105a1f74922c5210a46192c2e786c8a4871abc33e86dea48310440455239905a1c243c2881d06be176c32d45cb8b96174432d835f244f20844138788a44b18e4247521b907a1e1290bd22f0aa53a1e41e87e289331c0441f44938926020c24c4bc3882e11125abc55d0cea182490b479b86020cea3c3c6b50da512ee52992391802489c38487e30f6a12ec3c38bf303161ad4256852f082a10a45e1860f0aa610fc28383ab098515fe2b1857e8f0f294c3c3879b172926be1ba85e90da51e6e0c48c032472300425d879b0d6a489c384875f235246240e68385036a2abc05682d704f61b4c2fe829c8f0f300c5299239180212ec912883f0e021f5c3c3879b0d5e26bc13e8b5723520d7c1b181cd03c2077c32c82f705fe05fc8258e871f3a147c0728155027e10740648be78e7620943934b5794a6300c91c8c01097646243cdc6af06fe0e045ca8b0704fa0bd41af87870f1a1c04382883f0fba1b6c36e86510f3512ee91c8c010d6a300c35784bb17e614cc5e186150da60dfc1c08b95160e09f417a835f0f0e1c0441f8b5689771ad4357818b24822f9c41f87010f0e12ec35a85e724361b4a920c4ad0a5548e69138709105a300c35792390fae1c0441f92070a6a14e45f98bc30d72062c5f384290a5948e63068c03244e1c2441686af0d861b1c32585350a7248e45f98bc3247f12b491ec6b9085214ba91dc6290db948e60bd818b17e614d429052378d5e1b6a91ac6af0c52107436b86510a3d2f9e357853f0a862f9c5ea867b2469486e1bf838124362e5291ac6290dad48ce35a92318c2a1b4a3cdc5d50a3d1c1e383879aa45f48243f1522d8d8e17441af522b8ac60f2c2c352298ce6183436152279076300c912c6af16ad488e3579222a43b1abc90e8709105a48543c38701107e488e36d86dd0c8e1724361521586c2193490a5221907e487e4188786a43b1abc3c2883b06c2194c36d521b960e09f490cc2f506bd485e1098574a42b0d8c2e886c2a4271abc3ea87d70e121c04416883f0d82172436b52118bbe20fc907c8311011483616b862b07221b64905c793241320f441d52078c1a1b1a902c137066d480e1a6839296af2d5c900c67d0db547fe297866d06ed12ee256852e897314bc25c84bb006547f620b83d508cd47ee03f808505dd) (ReplayFast.packedGroup 6 0x1240a041458092051209fc049027d049e01b8126818f011c06340cb808e032a064c0470191033602380cc8473012c11c423b809608ea11bc04b046d04ae01b812a877700ec1dd421d80720872094c0370251049601b812487b301341ec43db809a0f6a1ebc04d07ad1d8641887608fe320c43f84713907a1c4a3f6c83d0fed005640680148f4f20343d3475b901a1d6a3a8c80d0ea11c76406871c8f6320344014729901a1ca23d2c80d0f611bf641286fc8f3b20943d24759904a1d6239dc8250e751cbe412872e8eff1e743bf47778f3a1dda3b3c79d0ecd1ee63f687b88fc3205c40547d3902e20521cec82707391dce41387728f57209c3f947918f221eaa3d9c7910fa51e8e3c887b28f3f1f84402476f8fc21dba3aec7e10eb91d4e3f087528df720ac37d475590561e8a3a2c82b0e891be641486f88e2b20a43aa465b9046196a389c81d0cb50e763cf839c80d71c54035470d8e2601aa385c70d00d51bfe385806a802b1bfc00a46fd8dfa005237dc6fb00294ec642386d6a4771abc91d435f8d660d7a1b0c6b306c10d9635983648d931ab436446c78d5a1b1a291c6b10a45149635885248a3f1ac428f45218d6214822b9c55d0ae515d62ae8574a5d71adc975528384c64a0a942c05325094b162b192c4a4ff015493f529d8c724a729d7c6292561045635c811489030154240527184c649c2932c0a724c949ce1349272a49b03dc926424380a6090a122c0530489091e02982468497014c12543ed80aa0fb21f8c05507e10fae02a83ea87d301541f443ef80aa0fba377c6b70ddd1bb635b86ec8de31adc37846eb8d6e1baa379c6b70de509260298248844f0104113452d8d7214b2295c6b90a550de635d83788a631ae429845298d7214a2297c6b90a5d202635c88088da31ad436842078ad2081a1d4c5670751037e02780de8b5715942d5414f80a2053a060c03d018116062b185808b0b158c2c245a98aca16a22d3c5650b4d16962b285a48b4715942d1422580820892116c041045908a602082288457010411543cd80860f321b8c6bb06e10dce35d837286eb1aec1ba43778d760dda914c6ad2451160e2b185828b0f158c2c346cf8d6a1b3a9cec6ad27394dbe020936ea5ff1ae497f52c380a64b0a936c04324d91be637c8014a75b03b481d53aba7560b6c16e89dca7572ac416b8a56a7530fb42b383a70cdd12de3378121274d12d625a84b700654e9e2fa85f3274b02ac95953a3a1ae43d41a08f78a6cf41448ac838f2229429e0dc81b301360302846c34d26ce084c853858b21194e8632e86a2a73f013c02982cca73b1ac43598b8aa7371824109829aa733015427e5397882e11aa8bfd17f071e42229cace91054e43aa9c9c6890a221a9a99dc02b08624cea9c8c51109f94e3e21880d901554e3635186a5271705e41ac5389884a122a28ac51509f94e1e256866ea6df01cc0118228a607145c351478f8f1e1e749b745938abe189c3408592905f4c0c4174593846a164a41dc62b0f0b1ab441d47098e121e129c2c55d0fde1dc42b983190b5a0d2c35253838ce2181c361c6ad0d854b1e34292c6a7031dd43b2c8170ec9317e62f8cbf0622343a9bfc213111d4df601f80410f35482e9058392a6f71d0c0c05379807e00f40d8528985024a3a362c6ad0d894866140921890771b0c944883a8f83205c3e0537790721c1c1c852cf8d5a4b3c361536784264d9a9b2c21326c94dd6185866ea6e70c04178892f26e31acc140835ea6df211c966536d8cda13229b5c03f00824da6180837b06754d9e304855d0cea0bcc1a6857306321fd63fa88170ee94d9633a855d0c120b5c13d857305361fcc4138762a6a70b5c9a9536385e60d341a25361a50e1e2a913d2270cb54d7e1278ce6a6834d04035535d856a0aec1bc535b80d64d0405c5359a4361e4a9abc65f26ab00fc02184c8a6a709ec1565351932e1fee25684c88fab1f5441e87e30aa51efe3fd88270f7d4d3e03b807b05c94d3628884faa697205c3fa53499a1a334c14c8c2aa59314d4964470f904a1c3c035532780d64c9c10a533f8ce2181c2ae833904124cfc2b953478fe6209c41942b7856e09123e5c7cb0e6f20a439b533182ea4cc240fc831103e196a9a2c5350d81256e267895a8e231c4403548a7854e133c453472d90561cb29a1c06b01624d0638c870ca67f1fcc41388330d8532de1c78cb6a67b041c0a0533b87da123a99cc34710821dee413877aa66f19d4410c8271042196a3e7c8250f9d1c8e4148722a66b09f4947476d8cfe13543b685908e3320ac38c533382ee4cc607e808aa65f103c351532d81fe022a995c71910561ce24c5c98b1312022a994c06b042e4c9e3a6870ca64b1ff43ba47118e22049440687308e9f20943a7532381ea022a990d20b07214c7e0bc808aa63b09f41b1531b82ae059426c5319874e0e7c26152c78d6e18dc96353178d6e1a2c31786ec9d0f155c74387d48d9b1ae4366531584fa0a1410a53138d6a1b3236ec6b10db91f1e41387c6901312b429445df8c3e177c40484668f871fb43e153118202022a987c79d0f1d4c363be87fd902e1ff2157c2d7055d20ee41d87850db31abc36c865306bd4c2e90d882ca51f1acc94753098942147a983d19b221e4c16080849d01120bba981c8310fc94c0641687bb907a1eea948c55f2521)) (q (ReplayFast.packedGroup 6 0x3b24058871b0e5e53ae09583110d4240d2a73c06300d2417400894e6a9d31d4c38f54e7842e53963a794cf8e3602c282ec0b520b2019c03184c11d92165e058947d024902d61fb905720aa02d407a8e490b2e5364a674597a0ae02d407d8dbb01ea3924080902301020fec82983f720aa0e7c1ff905f07e6328c65284370896114424883eb0b12165c2ce85fb20264174a6f81f703f240042bd8226a0bb0a64800857b03fa089a05ad05d1eb20fec82983f720aa0e7c02a905707fe417ca6d806700d20fcc978826904de09d41399013200240d481181f90682538c21b84531b760a6405a8e4908f20fa41f584cd0b1208ec3ae873f028902d60318069054e023c05a8236a9c7536424b54cf87fe417c1fd905307ee41541cf83f3079a15ec800856b20ae01a41f584970b12167407d8101202636ec81181f9054e533aa70c1090249533e14c8239299e085aa6fc06300d20a9c0478239016b02d4a6ec7190ead41761fb905507e6415c1fd9053073e417423a84f507d1536e1f9851920b20fdc82a905700fe126ca6cc47520b9535e764831129a1535639c94d38e5a0492a68c06700d20864a66812aa99f1c543a554cd8ea61ccaa65c34103f208eaa5cc08f2971532638c8724a98f3b240338063086e114c6dd808f024a51f405954c5824e521c0a054c3801a0862a60c08f019552e606494b90e4952fe34d9060a97b042c0c181410e761d1aa5dc4e320b952e638c80b2a96f02440588183296b1d0c38b46d9a412486c36c54b38f2a1e4c90f92090db152c6359864f0fc21e2c42186d88c9f193c32b94af8dae52b6910835ea95709ac11454a9826e0cdc19d94a784da089aa52c2f3069a0c62a51c155292a042c393873b02814bc602192f0a9430264060549f81ba0e32a4ed3470ae1526e329835ea933042c09f549781ce03948135495812a032276ec037007600e476e54938ea61c322ddc70d0f3e16eaa48c4b509fd4b2620092c8a91f07e410a548d81e60b92a45d2dd245e155aa44c127290f1cb439c54858c6217eaa41c62b0dad52063b9831aa8ff096c940547d8e3a1cc2a3dc28b06f11f4694087d08f971f2c28647d18fa21432a3cc6510bab175428f4347869a0bcc1a354198a0e5062a3bc6310d1e0f9c2d14573842619d42b954758bba0d92a39c62b25b9515ea2b8364a8e303a405c546f84260c62a2dc60b28b551b6303860d149951661bd9458a8d71074316846ca8d34a6491b45d98bb2147aa33c67328c5519634286eea8c7183436454618d0e16aaa2fc60b2771517611a82aca8b71834513530da61a0d12a2cc30106e5515e2ee8522a5f318b497c5455826e131aa29c29106e951462d685a4a89f030c167544d8e1e1c9a875c23521d5512e17b83608cb71ddc32d544984ce0922a23c0830799511617382d72289510e09b84c4a8830b5c1c8543f89561312a1ec3bf098550ee03f849ca8730c0419b54378e5a1c2a977c19325dd48f60c9923ca86b18e42fd5433860219baa18c7dd108a48daa17c6070ce21b224d7c37f135d50b6147942b85224b5aa14c175011550563439414a84f10a440454258b7a4c72a11c8090bce1b32a10c68b0c5e1baaa0fc60d0d85484e909851f0b9e175436492990dad5076910923685830b042fd541ba412147c2ea86d6a83316b435154178b5a0f3c2d154158b7a502aa09c7dd0a41502e2d185a90bc218cc962940b0485504694c86c2a81f07fc112540d8c2e17eaa05c1fb0b01502626a822f079e16aaa03c39f07d1501629c93bf27674ecc41b5403964e124ca00c53923d54bde09b830325ee13229ffc1a909954ff6317868b080a104c2d153fb8956130a9fcc28d019e0b3a1dac7af0eaa0ed29fbc4ab0cdd4fd61348242a7e705c41ac53f18f3a0eea9f7d2bd0a3d4fb61d993eb8f2201aa1e3c613078e15fa9f4c28b05a54f9e308857ea7cb09d42e353e386f60dda9f0d1fb27bf09c41ac53dd859e0b441448246a7b713543e387d8a7b30bd41b053d79f56133c8e153d58a724f4e30586c6a7a312b49e7c3cb09854f3630992e2a79718dc9e4c6850dd54f1e28386aaa78b184498953c38a6a47da9e0c4a126b714cc9ad52478a42491c94591fca77f14e49dec60b0d914c76309931ca7774a2c36253b9a5161b229dbc7c10fb54ed631a92ea8d9f185436753b38e0a154a9c3c493270b1854989535d894214dc9adc4190a3d4cfe30a845ca67b09ac116533b84e6171a998c41d0a3d4c761e5857ea62b12cc29453098d0a4bf631a86eaa5f309ec3f044878bde121a964c39f07d94a4e90787f8a51b1784989522d8cea4e1290cc30925f1485601a935aa41b1ab499f45df882e177a903c6b125194806356922ca3ff007c99d476d8abe1db22e6c6ad2591172e2e685caa3fb1ab490a483d8d5e4832418c67f25f91b7e31586de90571aec8ff48298c4a47f2413c6b9270d209635d935c90471acc90c481d80924cf215bc053056d205e1389330902b00e498a480d8d664c72405c6b12611201635692069007188494947f78d5e48023f9c0f905dd0d8e35983628ae315742b845918abe164210dc0390435085e01c8216843300e410c4215807208521dcc03b07710ed601d83b4876700ec1d943b780760eda05ac035016902de01a80b6816300d405840b3806a02ca05cc0350171050e02481428283) (ReplayFast.packedGroup 6 0x19ba0a4c02d004e0524a4854ef80ce01a41a994ef024d52161f683e924de5212a7ec16b0d3253ee0a794f98236046433754f7820e049a230d4610b8d116e23085e708b553ce183828f06ed53be3c18732a4d70fd41cd812524d60ecaa73c58b0471539601480c0a9c703a401a815b02561cc438e928129bf000c059505d8aee11441e6505581d200d402481070e21404e2f485f908b91e8e0ba80f125e112363d18740890f121c2464fb3809a01247d9476f8c5e1bca171c70d0ede0b8a7accf590d0a404c8f75001809600e40fc905504721c543a586ff0b6a085a7acd05d211207c498493cb23de126c2498f59229a0b6c16e90008e430ecc3c88720a9bb0b9c89e54db82021272a6cc0fb0935535e26f849ca98f04fc0088236a97f49ac09254bb84e61a9282ed05d23dd4fe6256818b0a554f2620383eea71318d49c4532f8cbe1312994c5e10bde117282ed30920b949ae3c88734a4d3057ca70505da792124c07f849b081241748d652038bde178422f505d8bde17840d5845ea0b71e4c1c95055807216cc2d79328a0a71d3410b50358112020424d501388224cba800c0fb202640040478e20a02703d4753500181f610dc06387250e3202e47104fc987f21c3a7acc1010936392604482ec9b77480c3f58ca58c02328e33986c28b631f4c3cc44df889a11542fd446f84b200e4024815725010ebe02f806106571e0c1a940b58d0e19ba02ec4bd0cdd016e02d902300ba040482b405d80b6408ca6d83f300ba414c1fe83f520be415482b827324ae00f405a849b08ee11e4237845f0bd249a42ce82d305d102d682b83f30939017682b804300b6408c05a905929b60fcc02e8273011601440278f591c9213047648107298e127202ed26b065610dc02d902307e6010ca6d8055011609ac8008265202607e4138903500ba36ec82f80b520b2019c031806909823b2418894d1025616c439587310e2a1c7411c80b3054202340478e4908f2037a195c05b20460fcc02194db00aa022c135900104ca404c0fc8271206a0e7c05a9059079a13042b594d6819703bca50405b80b636ec02e80b5297e416202ec3f320be49ac1fe905720a603ec22994e280b7017402d900100820b54a6d83f301960084195826f011653bc01083f30082536c137808b020a00bc05680c302060ebc82a83f520a615eca6383cc875f12c41f98ca3194a137c1d7411d823a19ba1d7c26f005a00bc1f685990b7a19bc182822886570fcc82f926b07fa415c82984df29b2501a065c05d00b6400416a83f3065649ac82b83af0102098c0658e4908f2126a065d01320be0ff4829926b00ba3b24a6d806700c60fcc04784df054e501c23180cb0e4e053c3978f590afb041c09243afa4d6417c1fe9053073e415c02a804129b60fcc6518ca501160ebc1e6857d09be4b24a03863108de17ec0fe8687006616949fc824289bf02d4a5d9058875f03d47248ec9016a41641f98491298e501c08384e91eb10cae02d900104de02d482c8ca3194a0cac82a83f520a612f42bd86950cde07fc82d8228865702d482c869500b6400405a905907e6328c65283af1f92414c19584df20ba19ba26fc0550cda137c2de93a88657016c800826f29b6010492b905701ea39241958226a0bb016c800905b864e41127e4c26f016a41646518ca5097a15ec33781ff044d0ebe02d900104de02d482c8ca3194a0ebc82984bd0af619bc1dcc1ff04510ebe02d900104de536c020925720ae03d472482250657023c02d9001016a4164031806907e6328c652803103ee07ec0ff90130cde0a9c26f905b07da10f42c480b329ba08e202ec05b2002010405a905929b6018c1f98ca3194a0ebc7e48091098212fc829905b07fa0fd421e905f20aa02cc13780550e36022c3ce805d0b3219bc0ff832b04490ebe0d1904480bb53d42b583b9073214441f6405ba9ee414c1fa905529ce0a64a6f905d1d9253cc134901303f202d482c94db00c6017402d806920b610f405c871b0e9e085c1d79045025e068c7e480910dfa042ca7254f7a0ba3b2405a84c120b153ce01f80b520b2536c92b905507ea130482954ed80ce018c03482150ea61ccc38f94eb824e002c058505da9ce537c14c94db29da165ca75905507ea414c9788051009e3d647248107011e41722cbc06700c600340088596a9d7537ca7394db00aa0a64a7692f120a602d482c806729e61cc4a7554f380c601a438e875101720ec410b54ed80ce01a41348275202640d40fc83110256533410a54e7853202d482c806700c601a41f9905f24d60ff4829839f09823b24a73871b016202e4005800d086e04941e687310ad61d4410b54e7816a41641fe905309823b24a6d80670e5e0494082810729cb3d64274814ea9bf0a64a6f905f24d60ff482b905301ea3924047839f016a41641f984c120ba539c76481070ad63d641e684e90922501aa6fd05701ea3924047829900c6539404094ed20a6415c07a8e4929e600441fa9055053201a41f982170ad60ec4a7a85890b3a537c80954f58102171aa79c08f07ea415414c80b520b2018c03483f301621c6c38b874f0e4653cc10b81f703f2404c2ce824505425304231851107dd53ce1fa905500ba016c1f9856b075e1be40fc901329e316742e354eda9da023ca77ce4901ea415aa76c299016a416403380630982))) (q (q (ReplayFast.packedGroup 6 0x33c4679812f1de25894884859d21ae093c84995170d2e53aaa8bc6a12a2e08a2b12d61d1ef21a8488684cf0d4244340348065020a534e28694d30f99588e267850c8b37166c123459d8b3a091ab10c40308ea0fa2b0fd6191bb95876126961f21ea05acb0e8358ac3f09340168cf119e6094c13090d72226588c123561dac3a046c6788cf32c42435c127961f21255886b1091132c3a33c467996238b3653e2b02d6051ccd5886b0e811b19e233cc12d8261212643d4b0fc68729d55876126802d2c3e444c12a961cac3f33c467994f9021e046434b8336ac3b091c86b561b88a61252b0cc0910165585e34685472b9d5856256852eac271e0c39f54c3a986584688881cd22094d7e0a994d526bd583e0e39110ac1b099c1ac560b8bce123ab04d5ed2221581e04780e3019158161629104ac0711f407a849aabff1a4ca7c54c3a9864442afdc17924b9530ea6181332bf5530e810910f2216445434f869b0d26444ca6195fb8366076488254c3a1ea098420795fb19e233cc01f84bf098204bc09b866f220e00ec1fe95ff1ef2012488296010e164a043a2874d2bf21cf46ee81a101f63f4c085813f069a4e8c029820301160c2c131835b212606042b794c2ac0303940f08e66abff077c88255fb82a257eaafec6a10d364d9a92bc26f24ad57e638c87552bf157ee0ad81551de23de4087814e8a5712b429546f18c6a1bc2afcc43d0766003c0594fc9809a3f22afbc0190042022aafac017003e022aa75c3230cdd1c8638c94ea8027004c005843d0e4202caaf9c43d016557c620780ff092957be1d083ccabdb103c23a84e307d157ae344868707d957a602695e787364fb2af2c0690532165c10b874f0ea21c6c39880b100160492af1c323045157861cf92c907d2577e31885a4a9c3056ca70409f813a027c2fd55dd8af60f32aedc2632ad91c4601b8710abb30e6c2c583d8abaf12ac28255d5807a03dc04554a188aa5282ae9c47308fe17eaae8c40f0939573e31a86f2a9d30e2c12146d984fa1b629dac54727694c8633e834d26421b5a15ec2b5057a17eaa47c4cf028102de05b94e9291d57360fc804b0e161c343a6875d042a0b5c11b55cb80960fe42c5870d0eba08eaae4c03902b201241ff947eab8f0fbc1f880830056037aae2c24f03f20862ae1c27504da1602ae0c4ab0a22131a241c4010906501a920c101248156fe01d83fb250156f604a80c69a1f33c41c78d0eab77028495955b9899e56de07294a2ab6b014408b95b3830e4acaad8c0e5188156be0a9935f820e04fa667c7d30fb532e665c935f199d56b60088214ab571cc409255a981d2569e04880b0a957158c2b494aaab4b039c62055a383960b4a65cc25b04aa32e2a49d49304394c9e0fc9326ab3b567438555a181d2307aacfc70f0e161c6ca75c72d29d55676396812aaae70cc4ab9559b8132037a683d59b1a0e0944673559b84be095466a5587880a561aaccc0e3250155ce2b185692ae5565e90d8770ab2b15bc653559382aa0502ac8c7a70e79563e026804918f9563632e86690aca159c28084ff08ea0faaac5c0d30915356e6af85511ab556262b1856904de08a2290c4a10a4149b69c2926cab0f15942b384e307d9561690f835eab0710241e654fd807e53f2ac0cccf18d20c4468f557f80d61e441dd557d8912153aabdc40901f6114c24e5579907e487c1b055778ac6159403a80730b8d346e68f838f1a0d32be6578d1b071e3402abac0fb092955ce13682289ad735546b584cf190555c613a8358a9fb044404d92b2831b06440c68032a6b34cd49ac839489e701242798e3898a317842f482ce89e73144626804d00963a5c73184f30b3a168435186a509d253f29e3c203061513ce0258e63009a3a5c6288c4d278e091c016820309e213cc0a753c7809a3a5c0448085278e3a8427483ed005e053a9e3c04b1cc6099c13493c689f312ac258814e89e313c427c866e89e7021c04284f2aadf099c123556d83f60892533c6730ce2299a1b8c307051e0dc2ab5c5ab27ea168aab4c58704de15faab3c4a10a4908b6136822caacb159434793f6aac71ca43a455618cf61284aad555fa8221b5aaaec2130cb555662509558aab714d490948318abe20c2aacc53525171b249459330aaaf18d42a682eaaaab507c95692b68e270bcc3418712a003096c80055538dea4e123f6c7ed105955463e9863caa9f0f9c34784faaa9b1c04361554b882e119aaa4d299247549862b29260aa8f482496653b1a61e4ec2aa2c5af0c364adaaa1c6d70bae0d7aaa0c2dd053554fe34785a2a56f181495b443b88760a72a9ec8070ebd196ea5282f30cb554ee137822caa73197c25786a32a6f10341e655358c3a52c2a99c27d295d54c62de86a8aa5f0f549d788432a5b1f04233552b8a6a4cc43ee88370d8d1db61ea876caa534d641c8552785ba0e42a92c61d0c0618f2a91c27d06bd54862d6931caa3f07ec121542b8cda53cca158376aa3b10a421983ccaa370f2c309858706661322a8cc3330995545e2bd84c6aa2b1fc440855138822126aa88d2090dad543e3b3881a825b0c140968336aa1b184c22c845f0afe03ec2e285c30115542e2569442aa1316bc2b85507a5561b5aa82c193247d540e29c85528fff0f2c264477f8ffe1dfc1a455018926127407a848ea9ff046408d94918d2a) (ReplayFast.packedGroup 6 0x593e07c963489d705b4275505d88224172b26c3810f0d528607794a0abc709b4af155dd881a5772418c6251061530607194c0ac9709ac113545b8c02516aa36c60128d920760a9881c856f099415b564984e21fcaa8fc2632a3d13ce02384f2ab3703bcacd476f8d161dbaa03c401280d4a0e0fd9282a4ff100493f5271808249c2b23c63901ba0b4a9d8d3b1251d48462af92112599591616d9640ac870b6c9bb8ca4ac0b0c14b025411a822490ab20d529104558fe0fa81f3011558f690d835eac7717242e894aeac73152c3b7531f84e24c7ab1bc3cd00560302b1ac26b05dd13ae275814e8ef3207c3bc834489c313840a75633a9ca089ab18c04902b21c3ab17c2550ade07e410b562d8d0e168ab15c5e7091558a631c8488ac4f0594387562580761e7438780090765587e2cb94ecac3b0c440955613887a52e2af2c2a72b79019e03380632bc958460bb80ff25e1528e07d94a2a48309cc92040a98152029c2fd560981fe1272b02c303006558060188226abfb11f407a8494ab2f565c18d55f78c16106429b843ea65b05a499654338d7650caaf5c63707161bb2ab2c2dd283e54269568640a9ff0b6c31f54eb8cbe1a9aa6ac5670aca19a432e84fb17cf100c1f542d1a92a042c5f342c985a217c416454c38abe186c403538b8c221e1a9afc5e90f0d4c5642392dca45f4acc1cf866f060e00ca87ac5ff2a11435e952922f0ab133ce29781c10a511d0e3f19209275d166e10990928afb14fc98a43b183061d0c39541e7820e4d7a089c1530af9009e6788cf303ce3de4013938b2219009e08983f7004e4422089c59b03ce3de40878ef1022604141d89109009a4444afe8710876300bc0f394ff1ef100b638c9618804f079c7bc8119005a02240178cf119e6009c88983ff07fa443488395eb00b9009e01781e71ef2442c031859b021e3bc408b8fd3005a0204082802704d209bc13a90d7212643d418894c3221a049c398871d0ea257141d8961907f63774a519106a987079cab254a388a603022cdc1e71ef2043c7788cf119e6057c0ae910d0b3643d29d1c7272b790cde1a99613027d079e0f384cd066e530a08fc3e92bbe0fb208ec11f02390cde0f384cd005a022401784cf22120cdc88842c7811e0b1a915c0e31bb91676309922a858f038c05941e783ce584481041e783ce3f4c0888ef102aa0414a6a959283cf05ec2ce8e6722164e8cafb80e91bba07b409c802d010202246788cf303ce580488242c383f208da0f3c02701be079c16382c329d54e8e885804902aa0414ac9873d0b3a399c39c8719005a044c9d1910700764a041fa910908f240d29d1c02d01020224888847d092a10dc229961e8b3b0394a518463020a564c39c87550e3200b4044802f2222167488483e909c644342a8910e8b3b025404080892216125421b80b31bba114c88381af87360fd41d94149804200640b9840f011500b6097802c828f1014045402d8226041401080191de20524889859d005a44341ff93a32c12051c0b4910b01fe022c20196052211051e88593a3022e06bc77893a32c120524889802d221a0ffc2ce8113020a008400c80fb0e2201348848403028e022ab04d3a3222257f60ee8e6701ca071c81055f788fa4442adfc47907d153fe88884f529fd4e8e0a49113005a44342ce8ef1020a00bc7bc93a3099a133c888910929ff0cdc201910aa7470ffca694735857e17ea19bc3e908ea442a016d10b005a44240179608805b16740a491131de2044c082804d07f2442c207802d1ef205b49d195f6805b3bc4885840f0b3a04140108019005a1cd40708337011604fc0bc873921ea1cb4093830d0622089484954eb89be125239acef10292444c1fc804d0b3a00dc0898734a71757fc88a47358dfe1cdc082813f009a044c0a4911307f21674778803725021cc40828127061a0d349c590f48b3b3bc40a9815f02ba3de488690f519e233cc2cdc69929f1166634c805c82933bc401081490b32056c0af90212c3a44322ccc14900421664886961d2bf916662cc9107029255ec88545999de2041409287350f661cc42ce811307f656fc28680e119e233cc88a911122161a44a7c925b1ef2133c88441499de233c4679814902a6057ca7f8f788293377477881050042006401781250b36038403180e901c640848858e67082253ac045910d02d2589488484790b320522b12cf790e6a1eccb11414980420064017847907d2072c0a4459b804e008400c802d2c4a141c2cd56259de2167408281130e220fcc886910b29d606e21d8c43707e615ac1d883cd220d16662cc83eaac3b104ca8b54ffa9fe44322cec02d0b39581602687108b3b013402591090b3a435aab2cf7919e233cca7f54eb82ee03fcafb53a381c21c422cdd2d709890cde09c8021003200b4070808b02f205dc9d1902104860394b024113a9d643d4130911304a6435c126802d19e233cc19b859b02252f9e5f3813eaa2f05dcaea4337a9d6545c1828336aa2f00b4a7590f504b2424c12990d7049a08a412394eb21ea09842de9112a9d7545c889825b212600b41268225049a00b4a8b911304aa435c123825b2126008400c802725ae01940828cf119e60c34182813129d6559477885a1024e4424395961d2987530c886561d8e6e58747bc8065020a523aa8bc021003200b401392d7049a)) (q (ReplayFast.packedGroup 6 0x5e6e2509330aa3316741e59518af330eac09184c8af2f041c38856c3ad864cd2bcac4190fc15e4e25085caaf234a7caed85a4ae070e0436856a98d625aa21e0c61307815a9e35c96a68ae71a34b8144e18c1215ca08dc11b09c11e8e02787a2abc707fcaf1482b86fe064cbb6882aa45f015491755cd80725732171c1f105c55e3e20c853308895e362a88392af17056c3885789a61e4cd2bc3c40f09295bce34596f2af0b1844b7457838e120d7abc0c0dd24495dfe3e9977aaefb1f942a9577b8c3e18f2bbcc61b0c795dde04a94bcaeeb0eac2d693e6a98b041ca625773a43e4dc2bb8c6032d215dbe5d696a515e55db62f38786aed717e4ba857698ef6176a9a3d3470d915d9e1cf83cca8eb487c95e9474ab470734ad157658caa4d6abb1c6030c815d8630e863caebf180c514575d8a6a14e45104349809601241a4457f8c7a15fc2215475a8ea1492aa7c5492a9d5d6e359827d0c0a1f82bacc60916055d5e20584c8aea318e4ba8575587fe1c3aba9c5f905995d4606e82ccae9f09f4ba6565585ee5952ba6c61d27615d2e384829cae9302f4215845c82cf059c0a75747ac76557aa9fc6332a7d5d161af930b0d91504630e9410ae871dcc18c43e587ca16aaba0c6010d915cfe028804f03c55206a408832ae7b09f49d8573b882e505e31e941708cd5ce604080d127b91766419882d10424b7c2ec5737859209a49ee5735831614b2b99c16b029d5cc6140971eae5f0a2cb39572d8ee20c6ab39c37f2ce55cae214857cad27105cb49572984d20922958c61d25615c9e17a831c8feb1fd418e54af8c560a04a57572581ba18e497285f9059d5c8e06182d28fdf486c3f75721a43e548ab8fc62d082e201ab60c41d2d81550e904921b2a8520ee13e860d1075579607395e4ae3b07fc337571b83160452b8cc19902295c5e36c875e8a5b10bc2a1852c822b14fc08a57158c525c12b87c60f2e1d5c4e193866e8caf487c32b920ea8bb09ec16b945cae2312cc29e8530ae1f18a420b94b0ae1b486ca91570b87ce1a3c318956aae1303741645655ac765952b83c6052541348e178835e8bb71e2442095428ba7176c2e94cb7996e348ab82c60d2abd5aa62af841d2d514ba635b863725d139260418e48ae07152c37744b9832612e2b47c54507120664b4757018d1a152c17556ff8a8a509ab45c61f2d155bf60f186e703c95ace08381532d655bd6b7a89fcadf70e2cb7cc54d2b9d5bde0f681b0adeb5b844e556f38c5e168ab42c2db2d095b8634686372dc15bc63088586addf152c37956ed8a9a1dbab75c2db2dd55b862a596e0add7188432056e9808601042c356e7871248e2b72c68d09f55b8e31b96e187161bca96ac2db0c424b52b6fc1932d8d5b762af8625083a1f82b6dc0ad036951663bb8838a4730624a2c4a9994560b5c54c45cb8d5a0bdc34185cb24721b0ab6cd21b0cad4aee95d96d78be619ba95dc30325755b56b02866e8caf176c32b835eada710bc296471f86a61c7c05956d18df21c5a9f1c30127c55b3e31c848a8aff16b41d5857e8e3f1e0c38f56cd85165b2e1c28374ad930d34a9356c7860259aab62c6610d515b0e985941ead8318b43f056bf869a0c6a598c61f16615af602980550b551d6e11b875b0e795aee0448244ad7329a416b89f0ad6f291c16b8aa6ad6b0c04a3d5527a83e1faca9356b3a91204fab58c109024d160e3098582ad47157cb515375805e00c49ba52278d660bdc99a8683244d5abe3fe8830ad5b18242b856ab8abe18943f056a98c4a201a1e0c031078259b2b53c639085e17eab52c6152c9954a61c7904ea8a354a4a9148038c424a1c3e9880328a24adab51c67f10415a863c5969fa50e1f4c156863f28a308bca28569d82aa52f2b4dc28105b654a41af56998c5e1a2c2d25697851209041035695884a1172b49c60f0fc15a4630f8640ad1f0de42f885f90de6197c298568d889e115c2fd547b870e51eab45c7d30c815a2634484fead0f4d7c1bb56858c4218fab41c5bd2ceb1a1c2d24ab3956659d452c43e580aa0f94019568185ba166ab3fc267048959f62f78530acf749c416582d304d659baa8ac5ff0b5e5514a8a8572acf309cc1774ab385ba0b5c559567782020bbab3ac2db13bd59ce0c48374ace3181414e566f81e60bbab36c5872ad20892972c63925c959ae145838506f14fbe95884a127de20fab34d2b72ccf201c4075665868a0ab4943877cacc716b431f56618cfa482490d86d70bae4a3a95dc66d060a4aec29854ff8c4253fab2fc5ff2cae1c24a91565d8c3a0b74990565b85ae09ec9cd565985024e0c985928eacaf084c13e9540acab1b0c416921b0cfa4a3c2eb955eac7b20b42eb963caca7101c1f4553d85b209eca9e829c8ecf4e6c3b38838ac27328c9858822aa470bd4a9154d781f6535a90cc66d243148463579210a8231804a0854d382be534aaf4c3f52bd10cde0ab8336816f093c05b55cb84aa572a05ac565016954e625e9538a75301549d445df8c06177a903c419240d4ec633e93b0abf3038cb0955658c025592a7fc60129fd54be07495f8a0ab055482a464f8c5254ba2e9c5d30c9d13860b684e0ac3b0574b0e532d80a24cb2aecc3fd2bb1578620095e0a91f0564a47565182b60492a5cc0e329711e8e13a87a2a9cf0954a73439d8ac20e72b1cc68b2c71) (q (ReplayFast.packedGroup 6 0x24c49d989190a0e14ec2178541123624d433d97f9125a1804952861d108620fc3e985a70bc218c423d8459022a0f2c49185af0fe1169e496805500a618f42d6931d0b4e5fcc49157f980de01540278075122e14e4bbf849d0911551eaa38114aeff186490b86d6acab4ecc48c806f00aa009402780752caa5fe448f853b085e5dfc25683cd093a13242978489034617843c357f98a0e144448d977f122e14ccbfbc7d527815dfe48d9655124624b42ff805500a64e1434986f50d3624d42d4861d2562045442185af2aa1595630893130d261a6c94f93e70f0e158c35a802300e65dfc02e53b3acaa118c28397fb12624ecc32586470a22246cbfc85530fce1f8c3e3920909aa4ebc1ea97f6aff314e4bfc8916aff7595402a80530c22144448d93130d361a4c37a931d0b5224d448b8115280b105c32753b3acaa118c2839405122e4eccbfcc61300de01d429a891f08520f2c24d8458a767141c9d986c4afef24d4bf88114aeff0c9c112565588c601bc03a849b2ca91fc630386710fe21c042b8942f075614d422c8429123d595649196551262181c356855d00aa014c027892d0c3e5fdc49a977f022a1a1c2d485ab0b5a1a6c319977b1d3e475c877889f10221194154920eaeff181c96685af2efe210abfbc92d2caa24c449186072fe204542d7977b2feb20443809382acab248c03980752caa24d4bf881150dea24b42e385af23e1595649197f52caa118c29f97f6acab0154029891b275e1a6c34988430b5224b43e981150bfe5952bfbc6d50a22153abfac6d508c60154029807300ea14449c2891b0a9e245c36684170bc211842d3864f02295fce2d78114afe318bc34596bca5cb4b94b6b9780af8b1834be252578082495abf7cdd71bea099c12157ed824e004410c42af84f60ababf5c67d26c55fa602880550a095f9e4b1896100655a3eb8d8b808de70664b4786610cda1bca0a3c055028d5f9611a92910ff2487c9445723845e5c8abf1d721107d5f8641187092cb50ac6358952b0caa5b02155c2b10bae0aaa3bfc34d0ef116563bf8594855b189c15647858c561e12908c62304fa183c908572f870a5cbabefc53727795f7620e979b276e11b2bedc4ad170d5c4631a848ead9f1094b6756d788060fb2948c67f25215b5635c85f3086a5b52298c6b92dae14c295dc6b9096614f434692bb2e215f6621880d9091d5efe05e845eadb31acc3618835105a5b64bdf44498f5620cc9c144418892173c22054ad84fa1e163c297d90c9a52b2becc6d70c8e1e12bebc6010d855f563ee88450fbe4c3ca4d43a58b5616941d29652855b4a2411a936105594bd61378226860f0c1c14783788fd718ac97a87eb0f2654463239510a52318949485213894219ec90957d3883a148aba3c09b006550c6a1885228cb31964328864b2c7b58ecba3963d0d855f46020803f0671562e248958aacfb06249f140598e5e1bf402c8126849f012c12746f3acfa1bca171c3930722094417152ada55a5dea3f5d41f0fd64bd297cc55d25f15cc63599730af9f07f414957cd85c21c2abe5d12b0ade428abe4c29f01d60a6a14ec55701da03a414e541ba5be506a97cc60925f15f1e94c92dc852f177414b57c584f6483abe1d2cd0229526e96e92370bae526abe0c5452dc55efe14096c08e3f03a40f7871ea913041c0a99488af774c3c423923aaf67187496e57798b5e5de2bd6c5ff2f624e0a97ec54d25f95abeb5787daacab16bcbbd53b98cfa59529bdd37b0e552e6641a87d329fd0a5e14b8446972b10141f64b87885e150429448098a5620240d1976c96ff1c049df4b738c1614cc328864727724d6a07ec0fd05dd2b4e0d484c4942b51f408946ef8266132a08acb95142a2dcc08a9735170d04565698a1516e61bbc08a8b7f27821f7442292b117321534bd4c6850dea4bf25cbc54d2611285656986ef022a2dfc50a8b87278214cc3ed87dd25be1f4c42287e3275e154c5cc85070d0a1bd435185ad172a180cbbd4a1595a604545bf93f90a8a2e649d788430fa628545ca8b6785ba5dc2569c11516fe2d9c5699209172a4ac45cc95530ddd2b4e3778b67270a2b4c37a8b9895a72e5430e880f2e0e2852377cb9715a61bbc5cc811516fe19ecbdd8b9495a714e429a8b67170e2a1e0c5923e8ddf2e5c5ca8ad30c025efc377838b2f662a1a569c5390a6a2b4c5b346ef8c021a1437786f30c6e2a1cb7597ad10222d9c38085392f515efe08a8b7f0a9a15145b98b8716331284a954ad3adfe2e1a08ac115173212ac2888b1928862854569965d17295ef693f84c2af774a9441f87012f515ee629a942eaf6f081418557b58e021b1a08ac68d0a960454ae78b952f6a124c2a591bcaf6b5ed43028a14af6b152cb708a870d1a1bbcbd6c6f5172e5ed4b7541158a9604540e897acaf6b204438097a90a6a509c5c357ad8d1a13fe255851109fd590e1a69642822b5b845438b950a965eb45cb8601022a5ecebd497b1906a5ebe3e996ea822b14d408a8b86af5b2e54bd5c6f51eb15ea64028a14af4f14cc291849989321fdabd2c0dd09114c9e34286f2849f093c99354c78e761d64a6357a3811e031abd0c40b0086013c079931eaf3f1444261579d831259aa25cc4b910555d0e00a874903015b2e14581892d95519ea3382132e8620caa1cc37b026e50e2a1ac28b2869) (ReplayFast.packedGroup 6 0x158c2b38409079a10dca5c8c189a8f054cbcb4c1988a630640e68c24982f103460b80e301ce352c2298d491829305e2b18567081a0f3421b8c170e361c9c1638d4b08a6352460a8d47019935360bb84c49a8f0a8415397831825305e2b18567081a0f3421b80472972352c229872f0ac610342b285c727ca09341378c17182200e4b0e8d47181213046104d4b983e06ac6954d498ac6159499d4d4787ee589a6a2c5630ace32ac2048453079a303c21b94b89a6f091c65c4d27818633da689c6690ac6159cadd83cc99ef17cc2b185e30ace11741e680752c16337609797f8931f55dc03985630aca264c4c5898f0b5e3502661c6232abd114e2b185670812114a653c6710c0e4d1a645c051022e4b0a63dc66909893186a6480b098375d74514453b931e14d44da41279a964e94630803f0be617d40938051021e074c0ee92b30a7602aa093d3a518c231ec60d8c8b024e05bc0b98ca71a8e15446a44c1b9a96076469b4127a74a318409381a91a4d049e9d28c61024e14ee0d68d26824f329c6a48155021605ec60d81b5012203a4093853b027e1ce438c8745016614cc0c1453b8a76344c1a0982319b914ee9d28c61198633dc138853a824f17cc2f1845f183635246a595a90e3615446a28d471a9a103cafe869f024e344ac14c10f2565609e0ee85008223013c08856d78aca159cb6b57478e32569a961c5690ace00f4ba342b984ca0ae49614851812203ac0584721806e0a64058872110a20034a76870ab04b097c7e454a7811e02c29d2c1232ff9350e39694e09987158c2b48299294e330a61dc10930490f4e00680b0828b17cc2f184590195049e397816107a6608c66e814518c2049c1868311198652ac6a141459a8600d40b080e91876011c01f8759015a17cc2fa8d372caa330c0fc814518f601440e8810f274960960ad8126b047602c66a8d131a870e3c67b43d3815a34dcc1181d91a95051639d865d0cd6198c2b28253068208ec387814507e613341e993a91a85608e0828c8b0212042c6308c7b007e01449d3423784a60d0411b582181ca03b461b57f9807e5fe2bbec03f2ef9606e32e981ab03f1444354581bb0361a9266ac5650ad209941234c7798ee3352a26d44d2b7950de095804d07f250da088c03f0ad2159c05081110065607613e974498ef0d0463b581b8aca15a4c0cc269048d605e2b185692c960cd2c0acc75190e162c63e4cbd869a084c65e5813810e02241ac58119962319c61290551905338e6718d4e9adb0fe41fb8d6cb00b60141ac580f81d60a6490a4ce39aca162c6714d7b83b20b4a6accd591af560360b8853ab01715942b4956e9ab333a42c58d58b01319a4261559584e259da668cd7b1a9a15bc6684cb3ab2a32cab28cbff2ca22c3ac03c5630aca10449f2580582e213123f7c4e10fde548ac01c66b0ac615a41c094a89937303c64e829919356006665829918455ffe6768cbd0532305a229c45307995ff633484c889d315942b384e907d94dde9bb9382aff71d1c0c15595ab2a326abfcc1a703364e9abf9c53317f1573607595ccafd314d429c8bb8af7f17cc2f197be831b15a42b3818ca68f4d1c2b84bd78c36187c5eb57df85ea0c62be1c5e303561e1a685ccd11a160a64614578384d24b0abbfc65d0cd219ac33181c5037e12daa7ac08329e906360c692fe9a37346c659577d834604bc0d693a6ae231bdc3524d0f9a1e3282b2ac5630ad2592ab28c21314b158ae13e82f5071e5e0c9cd538185ea19d413e821327364e0418c560b8cd256ee20584c4aa8f002cb28544f822e56ea9d9c65d0ac6159413486a70826171a9c8c40f09354c8e20793228d831804360535da01a372414c9030a5c70b6c8914fc5a27a432c14c8e1896e71784b1547d58aa247923a1c2d705ba22d22a3c5110d4514ee197835889cb20443de861f2ee24e5c16a944e89671784b05406d80da01bc02a804f00ea141c259893109ca24d42a3891f0a76150424d86f523dd14ee0378055009e01d448b849d0a66121c29d891889cb12cc498806d0a0e139448d8743122e1f543498b728fab01540288fc523ba508c268891f26b614cc3ea4b7380da01bc02a8053009e01d434d849d0b52121c08a91d507aa24623a1c4e5123612cc498805500a64e14349869b125a4c742d4861d2562248c08a88430b5e17fcaa844e580da01540289390896701b402a805109ca247c3a184b30d1214123a1c4e5123e151c49a806d0a0e246c33d9427122e14e43a18919085e5fe23a1c7430aa5151e036806f00aa013c03a97f1022a151c48c849b0fe2246c1ea91d48fe31a3425997e88a8f10bcb8845418c6a109424744e589ca245c29a806d00aa013c28385411232109424785530c6a18c43f195471269150629a806d0a0e14ee2a9841d00aa01443f287e3257a4824998880b246a127c48d89350d1a1412272c50707cb14d42d3977c80db141c9d989192caa24c429d891f0a6a150448b8b7300da18d4bbf893480db141c9d989192caa24c429d891f0a82245c0298021003e01b401192a70fd220b496f935d1236151c27283e52f8624d23f4c60b0bab14d436345a7a57a1c049ad864b2fbd150629a892d0c0215042a987e90fca1f4c95e87010d92192c2ea85a68a83109429a85e10c6a18c423d8935022a4b3441f8701285e4b8c491453bacaa))))) (q (q (q (ReplayFast.packedGroup 6 0x2f746038c49187a30bc1fc905504c2095461c95fb18692f7644b8127090a102c2f184c11a2617cc294845d1a92040421b81bd01ca2f7465494b897bb563c6138c1d18160fe46a3825515d7335460948978bc6049c24284c11a2617cc294845d020210dc2058c0918ce126c231847d297230b2294c127090a13042298c65037a049c22985292b62056c57581a50ad2158cb258485081633246208c8f008e358cac38d491a9e359412d83f90ab514a60de815b15d6069407c812708a6121420584c1008619a4335804f01320ae49598105024205b4274808b0a52353c1268273112e1c441fc8d6495d7049c2298d2a931f0fe4940489783e206f2390c5630ad2089c65d402d805a1c2a331d5470165156e08487108a7709d497844b780a260a2242c1bd024e12142298d5a890b1214093840d037a352425b8cff0aa2340225bc485024e10342f185630ace0f342f9845d0cd213140978133008614ec0938485081a158c2b383cd0cd2510cac485e30be6117439084b7037a35244af84370aca56342ad92c90cc6225c1c78d18912f1a746b747218ac6159412685c68cc7198c14c85511995198eac7921507ee15446a944b78e4206f2242c127008619a425b8453098a04cc09784850a77159c2b48051006656d40a793a701b20774a6a4485896e19a4a2185630ad214ec11581bd0aca049c204958d2592198c2ad958f08a61c840938453090a06f407285630ace10241e684370aca15a4163871b0e1e093469b453b896e19a4262812f026606f4093845308121594ac692c90cc61c8429d81bd01d200d42b2812708125634964958f0ac6159c1e6843708a6010c2b4804f01ea00cc045808d049a225a4afc0ed01d2305244bc55b0e161c6405987219842154461146639ada35441ff8d568ab7058c0aa8c808a77310c2a88c448a5301340258cde896f356c0de4485807200d460842b7871e34520dec127131e0adc0de81a9039634ba0dec1bd18f5112664383f918f906f6027804301e2102c2608d130be617d42f185690ace06f4390889708ba00cc9c7849a856f11244c782b7024e121429d8529008612dc02a840115d6338c2298d268a7719a46a644b7985a12dc039805100a614ec6178c353006079c1a08359187112de021865d0cd219ac3318ce312be06ac2ad84b692bf344c02186690cd606dc05e92b30242156e0e38c468a5317cc3348cf2890b010c2f1895f0352066c97f81a708121e1c66e8d270a7511264c78449090a55dc66e448598aa1212224c127081a158c2b383cd131e010c2f985e3089214a4390845c8a531034260855a8893263c0788485024e10346a485630ace0f3434e85ad0cba17cc334856508a6313424d85c708fa09a4137869b0a5213ec26281c31ad630c462f97ff08922fa45a082dd18ed1126bff856308922f7459d8535300231da224c67108925ab262fca39147628fc29a8ca6986306a4919498f824e0adc4c78c3098ab19a461bc69b0989263e655840901ea126c23e8cb0890b0adc2428cb48f9f09d493a47218ad2159c0278099186d121609380430cba17cc33485f50cd615942b48567131e1304205817724da1c8424280ff08a6144435292c9093633cc29d808b19c60d540db938f070600cc1bc87cf2efd313623c927e890b1c842424c378066225e334866b038606f409047cf809e19a43358ce303860482242c5f30bd6159428884850f9d1c862f585f30aca1c8444b8511090b4b2424481cb09091c8635084c108163524229866b0ac615942e3981b049a09bc19c87210396070c6448ce91a420d040ab8c67184a34146668311020e53bcae6498f824e4e844c787a31899263e32e86a68ab717cc33485630bc6159c1e6855b09891c866168c07187230dc619815d2c3a0c44075947d0e41235e98f86a48a7715940278053187a31246228c350b1614ea3e7c5e30982344c2f9845d0cba1a94626817701ee102c021925d0bd617d4bd087ce912f178c2608d130be6117420585eb0bea158c2b286a126764ecc62687cfab360724165455b834e117215bc127056e1f3c09380c318aa257c33484c51ac6010c2f985630bc6159c20583cd08ba0674334866b0be614bc0e381210bc6117407b80ad02ee17d42b185690ace5d240d597c3006652a41bb939d0ad201cc2b1822900a617ac2fa855b039a568c4c7841d06b2317c44b885311c2235c31686092a7922be0a994c4912f158c42588af112e32f444d4ca988c6126a62ac12708c6102460cc0ff09351f3e2b2846324fe32a46558cb10ac6159c20483cd086e114c60782c70e361cbc3e78c550362044c0e98c708f9f1f3c2298043098232b41fb8c1918e2133c0ac850c983304bc06180512b6a4e9a15bc1270aca0adc60c8ca924fe32ac23a8cb09833049c2b185671832102422983cd086e33dca5c8c1c99ef102422980c3008633dc693c0550cba19a43358663274e04bc26284e9096d33de02a8ce3830a56ca60cc1270186257c0618aeb1a4e06ac6944c178e3a02c2575c5eb0be619a42b2927f0916561c26242b78186049c6a28c19056e257e0d38cf6856f305c60c8d6507f20f3c69e8c650be617ac06184890cd615942b492c3056e338c4af8d152caa332419c831115d5257e2b2895f0086582c40b52c3808e030c67d95a51aca097c6a381c518fd352e32e86a89833) (ReplayFast.packedGroup 6 0x37c0158029014602942cf96bb07d50f5e0238e3500963dcc1628fa685770654184966a85730994a4642b7880611e424b41dd806a011cacc4111897e19ba031c10500c605140d381ad1941018e09383ab0cd2130c088806301c631040828cab0396358a088c0e1024e0eac2f985e30221052609383ab3011018e0318c1d024e0eac33484c32b0e3092031c063028b049c1d597fc80c7302c0708127075617cc2f18063099e308460f8111881e117c24e4063983e041460781270736302c02f80630222301c0738c150586309c0cd8c0d0216050439e87a507b6162c5754111820a303c093839b18160444606810b07ae118c09383ab0be619a42f1845f2be2130a082c06301c2049c07480e5056e0414ad08c0705860ae46138c13029230741cd858b028a302c0ee8c0d02160aec1ed848d2b250aee0a48c1d099e3094610847d272107760eb8c24828b041407480e5180e07746124105820a56c409383ab0289041608282b7058656546a5410581ca041415d8c3d024e0adc1618c490ad2158cb258c330ade00f40708565081e102c6178cd5186a162c4d0931f18720d045a7440b881e049c0728105057630f41cd82b7058631242b485632c9630cc2b7803d00c60384028816d0116099461a858b08161ea41db440b80c601843cf85b887af017c03183d68577039408284b708ea311a0a4c479096d041608281270756013ca7e97fc820b013c01e809925660adc15c82c30ad2158cb25805701c219ac0a4840b01be0a8415d8825090a12dc082848f1981041608281270be619a42b28c6f18e631d463e981503f20e6ca7381150a5e114c3ab44b78aca159c5f3448f890a026401e84b703ba319c093856f009e00f404c92b3020a017c03180e1018210dca5f83bb024d121615b809901c2102c06f82bb05863502205c149009e00f404c92b3020a0adc16185690ac6592c231847d08f2102a229c1270076158c2b281f90ade1bec0bf8bec881719ac32e86690a620adc15c8057024e00ec2fa85630aca33946668c91190635546ba81f9073615bc2c595d917da1ebc0ed86fb06f205fc5c742c3882235220a4c2b70132013c01e92b30572038416180df08c611f423c814919c90f5e2058140829319a433581390242041415b805f01c20f5cac9813f1ad60d040a482711a390f5e15b80630e7a1e946aa8139024e0e6c1eb95d91ad635d42078d4885870adc04c804f007a4acc334866b0272048415d82c3020a0adc15c804f00be564c09f84cd2dae336c1a08d391a22523c1388171264634fa161c2b705760a840d6804f057215a42b1964b00c21cfc3ae82c319b215a42b1964b007a01840708341198234440fc8271300e05c411c808b1a82100c2c58d3885871d7466c82c3197d11263ad813e88171cf43d283d6856f257cc10804f007a02649598127075608a633481bd825e1322093c127037a123c114895f08a622ca114c1bd024e121426082b71a26225c0ad848f086e158c2b4840b089209342748c110a5230a438d872f0256044c1868c2d04521a6c65c980b2b0114a6126825f04b61c82274c485091e305412f8bdc88170adc44b8127090a13046898437037a102c6088c252b0e3072205c1bd024e121426082b718461ce42f18d130be6117444b84370aca14a4205810702261cc4ac9871d099a0b1c9648c1c8817049c242840b188635542748c829887561c63e81d3191911260de8127090a130415b8c231a26225c0ad8037086e01341e7870b07f22f746088c290e361cbc0898c2d0d36324c6ba81d3089130b66bb8c8903a6325a614c1bd024e12142608d13086e225c5ee8c11091e158c2b482c728e230a434d92f51a1530a66498c4903ae35d25eecc290d36309a15bc1bd112e123c09384850816114c5ee84e91916353c647804d29c21cc467d82b71acd2f760938453185a1cc40de848f090a33ec63f8d631ace0124ac38d4f056f0adc0de889702b600dc34e8d6517ba263a616c897022631fa611c127090a225c0de872d29c2130468984370cc6044c6118453191e322c63f4c23981a302c0e98c2498130fe4a7146638e321cb43314bdd891e15942b4824d048e341a459c48f037a03b467d4897824e121444b84c12b0e319a44bc127090a13046318c65037a123c09384850982316c44b8c690d420e3c62e4897824e12142608453181206f42478c5b01da344c21b88b318ba602c44b8c5901ea30b416382a70e2e1c8cbd148b3891e049c24284c118b60e3c0de489787f2123c09384850982316c12f8453181206f402680ed1a2610dc0f6804302f2225c616804f264609b462b8299242a06c40aa944f18a5225e09384850982102c0bc804324ba31642c58c09091e316c68984370bd617d42b280c3058e0a9c166871b11661d6404594e704da07e462b4529890a049c2b28897189a14a46464897987a561c62345298aca31340eb8d54891f049c242840b0bc6130468985f30a5211746a481bd03da010c2b2848f009e313415c96551972225c0eb944f1aea35541fc9810891f123c5ee8896982303a4a70947d2c31225e0938485098214a4b7b81bc891f225c2f18127090a130468985f30a5211740808437081617ac6238c25058e126c38d848f0e5e13a40898c8297bb225c09384850816178c2608d130be614a422e8d49020206f4021958703a6)) (q (ReplayFast.packedGroup 6 0x173445482db0c56213c9908854887322a430285cd04f60b6c24c807700f60bb43cd862b0d5e00f4020804311de424c6ee910719de24dc109856f2cd2105421c88cd0c2a117a49bc79b11525e141f288d52cba1212477c79b07ca24dc477837f091d24de4aa879a91df22a42e6965b0ebe22ce90497b29153126403b807b05da1e6cbc285cd0c561abc01e80410086268c454892909d2237c442827b0c124d9410987432f96372c84b909305721b2c21c841508be251a454c5cd0c562214b9e89008f3722a424c8077008201ec45982ed0f36428a459c3e513760b6c2e648a987ca26ec2e682db0f360f9445988e311522222459c49900ee01ec17685cd07ca26ec97186d526d60e32454c79b07ca26ec2e6862b0d5e126403b803d008601ec13d860504260ba44d2912b1bda342441d85871022253421c920e9077010402196e90b0a17f4b31479b8daa1bda3b3c2f5295d1c8677d85511df117362e6849907ca22ec45a861d10921d9c1be87208ecf12642e68849116a187401f80410f361c8644c973d1139173624c88b5093222541f288bb2f0a22b42e682131091173624c807700f60bb424c83e51176212424c87211152010416e88b3213a14cc45045838082010c2c144e5893220ec42443e589ca00fc02184cb0a0e1d9cae084c9095a173495883e512d9173642287052a0513963b38601007e010c27295c1099224f425692b1128220fc29a97b489cb010c020859d0ece180401f84c92b8212b427297610b5a1732272c7671022203c380920925621394bdc896c8b9b010c01f84c9095a570403b8767007a01f422d849b084a117c2f08463008216749ab85cd11de19c42d789370b46496c23c8dd3219e42f4afc8e5691df01dc24c807b05d201044c488ad10fa14d416c909c8b9b1d9c35e86d500ee173433885af0ade24dc2d1925b11dd24de4b99561131923be02186f7239d17363b3861d12e2262443e867b0b991d9e24c88b50c561d9c01f80432b8225dc49b8721132120ee96988548f0b0a043c24767910a12640208767116a251c2ce89a30ce220ec49483012fa20b5c47747678932010445a894711be09ec2ce922905ae1d9c4d1495f85e61e3a4aec9a30b0e251a4a2c82d11f7486c904949a91e7210c3e9976091df0d2c9bb45878082010c30985868c7f187431f4875a4121dc2436d7d526b5218630e92b689cb268c9588970893301e403b803f008601ec03e88ef2b8221b443097850e4225c44c588b3128a1284272849926b521b6021803f2b82139402088fb090a23cc2c285ad1202209430e92b12aa2210a430c8ef10c222144dd89a309ca19f4021803f2b8201042b185850b3a161c2de8977128e17944d686232e0a5cf449b86731252264446f8301095a5244263486190da2224430887c90db139496c860509ca187442187d325412186272861d008600fcae080410b3a21b443089370e4221d248ec0491a8d23de95592d891df2574272803f0086570448e88f30cf6132424f84ad11ee2404958883f257a4d6c47788b3120e19c4aad491d808600fc4af883f108a4af490f8705270625a44598721099225fc43a93352e5e24724bfc49f26b6218499a897f0312244a4bfc49f0cda4d6cb35891292d300fc0219351008600fcae0897f094200fc02184cb0a0e15640f6937902f6062449782f728e9257e3fb84e492bb2574021803f2b8220b490484e511e64ac4480495d89ca19f4a34495586fe232249bc4190a6e4fba3fdc6292abd139601f80430ff61392459c077007a010c03e895c89cb13944ce8077007a010c03e890d1166255449b89c512bb185422d85318a62117a49bc4e5008216744d48043007e57044c284a100ee01ec29a86710c0e4a2cbc9896912660bbc94e48b389ca2674272893711ce14cc4868079008201ec1ac88b3069a2714bc289a926fe42aa49bc4e5007e010c45989c52e06132c34f873e91671394021803f2b8226143f4d3c10fba20dc3f4478f8aba4cda272c63700ee00fc021807d2b821a14390838b2bd65becb7186f5093613940f688b30f1e25fc4cb894d112f14cc74393c08f1f01dc27281cb00f61e3c4ae89910c3e225c17782ce89cb01dc03e849b008600fcae084e512fe265c4b289bb116625349e087db0fa62d9c44448b3807a010c22d44e580ee01f424d801d008600fcae083e9104a1e3c4ae89910c3e139444bc5e92dd221d44c486712ac913964c88079007e0064021814f20ae3c6c7d291b1236607bc083926b09ca14e4bda478f808600fcae0878e904b17f430386012dd2268a3c7c07700fa126c01e80430f1e116c49b893d128e1e96250879f8c0254aa3c7c60b0a6e1064363882d25be147c24f93548eb71804363473f807e010c9b697d08e43010c01f87fa8b3f096c1fe90548a63109424d44e986fa4df225bc1611e11123e4909785125d121647d9785120d114e303860d10f9102e306981c87af023c0718c612f450ae62ae88070ebe4e6a15bc19f24661bda015c78f2a4500a602580471f663dcc71a802907ae00ac6d282b70c2649c42058f6d1f860ae47c3829910fe15bc7dc84511f5d0ade0238e351f663ee407a82b6881709a420394f080573ecc0238e3507ae00acacd40a588025d9a014c0471c6a00a407a8fb880533ecc0258f73190a011c71a83d7005200ae23c8fb88053) (q (ReplayFast.packedGroup 6 0x99c0b8832506b1141601a80e30dfd13962558689269912d62c887bf08cd126600b865f0d4653ac13a9428892f005c8fd924088d3037431c838527d1114e00b86390d1e0f9c2d597812fb2090496884b5029a141221dc40f29b50f960749618862b00dc01a8d8c85d34c9c16292248597187c3e987c12e750ae620b861f08cd050605091fe81bf1a242a340dba0c20e3c8b0407d87f60eca03dc03928fd01e60ac814080ef0a3406d80aa8087173c363404185160b2a01fc01701164c7ca5d403d802e040492088d6803b06a40d181e2803709f4ba59288802f00fc24c80410086005c44e8899003622b42c2803d109222d499a85bd0f1622c43e9861b1075006e01f8499002e227444c801d0ce25b0c4244017803600f400e8281002e209417486c30c9a4dc490d879300fa0e4200dc01b007e216a00dc0790932007403b803f003601ec15c89210ce2090c49486212aaa16b4b4c80de857301e413d82d7003a0ae4174938313450ba600b882d1072486c383835f07220bc41a597d0857309ec00e860d002e0ae4a9386c3069620b4be8921b1a450ae600b864d2d3601f61a5873e80f301e402080430b0a16b42c3827b05ae0074306803f0d5a24a448986211076555440886490e021d84be2843b0d8d01e600e807900fa5b0c480407d8082010c2c285ad0c9a4dc43c585bd0ffa24042c989ac80f3010402185850b5a0b5c03c801c80ef00fc00e83e50932010402188c11266223c16b8077135216144e085ad00f3188441d955510221934bb94077803a00fc1f2893309322304b2c890c807f4dac00b403d89321d0c42a8884803b005c01f804126d200f4272892f120e01ec24c801b048622ec1f289c5055a26ccb4c85bd003a26ea01ec4e5093222ec16b8888803b139424c88bb05b6126403b807b05da13941f289c50d0a26942ff8499003601ec03e803d0b8e18bcab585ad09ca126445d83e5138a0074b428811243e01e434e8b9680f3139424c88bb002e4dccbe8401d807e0074021807d2b820fa201ec4e5120e01ec24c801b048622ec1f289c52d3226cc2d7823521b5005e2728499003601ec462803d05d216b400b89bb129a160c4d285af115226ca00bc03d002e251c24c88a10c0201e444a401785d216b424c88950b06114c00b8885109201e6bd88ca4802f2254339849900f2005c45a88a50033187cab240178d5a0ba42d6858308a6225400b86210ce6559200bc27b05d216b42c18499118a005c03c88950032006c00e97e7134618b43a182b9083a5bfc4c842e9807a225402082e9062a251c44293650b3a268a18ac2e9007a22542728041062a253444493650b3a269218acb9919490ba624c8079112a139445d88b5114a18049568ca481bf24942d78920807b01e424c803d114a258431084e512ca182c44a8ca505b6542201ec03d093222d430f889509ca22ec3399565109100f62348077093201ec174807d00f210dc24b801701be225401e831505b2235414c88d91b090c56307827b00ee126403d82e90c5a105c03e8079086e125c44a84e5007e010467e8ef7213233e418a920f2d26204441a86410d8626ea234c4e5110a11a444448d9893200fc01e801b008236446e88de506220a9cbf748d589ca26ec30588950ce601dc03e8079086e125c462803d0082010c66390bb1ba210f49de882d2e6224a41c490b888d3180c44a86ad0ce61b0c301862d082e01dc03e8079086e125c46280170932037c00d807b106a20b43e087d30c8218f42d688d508d230fc1e7971f2de60a8c1228e6091ab180c24c801b00f60a94153971f04863382464c6732e8101e603c88c587ca270427289c50932230444a8ca5106a1f4ca7f85ad0082010c4628585135123161f28499118213944e28ca5106a1d94b2d888e80f3231442a8078918b01e424c8743110901e644a84e5093201e403b807b05da231445d89bb06b2241c1a690f70712591449748c5912a1a144628601194a20e43838391069a18d424c854d05d62264b0988ea918b225433988c5112a0d3448048c587224ddc3ca8b7f12b9225624c889507ca239c47788c500f6006c121863511be0b6c27288e30d0a555c46497ad055a2354b4188d891df237c24c889505b601dc03d82ed07ca239c03e849b227a233689c86e7223522a6121969890fb023c9a144e9aa46084c90d922c89cb126403b807b05da126443e874309ca13a488a487d910a13a424c884909ca0b6c88a44e58dea1392274c38109d1215624c874305b62122156c281055913a61bf84e8909f4a34376479b8c425a822e6c67528dd13a627286f50d0a01ec03c83590d4e4e3400d801906165e1403e8b970b8e139434286f50d6a126400d801d00fa159431794212ad613741f444e587ca5e144d48499118201dc03e888f269e0b5c27484e50426239cb52937d093a0e3488d44e987ca223cbc289a9093223041c0837f11ce5f8449944e587ca1264460888f05ae4d3c0209092891f08d494844858ade424221cc60905710f9621c835b0b9a22a416d849900ee01ec176879b2f0a18ac1f286d50082010c1c69095222e123c40784e510fa5cf424244e58bfe15bcb42448f8872173431592090db2139221cc5cd11520b6c24c807700f60bb43cd862b07ca1b540208043087213a4247885b071a23ac84a911725a615bc95c44398872) (ReplayFast.packedGroup 6 0x1a1c2de97909077008c149402f805e00c418546bf963e0bcc56c437d86020df4b4344358b9e192c35f851e851f10d441d8a4f051e290c256887b1426275c52881932a0a14bc511842f0c1628c4aa486c6886b20ec527887b086a284a41dc28f189a290a147c87b1426275c5288c5513821f743dc828f149e0dfc3c392330bfa288c9ad84192782127c51d883b087d0a3e4eb8a5113821f7443d8a1318aa4bec0bd897f13da0c0414793e292ff21ec5098c5513ae29445bf883f0ce6293243dc9d714a221ec50089d714a2293c4bf8a430a6a309a621c673277110d629c8c430a6a288c91e8a42886710cc21a8032842f085ca668112987330e48e0428f86f60a3ca544c558a6a14cc527923114453126938833893af26946248c551476275c37a8a4f28da2694250952b0a9a28c262ac54b134931262a28a4293af31244bb89d6989326942a28c491485310e29a84ad1485293690f870118be1b1243fc37f29e521ee43d897f18aa290a43dca01147612ac1ad86b510f621fc33e82f70d1214443df8c43288604bc526830b13da187496c820504060d3499093b1000e210c42088472c7652bc16a82e10bba1dec38389d72ea20d1c1c98a3102aa31624bfc97f189b3134b8d8a3a92ff315c5288a4f18c610a4511853918ce284cb8c897f1475319e6138a00989b3134632c5e718c7062cb0a4c4d989a294462bc54527f131363c3837f18ae284a4bfcc4d107e1c04363867b0b92173c305897f27de288c50995051485317e29c85351446290c91f950502f647f45094c5798ae0e044f64c578cf648dc4238707107e487c4218c5505ea4f644118a432c760d7c2eb85dd149a315c0bd87d310f621fc0f781f10a5a28c43208c598fa61f04bbd82df08d6119c1fc944c98ab19ec91b883f0e02487c95e88410f8e1dcc42187d310f621fc25093c11446315429a8a4f2d4a27b417a93d92c760d7c2eb8285149a31640f781f10aa2190431e84d505be0e3c1fc855b0e16414c18b4c598cf648dc423870718af0e4c1a68a0098ab4f04511880b0bba173c3638a4f2d4a27b4629c2f506bd31363fb8a0092ab10cc4aa4c458a72309a4d2ca4d1eb21bd45278685134a3132417c557105e1b1a4d2c9a5132e31145214c4dadc6275a624c68525fa293415082db134a0b9c89e9387149d311e3429556988b14e4a138a22988719bc2618c418756049a609cc13288530fea9687da8d9f1bd43674c3d8d0a5f0261cd813206a126c61ac07f06b130ce184819506e50cd6104834b066930be3018644985b187416e8c298db2140a613c67d05ee5984b1d882d0d8d309620c97a68c7f0b74300861d0c7e5554a88880e9847021ca1d4c2184de09d419c4c1d8c1e4a8260ac62312fd304e1bd892498230bd43c74c0faeae131202cc4750a9d001e36b922127b100160048007000a000c02c94ce981b038cad34c0b806a03ac9404c07a4161fda5f6c55f07aa177a5f3c6f52769060e085818297bb0b7416b8a949733158c3374b8fa82627025bfc9c1246e4b743ee9478889303b437f400b84a2531c39380c700160034224458793821f0c1ea85869383211491b884525ba18a433e88452f662ccc5bf8845259a5ecc36a84bb0d0e1864b5e867b0cfa27025bfc8452f6618ac33e8a7695d71a1c2df9302938b14040e984e49383114c59f49bb84fa187416e97172ce126ce09b87be935b0a0431082db0c025a7c3c5883513534dc432697d6934b14d44cb49a3813e03024cec675042658acbef970d0ee1265e30097b10d8d264605f9012931b1ac4bca498ba0da15448e949898c261aec2fd8291078200ca220c60b0d8e20d43db8440909b19cc4264441806a00ec22049858d0a1a9a4bfc6d7107e487c38086c50c9a48024bbc6852bd525ce20b86030885235646a883090b35d4cb14484d807200dcb9347f5807200dc426887b10b219d417a87f50ae925c63fa8b568aeb00e401d86750ae925b6325831c8bab4c3c41c85d492d300c40fe968d079925961a096b292c34d044284017802e4c8a0c6c0170319257600b92ba92ab005cb6a494d802e58fa0a3c017028d12e600b84b8928f005c9964941802e581249ec017263d24de00b922e9267005c977492f802e4902494c0172859249600b942a9243005ca864913802e4bda486c017214d241e00b93a6902f005c40b4901802e4862477c01725a1109e00b842691d7005c96b48e7802e4aca471c01724b900ce00b80328117005c04548df9bca44dc21e912691b30a6412748d79c060a6485b48d5a52e4eba462c55d0cea0bcc40f48c1af8e5f5a45dc017081e4c4202cc03700b1198e0748662916b1ab4be2424f8072093a14bc5d1052d22c63399466915b1824b2b4583809a160a229c54908a522a635d9434914b19ccbef43a58bde0e92450c4252b1522760a994f680ef10c403b489981ca56f2379c3890de51fc607197a280530124014453d8a7a1fc22ecc6b10bb1225635896c0911f1814aa0488988224962442c03b2bd1216e00b841304e64cca42ac701243e0bd465185d106bd212630a926090770eacbcf482586fe4e2a3dfc4ab0a2213123a1c05500a21a2428892a8891317842f384888e7f1844b26468fa78a1a6c9f34593899e47822c8d3c1276e20a22c3c629083a119a2c1c3f900f500b601a802c876f0e6c1fa83b68a8f)))) (q (q (ReplayFast.packedGroup 6 0x12f46058dc9210a41ac21e863a98170c340ae812b0e62339438e825f19de0b7468380b10172000c0478437181657441fe80f51c95341e6cd8dbd1a0b0ff448e4cff82ba0c3409587310e3a132467f8dc905ba02c405c808f086e34047284cff899205140ae830d02561cc43a8871d04be1bdc34285190f7e1adcb8982c505ba33fc05880b9011e000421b8e431a0303d46494cff9b3636cc48e8cfd8b6a0872672d32f0d51303e6708381026e0514abd80fb0996132420786650cda197c25784ab093a126c19c931d08c633a493886f7203a047c83595d920e518ee16e80b8858b045c0a741c385c204dc67e838103863cd437b8f1b0dce3cc20e1cce519fa067c0d5801104be04dc1628d971d7a02440e1865f0d49070e01a80ff026e13246078c93093610dc23180b329721c6c715847903863cac75b81571f910b1667280ff19fa067c0d58381002218eca1c81370dee1a1435485170f7e1adcae8849b263a1094b7d96f90a9a4eac0e4854100aa33fc25782c5023d33fe91f8137028a19bc1788305122602ac13c82dd05b60a3c4e689d50ce214d4ba24cfd99ca04dc7898cfba40a19b409b8c0f0992198407f957b093a126c0db81bf24665be4b884cf785ba4852677c6f70d0a04b2674c0fb093a126c98e80bd0c6a33040fe88eb00e6089a672c137071e3b5c7678ce107021bdc7698ec899c70c1409b84c9028a1144054891299c348143368c9499bb19840964c95826e06e40b4d57b099100460b48381002246048af8cdf0ded00460b4838100220e3c82f908b24aa1bda606d5ff029d0f8607d849c82d3455c0089528825b1aa428c8511029d029e02a8137037206cc3368137013613241cf8940802304dc18680111e1a455c0d5819f1bf23f848bc80eb0212024409487310e3a5864af9843722ca45cc07f8c92802305a412e8011026e0c3405383810356067c0a283e1025a044c398871d05ba0b8448e83f3058a510c606859710a253b47e68c951fee1a4cb894c0d83560e0471186f70dce387a162c0530cda197c25784ab06724a0c0fd924f2a3e23ac2d1807707d104b67a18f410dce1bda053c1690022014c09b9205025a0cf4330866d06064a0c131924f2a3e168c3ac80a7058a3c5c08987310e3a0b741708e01294e3a22053c2d5026e029c1f0cf2102261cc438e82dd07c11d6609b8c0f19b9029e09b80a709920e7c01943e19c0e21447f54169802204dc18683e10eb2057409587310e3a05a40d5819f05ba07140e48da71e9a303471b4169826e05a47d04cddaa2e510a3acc1c51d690f8618683e102ba04ac395872305b60b847d4918d0386067c74795bd1fd50f8609b8f2082d305a4029812d067a053c131924f2a3e07d4a9f83e10115004609b8cdd00223c3486f81130e561c8c3ac915e99bf1b9c8be4759837e07247f095e51cfd004666e82d504a20c340ab801102261ccc3c182dd05c21d641a9c34106a51d6687181ab033e37647e880911429004666e9439026e3bb416e82e11e423c5c7a181ab033e365475d809101621c6c39d875900221b9c7a040118682055c1c682a1027e004411b4cdd826e337475a81c51e4133761868cdd061a0574095872b0e46337c7ba8ce11f51337e0e28cde99c306fc0e48f4d2bca38da66fd0e9038606ec74795e51fd5337616e82e122ae06ac0cf8df91fc2569c084871b0e5e04a2487c5190b3a0f2c11084c90962336c03689c311261c244874cdb884e2482004c15b29c2156c39880090f4e0eca66cc81d290e044a66ac03b27d933366bc8ccb8d6e1ad437b4167821e059a128cccb199a097c12890de999b332c86a82552201332e129826104ba436a664c25504c2403a663d01b04a64102660c4df018132f6a29803280170a9c0054cbb82aa054c7614cb98bde02aa50aca1501611c460ae8710996b02041ac484fa39a386421e91ea8dd71bd4342884f0dea1a1498985e1039a1baa658c25904ba428a46bc8d7222932b630182810c420b6c1e94ca78d660a0431096672dd51c2613e93350e12223a651c3bf00651956306827b0d5a107431686550fc21f6c41a93310c96518a32ac6550c924a2a650c61f083a14d423393012e811db6312876c992f0f0c2c24c9388121272648c6610d4a170c2e2808a991f12849ed979a991b1fdc33e88c5107d322e06e863907164f72644c6030fa61edc21f97750c79321e29982c687a71ac420c864110224af4bb2920e8437013c00b4061913a1cc438e8751043a086c03083d2990b07f41124c838cda130a0b2c15f02c6059476240a78142029c1674c8182ba0c44bf64c7f98fe0fe41fe9119222e446c1cf95ed223d31fe0aa804901d200d482a870b1de6130488e952f222d31f601b959e98f715ecb0095dc98ef03ec204961a98eb133c639c10729a5126624c84c498df18ccb414c69a6360e4c0aa816309b1319e31c97a498c7080c123402fa75200bc1f64c5f82ba05847554c5985ea0bdc5634c55ae72022424e46cd8d9a179cb0a4c4d86820cda59ec67d0cf219ec59e4a5181e6022a527cd9101d63bda526cf6f1cb640347e790c32b724332521c3ab2a6e049c9ba4a3b8c6221ea518c05304d2022a511d2172f65284e0ea848a940307fc11544e985ea13a227fc68909fd27b606e8c5093af3a7c3f88e1892ff00ec01c80351b9d0d1633e834490f7) (ReplayFast.packedGroup 6 0xcb41bd8381061a127421284c5028a4cbc26581b10cca114441d89d91a4e33bc09587311a6e42047b3900d1b9203acae44d379b8e03ac69b4d27893a1094332883b095612bc98e8437061a34e423c8d269a730c340ad812b0e6203b401b849d1a72344c92d9485023e49940f54d39a3f20c340ad812b0e561cdc23a881d9f8e20748fa84cf23bd2766255932f093a109421b8463061a3b5c0768d3d009e028423c847f13b223ac69c8c0f0402075446c483b8dee18d41aa83570bf602a404596fb107534f66cb94b91c55342e0b58137098a06c425582c498db55ec2654c6199de04ac39887511a6e097c630891d07fe370c033900898c3366c7a7829904392766257804f0142075c23c88eb0b464b94a248206856f03b46ca8ee51c520adc4d2c29918c2581a2ccc001014e0c8419682d5026e124c81a8437134a103c0bc821b0936038407d81b10d3e34f42cc89d91ece4d746e48d0b1ca1276663689d88287041c0a149d9861a056c09587310e3a1a7c07089d91a7f00dc12f84f303864a048618e0f0b6a019a4ecc9d923f1166634f8c6d0b323b5a69ec1791a3931b63df8d288b3303840a2859918d7097c34f86991d6e3cac636805d02aa221479245999d6a31ac7948ee502aa095c44285991e4534763df82c4934b124c98e84370002029c1968137061a510c26584b109561024abd844b08a2501c24d807f01c2053c68e89a493b3076416e80b91c0d269609b8001288612c4255807f029e038419689a51d7e3aac7688d8d1daa096c14c804907fe056490a49a5826e00041c09443096212ac2659407036201fc0a780e100de4cbc1968d39181e34f437b96f31a7e0b7416d89a50b5e5b8c4ec4d3fa886199409b8145061a1b9c372818711b217ec10088ea9a7b3cec2a88f3e91b3338478f85511b263b8446c8eea9a733cf42a88f389a6f402c7b28dc704ae0a64b0f891c9a2333bc01b825f038641bc6888f5c9a5f0fe448e4d2781da056c693812b05ba1cc4711871d28e134a6a0383e9074e132268ec0371a3a097c6938cef02561cc40e1906f1eba57248024d2784be00dc0ad812b05ba1cc4147871d038616d4a38891d1b413476693900b1eca41c483f82571a39349e0ad812b05ba0b7c398871d28e2348670d8e0d1b4e34761fb891c9a3305ac1624d17a4ce24747b34d15a502070c1fe91ca9a27097c27981c325020ffc8ed4d1187fe2472685c08f142900a61ff8029250133fe4a0803303f60cea677c15f02a63d82670c15502c63aca607c3ff07f23c9a15bce29011e3652053c001026e029c15b8b87036e06fc0e091c8981b0b7416d884a970f03fc0ba8137170e103c24e957b263a1324336833b295209b40119516970f04dca2184cb0cda102419d826d131f57d4a5142b781fe04dc4c784092af6324c24d81b7056e06fc0e08635264d263e34f84ca814f000409b81b901f6029c2078179192a1274336931d067652a413680230115029e09b81b90366026ca5184ca80c31adc606401185320a3a000c001026e0c340a2806122de45d468b8f070f5a004405383810356067c37b8df51fbe1a140758109012204a4398871d016257cc14c9163181e42a2053c06100024552008c137002200040308f07006e45d412f830d20764eb40ad812b0e62070c8b480a707021bdc2cbd15b0dce45c2053c0a72409070e026898e80c3000409b830d00c203fc0e18f0f22f633ec0d5819f1bf63f8c0758109012204a4398871d016657cc21b8c9322cd070e03080ff00021eb420795d1093610dcb52846303861bdc2a686852b9e07242cb94b91cf9165e0d58df6838733ec030c0010022097c09b830d19c201848218f0f22f603b40ad812b0e621c742a89177081e0b740e18dfb28e202c421b808f093a03d474041c3aaf603ec0d29167093a3f8c1fe8437001101866708381026e0004008825f061a1eb437b840f0d0a14643df8c170362070c16e8cef0b2e36dc5c38327058a3ff40308f548b2f0b6c16e825f061a056c095872b0e621c8c38a871d0ea233fc002947118fa1fc421b85b30b6a165c249849d043a0a3c11c808101ea394c11096f929d2397a67fcdef0dce37da677cf030dce3c2a030c91d0b6a01825c3c1450dee1adc342811d19dd064609b81450d6e1a1408e84ad104e06445c38493093601bc4894cef80ba33bc672d0371a0a3d5260bc6b7026e0514abd84c90cda33a419c463b82be0ffc0958c7d0e62000c60b41c381da03ac6db40018c76070c0ae830d02561cc43a8871d0e561c8c09b8ce50f5a0b7416d82e119fe342c1c0819f00023fd4ad38e18800305141868ccb0dee1a1468880b910a202c47f78001087a3f2c6078fec9a2338143738e149a1706dc0df918499ff06ac0ce91851fce0724ade8e8499cb18ec0e1815d061a04ac398871d0e561c8c07f8cfb035633943d6840f093a126c21b846305ba0b6c17080b9019a38240e48d8a99cb18ec67d819f03560e0407f81c302ba0c3409587310e3a1cac39187ad0dee103cae88685093610dc91f84630a9a5b8cb7c81c905ba0b6c17080cd13ba275405c85351b0d302eaff812c8c770e3c31d8c0a981f12f4b894c0ba0fa41241c086f720ae1b9c83c47ad826e339231dc1c302ba0c34095872b0f5a0e3c008813719c20e0460781b105c20c340ae812b0e62339438e8cff0962)) (q (ReplayFast.packedGroup 6 0x5d40089443099619b419d826d0b72262c0ed803702a6044c3988c0f23a20b840e14c0f84be0ffc48e80e718ea3a540e591d483b706ac0ed49a5ad4a4e2cb19498b800200a40ba80f7026e132c0d594430cda0cec13685b904be029c0088eb11e963ed47d8803702be0ffc934804d0e5a5f3243ec61713451ec6a2a8c410cdd1b8e34f94428c7705d427c45b980aa1004045421d8d3e087218ac0a70022000409b830d1fe63ccc08481290e621c7418a8e1701d6569c8cf8299065a432218ac011005206ac8cf421d82ea13e4a2140a7805200440cf91a100021a7c10e80a7005206ec0cf801105c20c522cccfb50c76368a18ac25f1f3624741ff9198843b00a40cf801103b704dc78940a7802200a40cf919e8053004405380291fea41f40768001026e0c348f8825f1e6a30ec39587310e461d4418a832d2196076c7dd891d0b6a0b7410e41db85b622648e081db1d3d0c5600880a7234100a600880a720fa03b400082d5026e0c342cc831504be3cd470c815b02561cc43a885b9065a432c7e2821d000a00a22dcc13703710c5683e830d23420cb418a45998022029c241c1a523410c560768e231e86056c16e82df000a31f4b0f90d2849f1adc0a786e329f1034e136833a814f029c34f8000814f093c00080a7026e06e419694430956132c00882d5061a0d541ab80d3062a49dc8368f5f1d9e31d483a431581da02dc43e815b0b3204ac3988fb123a2572486040d380aa1004a03808b01a6040a127c0a7026e510c25581b11a320002053c24f04be029c0088001026e510c26584af096212ac1ab814f11b20c547af927720ea247463a80e720da39342419078862b06cc196835711b20d5412f830d02b6166409587310f621d4418a805508024b240458589017e02ec05280330ad607dc2dc821907fe431246ccecf10fb3cbc2a88f2c849f004405b907a814f04dc0d2809b288612bc25880a7049e097ca2184ab026e4cbc26595e1002200041868d191e260c541fc85991ebe2076170891c8b3300dc12f80ed02b650da18ac98b23a1093e008919e816f47a42a891e2814f014c67f401180020b5418680a7065a00440ba80ff0356067c127840f0d3e238c24e8437016e1a6418a40b79932334c9a48c2b19d6024405b4315802203fc127840f093612742128001014e05d44718137028a06ac19082d500ba117c1aa85e9129a5d44606424f814e00440cf81ab01fe00040ba832d070204dc1869443265e132c25784b1095610240a788e32bc2324c24d8437049e0adc37b859910021cc438e82e104be0c5405c96191f9d166612f8c0f1d6e3cec7738d9700920564c0742b7adf215340e48540849f03fc0ba840911c60c3412785990e561cdc40e82b701ce03ac6c4481d81fe126c0e4847d2b9e1bdc40e4801825622740af8fbe862b36a46978e0e856f166439887510e561c8c18a8437056e0f3412b856b043a571414c8dd88b3304ac44e815f1f790c5639587310e461c7415b80b904ae348205cc29901710ade72c8fcd2bca423a127ceb51e7236547728eed1e520564075829907ee093a014c5b518f9004615b81370002029c014869f00223b5c19682d5061a2004845825f1ca240346e4935d01ce023c058871b0e5e1d3cad68128856f04dc00080a7005205e4207869f00223b5c19680fb2af60adc47184c91ff2197c25784ab023e0d5410d8e5101ce345a008c001014e16640148179081e1a7c196830d01da21f418a803702b604ac398801101ea086c23e847911b209340e191dc80230c54186815b02561cc401b887d01da0004053859900521a7c2318321065a04dc0a289a504be34fc279928107fa16d462884910d3231842c28e0b002242fa630c05d014a17942c04c51881e127498e89d985ba0a3a4d2c15b02561cac39189d891b30c340ad812b0e621c7424e84371c46434c14c9470862b21f400080a70b3200a40bc869f08c60cb409b831501da3b9c7158d97011e269243ec87d01da00040538599005205e4207869f08c60c841968137061a03ecabd8145093a238c2648edd086e197c25784ab023e0d54045821b008a23640ad812b0e561cc439189d904be34524ecc0ed1a3923660768c6b01da3ad47728f231e52055412b888490fb0004014869f026e0adc0d881d103a64722400c179062b0d5410d42b780a205e420780fb06aa022a014c5990002029c1968137061a31b44ec80e101ea12446858029056e34dc677812b0e6234442658c610ad6029215bc3151d563afc7688d8d1daa3894024825b05320ffc0ac887c80530adc186815b02561cc43a8872b0e4600dc685859913b2124407a80e1026e029c2318001065a0e04a2184cb095e560c2b58801005211d4689854d0ded00a612f875100520b7416d821d019a3952400c56b08c60c3416e82db019a396416f821c856f04dc00080a7065a16642318d0b18da276407a82b704be338424880e101060c841c0830d28864cbc2658665095e12acac1856b1002365c79d8ee709e600d41ff8299292520062c085e70bc215ac23182b704be0c3437b88d92a024ea42c482dd1e6e0ffc2dc88010e9a08742a88ee291b3160423182b705aa11d43738c0f28163144a2488d89a3b0b6c0668ea89a17276403f813718da04dc68e81b093b3276409b8409099527660008599026e029c6368d0b0642) (q (ReplayFast.packedGroup 6 0x19b42068c21067215ec97a8023129a04dca21866d0672132c2bd92f503fa103461085c724e212bcaee8665265e1a9c05383810f7e051437b862f0b565a34a03926f290a06c422896ed0a9a284a053c137067a48143368303099215ec97a40678aa2450a008c6450b92190a000c0a700ce0004350950b06ae09d40089703026e0c34a2184cb0f7e12c420687a3029e033c9d58c0d0932575407f940101a214d470e8ea51e7e0b1ca3e880081a30b7416d89d4819f019c00086a128860d5c09b87bf014e132c3d1840d095e19b4a85869704ea004416a80cf2a7257742de833b06f657ac96481f51926492440e976b1855033e09b84cb081a510c258866d0796171c31989610932575407f9013059a49c41209251084e02ac47540a780ce0004350813709960eaca8580112e0616b406780a72756180406840a780ce00040538697002257aa067c06700021a8409b84cb0b3219a4336866506ae09d42fb80cf181a14ea053c0112e06019c00086a1026e1664265840d075619b4a85835704ea16b405393ab181a180404580cf01a332dc4ec951901a1033e0dc833b017e31ea053c0112e06019c00086a1026e1664265840d06ae12ac334866d0cca542c34b827505aa17dc19681db0362029c96485c72a32033c40e8639030a5e9418a853a819f05ec2d682d51926124c07a86392e6e07648fb80cf05ba1172067c6012fd21874bb08b3d2a0d029e20684af0cda2584b4b80a7011623ac82e80cf0205076e332866d0cd21a8409b84cb0bee0cb415084b106ae12ac0a7950b2e060c340d28c6d0e6a54e40ed80cb0ad616f4964881d08c618e452689a3013e095c03780e111d607dc10c874b0ea21c8c39880cd100238aa40ec54f23dd1cd620683cb08ae029c9f245f7881a04dc0dc833b0af64f94a54863312d117b607d898e8b33019c00086a1288515e6206839f014a16f41f5445d9452281c5248c2514b508769d580d1843a14e463a40a78cda5a5c22e406780225c0c00081370b32104c053866d095a12f49028c210a32019c0d580d1181a022c07f884f08b6303a068c2d503ea2534518804f05920b740e6888b278621e2033c5990a32029c3368001026e308419c84bd096219a4332841328720044b8185ad01a24eac606808b00ce15e41108cdb11d6318405d81b1015218d440e45e58c0215de29a882e81a3029c336813706721664255865f2872004400082d501a206c42bb806f017603bc2f24577abd6146419c82091842104c16a8a31011657d4028804f004601b406081e525ea31ac166827905ba243cba6885681a300442cc80a70cda481428c8001026e308419c84bd08260b540d281870aee01bc06885e591d607f411081fb059a18cca7a45778116008c97a85790aee14c6298849c88bb19a432f86650c662584475809f015206c2053c59900225c0c00085ad026e262c05384c9075617b49d58c0d0c0232dc4ec85c52a36584462040b5867202d463d85e50bee11722f6c59900021a540089393026e262c05384c90756067c0bb81ab03da104c28394392e0616b416a81f52bd632642f683050e6a0b7465c8a5b147e19ec86b4cb98c0232dc1478c9100da219442b8c45112532de9c18671293917b62098a310672308405a857b24ae17b42304c99851a07d406b8a3119720b32053c599287200440008137014e303465b80b5103a32645cb84930aed32661828137122605a412349d185ba0b6c4e84c7597ba5d72630c49318835004607cbdd0f630b6c4e74247830e06c20c2c0d5020502d634a8413184202d45cc85c6814f262c0008599082650e4008970305aa04dc0a284c9014e06c40c58187030a4e4c34a95eb196e524439a81db048e0294af78c0f010209a464987b118575c24a4f9628981f32dc2e386330b5617ec93280da848f0c0c16a85bd0b8a0f0c1238941009e0b240ec917e8e6b546c6158912814f04dc2648145131600042cc841300225c0c0d2851927261a54af58cb7014e0c140a78c0f1882076c06581e518d6268c6308081073e0f0c1d0873508c131ae2f786392c2a153a630c9a3013e314603789409883546c0b48c2b80e625842e34c0fae7e078c527c1690195262e9028599000204dc19e826f0606104c4c585c70af613224c5c26f0b7a089a4b0c6332d7920761c680da8f63153c8bf4599802204dca7584c48aef45d41c7907c8023000434e80010d36004218ac5f9273d076e2bb8616802300441c080010b5a04dc18a832703b6019c2bd84ca83b7004418a832703b61adc00081370d2216643d8463b999e4f02051c04f014607f447545998c6e12ac13784cb081a15ec93884612df6501a18ac137067219b4a21421da756180436388350f6e0b7416d89cf2bee27520edc01107021bda0b4c3050cda02f448940a798420ce42d6857b081a089c2e389690c66019e9d5920d13b100a609b816880230004902866d0d36510a000c2d5026e0c340008011014e019c7fa80291e6a386408480eb02521cc438e91a12b4e0cb47e2402980ce004401481ab2341019e0ed8315005200040538011026e0c340db832d0dc618ec34f825f043a166440e83ff0b6a384403390c48b33012412f82d5149e3ae46c88f2d1dbe00d41ff81590532258210ec25f1d62368c7b580eb053216620edc0010d3e04dc0148001043a03dc0d5831504be) (ReplayFast.packedGroup 6 0xacc0418001227a00a4079408d826e02dc00482470196026407981a500e6023410f83550671023647584c90242328a030c13700e61a7c6658693067219bc10f88ea80530e040428137028a1bdc3df80608013000405b80f3034a00a4046913d06aa0022046c0b701e60e040448083014e023437b869f182d02360008029016e03cc1c088cd0ded00a605b8089010602140408073026e0acc330803f016e09940408073026e0acc0b480c1013a0b9c053826b011219b426496370b021784169808d054203cc1c0830d00521bdc373810320f2056c095872b0e4607c40638e9c820704dc79840f3810201cc09b80d302d2243205bc083026e000405b81b1020603cc0e7966f2279073eb3b81d7229903ce027813703720e04000869f0dee146428b821b011603cc81381370002029c0d88517039e146410d804f011603cc0fec1fd0dce44e215fd13b038644b20fed1211ef60c5487d4103826e02dc000810303fa44f4173907d1e6a0a84186815b02561cac39189d683fb040c05b9677000207f48188001061a056c095872b0e621c8c38e8e771bda039404782c7086e0324231849283fb04dc0008f008323074c8a64103826e02dc0dc837b070206c404180a700020c3434f86f70f7e146428b82c5032207f408182bf011601b4359835708c23bf21abc6e706ae409a0fec191026e02dc077c1b103720e0404187bf0a321bdc16282e701de0a843738f1b20ae0c340ad812b0e561c8c74687f11c09064609b80a7016e06c40dc838101061a7c3df85190dee0b1428b837b00020c34b3b8191273a07f41df86e7081a0384230d02d02b604ac39587370e6200dc7c395af229643fc22e834f03851176398871d0e561c8c6f48d031ce6023c50a82c70fe2581c13d85de881b57440a3854109350efe81183579ef6448487b831584c231fc6ef41fd8dee3bcc3738efc830b05840aa8eae81df0e2c0f540b78106029c00087f3062a02dc0778179043644f2077c0a7016e032c98e82470002020c18a87f3026e0ce411381fd227a03bc0a2957b081e528424d84c90cca574a05bc001014e020c18a87f3026e0c3405b8179030a0cb489e80fb028e40c4780914f1cee428c899815b01ca08ea0c2c083016e05e400080a7062a1fcc89e8c9501f6103c3368185011502de00080a701060c543f980b7034a44f4004c083014e000409b957b01f6103c264849d0cda10dc98e833924e240c4780914f22563f6c73b825107fa0394004431586ae0e0437b85190a2e0c540d28137028a1efcb7e851900c10d5e34f80b6862b013c077808a816f04dc0d9809b016d0afea4b8e6c848f013c52740b7826e0cf4902866d06061324113931d078631444864083814e000409b830d28864cbc33684b109561aa4351835506ae053c0418381065a1bdc12381b1016e013c05081d711d60754b7193270ede09242f88206816f04dc1868001014e510c258932f0d521a8c1aa83570956053c041837b065a0e0412381b10cca132c0a280b7057e0cac15f830d062a0efc070815b02561cac3918731081a45046f3909b1cde08ecb03912f08c6501a206c5511f0a4274ae49146877f1024649849b0896114441d42bfa05239146da8ec31ea640bc92f83ff01c6247205bc30d026e0004053944309624cbc354835506ae12ac0a78083065a091c173967705de0a8407088d9016e33bc095873120ea492c7af95c9200d02de0ad80b702561cac3988723057e3a643f88e10857f15447db95c9218d091e26582472c920afc18a80371f02012465d889d0e620cac93b8e45205e497ca4b9280865744d42a89136862b1c8476142bf809e03bc06583c50115076e0ed90a2856709ac138833881a704dc06992048107510c3368137099606e40d9833b030a026c0414247881217b211dc12b0b061cc205dc0e901ca35fa041c0bb01060f144864185826e008c03794a901ab4c7448640bb895e022c47580bf04420f32053c0a700020d2c2d680bb0721033e2a89148814f000405381ed0b5a0e5405dc799016b1f4c00840a7819e146434d81370f7e000418680a7049a09a46108273060a440c8188f0121ba053c0b0812b1f161ccc1a0832a814f061406785190d36104c09b87bf00020c342e38589016a132433684b106724bd493881f7014e0b9c88190311e0243740b0812b04a61cac38a823b0682053c7c540a7819e14642098185026e02d4264866d06724bd4011808b03fa49c425685c70d2a1a6c053838128721efc2d686330b5659ec69480d5059a593cb3b81b108b6213c0bd95eb03b247dc05d8bc916521174ba78b6a81771324256866d241a5fa431f828e816b033c20981850b8e162428c869b014e04dc3df814500020c3425e80b5060a0c0c193814f0176090c17390dd220640c478090a31f16094ca658161025608663968756817704dc0008145019e146425e80b5060a029c18186670826061434d8381061a171c31980bb077e0e7c1d0861708c217ec15982bf224502d634d949106723434b2796770169076eae290dc830b171406785190d36104c09b8001061a0614264866d095e12c419c82210177076c01980bb0115076e028805300de0bbc8818f0121ba25947c54185819e146434d813700020f0c1e5857b067217140c2806f05de324c89e41859282324405dc0bb048d033e09b94430996)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41c0dd417582ea3d947558f4f1eb63d447ae856f0622162c580417582ae05d40ce8ebf200e4014083843b037710dc935419d833a3b547608ecd0ade0d042c58b4e833b055c18881130e621ccc3d3878306a6406c80b856f076d05d676590692006405483183110682162c5604169abc255ec8368f5f1d9e40ec83d900720320fe4089891d06220d041d7873282bf01340258f7082830964130900a825752ac135971d044902de02480b68253014c132808a822f0c447ff4103828a1adc0d282e701960e0c31b82b528f65a349b640f780ba0dac1c140f384d6089417383832bb60a2431b836905a503c61b483828133093402f809881df0b9c3f983830c6e0994145838705a503669f8871a81a7581ca4a8dae816f011c71640a7806e5672051c6610d4d02860b284b6813b05740ad81531ea902666648cc680533bdc89d912721f600a47c0405780ae3bda046c04f14a101a6070808d009e022a032c24d04a2017e029808a807f44ec1fe912680530984682401783f208da004c6610d49000609b8017014e002401480f1007e017ca2184cb081219b433281450002324c24d845108fa574c05183392b2a453202fc13709961024649849b00be019200bc03f001200a4078804f014e00040bb840f002e127424d81cb03925a9406c8099229a018637b86852df100fe01f8009005200040e5913880af43ec7c0896521b100fe004802901e2029c09b82e705de02dc1c080d7013100a60148009026e00fc07e805700c2251c204840f09950186000813700c201a409b84cb081203fc0538001061a127424d843700ca39dc78082c728fa0282034c1370996102407f80a70002127424d8ded00cb5a9409b932f09961eb437b81750b720ada030c0ff061a05dc207849d0936022c21b846300a60184a5c8e271cee38bc72e869f013901866c78ded1b3a375434f89651bb5015e004803f01fa00a409b8057036e00040df911a80af002401f80fd0052000409b80612886132c25884ab03e607d42dc8de5029e04dc0008ef7014e000418687ad065a39b407180470142015c398806500d244ec03d90988143044c095815f1f050186000817703ea379405080610a2e014404540a1800244f2030c147014e000409b830d0d3e145c045805304a2018477b403f801200a401f80a101020224000849d206a10dc23180d3297239cc0e68e6881a737a40e68dde814302040398089026e0b9c15980b70cda0c140cf9035093a01dc489403f805200240538137000200fc0db80d30cda06ec05084c8816f09ac138833c814306dc1268073061a07040c38941073e0d5419e826b04c6379477e806180c2015c72e8e2f013b259473240578e6200d4071805680c3044c095815d1eed00fe01f80a700bf0d543d640579f02054c15f403f8002015c89e8085010201cc0448137007d015e004819f070200a40538001026e1bdc34f87bf0d26015c77b86b7011205141868fd7021204a439587310e461c746f2805f11be12f402e9713060609dc73680e32b7a581c1508463049634a4b79405f858e39b202bc009049a01cc0448029014e04dc18682e704d6099415982a12dc65bec31b838b038e568c694828d12820e6402b8eb91d62042c7838c4d1dd1015e02b805f021204a439587232b7a3a3202fc06100be3d347a38f451e92057411d405f913a1cac39187f11c76259471e4057806e017c02b812b0e5602740848e8d012a038c37c8dd103f2375a04ec09d00c301846cc409d81c638fa030cdad12ca36c2014c0090356029c0148b8719f500a600480f7035604dc01480612d4a2694060833b003e19b43ac4061801200a407e80a7000244f407b81ab026e1bdc34280612886132c354866d02ea02741e483c529ca52a204ec08b2bea008c060931d2951018607b81770d3e145caea833d2bea008c060931d044d00a600480f7033a06ac0008137061a022403980d30cda05a426496370ad6088c19e826704e21b8c7fa8f01021204a4398875103b500260538137016e00240dc81b1070200a40508099013a0182063c4791a51027609b81b103ae06e412680810112029c000830d093a40d421b847f08f202748998ded20623c04604914e813b0e0437b81d5264d020e81380e91bc9018605380b7026e00240dc8381005206c405080990106000489e8381013201cc09b81450dee1a7c66580610cda0c141818327122625042648277192e0e841cf86172de6092c31b82c0813301cc09b814505ce09ac15986670cda0c1448989410992325c1d08617057900a60048083013202dc04e8137037206c400080290321027600481370362026408b80b7014e09c466e82b28133002405b808300020264063809d0102022424e9035086e39dc6f684632971027605b8009013204dc0d882e70566199c04080730112127481a86390139031e09b81b9070206c404080730112029c0a280012ba21bdc34f90350f7e1a4c35b8635013a0acc19c866f04c6087cb4c88eb02821b9c1df40bb817639140718db4813b19b46714099826e02dc0418001013202140408073011244f401fc2b30cc200fa04cc137001206e41c08083014e000437b869f013207f48134099826e0024077408d811a37040718e4c811b03a40728d84801302dc042813700120264046809d294613e4264409d811a04dc05b8009048e) (ReplayFast.packedGroup 6 0x3b0c8128f531a0a40ba04dc3670705020e070849d0105026607b80f280cb017437a86930d6e00041d584c10135017600b86930d3e145c34d86b70002017425f84c1025e06b4032809901aa45541f0931d22a6343c16e866f051e455c500856f214903560008f7721f24404676804902aa19bc87d83e1086e4c74500909104b6035204cc69b0a2e1a7c349801700ba12fc260812f035a01941c7809881f3280411585690cdd026634d85170d3e1a4c00b805d097e130409781ad00ca000404c86b719e2442c33783e1263a280207bc24d2ada094204cc069212603cc0b0910703e2026421b83e1221503ce12c8261214102660a080491ef1019693c90330d6e0004810904901f6127421b931d017a01949b78a0111ce19ba032d04f208e0b847ff83fd007615bc7ab83bb0092055c9f5405d802e1bd428c86930d3e145c34d86b700ba0264032818501e63c1c7778f0d1d5e317478280fb01da097c02484c9093a10dc0a08ce91db503ce1c786b71dee3bfc7568ef518b603ec13080490992127421b8ce91db203560f8814080cb027403280d501da03cc07d849b0c6a127405e84370d6e13240a28ce9198203dc8a980f904be095c85640f981da221407c916b24b645f207cc0ed07fa24747c640f3a2c63e448b983fd04be247206ac6b71eee43e487d910119da044c1fe80fb0e62132424e87a7086e0eec674848480cb00041c7809d0d6e13240a280d501f6127424d843719d2045c07981b300ca01a407c9093220e011c0a0411781ca03cc0d980f9a20a075473340f3aaae0e0a04cc05d002e1a7c34d92790132407c762904105c2339204cc05d002e1bd434f85170d361adc264814501323b0c76780fb093a126c05e8635198203dc763409981e649e435b84c9028a0b8404c8ce9039d026625686b70002026407d849d093602f431a8cc101ee045c16e89f313d614d482540f78cda00040d2838328f6303449440f38d6e409c7a9902f249a3274812849d02260ff421b84c90e6233a43d38ffb0ade0eea02ec0170dea1a4c34f86b7075655ec093805d0b2e55ec00080f301de0e0c1b3838f223503ce824838306ce415a077c38f221503561c788cc8133409c93c8f5f1d9e41ec80383112c3a1cc417082dd0ea233f42374069aa52444a00bc6f50a321a4c34f85170d36000400b80f301aa026407784c100d2081c8aa4069834603dc080812900d103de7c8917322c642a46fa916f1fbe01240aa83fd04b603a421e802c81df026434d85170d26146437a80f30d3e1adc07780f7036213240a2811d0cda12bc0ba81b881ef3e44783917322c642a42cf8df481df1adc1d5809b824e06e407b81b08133145c34985190dea03cc34f812b013212fc09781ad033a455204cc09901f204a426481b30cda026c3f9807301dd04ae260957b01324552079c6b72c9e09ac046812b097e06e407981b081ab005c37a85190d26145c288869b01aa13040dd81f3040f040424d96fb05cd01a6080806883e725fc2c2816103e63dac8638dd12176432402480e907fa09840fed52f0e1507ce0f98265011a07f40d196fc83e707cc0fed19f04b205847cd8049233637fc8c880e903f907ce22d8001034607ca0fec43d028107ce17383830c2e4b9ca3d83870cd64ba42408fa5237e05848738e0523660d040fc80e92b9506ee34d80d50982161409784bf002e1bd43498517000206b40ce90b101f21adc17386371f3634ac8cf887d086e012412c816103e246440a0c0390ade0ff4abf40d58dea03540a04175820214c409485e9040e59dc1c1807302d3063c01941418362040e0dc800103120e0a06ac6f50a32145c00080f9025202640d9809b0fe601cc06a84c90cda03be475820705120b9a06ac69b01f2000437a809901aa145c34981b3028a1adc08e84bd2c6e113c22b82e70c6e05a204cc10301dd005e37a85190d261a7c28b869b0d6e000404c8175097e130409581bb0282005a0ddd03b020204a48198069834607ca00bc00102ea026428c8517002e3d7c080812903fa3d5a00bc4c100021adc34d8693097e04ac4bf85850dea146428b804902ae01a4b4c81fd036a005c8038db32016400c080849b07fa118c31a82e70542076c0dd8e4283b7141439194c0802f076c21d843705ce0a84823904f0ade0ff41dd87a90eba005c80841fd80021adc34d8693097e130409585850dea145c0d1821f03fa401a034c05304ca023445d80691c9a41dc83292631b82089e387808f0e3657ca10fd69903b607f608081f283b7076c83d41f3893614c431a85e905ce0e0c973838708fa0b4a0edd07720ca498c6e0845b203215bc21e83bb15be2eec5df87a90626186c3a995652c5d05d600080990dea146428b81b9036205d4135808d01e505d628b81db0d3605040ba41db8d3e36dc81d8f551d8a10ec080849b022610dc31a87310e3a0b1c72381bb83aa075c9934175828a1bd428c86930a2e144434d81bb09921614257817500a6099409488bb01c23b3c0e7d263123a3d7a0bad699023e05d20ddc6b701ed026628c86930a2e1a6c35b80f92c9e04a4b4c8099097e04bc0d69049033b03e421d849b089a02f422a863505ce1fcc03988e702d31adc33792e92f6e17ea04cc5170a3203e4094869b0d3e0264349851102d213242c2866d275205d481d8f551d8a40dc81c843b013a)) (q (ReplayFast.packedGroup 6 0x442c075805a81a71a6c00181c7038a1adc34993270bd6302a001c69f0005027601988eb0751000e001809d09ce059c001809d0dc2034c273816d029e12c426440d38d6e0eac09394f90d3604b2066d05722360e3c8ad40c7852a0a941eb40bb9dee43ec188909881731804302975e813b000c0b686b70a221a4c04e93270bd653ea05bc45f08b202fc24d409d813a1444001816d049e08a40a740b182b6156a04ec6930a22000c0b686b70756049ca7d409ba06a59da02dc43d00b502661d581272bde503203dd699278e494a034ccb319360a3a032d15b1f4a0d04873405d8a9a566a01fc56726e900a60779154802f18d42458487085a0fb2007c76f0c6e4f72001c0010d36144428b869f0d26005c02e8065000600a403d803f001e0e3c034809907fa337c8af4099a63a10dc35b8099013a3e547c98c7900b6026c7b4815b030a12fc500866e813b01240aa8cf6813300ec6cf8df9009205540a093ed110a37341cc809d1be501a698e843722ca37c47c7809902aa0124016891d1fba3c140d19152801f4c7421b80290d6e003c81b8c9f1b6e41046728ec5097e19bc02d8a011ff9016e1fe856f01b202e2007d31d086e00a435b8069001e0ff492a805a801f003c6388d9b1ec6026c62f84bf0cde02c43ce871b017228047a740b19eca0eec1d9856f07320e6c7a78f5d013b49f408f409bac4a031c041400f807601240ab888527da58943858399001e1c6c3aa80b30776371c6df856f023e49f46d94069886e3d6c8348069013316d44ec406982ae012467b8dbc807f000434d869f002e0194001807b0a2e0174014803f00d101ee12f825704ba03dc856403f8d3e1a6c01f809907fa026cae880f5071e37e403d8e7e81370e3c8b940998132574407a838f1be239e403dc2dd05b60f5a01fc07b007e026cae8849301ea118c04e838f1c6257e47c9409d871e367a04dc38f1f2100fe01d804902aa026cae8849301ea118c04e8083007e0e3c73d409d82aa01243878727071e0b6c0668d8081370554024809b01060e3c8b7409b871e37d203dc07b01363e3c0b08fad2ba2124c07a84631c66011c01f409b8092055404c95d1092603d4231803f071e39e204cc38f22c501ee1c78df080d3145c02e8065000600a400b869f0d3649e4034807b24c6499c1fe849308ea421a03dc0010d361a7c02e80650006145c014801724f201a434986b700f602646388f551eca3d7cae88493010203d423180b71c5a023c01f8c5f097e19bc7b1843d2be61c6c3ce83bb0ad615bc1dc8f4e813349e404c815720765744249903f01ea118cafc8e468133012404190772ba2124c07a8463007e393a041c03b0e1e1c6c21e95f3001e4fb203dc069007636dc6e38d9b1a0e01240ab8dc11b1a1c3cae884930e4e03d42318d7d292a36ac0d18db880d336f47ad90370092055c83295d1092603d42318e4b007e499c23a9066807f023c01a870f03b61c6c16c80b08053038407680e701d635f46e0849b08fa3712001c06500ba005c28c86930d3e145c288869b000200a425f803f263a020c04e845b263a10dc09786f50d6e000404c80bb0006026c1fe8f8900f6068c034407b9bd606d47ec807b0705026e6f08f7d220e068c1c18fd500f70d6c048810b07ca52d40c040038d6e02ec0b0807b00765894442871b00064fb4007809b0166068c6ee40038092000c0598d9c81370e6400780b31bc60154adf809b07d101ee7be804900f6068c88340bba04a3d4c8178c9d0092055c0a0866f14023fea041c45b0d6e038403180bb093619bc10d847308fe11f423c96f3140209dc10182e9049500fe032805d002e1a7c28b869b0002020c01f809d9bb6407c87c8f77220243f401a804902aa0ff4a9780f10e1500fe28b801700ba020c014812f097e0194349869f0d36000404c803f09265744231806f01ea02740b0809b0346034c88383fd1bd6451cafc8e7481a705840698d9d1f0a3df471780352a5e011c38540d382c20124883803b0dfe1c2c3918ddd2a5e581c738409b8c6a118c37a86b7036a241c33780d501a603cc23a809b264d03566ce8f851efa57e471740d38092035401d86ff0e161c8c0698e712a5e35fa06ac0491bc23f5473594950e46141204ecdb5204a3d4c817902b016e391401a815707fa089a01fc8df204e058401f80d5013a068c883803b2c4a4fb438d800f0166377206ac0491f0102760b088df00f600ecb1293ed0e36003c0598de480f737840168fd48053019402e80170dea1a7c28b85110d360004014843708b606e40d8807b01aa3bbc7bb9101013a03c612d811681ab026406a816101e23bfc7568efb1b1e3bd4024803507fa07f2078c037013a36747c48f7d0cc60ff4b12870b018f1c6ca6f409d899212b448e80f31a52031c23a863502564c9c1b4939c80f7116c07080bb093611fc23e80f1264d00a6032805d002e1a7c28b869b0002020c0148eef21f23ddc880809d02260ff40248731123a01ec08bc0f7212100a628b801700ba020c03286f50d261a7c34d8001013206c406a81610052124cae8808101ea045c08e412b8226247407983cf08ea117208ecef11ef2247403483fd220d045e31a802907060db41b495cf059e11d4b7982491de600dc079891d1b3a3e147be8f7f02be10f4af340f381e644a41fa913081e70ff41fc912481ab) (q (ReplayFast.packedGroup 6 0x74c230c53308324f049f787dd0c3a2114223c7f71635074e5058b691592597458840ad97122dec5b28a110c3a4ac49558c1c80b3102c3c385fd246611fc9c584470902120c23080590a662f945208af7133a412a02cc447090612842308533081a468c903919b015a01648ca84cf1f3a074c0da4461978228ac5e3846115cd120e5258bf717e22bfc230c2dd133a084c2304447890612144e087dd0f72111c2408498888f14cc20c935b0a46127c0bd84c307565b6c2234499943e2eb45d5965f15b512165ef8ba9058228e2241c4810cf648dc4238707107e487c95e88410f8e210c3e98765090612849e084850916233c4f28ae304fa203416e89bb111e21846348395041e16d4016448b8d663042242c48515bd120e33d9237107e487c241848b09322bec16089ea8933157433d9237107e487c420877310861f4c9a586b305ea548c33a857510420d7c5238877093e128c25285d7050a0a1ca9284c52ec61be42da85b702460b8437f83510635122e57c8485aa460a3a241cadd2fc62882240d443026e12bc2659447121911fe632878688f3062c297444f889e466a206c40d235111ce250886c88c33ffc99e902088bb19cc16c440b8dee102c8d54433886647aa216c42d23ed1166311860d2959115eab18182889f41242a89198886b470c2a8906088671f5483e4431a0f215448f0442da11215448f9442b825e1312206d04d0aa24692205d1a70aa241420a0c127028222146624405824e10f460f42078f121dcc103878a87db21043b98843040f4d2c1098b572f320c720edc20703b50f6e29a8bb68793049c1fe83f51aad0f169879314877f013c02a8486877719e460a43b9883248421d7d29916fd010e29a8042874f0e242b942b783160ada1d0c6c7086a1b121cfc535073d010e32c8b7f2faa20fc28f870100850e7e95f92c10d890db61a68c0686d720fc5bf436988165d14303828e86cf182427443579ab226821aac2c729921fc219ec61b16610ce630e9320865f1804957875a865b1804a84875a864f03d4ae8431587360fd41ed43038e320f92175c10b2b250ba616d82ac85b3187446040a182b60282167c6b12db90b1662c86be800b03a400242c18c0630b215fc6012ef5050e0a98142856f14f44ae42b58a8a1bca159c6030afd0a96310969e807b103c01e42958c4a12d2016c0e900590a2635d893684ef152c975425d8d1a5bba12dc1d901b7036c891407b80f60faa128c549090d060e04a8182849f4e141c1424babde0294912424985b60b744e94247871a07a211dd233019508de219961484532b7c2d78ae0844f541c320421f8bfe181414741d5835a4d9a0bbc91d0e223e5a02dc05b00063d62081c6012a125f5a02ec35b0301016e02e81030342000c02e81030d0a016c260920303b21bb202dc05d02060684081805d0006068c28b805b29b6468202dc10300ba066c02d8003034605da02dc05d03b2000c02e81030d0a1a940d186b7098212fc0ea86ed0bd618d431b866f2bc60b9c249805a836f32142fd41038206000c0db840f172e536210ec0e501d2362a103c5390a662aa20dbc05d0206000c241410380061a1402e81d90dda17840db9313020506de0e0805c833f1094b1441778d424d9a02ec5170a9a067c001800100ba05dc24d91a082ef02fc0fa81b480bb146428b86850a9a081c24d805d098206b422d405da70a05140db95eb0d6e1bb499481ab00ba05da103c685270a02fc0fa81b10982480c0db86ec8017039c00541fd869a59020f9c9510a66266a0edca970a6a2a4a0eacb990b0a0c8c136940e839f17bcb0a419f8006067c0dec6852bd60b9a0ddc32f0d4906de1c48382833f000c5cb84930a8a47ac3428003172e124caf580bb22790676be5914e830b09bca0740bb81a214cc60740578176015a0bbd4fb03c505d69d5853501a1057e212933e825b10ac055412ba49e318c19c411f8bc617cc22f409d884e328c04e411d86e230cc65e411786060ce2046c273011903de0f78884805300a482440f384ca318a078c40507dd03bea8e84c881c315742af8bfa81ab09ccb3740d38c3a2f5a001c69f000502de16482cf00a617e4144828d013900be572853515b9005e16e82db1391000e00181770d6e00040fa801703821b9c37086e50a9a152c34d802f0aca4ff4bf896992de6126c4a6812904c61204a0383e90dd616141d3803f01a60dd42f480b710fa016a069c1a91a5100be00180170d3615142a686e50dce07d406985170dd6126c8c28517039607040fa8177000206a41c1830701aa0a2c01782ce81ab07d424d81ed00020b9c125806501aa08ac98e80b901c203442bb93aa81ab0b9c13b894d181a02ec463402f8252568a00bc00303ea1adc000869b0a22145c34986eb2dc6035431a95cf2aae07240df80170aca5fc4b4c894d2a3e08f41c1802f2ba203bc0db94d7017a0a4a077c4bf025e01ea017d6f32fe218d4245938908624a8c47780a511d606f200bc6b7005e005c2a095d081ab1a4c28b85110d361adc00080d50c5e5bcc17583e9074e00fa06ac0030a2e03540fa849b23390356001851703ea126c06a86932dc61bac06980010356067c0d4852b07060e2418382eb049617c4994837926da0eac10e80e180ca3e040f38ef681b30d3487b40d58d265b8c173405b9bfe467c85891912336) (ReplayFast.packedGroup 6 0x30f45484449905a486c9448a91251e0a1c14285d70ba2512c41b870525be20d43e98685127e24ec0be96fb173e4cc45d684a72ef6154c196882f0df20ffc0b1825f089117d656d85f380022eb21abd41d26690cd63448356853720e438388350eca0a6c19a83908bc714d49dd851e8b7319cca4092288adf187c4034569948e016c5254451a83e0b74922444b88a2112c14443698cc60bdc1b4456787aa323a2b2c0d12d6d158e5ee87b10e2106de301860f14b100f601e81b68a5300f42dc44b7807a12da11dc03d047513c601e94fa89db00f4b8944df807a268a21dc03d1311101601e88a8822300f408840a9807a02a21e9c03d2d4d0f2601e9432813f00f404f42bd807a0af21e2c03d09e10d5e01e93f686a700f426f4327807a209a161c03d09d90a2601e85fa84ab00f4337423f944e4b644fc41f3818611aa0ddc60d0c1628aa0cad6af2f3504761b8811c831b4a445f94149832a0a220a3c62b0bed051631583c48283141c27c406982ae01a2093c633047d041629b92a7254a191c20c865128be147a07bc6b11919023630183d280d3094c1a9406384b23202022c101081e24f201ec127075617cc33485e3007a01a4022878700c6117c6798d2d010f07cc29a85391285018e031803c80d3052401e806901fe103c2fa81450336069c24d938f028d01a60228d2a80c7069c0a24045807a06a40a2403d8cd601a407b803d302e01a407b803d0292023434d814100a6021c02887f12956041421b843b00aa0f24093803b008a0144031870b0eaa353c1db8127197e15bc69841418292051407b81270756050421d97bf028f04bc473414180d234aa043c08704c2095466b40879a3e094c673403d81ee052432e869f02f21a8413880872ae60504080980b007a051c09383ab0ac6159466883568283052434f8d66810f03dc034808701ee05240bc93de820b018c09385650ace14444428b951aae563c0a040f782920234034869f1a1d02366998069824e0eac0a28105028a15942b381490a222e5403485f3011a10ec07b818d0dea0b9c633854f1ac506360a48069028a023428881ad0876357c202818c811b01a40a2814902e6197404682c3037502360348145029205cc32e808d03771a940dd93de811b05242f1931300d205140d68173082602346b9840503465df497f81f30a6a250a08fc67f198501a60a48069024e0eac0a28105064e2074bbe4105835a047a07bc1a325fd01a641e8105024e0eac2b28567029214445ca85630ad2359c34f8caf1a36051442784050a5203dc0348333045503de09380f71a9d063637b805b178a252429a818d176d213e0d68144907b052434d8d66820b0414655483b8c72216240ec07500de1272400c3ff2c611fc63f88c9f02ae31c23f8c15502c231e227bc55122d9045ea8f811727e9059e27b81668fab03fc92d44dd89ba50fa0b4c51100b504760b4811c838709540e147ad83be036a3d4d3952245131ebc384950812131a3d1c5010987029426147838d12607a3b7d2bd26611d76c1384fa89bb051426e416585420e32050c0a102ca40f40ae81611da11d6633e933924851d5e05285008ea3099c942474b838e1402144c51109561a244e2819705111cd600b96b88e67020461a41b7aa7609bc30981b6886310c483b472188065822378c54d00c21bc238ec27b0dc71a0431386e28e2b19d41f64697892610ca1e2c3c526e1176607886968b8712842ec43c78b860f1a388cbdd144d1c0e16b8a3c8de7128435f46e3846a0bcc1a696648d7f1a0c4af4697a6320fc2348c62728b911b61ea87c10ffa11b4b9192908ccf17ac57c42d38d62189416942a7854e51aa332c6332c59198e13e828113b5197e1608a2c8bef0a04a5843df8c620f7c2df962c847f08fc2e096748b7305aca7d42d387aa157c25093312fba17dc3ed80c304f21ff42dc82d28cb3196492346458f164dc2321c633048216aa31fc2cb0fb517ae30985ea8c2f1a0c11a930d252115862b084a31041048609881208bef1074381979a895f12bca1e45ed869a20f22f5c3cb2cd9177e3b985cc8597180c165429587aa0a522dcc22f25210d1617b9769068916d69c186c30c1a0a3a2cfc6872a610b9614582e48b331a0c17b88208b2f19cca084583aaf24b722bfc3cb12410de633683788af759841a6905a86f324a41bc4577826604dc1ac4573b026308c65a849c867709b411240878cd6595419d407f810e01fc24d455bacee565413986a8851b024404a8d8a825b0a34096440babb6102a27cc4f922890ec608483b12d6114f60c19563292914ee475943d006514c618e8505a8b21b0a27cd13f0aa240b2274d5db190a591a273c1072f1512fe32f84c2897b5db4b0a432b8656409a217c429085e124a25bc6910cdd12d625684c4893323ccbd94485967a1b5a1d2c6870749120e8dc91bb0aa2415a205cc8505990ea62048403075108ee2fd809f2f9d02b6bf1923680b3102c02c80ad0475120621891e688ff12845c7423b8f0e17a42f385e124664e2c0c48377036606d4641816704760294abd957d03c902b64998059881611fc9c58787246617f402c80ad171a2e145c98b6d14362e749e0853308320b743ed87b70eca1f4c21f9763185e15bc2eb829a815b12040568483141e2e045b18b7d159a0b742998213221e4cf48594483815a)))) (q (q (ReplayFast.packedGroup 6 0x19240b3411b821e046c275825482cf0ed40ce858702f6030c0f480db02ce043c68685472e6613bc12a416b82d658321dac5872062226478087270e5e5382131c341010906760ce90dd04c6440c1a0817684c7161c818889904c609a609b817182e200b41ac42638e4e096e397858700ce40c20cec58720622264393873b010a05de7c581138c92448a042c15529310206a8f90a2805b00b4040865d2279019ea708f00805b00b42c39030805b05dc6f680e9006a021401681611fb6044c899824d010202248a4819d1cee44f424a8463297252543938fc900ce453a0ced14d03c2448a0bbc19d1f1600b40f68176833b00b40428fdb226607b41a59367035a3c04a7081e70e620d043d390dd227a09a4131957b033a0edc89540858bee0212089c1130af200b40bbc34b0f5a4532089d1330b0e4534016834b086e3e2c0ab9031010a3f6c0898e7703c2036a089cf8b049a039408982eb2b6e1ce4231913d0e3222141f2912b18ee37b2089cf8b0216013412684cf22862214895811309821cac780872302ee0f44a4a4085805a0d2c12d914c805b44f4016808929b2440c1368275005a55ec0ce912b0c9e453c0408089010a238c86e8463093a10dc3aa913307360ed4aec47558102197692d914c8c9f453c1fe913d2af644aa016d1030b0e40c413690a300720204044808511c643740258275229e37b4891864f229a07640f08fdb1cee00b41ff83fd07f244f48a1912b2266138c139402d81d2093404080890dfe00b4391913d086e581c23184948c9f40c40aa8f8b0c93077c8a6464582c65d522fbc1bf2245161e89181cd229915e60e3914c8aeb1044518453f811209341f4839919a90ec62319494822713040898f0084e711d4a0341d583b2448a033c27304de428c13a910302c205ec06180671cee3f6c04a8f01062214cc1d8406784e607b40ea8ded087a44ac260806683ab09cc13a81d48a5f08d416b827b2cc914960c982368a036064ab786a889eb18dc37644b99f7245c41a090ec8917398c1a08e38886301449cc437785025b64324864d112a19121aec35d0a490d161e593fa847f1acc13e82dd087106f611f817b05ba0b6c4e7822914560e2c16a81bd0a9a0374b9296ed191607a40449608837b0b7416d89cf045228acb708019143a06f451480b9163230f4510423f85ba0b6c4e7822914565b8400c838b0c6e0b5411f8a0b056a4a6c94e8a2101862874250861f083a14943ed87c108d508fe16e82db139e08a4515838b0c6e0b5411f81bd0a9a5c94b768c55191506f616e822914561bd40de423f85ba27e416e82db139e08a4515823f187a306a11fca2901721b1c985944a84530b7411f8a0b0002279430e82db139e0b544fc867d069a4ec41a28279045e5d44114423f85ba1aec1bb801908620dfc4fc823f10821dec245800113c9122e344867d068e04e42558335271614443ab8c8288630b74514800113ca32944169209047d0dde26682dd06ed08a616e8229099a0dde958883f0e0202b40008a29194a2792114c2dd143a187c249801904523334288833509fe0bc409c89f90eb246f41c781c5086108a616e8a1d05b6273c00c96e10c3e0b8416f82d509260ddc6b480190956217c43186890a22037c19a91e505e208a427a85791f7647340ac83fb0fa10dde2558a1d0a7e288420e8a2b09261bdc34486b50a220cd41788229079e119c3e08843047d08a6515850113f204e40e381df0eb20d2c06641bd892606f489e82db05ba25dc4e741d385e615d2056c0190cf6074c95288430fa62104056837f0d5e122c25084b90bc217a42fe861103125b2cb3e837705e21984297857514c22794b428803045115d6357878f2cba0a3a297cab90f1e2c9225cc6d30159122e056801903a60f4c33d92a510861f4c1bf88250da62ecc2f08a212a8a2ed434388032d962a4a1e9c5f71055074e05680190cf648dc42081d315c606241be41d3929212e45db84a10cf61abc4128bbd12be2c9a056c1d3015a006433d9237107e487c5139335164d02b60e98001015a0064571867b254a210c3e989e5040f1874b8340ad803219ec3b380ad254a081c41f9721139d02b633d80ad144d081e00c867b040e122c17a9543101e58ec30e92a5000e20fc0bd921f2a46314c13c85dd07a628842978a1d0c3a126432085ad05aa4a7caed97508a5f19ec95288430f821874bbd85870b5a119c51283cf0cc90f4e30884ad0a5e0f4c2f78a1d10f6193c512448b977a0a3cbf192a4840f0bd400c867b0bb6122c24f82070aea289a103c67505ea081ca914575803219ec17a85db0916128425184a52c761eac2ba861d254a597c003883f10c6487c6298285050e17d637e97fa83a7074c0008b6889d313a4aed826b2e1117ce1a6867326420e442e4954d0f29112647d8855105a20fc91140198be62b6c32e8baf0ce61d545d884490312287c00c85f515210066973854d173e00645d6444995b62ebc3398b6316461124beb8bac8eab19745d78adb143e48a441692090fee2c8a32ecadb0cba2ec45d68a1f2cba2c8a388c61d05ba1814614466faa46187498788470db917d632e8baf0bea2eb431082db0cd719cc081465d8dea1972334d21f0e0226a232ecb970d0a57ac5488bad09260b6ca6e45fbace617de1bf935e889317dc5d48535089117de416921b2512) (ReplayFast.packedGroup 6 0x3c62b8bf516ba311c5cd8ab10a9a18d400d8a5727564cd4156878d18021f749e08be907ce139200dcbc511422e6c17b8ab108c64dc43c5878924364a1c3e3879300c207b452b93ab05ce1a44a2081411802509402f8bfd17d2182434184a100361364a5c8341055501869d58394807b315c01e8c47001e01845c4414b8c4e05c2030c00f0a6a311c01e854d1512511450b403d801e311c31a86b7007a05dcb2c9289261e20e462b8183084a052c40286c70bfa0184147414b8a6a052c5f74183830614e41ed4183a5124c3c41c93d3100a289a0bbc00f02ee5f6c5a44177801e00f42a68535288a281201ec00f2fb62a9c35b8635188e29dc01e8a950a6e182c363882d2436198c947403d884a14d401e814b8c2601861e5859d0476117a01ecaab0ce20da2007c54d02d200f40bb814b001e311c0f4800114ce0e0c03081ed08190186beb88390e0e11441ca89cb1b761cd201ec54d002f4f2c1c58060801f060c16a854d002e0e2c06e89ed001e4b14b84401783060b7416d81770296272c16d863502d21a1416e86b7007a5f6c00081db0eb620b490d928f0bae17744e7875b10661dcc41a87d30f6e180421f863d075616b42c286a904120d2c452801683d318040f44183829605dc300818303d35ec4361864d26e25ebc3c5418382ee052c0c1854d0d0a5b8c984860103d207ac0b486a90b5a080cbed81da84071d6c197882d0bae186c90d928f14e907ae31a86b7007907a61a5869d07221e5490f870123fa1b1c0bd96d3263a076a0c1c54d0c6a4c9c34296e30c0226b4b4185bd03064c741a58267072253a43ca82030e020c9c0ed86c6807b1094000803c82971bc41c5854d188e000417393ab0706444202fd70b25960f9c1ef823d00be052c28a41d5809e01541df8541103906763018419194d00f698e803d0b39064634181788303142437f41778d0a1bc41c58c470c6a05dc0c0800115ad060e342947700b61aa20c0ca8b05b62c741a68a190722181413d87990dc60a9408a41778de20e2c623800102ee297c5378673069a549c4e641798a6a170a0bbc60102ee590cbd788352fb62b3c29a880513c505de16d86210cd62ada0b8c681046a16520b2c7c1059620a408a41438c3e4e5a096d549277d044e07893c90d45033e1ea91b681930b74302827d0abe186c06488110c810326358921f241e14741b140c38c365aa428140bd8f16210ca4d409fa4664e2c1e6408586fe26bc91996870cc2021203bc09f00ed02160ef84ab0f45020e3ed88432469020631b8387264d01a605e812c808f01cc0238e811d1602040418e5103e201a2041cea7039a3a42040d80d1c5501a60288e3902aa00dc0238e8100aa3a5c0298e6300a238e4038807306b20c3444e88af0e62133c0e18ea10d423aa2033d3ab0059011e02980511c72122c03380690102011c7154081826e01a402980510916231a034c02300e60c34034806700a238e40ab83111c563a2c0d481ad034639446c58e411d4a0a3417594bd0e7214cc181406780a6014473182531c72055c02a8e971896313c27984cf09a613447508067061a020471584c11d263a941fa80851cb60c3c18988211d161f9c0d68d8b010608742ac4085804601cc112408180ce0c340118073062201a61128e5a80cf014c028848b118e38e473180690f021cb444e81371c550176176802c808f52240a1402d805a450c2c380cf206100b689e8587008e39dc016821b02f2036c0238e7703c24532023c0471fb601740ec914c80bb011c7ed805d03223e2a02ec0471fb6161c061813903aa07aa023c047026e0322023c0670b0e40c489181131f1605ec06181e501920a840168d0d00ba1ba49f99103008e1d1c39d826321ba090c10181110d4d011e01680c90b0e40c489181131f16059402e93f322060e2403380470c5a042c04a8183030202049958281005a4fcc316858720624d9c0b892950ed24af490f8085251e208c55d41718b0e00b49f9910326ce0a04085834104a605c4411833682e334243c588950bfa4c4c1c14085a7820f940d68dec8103021417b8263252a4d849b840478b0e40c40898f8b0216055406480670542025407280472b6e5254168853d09421c9c39286830e761d140c0817103fa0bdc8818263069e43740f4808080bb161c818912302263e2c0bd80c303ca059408580670542025407281770a9e118ca4a8725071a1d1402e41778b0e40c40898f8b02f6042c0aa80c900ce0a8404a80e5008e00b428d923f030614f4a5e87470e9218b439d874f010a05c4341910304c60d341a790dd0486547c0fb90a3042a00e423786df26a61bf41e88ae70ed6106c25183ad073905960bd80c30b0e044c0f2854b1f16042c04a9031099a0bac39c874503020d6c891816500cd059e1948254819305dc78081090b0e40c404a80e504b61c9c3a380c90302059c6a1873882cf019c140862d0b0e0424818815b006e0254072804705d6021417b81fd18761cc40b392952b0a1da20b3c4cd08c608c41199281002a0fcc1e8839907d244ca033c58720622264393872f00ce09a4881858720622264392819d222a0ccc65890a302ce3e2c393873b010a0cfc1758683021605543a2809501ca011c0c18181069a12840f443338666576a0f4c74f00722054387835f0a121e248a187c7098213541fa912a82cf)) (q (ReplayFast.packedGroup 6 0x5ec0ea800a833f5f4c0cf41d5a61e211c06081d52f66264a0ead30f108e1e343ee92b48017075411a800700a6013c028807321e23f04751908302aa002cb3b9144846b030433e82f706ca1774a1841d5901a21e20cfc65912cd030600380c1033e01bc03a89c3093a186c0ea89c72d4a185447486d3126a224c30282dd0c825c8440841d58182270c2c4860103aa4c744d597f52ef1075606089c3004601cc03a85c7000217aa0cfc06f00ea32a411d40c180de001c03a849b0a9a075202ec07300de0bb412889b11206238445b8681069a0bcc313852f110d011e872834122b100f6029804f00e659dc1644021800e01bc03a849a800f00f40038021046a001c01e802100ba011c060860100de01cc177819f005a0b749a288788183011c003803d004201bc039823c80bb2a1c023c007007a008402e804f008e01bc00f807305de030401682dd07ae386212dc21d136908f6177802d05ba4e14445423580de01cc177889305ba00b20cfc06f00aa013c03982ef005a303416e819f10d10796037807305de00b422e81e4804300844df802513264e144a4853323d500960c586cc8043270c010801f0046009411a97e7073e264ca008a87129108d61df8549077e270c4bd867b0a86264c29a84a1283620b44028886807b001c01e8235047a258a11acf590a9608d42a5805b00aa01440e6854d1f5646dc4ad91c2846b016c219403d800e096c8e091ef2fe200f44d8892d0a960e2c131897a807b47bc11a803d00aa475c027804700de01cc2a5838b00b60bb401688a723c9098e45b97e51205096e1c491c084a33034016423d8a9a0efa11ac0511f75069625084d480cb26d445f8235121500f602990ee800f00f435e86f7000e151400386e72fe200f435e807100e6152c00b806506b208f400089b1132606944bd423d8002258a0d2c3d50c4a107429a8c3f2f35019635e801700ca240c47a88f10f4a23e2032c05300a201920bccca50ce60bcc0bc401d86fe027c35a80210046013c028801d0616137201ec0070042007c0118025047a1bd401e89c304a25f9c0d2800713860094011801f00420944bf3862900de013c0398949082e0bbc44380c10c1e096c4c983d3125a09f4a58425b8c521abc29980831aba3a6c89b8e13018e5a4a128c9c30a86264c12d8949009e015424489c30da60944496847312f5096e027805509125a940cf86d311c222dc49681ab85ea05120d2c6152d4a1b4c470892d110e0326bdd9522807b1bd401e4057901e5d8a01ec00700de01540298023009e0144039803d091203240d596a52466067c0d29695044a0bb40e681ad181a0cac34f80568193001c01e8543009e0154244846300de01cc11d899f0c3609444c3826312b248cc0cf86d304b60bb44498c0d019244da131c63b0c060154029804f2ec65bac16a883b118506ae01e806f00aa014c02780730c3a0bbc41d8c0d0356090e1299762807b090c01e896b127221a430e8c1d101e482496c88f0807b090c037801f007a09a4060828d0c06187c02982632476126442187c10fa6552c9cb97632dd630341eb821d1bae162c440428d8c3e06f443286050db2203cb484269835601bc03982ef0c3e014c027826310ba0dfc1e996cb10f23034425808d1cda0aa486c426396ce094e459880e807b01bc039895905de224c01e82dd126a0dfc885403d8d66105c301861f00de01cc177889316ce09f416e803c848701bc02a804f00e61854b5292330da60bbc121861f04b61acc129889305ba181413e912d19f239b4b4884652ccd096e037807305de0154028806d10ba0b74195912d226a3e040d484cf19b23bda129c61f0e22214c17a923b017a0514420883f0f82212c3bd921f043a314c44085d10bba215c24c84670b165faa121c96b12321c4443441ab8e8602b20d2c04f00aa1224919969503560694b9f423d800e26fc37b97f1136a15144cd80170a96259c4c1841d0b2219fc14a89510b5e54844d3423b80aa014c4b589b7046318c4a3042038db2203c43040078462001c101816900aa47540278e9d00a23ee427e91e102b2133c4b7977703163fc2101cc571325001e1188007047a080c8f0800300aa014411d897a8407001c118823d00aa001c028850709fa080c4c1423d80aa01447dc84cd047a016c2c991d4847b479c29a89be84771a34aeb4231800e1bda101c53523cd001e003804f00aa121c10186f512d5080e02a80530dea080c10e89b721da47541ea858b130e47b434d8430843b1a1c4b04203938601bc03988c305da0b6c89c4007813e080c038805300a201cc00383590971027e011802500ea0e0439f8137013e4db4a5441e590a60b7447040078e86001c02791e700a223d49d7883f1f724af40f38f31026e2024469841d2ace14cc0bd80ad18620792003c0550c52014410e8231000e19dc33d95d710e21c444bd4231804601cc186822510ae23b41bf8825216a084c47e421d861a01c4039834d06b245c2003c04f00a20bd400386d72a8605ec41f879303ca487c0f6952307260d3442b4203809e0154243886900de01cc4b182ef05ba44e202ec06f00e60a8416d805c83d7156c27c418382d205de34286f50d4d05c634286f50d4505061738ab3005901863818aa280bf032c0fa84df16e61c84259403d99f2599a00dc54d2f52005e2a68017007a) (q (ReplayFast.packedGroup 6 0x44e41d4960881770dfc1be96cd0176209402e822929e648cc3c396870bfa0b9c11582f104662b0c5028b5105ae166a119c62b0d5e19f496988431082211c3bd870706920aa452389f11106289c147834d26c60d1c20c855d12be08cc3f084a7094212a41518283072e1bec39c959285534b4c421862b04f6090c57d8b0315c615744c642438cfa17b2114ca6914ee209433e82f31556276c33a83ed246d02eeb6694f306fa090c412822b05ce02ec52e89cb2d0229ca05dd2d910861f4c91996cd104a087c30e864101a202ec11482dd0477106411d4243ad9a090c16d96cd05ce443a121d6870cc2209402e92330176090c05680858a22021426184fa8487187412142a5a20a1b9c888428d84d20a3a0b2c1650d0a5b8a0b2c97702ca0a3437a8b9a851b315c4bb86f502ca2e2c14696e117050a360b285330c0625dc37386e10c6e4f043ed801b16ee0b2c169811482cb006c0b2828d2dc22e02146d6e102ca2dbc30f8c3d16f6169c4089707141d059631b801b0d0a30f40b287e916e1059629c87e927a62e240b2883484c71894b55827908d9020e29a83a0801f2a241318a81001e5c6c541400f801e2a3414682631502273417382dd0c0a45142a48a7f2d16020a146c2631502003c546971b150614d42998a8b14fa1ad4b5284ab066a14444e68a5f05e24f3c54287152f65098e0078a8d15124ac442187d3001e2a34544861d04c509a616e822484c75c1c4e6401797ce005a007c26314fe2a2413486f5001d09a6342826325fa29fa131ca890c3e315c541841d04c6152c27297ab079e2a2c233853519421ef4325876e84c72a240b4846318ae2a0c54084a10f3e2a2c37a86eb04b74e1434b42518cda198403785132d8a101c3a5927a847b23dcbb1423b8c0618749f789c11446522c24c87dd0f72058c1ff850d03e2148cbc797470f9908de0568bc68407187410142238b8a088c2c042358dea25da118c64d0c8e54ca112c2e700590876104888e842f5d0c29141e582c61f42003c0070a490476003811c808b001c02241d5800e15fa0dfc00706f1067e003853a80b3001c02c4179800e08da04ec007013903060038c12813f001c21d408b800e114a043c00710b501d6003849680e7001c3e74071800e2552037c007129901b6003893280cb001c497405d800e249202ac007102d014e003890080a3001c213404f800e23aa019c007006500f6003808a80471a0c0bc401f8a1607bc2aa401d8c3a089a005c5ff2ef1001e0058023003a01cc04f822500e20d64003806f00aa014c03a849d0bd648cc1bf803d11da232c42e8923211a0452005c01d013e002c003806f004601d424e85eb247e00f43a180c10d5e067c31192cd1082007cb9e885310f221c4379828e803f23e446388570cde240a00ec007007a007c060890b003a23944da8623259a21043bd97eb00ca01444988053009e4c8416a83850591014600f80c12e7a222a00fc01d0182002c003803d00a2007c3398c4305ea01b447f4051803a017402888ca80bb021c4768051800e00f400e80c10daa01bc029807509361bdc234805c807b01bc03a803d00a1021e060867d0be61fdc1a682f30ce6210441f87730ef61c04a52831b068e4d8c914938304ae07e410b401f803e0eec46d406d8cf258f201ec6310935007e29a853911a648fc468401d80de01cc00e82ef01821b54003806f00ea126c37b8639007a00b200ec01f00de01cc00e82ef273d008633e8356803b008400580c100da24c4476889f25a620fc00e885c80db01b433e82f7295e22fc0218c45115648fc451406d9216226c3c286011205014602a805328c1007e01080c1003e008c14980511262222c485973d0c46096a028c0210182014403688ed10ae116447f406d84f2008406087f7107e487c00e928f10b9014600f802300420874149401da43e1c0499a801d1009008600593e30bf2585400593e3051601cc03782e501821b540108051111622fc16b86f70059014600593e305160304028884b1156183429a83af0d8d014600593e308c601cc03782e506f60304028862b28e6210c943806d10f20b5c3f582af1ef23f4c0f8853c80db0304a39883f0e0214d44028001110d0076498806d0a6a542c48f400b83aa002c00e81bf013e021c06086d5000e01bc039807509361bdc1778425005a00f4202892d05ba21720eac1bf013e030436a800700a6013c03985e10bd21bdcb3b802d059a00f20dfc01d001606fc465819311a614d429988e5246223420dfc1bf01820074496885d2cba23b20dfc1bf000e01bc03a86d30c2a1272043c087032624c429c8916837f030400e86d5000e01bc029804f00e601d424d86f72cee00b401e82c90c724e7c1b7893103ca24b201ecc0d110e0b5c45b401d807a03040bd800700de01540298075003a4c3c423849b259a08c40cfc9b10e22220201ec007007a5a9440e403d818205ec90e888b0e2226fa00ed3d9101a214a005c1890316002c0bd80c1003a00f448f921d133500f601e89310fae1fdc476403d8cb2270423f87dd130615240cf401d807a002c0ec800700de01d42a48495003a48ca01ec00b018206240ec818b0daa001c2a7847b08e2207435a8007003e008c30a8289007a0a4a005c00b037e4712005c17b01820154028818b0312002c036891f09fa11fc48d400b8316) (ReplayFast.packedGroup 6 0x19fc2b341dd8a6a054a0ecc5452845075602a84c481ff104407f803c8387187cb8341c1800227820dac165001d06be31b929a834f15949d587e900c106861908254831f1a74b164173ad226094bbd416f823205b617793cc80ef18e403b412d96a2010e0218b55025a2d4c37a8235051904b6096804316aa152c59d801b165e15143d28b44825b010c5aa8f59025a1bd45a9412d80862d54096801b165d04b60218b550d0a04b45a285352dc629cc32a828e825b010c5aa8c3d056a29cc0f48b1680870a3c0218711162d010e30e804316a60a3c45982dd101e5d8c9188b2481df15dc262404380862c5c077812d168a064c296412d8a6a2dfc41f8701100a0a3a077cb2f01de2d14a36934481df2cbc0218b17032603bc0968a871649010e1478043164a14e44a2880480872a1c0218b4481df19cc55f950b095a04dcb0a851701dd058634c825482af152427241538c02107430f82bf2d225e6c23584670aa6155c12f80e707f207920a8d7e92fe62f22094c55d0cea0bcc3bf4119a63a0f2c30993cd08be1044a6c410b884a08aa059d7c901660a7a083d5db013d039633d84a1283620b436385c90b9e4fba071c67d044d02a621481d50a324f42033c2e700cd028e1c18038813f16acb2985a4812b14cc11d40898112039c91540899cce03ac6c140878d66166203cc67d2e290186124806080ef02a403b405d8d760172035c6b510910196028809e80ab145c28c803c808f063c01940458146198404386a4807704649e34039a34246b401b91a7011200e43ea9196807300dc8d381511f46133c1fb803918e63c6201bd1a1006e00e40d9918f039a46b201bc037099a00e478c815119b23e8a01bd1ad038205447d180391e32414401b8045005a1a848d782eb07fa011a01bc0391e3205447d181e7081e45649b3803b068204048d790e5006e04a201dc07526cd00de8ac905101ca00e478c81511f460124130803b006e011e8c983f9008d00ee8ac80391e3205447d1804907fa098401b403980d605840a88fa3021600ec02a8039232501568d0807902a23e8c26091a7291e46b4023c273232d00e603581a71c0600d48d5803b02a23e8c08591a101fe01e40b78049087a019438d91ad012a469c207803d00aa00e41268885027e011c3874095a34201ac0d38e03235610f407f807902de05447d1804902b2523c1fd9197080611d401e80550a7d019621e806b058e3a2c0e591ac8077468403587390e3200ec8d3840f0982464c8d581a71c06024407195f2807705447d1815900ca3a2c04a919307f61d043d991a10076100cb119196807705447d1815900ca3a2c04a919307f600ec39e806b234203fc0b78049007a041c1269280820f01ac0a980e380aa46b204ad1a10812580c8d6406580d60194071815280cb02540a88fa302b21cf43948739021601ac8d080ff02de0124ade82a1020e445403291af2b9242dc135803d0812100c8c9919700760e6c17281c30df6162487281f70489041e0a88fa302b21ca403591a101fe05bcaf290e50aea46bc1ff825f03ba054a03cc06b033646b40a88fa31fd2042c083815723261334035816d232e069c70180912356469c0a88fa300f21ce48d0871908060154af9416d9fd20544083815723260e6c7d1810b234e133403581a72356380c21e80792b2201f2083c157232601ac28791ab235a138c8cb819b034e3fa47018091087a015408395f282af13048d681571c06469c266806b2342058420481511f46056408580790e721c64b0191ab1d16321cbbb416183363fa20abc1a700d705848d68089234e13048c991a101f601ac1fe83f5235e22248cb406b8112469c0b9816120a2468407d840f007a09342609193007646b407281511f460554024870f00d61c9c3c88157086e06bc1d99197073257b20abc089234e41448d0840f235a03940b080cb034255d474583b11fd1011e023919681cb03948d08e8b08fa055a0b0d1ad036a07648c7404782a23e8c260919307fa46bc93986a1008d055e69a80ed01d2039488a8e031d16032cacd844d08aa0af20a8c1512359054e0d38e0280bf0b7c16e805e82a3077c8c741078e361e740d74089a0a215448d5403982a2055c0a9803d22b23c641368038806f41448ac8161006e1c2c39686ff0e6e05b47d18107113a3e8c828915902c20d3409f405581c64684b018e8a807342dc13390e504ea46bc0448055005a00e4126819b034e3fa470188d701d6214438d874f2c5e464c1818fa3098220048d34303838a463a177c411092200f2176c613079655a498e842508be4bcc07d8411007a146437742eb84be03b448e42e5a91e1234267831485a31fb4a0f42ad883a12842f142ab8bba4a3c59042a987961a3a151d3fb24fe4aa2063c4170c3e180c3db87c10fa61f842229397018e5a4214ac5af0529099617380fd04ca568a144c6f50dd605a4219423386a207bc1c9422b8c720a22114c27d2e1d0476619811c82835a440a0880e83930b745ed41418d6210742b740ab8dee0502042c42108461be200ac0152b55017eba3870a80bb12c41848254805302ec1bf96cd0bf60e24559968706121984a7988250f0e17a42f382e70da2017491980ab00be021417380590a2e1a7c1f0802880bf1e1c2f092330d6a07340fa81a700be131c89c40ab836a07340e480ab0066))))) (q (q (q (ReplayFast.packedGroup 6 0x7604984cd004a01f491880ad010a074c00e8afb09424d6c3ee88450fee2b0a00ec67b004a4ac441f801d257a0b749e089ea810b0c041bf8261295101f6049807d010a4ac42234085899a009441f92bd010a5a9405693c100022e22042c9e304a62b5203ec0930cf6133435a92371086210441f88470f821f4c3e392bd243e1c1c09e84a126b602b430a96a518d2074c042807d251e4cd4a25928904f2175c2ee87f513e2272407182e10166042c4f340b388d6119c0b993a280fb01f430e8ac2810b0a3c1138b0280fb19ec91b883f243e4af425085d30d5e210442187d3028e20840e7836303a6195c28e8421083a05fc17e82ff0f8e211c3838c6901ce4d6c42287050eca4d2c05982070fea021437d87a10f5e1ce409f92ed09b6142403e90f507b102ce21084a101ce23744f880850df60a7438b8739016604fc107818125d9074e10f975913e1073e2ee835c828f08c44f0413d821a19ec91b883f243e009452393351691043601280010e2227aa049c67b0d5e0094186809306b60bd42ed92372c7620fc90f83612a46314c14787f5012e0a1433a878f0ac2128425288770be9024e04980f706fe1e1c2fe810d09424d6c3ee89c0821b00940868a472e5e2a9c1218b48821b0dfc33d8025003a5b2c2b240f78cf600942308a110c1e2e2416e801c81271334056810d094218549188787027603dc58d84a101ee087c95888430fa6002c08a96eb012627da09dc28f04d62e42092c10926f60492086c025246228441298b8882031a0c33a955c81cf013402484da819341148a8838f2209009654380c900025cd4080802501925c6c00c83d301ce197c5b740e782020324012971b07a6039c5078acd2cba2c52073c0252e36006420b81010192180c30e86af058254d40a397b3017a1264437886b13d20a1c14289d310821edc3e087d30b5a0bd49cb954b2ee2160c07383d72b7a0f3c4b987270cca0e6c3ce86fd167a0edc086878e81930f4c06480252d1d032606480252e3628f2064c02502025cd4064813b04525c6c5e5413b804a5c6c00c40c982020094b9a84372e565dbc0648bca804b13341158025020219ec0e792a510821dec42187d30f821edc09d813d0c52062c20b86030572050ca929405079e16b400084bd2c2a1b2c2f781472c5a08a44f783d714060d1c15984d103a5073e09d84cd02022a1c056862903160f4c36a9735275e501442184bb0f821a1caa583cf095a12f43669615064e0e042f783a5278e58b40978c36827b13341158101027604f49d788430f820f4c50b86290316552c41483cf022a1a1c25684bd064e50541c082f117221c5456a413d820204ec0c583d30cf6133495288430f822a1c0568829022a1a1c0e782ca82772a1c0c5813b070212f209dc4cd020202b40c583d32e6a146cb0a8415027628345658b752cba2c4a09dc13b14660084599413b8cf648dc41f921f10821dec3b980bd0fa61edc2e9861d0c065494bb1975b028e097c43389e713f60b849ec82f506da5fac1a68347027604f4a5b900108860c5c1fe84e68457040454380ac82035cd462b83d3031612f41c08101146e2de457881c903b22cda080c10103161b3425e8381095a11e4543971b07a6315cb9a82c50bde08ac5878beb14b22d7c5ce834d266a1e2c3c487c10ee60b1c2e6887b17fd08ae16285ef04562b6450d8b85163e0d345b38813101e1dcc3dd85cd10522e4c43d8114845706dc24985ef082a179c11f822b148227d4341834d05ca176452a83d5052a45a4147869f2b866012172c5ef0d0e0e94165822f0efa4d8a115c6b30c3e09f4115423f8d66187c5a18ac7141208fc13e812d17da21ec5ad4101950e5c6c1e98c5712ae04044a98a2b053e08da16fc5b128810b1e5e38829180507260e48a3685871a1437a836703050af637a9702853f09f4359861f05ba5c1c30288111036487c3b086570e0e20341af9671082e106c20f839505fe0bf4b6883e484db4b34bd984ba84074e4c06f82750aed024e135837f0126003c135809305ba1814101830d2cba0af414f834b162a1e0c2d684988407024c30e826d07022ada049c2dd0c0a187413e89bb04060b04a5995352762597c04985b707221c7c1ca42bd8c0a2adc14f8b1501162c4cb48801d1026194c2ef429f8c0a19ec00e425384a6081a146c5ad06961e0a139c61d04db4b6442187d32e0d09ae30e9707101e4824921812c849f034c9188b9281a70b740ec8183025a09f42ce942505da4c7410480d30b5a223ca8792b680af186ca61805683b30d34a28418383b2554c127818316d21bd413541838dea0c340c1426b836a059416b8224849f1bd496d41d98dea0c341ad81d9049e1b3a0c1c2dd005a47ec9ef818283b309f437a86eb278a314c3c687dd048e2ef400d8493086614445f193c103b22fba123c6f505120b74982802c840b04b40d1d38b0d6a144427284ff09560cd43df93fb15a6043c01d81a3079612041858493260a340423b8205059a091a0ffc6890d6a16f4133929f0586138c0ff833b0b3d099e2de85a92bb64a7a083c59d0782041a130c18910fd04060568b6c80eb040403a9635253d095681d84f722dd09365718b69177a0d9c5134245837a289a11dc2e70aca00b2115cb670cae204205dc1890175061e0c3806981ae01a2113c71115a107de37a8afe83cb) (ReplayFast.packedGroup 6 0x166012805917c22e141bf923117d6006416e8533260d016601289b309561ad428887bf066a4fec09182f1075600a456c8b8d173a181416e806b17264e2c9e78ad316da01dc20c8533022a10fc30d87b910325d8a014c51127f600940a48028807b004401e80590dea1bac2888be704b5016637a938525b6091c5c0403d80221bd498982bd0bc209dc37a9385048e0b0c579402b84a61b54008802500565a9409b87bf17be08dc59f8c250fee05ec41f837d243e4cd45c0402b84a60044015803d003a2e0201ec021167d00ae36a80250d6a1efc19a851102460bc49fd83ab007a0dfc0d48059079601dc25d807500562bec1dc8ae280eb2e2456a8b69259a21d403a4077947607fc249848080eb14cc30784190d5e157c31192cd108620fc3db87e1257a0a5c4b6935a80b30dfc28893fb07561ad419a82f10f7e048c02c8ad5027601ae109867512e101663df837f0d6a0cd4178812f0daa09f41af930f108e4b3425d82f104fa0d7c9878847278e4b2c010923b166500f628893fb0d6a0cd4178868909561b549c592330f0e03e405285e1003a00f413e835f261e211c1368a432c5900f60128b8915aa04ec5b482130a6642ca00ec0250175004602c830d003a00f4008806b00ea4f0420c8533036e1f6c96f87b70fa61f8c03b828f17fe0b74b8385532dd610fc617861b0a0e2ab41d585ad17f612fc26586a9024e4fca03bc01d007a01d49e087d90022016425086b10d7e282401e86b127821f6425086bf0fb62d7c16e80e280eb007402c801100d600f425086b100ea2f045158093165501d600e8059002201ac01e84a10d6248c403a807d0cea01dc50d8b1f01271574080407d849e0a3a03bc05905ea0074008806b007a1ac4250923100ea01dc2c4807d051e157450486830e26196c1a686bf0ee21e4c108820d06361de4b22878927b20e4ca708219047101f600e803d00b2004403584a1246201d403b868705ea093c16e821304fa22b43f7938103b21d8c3af85ad06960d443d587730f8e486c3548b57063a0d9428381e7021249ac26b407785ea128435880e100ee29549138b5a80ef5a8c40980772a2a093a03bc00b051d01d652c8b9d17fe157433a922716bd01ae18684cd00d648cc01282a905da4c741e5859d0a9e04642e293ff090217bc03a951301ea13e42058ab280d701ac266823700ee20945b6407794560b740ec8b2a80d700f420c8533036e4f043ed806b14b21f7c9878825173a4cd45af406b8eca1edc1868c89087e175c30c861b075621ec52a821d2de1004637a93c5003a00f402c86f525b60c3425086b1099a01ac03b801127821f6c3ec934b0eca1dcc35f86850dea01f42d686a50696281433a82132cb65f7c0da407d89c22812008c01d007a133402c830d00ee4f04358806b0fb61f4c299855d00b605c406385ad002208d400d89d080ef1bd49c286850da20dfc126805b037a0a242ad802c80d7060c147405980d6007403e850700b20af403b4059816a01640858b0e80b300f4266824701262b9c0f693c100b21f7c1bf930f01ee2b6205ac0b513ea042e37a86eb02ee15cc21940b580020af452c4093912e2b9a03ec03d00fa14cc04982bd13ca091c571407d807a5fdc03e809380ee2b9a03ec2bd003608d4249873505ce44da03bc03d000259345e38a590bd24f045af967d0fbe5e245ce406b80fa01ac41296a50782007401e84cd2aa60f1c4fa8ad90c0a0b7413e80771616030c1768af080ef28ec34383e904cd01aeb52801d00d6554c582406b80fa087c2ae96a50c2a007401e86b52aa648cc91889f515b20b7413e80930b5a16bc585868702822bc4aef863100d602d410085a309220f8c08596eb14da01dc0938033009e0154215410b9022487c07bd335158d02d630a97490d0e48c4aef806b02be08044c881ad0526013c09381d481275a9400e955313ea48c456c82dd158e4cd405a878a80fb5a9400e9553161d00f6012803d00fa5a94049955315fd024e0129231270a1bd45fb8a4b17e2597c5c6407d807a009403e80930dea2fdc5258bb917e2084c16e867501c61dd4a528b4c81c71d943e9939b0bae5d8a049c07d004a1bd4042cbf700022bfa03ec02500fa08d411d407d807a0094b818aff004a2fc4525830d04262fdc16e802d260a4cf4865403d8c2200f4042809326261bd40128a4b17722fdc03e8b4c812715ac01293850dea292c0698bf6810b184401293c52c9a07da03ec27d05ba4a3c384878b04121f4c94f85ad185d00f601e8825004a2e345b286f502ca08ea01ec025270a209437a8b8c803b007401e84cd104a01f407b80ac80fb2094a12931d05da04542d692cd11aa210c50687d310c22dd201ec07d003a0214266867b246e20fc95e84a126b602b49c292330daa009498e83cb0b3a0bb4137854f01260f1c34d811909964ffc2f78133090200f403a80f509f2102c39a40938daa133433d9237107e4af4250935b015a0bb498e85ad284a487c42187d305ea548c629963b01262354bbd84ba8127175c2d6863d1465021603e801d0cf648dc41f921f010a548c0128a4710861f4c26687fd0c22024c05695250b5a4a7caed8c530bae5d8c17087b70bba0acc43b887327b2211c383876713aa31bc52285b30466017a049c025284a4c741768a450b5a20c45174085804a043457d407d8e7e)) (q (ReplayFast.packedGroup 6 0x15c8f74015869a0054115424b847a0daa123c5170995020e3ef8839010509160f885568487315c11cc243007a27ac523964313aa5b8412189eb0ce6091401e8833148e590c4ea838b003628bc41a87d3057e16b43b9822b02461a1436a85690d521cccc09849b04720e2c0c481bf09890916beb8a46805f14e4017420384061efa121c001148d08a6055821f04760b9c016806104521cd211fc79b251d00566298393050a07bc00a423da57a1c04041423981ee461211bc62f262e1a74b3a42358ce619c456842338316542c29596150d2601c2118cb11024302b45b68a0b04e62da2084c305024102b65b4800102122d9405686011592329441a87d3187a5bac0074109800202b429a8911122a2b246528835105a20dc3e087d325be1c140a9801b16c1019e03386a2810b02140848bf7149619ccb648b4c84570bccb5f419b833614aa114c6732ac1089e523853500e9087e1098224843b04345ba8b81171219c430395588433043417b8148834f041405e8157028a1644080400b8016158a038c52700e1002e00581a68157002c05541db8016076a0a8c00b02a105d600581748173002c05c409980160262017c00b005d084e00593aa8423002c9ce420f801622e2106c00b1331081e0058994840b002c4dc4201801622f20ffc00b121107de005890483d7002c4a741e780162d620ecc00b163907560058b4a83a7002c5a041cf80162aa20e4c00b14d507060058aa4836f002c4c041ad801625f20d5c00b179906a60058aee8347002c5c1418380162b5a0c0c00b171505de0058b0c82e7002c53c417180162cd20b2c00b1541057e0058ab482af002c5f4414980162d720a3c00b17f905160058bd8827f002c558413d80162f2209dc00b180904be0058a5a821b002c5cd410b80162f42084c00b17f104160058bf48203002c60040f9801626f207bc00b070503d60058ac481d7002c57a40e380162bf2070c00b13e503760058b0881a7002c5d240bd80162f1205dc00b165102d60058ae4815b002c5b540a58016252a051c00b1451025e00589dc812b002c524407d801628fa03bc00b146901d60058a5680d703ac9a1406798ae015a02cd23f2c2a57bc2f3858080af002c37b403d807a015c4fe80592e3627fa02cc00b140e14d45048067105a50bc147805913f60bb44fc81051409019e0058a070a6a48245bf40598016281c29a86c11409015e502800b1412281c958883f0e02015c00085390a6a27844fc89ff089254144fb403d940a006c01e40578016281c46481c0807b00f44fd4043800200a201ec0010016281c01e85390a6a27e454389fe807b002c50389e10ce6180436488350fa65a4416d803d2dea30f458c89fe807b002c4e58621140e0b6c000866b13c100ae71083551d4d00a600580a2804b075c6bd401da15e441414c8dfc8023002c37b806680170074008800b0dea1bac5f384930a2210ca00ed553001500460158011147a0074008802b147a002c02d830d0dea4e140bb85730511007600089e8801700ac00880250052002c51c8a3d003a48cc04a80ac803b00a4005802b002228f430e801d13d200944358a3906fe283c17a81ab0dba270405e858313a6210441f87c30fa61dec90f8c5304f217442ee89fd0af64c84bf581f103de0b5411780b32ea228b200ec02b001600440008a3c801700ac012800b148e00a40158025001600f450889b3003a27aa01ec61d004a0dfc91896cb144227fc2b2823c803b00ac012801d25b227fa00ec02b004a0044420883f0ef6487c9ec8c53012e27fc33e857b2d3a0d1a005c029005626cc00e851124621ad42558335098a4fec178812307960a3c00589e3142e19d401e831b069a27da01ec77124124b644fb400b851e1ad419a82f113821f0c00589f10cea28141a696612e59002e05e87d326961ad419a82f1028a0a3c28893fb0756187410f97b3108220fc3b9921f1a4609e42ee803d1392015c4f3977b08ce0f3c00585ad0cca27ba01ec67506360a342b8401d805600744f28a27048a187499089f8803b14cc015801d007a27c450b82f50f7e21b45bf81230c9621043b996bf140900f60158094805300ac0088a410d6a26cc4fa85110d120cd401487bf27f6286c097803d04f20a044ef8a09278e0c2c1a68057008631bc31981270c8602949f982510896095202bc9b30d6a0cd43df812f0a221a249e393fb02ae03742a4975107ba068c125855b2d9d010e288868927f612ac93f82a309ca1d740ef81c70592156c241403d936627d428893fb07561efc091802914361ad419a82f109560094525803d14564f3c147867514120d34acb928e807b06dc20c8533087e1ed490d928f141100ae008802b007a010c00089b317d5010e008802b007a016403a84ab04fa1acc1ad80250d6a14443df833527f6048c17883ab00862c3c5fb806b17fe4e2c9e78ad3178e01dc307841918062d7c0d1933503b215243c596ab0391010e16e86050a224fec1d586890f7e12ac13e86b3004a010c57f80570c2a48cc1e58ad3035a2c142ae814115e215240f5969480af0b743028ae7083214cc02b843f16161ee4aa7881916ce2bc2021c6b5066a0bc416e851127f60eac3df812304fa0d6c03581d901a6010c9c58511095600945698077169a08142a4833d011a2caa03ac05915ee2fac16e81d91685) (q (ReplayFast.packedGroup 6 0x24e0108bb680eb315c0039735150e015ca01406b800e1b0c2da80558042516a028c6290c462f52024c5230a4210745e54021a63a0bb4024859d04de00841e584cb0826015405f845b183206e40d8818901ed008601084250b3a4c74137813302d90136345862f020d008698e80a9284a00842d6804d148e294c5198a3d044e0652026c04d0b3a012498e81850152509401085ad000e01445798afb160e2bb420e855f106218943fc81892cd622d45344051800e1834026859d263a0124aed8185015250940918021041219cc028834b0a0a0c7a028d3c9024616b403580750a9e12ec00386730c1a48a487991dd106a20b42c7858d0ffa4824aaf805117d501d635d868502222612035c0070ce6183435d84b72452127c4198773063a0bcc599952b1691018e0038bcb2a562f7a028c00700a22f6c08f8bd480a320c49d78c02809b50940248021263a16b4003804d022a2b545c08a1716ea20c433982d0809b02a4a1281230092008498e85ad0b3a082400386ad009a183413e805115e62bec5838aed0abe1894418841d2525014630681230b3a082433982f50a61013600389f114a628cc51e867305ea0c74992883080931674110931d04de0f2c30980490ffe132c2588051279a117c07d805480931674110931d04de04c409a805102dd00862888344800f01ac031810d000e133401086b70d1a006c2a596e1028a04fc0a492890f1601340bb8049026e3c544578f9f038a07440d9404d809a0414010801b028a018c0868149000e5b8409f92890f121dec3c587c10432152c1a684ff09ca04e41e781fd054e0d0a024c00709564a1c09f862d009a041420e86b1040a03e40bb81a109da059c03a82e70426427c77e82af25f24d4c87f804904b207e4a68815d018a1c2a010c13b00c604340a4802100e901ae03580072c72040428884ab000e5b8409f854b00c65b94b4483cf0272052410c814a80d7001c02b80390a2212ac5698435238d01961bd83010956481409b81610989018e00380630a96015c1014063800e018c02b83892dc20b9c109911e80c7001c1d391c9070a0042026d71b000f05240ab804d000e04ec15a810509421ac41c4801b028a0624b73830700ea05dc179834d0126051c031813f05ce084c30b90f7020208dc3a8808e80c70134003813b056a04143588157094201d4b7381770126051c1c48189060e006c31b82bb011e01940d340078daa0044026828b070a055c00386d50d06015c91b91c91082153c3bd8469045e4d8cb3e8176800f01340cc80070daa0042026c0630276055c0868683246e20fc90f804c80c7006c0a28157021a1acc34180f900c605dc1a68c57020a128420e806b013e051c050877b068e4d8c26785090a16081407c80a72f361f7c9878707266a4a2417140a7883a15442998393017a1e64a1287c10202189423340a18f2e1f64bc6851e813f1424250834d0d06157435f86750e261e5c3ec865b0ee202c4115406b82ae0414250868502ee006c08686b30d0601ac317808f028e231409487c52811023e2de94152d06501caed858480c7043400d81450d0a315c08280630a0e04dc04780a10aa214cc26584c525c202f41d183cb028e01d49ac933504fa1824109878b059e18dcaf58101013e063c62440a182ae0414086801b028a5e6c3ef930f0099023ea0384ca80c7006c09b8063280e091c694406398ae055c00d814500d618bc09b8685061a1a0c07c80632de616ac2e085bf00de023c1e880b52bd60e2c0c78f1d20b2457405081f1069e029a05ac22f026e043410c813f022e0a04316834b04265992047d1b523b21b9c8ed406b80360514082841d02ae128408686b304321a0c08081a70abe5f941ea876d027e06942d6863707161f243e2931d04c6207c2b6814680c718bc34296f30b561a6c35095eb022d013699a8074809712ac27285112f790126396874d00c500c634284f5044a00c4101868509ea0182018c0310d0a4c5c10186ed0c6a03c402d804b009213d402680cf21d62cca026d72928921a92025d317040600c402d80490d0a13d4173802d05ae294a018c0310d0a1a9c10186b7009500c602482030d0a1bb431a84f5262e571c1f883ef279200c4355967f1c921ea2024c6850406012402d86ed0c6a4c5c35b81130d4e012e29493d7236d012634286ed0c6a13d498b8aaf153e012409f8aa70a6a0794a0c819480931514a324037816a14cc071401d8312001e1c283070576001a006c69f006d001601c80c9000a1a7c8c34005819200148229105001a37f401a803901da058c34e918d04be0ffc02482dd003a16ec2b5822c8093097c07680350c8a1c6c1ff816300d621440478fe52316075c741400d80960124870816b1f3100168829045019200e40028f9904a20554024803901da00341278214801b37f400e90af04ae0032002d045007237f469280ed0192093c0fd801d04a20014788810f064a046c8c38163001a01348c183c52e65046e192811a800b03b4186815b000a00320fdc0c9208a00e4127832303f6094410a424f84be093a128c69d0d3e46341ff9186849f1a748c641fb9a4a0134025918321c20f140fd956f0b4214a210ac0ed061a0cc4788815b014d003601a830d00d61c3463e800d0ea63c4410a8331215d0506302814081630e441c9825703e215440588522849b) (ReplayFast.packedGroup 6 0x12e2568ad28093187c3e087d3282d01160ac948f07ee133c3e5402d80da0542014c00300ad002613482dd005a47ec9ef8029070a0aec0c4966b23f64e4c0048045029e03540f1404780ae010a020d07d1d3e3eec7fa8457113100de5b881e9153900ce11881e9151d00c60f780b2804b1aec032402180ae00e200fc0e3069a075200ec00700020074005800700ae004413489c90b2e00f200ec00b000e00840af8a7b13be00dc536400b80160b9c963828b010218dc00591fb04ca5b8415d801d0312053cb7e401d85160204005800702d2075c06a93e328f64f84b62400b804a007c00d82b5092600740ed800b23d61b948f3400b856a007c012801d03b6006c1c4849304ba002c89b401d8712009400d8081003a072c0194025804a0e1c0c482bb060e001c0b48069033d009615a8025003e001c00d803102ca073c04b82130c0a5a4440892bd00925e6c0e0403180360094003875b106a1f4c300801f07125b9c023803101a2274458c824880631804b488a9d153629c40118a62804b0ad400d8025070e00c2012c00702d212bc1c4811d004a06240df8ad2806318dc040828b006209940e5801c8063009400381690312012ca3d801d01ae014a012c031008e001c0128169003e1a1435d82e702ea01040b28097039e187c20e832b038601fc407818909e21eec0f996fc8083007c0038535153a0dec30f866b14c900ce15a801f0d7601040ed863705160aec0c48307009651ec00e80d7006501060238007009e010402682dd037a28bc3f48a2c8083001c02784930172011c00f835b00ee059408580d303560b7431b84a1112e062490381ef009651ec7eb80af019a01042a381251ded013e023800702d21a1402682d505ba06f402782130312025403e863700820c1c9e0863f0a01013e00382390eb6110441a882d106e1f043e992df0e0a5e6c4378152809b124c0c49137009700c4023800702d20b9c8fd82bb2d8e51ec9f0814f2d8a0354b7e4047ac2e012201bc6732d9100ce019800702d2320c1e1819f077a0262012c371000e009401b837506e617c4148830904ba016c0cf40378d0a00941b8800702d212bc02e8046804b006c2499184803f0a84173800705b600941c482b5000e5b9c0c483070c42040c19686730ce214d4333801e804b0e2415a801b2dce001c310802502e201dc0d49707069a0b7a012c007004a1cccc09849b2235009631080250d62107401b80f5007a09ec30280c3011a10e40f380bb025a58e4026403799ea43dc1a680e104f60502012c1d501b2038a010c001000d007e0178036803b0e1c0d74007803e0084028801b003a001c0258049004a2c6c1bb8b32804b007c010801b0092012c028801d000e00945ba85d52511009600f8021003601240258051003a001c1bb892b124e0092024c54b0091012e00d854b2dc2007400389db14ee020c9879335001e0126b80862f00950096003801d083a14d4a9586c70952129c41a882d05624b7c13f8283042d008600f802100ae4e4a010c01f0a2212ac02b80df04ea03ba00fc007009e00941c4868506b6007428d801b0a6a020c3bb80510d8e20d441687b725be01240bd81bf0792007c4bc897517962cfc51e806315e60bcc1a6864b0952129c458831917c6082c0109743003202445e1401f800e007429a86c7105a4b7c11e87e5003e202c58c8423166628cc576812505e60d342dc4051800e0154a36404f803a001c0278b8101064c3c51e9335167d013e012801b003a146c00387e9009e087405680211721013e00e80250036001c3f484a1009e2e8c0108bd30ce2172c599404f800e00741568b190ce2183402a828e804b00740038535004a092c5f54025803a001c3f4801d000e14d4012867101ca2f1c0108bfe804b015c00e851b000e14d49098bc7004200e48fb854f004a2e741bd80ab2ca20e1427490d0804b001c00e92130d8a20cc02b8d710942021c5af401d809e009415a800700ea015c01c801d01561fdc41f870106f60b9c035802d0ce61cd2027c04f004a062c35c8079000e12b4b9a950b150e08cc09b852b2c2a315c28385170992179c2fc85ef00e2026433b86870d2a1a64047945b044601442428059025601bcaaf8841044206c432587c702f2032c3f98109059a00b409c84d900c1013e0128075000e5cd45438c5700ae023c02780071886309c29c8ae2811f124c0039401178d013e56a867300f201d40038b81173a048434197350c161fec5ba402580f22f7c03a80a11712024c00d8bcf013e20d43fe8025154e123c5f9862f2dce023a012c0a11712024c04f88350ffa006c5e7868500f22f7c14580810c6e023c1e496b5032e0094027822f04820632047c093013e20cc3b988350f82006c5e7807917be01d457d82f3069a291c2e68bef0042023c5db882917e5024e5fb807917be001c0538afb0ce6024c41692090db5029e5fb80a1171201d403c8bdf0d06029c1c28aa7290620fc380809e814f028491c8b8880f35c6c05480a70956291c058807915f61a241e44079ae3602a45fb80a700ea001c33985f300f20b5494e8bce81635c6c02b823a8153029cb8d84ab00ea1a34b70970107922a9c3178afb17e6291c2b2871c814f5c6c5c480a180ea027c416921b266a291a03ac0751691024e00393830d862fbc3058092813f001c9c193d517de)))) (q (q (ReplayFast.packedGroup 5 0x5b84001801f002e13fc20680d12c1d000e0018038805b14e400d84370926000400580f72335009606d809b2381007e62b8057150e062c00f9615085e47aa00fc539001900660c5851b03c2077c0e68040802f14d400b80010eb620d43e980f70042010c30080190036007c58c82492d21007e17389d105490066000801701ee14d4010854b2351005e000851b0016015c114939301be144425598130e6601cc26240158d0a005400b805b2fb6000425a84930266019cab886a700321b9c241804b230900660cd8480802b0054103820d0302006c00f810a802b005c0068019034632b400b80190346074c10881c1001a14cc0db81ad00360e2c24981ab1a76000406380eb0eea1e2c3cc87db27b24d6c0bf817d0c96129c00a4019801a10643018019004a05cc9e085330c6e1f6c342801b071605c4169804903cd00960068019036a128420c86030d064f0429988970fb61f643ef92df240e1edc3e087c7261e1c1c3f180e9087e039c2a983fb0a16006c99a83d7028600d400081a928960d3402f83908033003430192d52781005e00c801709261a3435b854b23de45c434e8001095613fc272803f3026053403d401f853e025200cc01903b2006c0fb81ff02e20a7c01e4019869a003430196e10a96006c249801900020d340c1801f039235840ce4019adc21a3415b857d030607242f7828105b60ba411f80dc801b003402a813d03d60294003800b0462006c069829f01450036003802f001a015c00c400d806608c40068193005e01541bd83012dbe4f8c0168a2b03762a6413c829b10090036017805502a2003200cc02f00aa0024515400d805e0154595802f00aa00c441c8707105a4b7c419877b0ee62ee40068019004a2b9c339834d04560e4402c8ba72662194466c834680b30b540198231005e015494e8a98804b00cc0128230801b00bc02a8bb90066254c4ab882d25be1484405817b0842108c00682f905f65d0a006c02f00aa2ee40198231032219cc573837b287200340604033805e0d6c0238006806300bc02a81bb0d8d00be003800b0462180400d802f00665b8461e8019174214d43638083105a4c3c96f82ab101500be62b805900ba5f5c41b8705105a486c96f88330ee620d43e987c1001608c4000861f0c0200bc426882305ea2a4c0ed85e5083a515c122803080bb19cc000802f94c200bc4cb40598c0230f402c864b0ce60004a958adc80b35f5c41a87d30c0206f4b484055800e000402a80590ce627941398ab880b30b6402ac0070daa008405d92d9107e487c36a805700aa0024051405586f6028c99a823080a3124c8e0404fa06a03fa026c08b01e5) (ReplayFast.packedGroup 4 0xa427f833509ca12bc0a693fb2f6e00ec20083eb2d3218bc34e844b22e1004616d82a10002003c005804301ee0b9c152400f85420044001c0132fae20dc382882d24124b7c41a87d30f82003c001801f0c025a4416e803d25b20214448888d03b9004e00780130c02192ca9540138ce6000c00f808500022af413989ea801f000c00f800f00ae004c3398001001227aa009c00300ae007c007823b003e000c0078085002e5f5c416920925b24a9433d801301162ce200bc01f0006003c04280172fae20b490492d91659005e339800115d1004e3009411259e2d1a007c0170c0214d4363882d2412000c0108057001e0decbce8009007a4b644fa8a3700464a74234804d1481003e0018046800b007400740038002002c07b80030d0a006c002809b089e07d407e967904e21aa2002c039003e0014373838b006500160178003007200b4006801b006a1b940028013004e442c886910f0aa212bc81096210396306420480b680270b7412185352311001600f8031006a000c016800d0002006c00f910d000a17e4887800b0c0214d408c80370486187cb4895651022299c3348234800b442c01c86e50d6e18042258353220e00146ee83fb03da072c3ea81c7105e02248848f790026011201ac685003e5b8c019d1110063005c068402f8a96)) (q (ReplayFast.packedGroup 3 0x40018043253a004c00482d5025e0ce401e401d830e014cbce40178016015c00e801700222bac093806f003e10dc543854f085a47bc28c821b29b200aa00fc00b00ae005c24991c1070a010a00ec0170016011c00ac057095600041c296cb0a222b4c61c802480270024070400b8d0a005cb71838b0c6e0044009805b0016000400a80f72312461c8c28551206a026c82281cb27b9005634296e30716000c00580150022004c02d84af000203dc8c29189230e01fcb1085510cca013c82240178022000c00b80048027000cb708013002f0594100820f053e025a009c003001600542a586b70002060c0ec8f59069a) (q (ReplayFast.packedGroup 2 0x2c000800f00090006000800b00ae010c0c38017002606241c282bb003a0c1c00a80f10139000600580570002000c0068009025d0036005801309260934009800d0022180c249800b00ae014424c80190b5a037c2a7401b8016015c1ad80428017004c0054017802e004e00d800300ae087c00d80570036) (ReplayFast.packedGroup 0 0x70036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33660 : (runProg 6 (evenMask 217) (s33660,get4 s33660 0) p33660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h31 h32 h40 h47 h48 h64 h78 h79 h86 h91 h96 h106 h110 h112 h120 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33660 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R Z7402 u31 31),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R Z5096 u86 86) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1848 68),(R Z5864 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),(R Z6846 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4172 u86 86),(R Z7482 u64 64),(R u68 Z169 68)⟩,⟨(R u53 Z1038 53),Z5226,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2014,Z6214,Z2014,Z2014⟩,⟨(R u57 Z3014 57),(R Z6991 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4354 u91 91) u120 120),Z7641,(R u68 Z379 68)⟩,⟨(R u121 Z1268 121),Z5403,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,(R Z6478 u110 110),Z2239,Z2239⟩,⟨Z3331,(R Z7117 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4615,(R Z7732 u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨(R u78 Z1545 78),(R Z5555 u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2608 u122 122),Z6720,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3582,(R Z7232 u40 40),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3837,(R Z7424 u30 30),(R u65 Z25 65)⟩,⟨Z899,(R Z5130 u86 86),Z899,Z899⟩,⟨(R u53 Z1888 53),Z6010,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2810 53),(R (R Z6882 u47 47) u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4206,Z7510,(R u65 Z212 65)⟩,⟨Z1129,Z5266,Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z6310 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3098 124),(R Z7030 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z436,Z4398,(R Z7658 u31 31),Z436⟩,⟨Z1315,(R Z5443 u91 91),Z1315,Z1315⟩,⟨(R Z2318 u47 47),(R Z6530 u64 64),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3380,(R Z7143 u31 31),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z683 78),Z4676,(R (R (R Z7758 u30 30) u40 40) u64 64),(R u78 Z683 78)⟩,⟨(R u65 Z1692 65),Z5655,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,Z6757,Z2659,Z2659⟩,⟨Z3632,(R Z7255 u30 30),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3883,Z7442,(R u68 (R u65 Z64 65) 68)⟩,⟨Z956,(R Z5164 u86 86),Z956,Z956⟩,⟨(R Z1946 u40 40),(R Z6078 u40 40),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z6931 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R Z277 u86 86),Z4250,(R Z7546 u40 40),(R Z277 u86 86)⟩,⟨Z1167,(R Z5322 u91 91),Z1167,Z1167⟩,⟨(R u106 Z2177 106),(R Z6366 u31 31),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3179 u64 64),Z7069,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),Z4482,Z7680,(R Z515 u15 15)⟩,⟨Z1349,(R Z5479 u91 91),Z1349,Z1349⟩,⟨Z2441,(R Z6594 u31 31),Z2441,Z2441⟩,⟨Z3430,(R Z7170 u47 47),Z3430,Z3430⟩⟩,⟨⟨(R u79 Z735 79),(R Z4718 u120 120),(R (R (R Z7786 u31 31) u40 40) u64 64),(R u79 Z735 79)⟩,⟨Z1744,Z5697,Z1744,Z1744⟩,⟨(R u124 Z2701 124),(R Z6787 u40 40),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3684,(R (R Z7287 u47 47) u110 110),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4142 u86 86),(R (R Z7460 u31 31) u64 64),(R u4 Z153 4)⟩,⟨(R u4 Z990 4),Z5196,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1976 u110 110),Z6138,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2938 121),(R Z6965 u40 40),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z334,(R Z4300 u120 120),(R (R Z7588 u30 30) u31 31),Z334⟩,⟨(R u32 Z1202 32),Z5358,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2219,(R Z6425 u40 40),Z2219,Z2219⟩,⟨Z3243,Z7090,Z3243,Z3243⟩⟩,⟨⟨(R u4 Z563 4),(R Z4538 u120 120),(R (R Z7704 u31 31) u64 64),(R u4 Z563 4)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5521,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6661 u40 40) u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3528,Z7197,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5073 u86 86) u91 91),(R (R Z7834 u40 40) u47 47),(R u79 Z751 79)⟩,⟨Z1799,Z5795,Z1799,Z1799⟩,⟨(R u117 Z2737 117),Z6821,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3756,Z7351,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3803,Z7406,(R u1 Z11 1)⟩,⟨Z864,(R (R Z5101 u86 86) u91 91),Z864,Z864⟩,⟨(R u68 Z1857 68),Z5958,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2760 53),(R (R Z6855 u31 31) u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4182 u86 86),(R (R Z7487 u47 47) u64 64),(R u68 Z173 68)⟩,⟨(R u117 Z1062 117),(R Z5231 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2026,(R Z6230 u64 64),Z2026,Z2026⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6999 u30 30),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4363 u91 91),(R Z7645 u30 30),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z5410,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2247 48),(R Z6489 u64 64),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3341,Z7123,Z3341,Z3341⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4626,(R (R (R Z7737 u30 30) u31 31) u110 110),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u79 Z1595 79),(R Z5562 u120 120),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2613,Z6729,Z2613,Z2613⟩,⟨Z3593,Z7236,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,Z7429,(R u65 Z29 65)⟩,⟨Z914,(R Z5136 u86 86),Z914,Z914⟩,⟨(R u117 Z1905 117),(R Z6026 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2820 53),Z6899,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4222,(R Z7516 u40 40),(R u65 Z219 65)⟩,⟨Z1141,Z5290,Z1141,Z1141⟩,⟨(R u57 Z2102 57),Z6322,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 (R Z3102 u122 122) 124),(R Z7036 u64 64),(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4406 u120 120),Z7665,(R (R Z465 u14 14) u42 42)⟩,⟨Z1320,(R Z5452 u91 91),Z1320,Z1320⟩,⟨(R Z2342 u110 110),(R Z6542 u30 30),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3386,Z7156,Z3386,Z3386⟩⟩,⟨⟨(R u78 Z690 78),Z4690,(R (R (R Z7763 u30 30) u47 47) u110 110),(R u78 Z690 78)⟩,⟨Z1706,Z5672,Z1706,Z1706⟩,⟨Z2663,(R Z6763 u64 64),Z2663,Z2663⟩,⟨Z3639,(R Z7263 u31 31),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4122 u86 86),(R (R Z7447 u30 30) u40 40),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z968 u91 91),(R Z5170 u86 86),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1950 u40 40),Z6094,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z2916 57),(R Z6937 u31 31),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z303 u15 15),Z4258,(R Z7555 u40 40),(R Z303 u15 15)⟩,⟨Z1176,Z5328,Z1176,Z1176⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6378 u40 40),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R Z3183 u30 30),(R Z7073 u31 31),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z523,(R Z4500 u120 120),(R (R Z7684 u64 64) u110 110),Z523⟩,⟨(R Z1367 u31 31),(R (R Z5484 u91 91) u120 120),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u79 Z2445 79),(R Z6614 u110 110),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3446,Z7181,Z3446,Z3446⟩⟩,⟨⟨(R u79 Z739 79),(R Z5057 u86 86),(R (R (R Z7795 u31 31) u47 47) u64 64),(R u79 Z739 79)⟩,⟨(R u106 Z1752 106),Z5707,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2721 53),(R Z6792 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3721,(R Z7298 u31 31),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4148 u86 86),Z7466,(R u4 Z157 4)⟩,⟨(R u68 Z1006 68),(R Z5204 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2000 u40 40),Z6162,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u121 Z2942 121),(R Z6973 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4312,(R Z7603 u31 31),(R u4 Z345 4)⟩,⟨(R (R Z1231 u86 86) u120 120),Z5365,(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2224,(R Z6446 u64 64),Z2224,Z2224⟩,⟨Z3256,(R Z7101 u40 40),Z3256,Z3256⟩⟩,⟨⟨(R u68 Z577 68),Z4550,(R Z7712 u40 40),(R u68 Z577 68)⟩,⟨Z1476,(R Z5528 u120 120),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6672 u40 40) u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3538,Z7204,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z755 79),(R Z5079 u86 86),(R (R Z7838 u40 40) u110 110),(R u79 Z755 79)⟩,⟨Z1813,(R Z5812 u120 120),Z1813,Z1813⟩,⟨(R u117 Z2741 117),(R Z6826 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3761,(R (R Z7361 u30 30) u64 64),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,(R Z7413 u30 30),(R u1 Z15 1)⟩,⟨Z879,(R Z5107 u86 86),Z879,Z879⟩,⟨(R u68 Z1863 68),Z5974,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2784 117),(R Z6869 u40 40),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4187 u86 86),Z7501,(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),Z5249,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2060,(R Z6282 u47 47),Z2060,Z2060⟩,⟨(R u124 Z3083 124),(R (R Z7008 u31 31) u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u65 Z418 65),Z4373,(R (R Z7649 u30 30) u47 47),(R u65 Z418 65)⟩,⟨Z1302,(R Z5419 u91 91),Z1302,Z1302⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z6498 u31 31),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3355,(R (R Z7128 u30 30) u31 31),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z634 78),(R Z4634 u120 120),(R (R Z7742 u30 30) u40 40),(R u78 Z634 78)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z5573 u120 120),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2634,(R Z6742 u40 40),Z2634,Z2634⟩,⟨Z3613,(R Z7242 u40 40),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R Z7433 u64 64),(R u65 Z33 65)⟩,⟨Z922,(R Z5142 u86 86),Z922,Z922⟩,⟨(R u117 Z1913 117),Z6042,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2844 117),Z6906,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4234,(R (R Z7525 u30 30) u40 40),(R Z249 u14 14)⟩,⟨(R Z1154 u31 31),(R Z5308 u120 120),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6338 u47 47),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7047 u40 40),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4416,Z7671,(R u106 Z476 106)⟩,⟨Z1328,(R Z5459 u91 91),Z1328,Z1328⟩,⟨Z2347,(R Z6562 u30 30),Z2347,Z2347⟩,⟨Z3417,(R (R Z7160 u40 40) u47 47),Z3417,Z3417⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4696 u120 120),(R (R Z7770 u31 31) u40 40),(R (R u78 Z700 78) u110 110)⟩,⟨Z1724,Z5679,Z1724,Z1724⟩,⟨Z2669,Z6768,Z2669,Z2669⟩,⟨Z3647,(R Z7272 u40 40),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4127 u86 86),(R (R Z7452 u30 30) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),(R Z5182 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1962,(R Z6100 u64 64),Z1962,Z1962⟩,⟨(R u57 Z2921 57),(R Z6945 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z315 79),Z4268,(R (R Z7563 u64 64) u110 110),(R u79 Z315 79)⟩,⟨Z1180,Z5334,Z1180,Z1180⟩,⟨Z2204,(R Z6398 u64 64),Z2204,Z2204⟩,⟨(R (R Z3207 u110 110) u122 122),Z7077,(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨Z546,Z4508,(R (R Z7688 u30 30) u31 31),Z546⟩,⟨(R u32 Z1406 32),(R (R Z5495 u91 91) u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u48 Z2467 48),Z6634,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3493,Z7189,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z743 79),(R Z5062 u86 86),(R Z7818 u40 40),(R u79 Z743 79)⟩,⟨Z1770,Z5730,Z1770,Z1770⟩,⟨(R u53 Z2725 53),(R Z6800 u40 40),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3729,Z7330,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4156 u86 86),Z7472,(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),(R Z5211 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2005,Z6174,Z2005,Z2005⟩,⟨(R u57 Z2951 57),(R Z6978 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4328 u91 91),(R (R Z7627 u47 47) u110 110),(R u68 Z365 68)⟩,⟨Z1235,Z5372,Z1235,Z1235⟩,⟨Z2230,(R Z6454 u30 30),Z2230,Z2230⟩,⟨Z3261,(R Z7108 u30 30),Z3261,Z3261⟩⟩,⟨⟨(R u68 Z586 68),Z4598,(R (R Z7720 u40 40) u47 47),(R u68 Z586 68)⟩,⟨Z1495,Z5534,Z1495,Z1495⟩,⟨Z2581,(R (R Z6697 u64 64) u110 110),Z2581,Z2581⟩,⟨Z3563,Z7220,Z3563,Z3563⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R (R Z5084 u86 86) u120 120),(R (R Z7842 u40 40) u64 64),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1817,Z5827,Z1817,Z1817⟩,⟨(R u117 Z2745 117),Z6831,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3776,(R (R Z7385 u40 40) u47 47),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R Z7417 u40 40),(R u65 Z21 65)⟩,⟨Z888,(R Z5113 u86 86),Z888,Z888⟩,⟨(R u53 Z1879 53),(R Z5994 u31 31),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2806,(R (R Z6873 u40 40) u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z202 65),(R Z4194 u91 91),(R Z7506 u40 40),(R u65 Z202 65)⟩,⟨Z1088,Z5257,Z1088,Z1088⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6292 u64 64),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u124 Z3088 124),(R Z7022 u40 40),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u65 Z427 65),Z4380,(R Z7653 u31 31),(R u65 Z427 65)⟩,⟨(R Z1310 u30 30),(R Z5426 u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6514,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3373,(R (R Z7136 u30 30) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z641 79),Z4643,(R (R Z7754 u30 30) u40 40),(R u79 Z641 79)⟩,⟨Z1659,Z5580,Z1659,Z1659⟩,⟨Z2647,Z6748,Z2647,Z2647⟩,⟨Z3617,(R (R Z7248 u30 30) u31 31),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3879,Z7437,(R u4 (R u1 Z38 1) 4)⟩,⟨Z940,(R Z5157 u86 86),Z940,Z940⟩,⟨Z1931,Z6058,Z1931,Z1931⟩,⟨(R u117 Z2848 117),(R Z6916 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4245,(R (R Z7533 u31 31) u40 40),(R Z254 u14 14)⟩,⟨Z1161,(R Z5315 u91 91),Z1161,Z1161⟩,⟨(R u121 Z2126 121),Z6350,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7062 u40 40),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z493,Z4472,(R (R Z7675 u40 40) u47 47),Z493⟩,⟨(R Z1338 u122 122),(R Z5473 u91 91),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u48 Z2362 48),(R Z6574 u31 31),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3424,Z7165,Z3424,Z3424⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4713 u120 120),(R (R Z7782 u31 31) u40 40),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1737 u42 42),Z5686,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2690 u60 60),(R Z6783 u30 30),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3677,(R (R Z7280 u40 40) u47 47),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4133 u86 86),(R Z7456 u31 31),(R u4 Z145 4)⟩,⟨(R u4 Z984 4),(R (R Z5189 u86 86) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1971 u110 110),Z6118,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2928 57),Z6957,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z322 79),Z4294,(R Z7572 u40 40),(R u79 Z322 79)⟩,⟨Z1186,Z5339,Z1186,Z1186⟩,⟨(R Z2212 u47 47),(R Z6410 u30 30),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3233 u31 31) u64 64),Z7083,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4512,(R (R Z7696 u30 30) u64 64),(R u4 Z555 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5501 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64),(R Z6650 u64 64),(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64)⟩,⟨Z3501,(R Z7193 u31 31),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z747 79),(R Z5068 u86 86),(R Z7824 u47 47),(R u79 Z747 79)⟩,⟨Z1788,(R Z5748 u120 120),Z1788,Z1788⟩,⟨(R u53 Z2731 53),Z6816,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3737,Z7341,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4160 u86 86),(R (R Z7476 u40 40) u47 47),(R u68 Z165 68)⟩,⟨Z1023,(R Z5220 u91 91),Z1023,Z1023⟩,⟨Z2010,Z6190,Z2010,Z2010⟩,⟨(R u57 Z3010 57),Z6984,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4340 u91 91),Z7635,(R u68 Z372 68)⟩,⟨(R u57 Z1250 57),Z5391,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2235,(R Z6469 u40 40),Z2235,Z2235⟩,⟨Z3317,Z7113,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z592 68),(R Z4607 u120 120),(R Z7728 u110 110),(R u68 Z592 68)⟩,⟨Z1499,Z5541,Z1499,Z1499⟩,⟨Z2599,(R (R Z6708 u47 47) u64 64),Z2599,Z2599⟩,⟨Z3574,(R Z7228 u30 30),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5090 u86 86) u91 91),(R (R Z7852 u47 47) u64 64),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),Z5837,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),Z6837,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3786,Z7398,Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3797,Z7403,(R u1 Z8 1)⟩,⟨(R u65 Z851 65),(R (R Z5097 u86 86) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1851 68),(R Z5865 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2756 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4173 u86 86) u120 120),(R (R Z7483 u47 47) u110 110),(R u68 Z170 68)⟩,⟨(R u53 Z1039 53),Z5227,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2021,(R Z6222 u47 47),Z2021,Z2021⟩,⟨(R u57 Z3015 57),(R (R Z6992 u30 30) u31 31),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z384,(R (R Z4356 u91 91) u120 120),(R Z7642 u64 64),Z384⟩,⟨(R u121 Z1270 121),(R Z5404 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2240,(R Z6481 u47 47),Z2240,Z2240⟩,⟨Z3335,(R Z7119 u31 31),Z3335,Z3335⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4616,(R (R Z7734 u30 30) u31 31),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5557,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2609,(R Z6721 u30 30),Z2609,Z2609⟩,⟨Z3586,Z7233,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3841,(R Z7425 u31 31),(R u65 Z26 65)⟩,⟨Z905,(R Z5132 u86 86),Z905,Z905⟩,⟨(R u53 Z1891 53),(R Z6014 u110 110),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2817 53),(R Z6883 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4208,(R Z7511 u64 64),(R u65 Z213 65)⟩,⟨Z1130,(R Z5281 u120 120),Z1130,Z1130⟩,⟨(R u57 Z2097 57),(R Z6314 u31 31),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u124 (R Z3099 u122 122) 124),(R (R Z7031 u47 47) u110 110),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨Z440,Z4400,(R (R Z7659 u31 31) u64 64),Z440⟩,⟨Z1316,(R Z5445 u91 91),Z1316,Z1316⟩,⟨(R Z2319 u47 47),(R Z6532 u64 64),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3382,Z7150,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z684 78),(R Z4678 u120 120),(R (R Z7759 u30 30) u110 110),(R u78 Z684 78)⟩,⟨(R u65 Z1694 65),(R Z5659 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2660,(R Z6758 u40 40),Z2660,Z2660⟩,⟨Z3633,(R (R Z7256 u30 30) u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3884,(R Z7443 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z964 u91 91),(R Z5166 u86 86),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1947 u40 40),Z6082,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2884 u40 40) u64 64),Z6932,(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨Z281,Z4252,(R Z7551 u64 64),Z281⟩,⟨Z1169,(R (R Z5323 u91 91) u120 120),Z1169,Z1169⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6370,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7070,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z517,Z4484,(R Z7681 u64 64),Z517⟩,⟨(R Z1362 u31 31),(R Z5480 u91 91),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u79 Z2442 79),Z6602,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3441,(R Z7172 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u79 Z736 79),(R Z4720 u120 120),(R (R Z7790 u31 31) u64 64),(R u79 Z736 79)⟩,⟨(R u106 Z1746 106),(R Z5698 u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u124 Z2706 124),Z6788,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3686,(R Z7290 u47 47),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4143 u86 86),Z7461,(R u4 Z154 4)⟩,⟨(R u68 Z999 68),Z5197,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1977,Z6142,Z1977,Z1977⟩,⟨(R u121 Z2939 121),(R Z6970 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4306,(R Z7595 u30 30),(R u4 Z335 4)⟩,⟨Z1205,(R Z5359 u120 120),Z1205,Z1205⟩,⟨Z2220,(R Z6426 u40 40),Z2220,Z2220⟩,⟨Z3244,(R Z7091 u110 110),Z3244,Z3244⟩⟩,⟨⟨(R u4 Z564 4),(R Z4540 u120 120),(R Z7706 u40 40),(R u4 Z564 4)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5523,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6662 u40 40) u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3530,(R Z7198 u110 110),Z3530,Z3530⟩⟩,⟨⟨(R u79 Z752 79),(R Z5074 u86 86),(R Z7835 u40 40),(R u79 Z752 79)⟩,⟨Z1803,(R Z5803 u120 120),Z1803,Z1803⟩,⟨(R u117 Z2738 117),Z6822,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3758,(R Z7352 u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,Z7409,(R u1 Z12 1)⟩,⟨Z869,(R Z5103 u86 86),Z869,Z869⟩,⟨(R u68 Z1859 68),Z5962,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2761 53),(R Z6862 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4184 u86 86),(R Z7488 u64 64),(R u68 Z174 68)⟩,⟨(R u117 Z1064 117),Z5233,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2027,Z6262,Z2027,Z2027⟩,⟨(R u121 Z3036 121),(R (R Z7000 u30 30) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4364 u91 91),(R (R Z7646 u30 30) u40 40),(R u1 Z398 1)⟩,⟨(R Z1282 u91 91),Z5411,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u48 Z2249 48),(R Z6490 u64 64),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3351,(R Z7125 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4628,(R (R (R Z7738 u30 30) u31 31) u47 47),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u79 Z1599 79),Z5564,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2623,(R Z6730 u64 64),Z2623,Z2623⟩,⟨Z3594,(R Z7237 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R Z7430 u110 110),(R u65 Z30 65)⟩,⟨(R Z915 u86 86),(R Z5137 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u117 Z1907 117),(R Z6028 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2821 53),(R Z6900 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z225,Z4224,(R Z7518 u110 110),Z225⟩,⟨(R Z1150 u31 31),(R Z5299 u120 120),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6326 u40 40),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u124 (R Z3104 u122 122) 124),Z7038,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4407 u120 120),(R Z7666 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨Z1322,(R Z5453 u91 91),Z1322,Z1322⟩,⟨(R Z2344 u110 110),(R (R Z6546 u30 30) u40 40),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3412,(R Z7157 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z692 78),Z4692,(R (R (R Z7765 u30 30) u64 64) u110 110),(R u78 Z692 78)⟩,⟨Z1712,Z5674,Z1712,Z1712⟩,⟨Z2665,Z6764,Z2665,Z2665⟩,⟨Z3641,(R (R Z7264 u31 31) u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4124 u86 86),(R (R Z7449 u30 30) u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z969 u91 91),(R Z5171 u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1951,(R Z6097 u64 64),Z1951,Z1951⟩,⟨(R u57 Z2917 57),Z6938,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z304,Z4260,(R (R Z7556 u40 40) u64 64),Z304⟩,⟨Z1177,Z5329,Z1177,Z1177⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6386 u110 110),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3199,Z7074,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z526 79),Z4505,(R Z7685 u47 47),(R u79 Z526 79)⟩,⟨Z1394,(R Z5486 u91 91),Z1394,Z1394⟩,⟨(R u79 Z2446 79),(R Z6618 u47 47),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3488,(R Z7182 u40 40),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z5058 u86 86) u91 91),(R Z7802 u64 64),(R u79 Z740 79)⟩,⟨(R u106 Z1755 106),(R Z5721 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2722 53),Z6794,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3725,(R Z7314 u40 40),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4153 u86 86),(R Z7467 u64 64),(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),Z5206,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2001 u40 40) u47 47),Z6164,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u121 Z2943 121),Z6974,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4314 u91 91),(R (R Z7604 u31 31) u64 64),(R u4 Z346 4)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z5368,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2225,(R Z6448 u64 64),Z2225,Z2225⟩,⟨Z3258,Z7102,Z3258,Z3258⟩⟩,⟨⟨(R u68 Z580 68),Z4552,Z7716,(R u68 Z580 68)⟩,⟨Z1479,Z5530,Z1479,Z1479⟩,⟨Z2560,(R Z6678 u47 47),Z2560,Z2560⟩,⟨Z3539,(R Z7209 u40 40),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z756 79),(R Z5080 u86 86),(R (R (R Z7839 u40 40) u64 64) u110 110),(R u79 Z756 79)⟩,⟨Z1814,(R Z5813 u120 120),Z1814,Z1814⟩,⟨(R u117 Z2742 117),Z6827,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3762,(R Z7368 u31 31),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3828,(R Z7414 u31 31),(R u1 Z16 1)⟩,⟨Z882,(R Z5109 u86 86),Z882,Z882⟩,⟨(R u68 Z1864 68),Z5978,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2785 117),(R (R Z6870 u40 40) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4188 u86 86),(R Z7502 u30 30),(R u1 Z182 1)⟩,⟨(R Z1070 u86 86),Z5250,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2077 u112 112) u120 120),Z6286,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u124 Z3084 124),(R Z7015 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u65 Z421 65),Z4374,(R Z7650 u30 30),(R u65 Z421 65)⟩,⟨Z1303,(R Z5420 u91 91),Z1303,Z1303⟩,⟨(R u124 Z2276 124),Z6502,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3357,(R (R Z7131 u30 30) u40 40),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z635 78),(R Z4636 u120 120),(R (R Z7747 u30 30) u64 64),(R u78 Z635 78)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5576,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2635,Z6743,Z2635,Z2635⟩,⟨Z3614,(R Z7244 u110 110),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R Z7434 u30 30),(R u65 Z34 65)⟩,⟨Z928,(R (R Z5144 u86 86) u120 120),Z928,Z928⟩,⟨(R u117 Z1914 117),Z6046,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2845 117),Z6909,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4236,(R (R Z7527 u30 30) u110 110),(R Z250 u14 14)⟩,⟨Z1156,(R Z5309 u120 120),Z1156,Z1156⟩,⟨(R u121 Z2121 121),Z6342,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7048,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4418,(R Z7672 u64 64),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1331,(R (R Z5460 u91 91) u120 120),Z1331,Z1331⟩,⟨(R u48 Z2350 48),(R (R Z6566 u30 30) u64 64),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3418,(R Z7161 u40 40),Z3418,Z3418⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4702,(R (R Z7776 u31 31) u40 40),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1734 u42 42),Z5681,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2672,Z6779,Z2672,Z2672⟩,⟨Z3651,(R Z7275 u47 47),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4128 u86 86),(R Z7453 u31 31),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z5183 u86 86) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1963,Z6102,Z1963,Z1963⟩,⟨(R u57 Z2922 57),Z6948,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z316 79),Z4284,(R Z7566 u64 64),(R u79 Z316 79)⟩,⟨Z1181,Z5335,Z1181,Z1181⟩,⟨Z2209,(R Z6400 u64 64),Z2209,Z2209⟩,⟨(R (R Z3209 u110 110) u122 122),(R Z7079 u47 47),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R u4 Z548 4),Z4509,(R Z7689 u30 30),(R u4 Z548 4)⟩,⟨(R Z1418 u60 60),(R Z5497 u91 91),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64),(R Z6638 u110 110),(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64)⟩,⟨Z3495,Z7190,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z744 79),(R Z5064 u86 86),(R (R Z7819 u40 40) u110 110),(R u79 Z744 79)⟩,⟨Z1773,(R Z5739 u120 120),Z1773,Z1773⟩,⟨(R u53 Z2726 53),(R Z6803 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3732,(R Z7333 u30 30),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4157 u86 86),(R Z7473 u64 64),(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),(R Z5216 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2007,Z6178,Z2007,Z2007⟩,⟨(R u57 Z2953 57),(R Z6979 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4334 u91 91),(R (R Z7631 u47 47) u64 64),(R u68 Z366 68)⟩,⟨(R u57 Z1239 57),(R Z5386 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2232,(R Z6456 u30 30),Z2232,Z2232⟩,⟨Z3263,(R Z7109 u31 31),Z3263,Z3263⟩⟩,⟨⟨(R u68 Z587 68),Z4602,(R Z7721 u40 40),(R u68 Z587 68)⟩,⟨Z1496,Z5537,Z1496,Z1496⟩,⟨Z2582,(R (R Z6698 u64 64) u110 110),Z2582,Z2582⟩,⟨Z3566,(R Z7224 u47 47),Z3566,Z3566⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z5086 u86 86),(R (R Z7847 u47 47) u64 64),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1818,(R Z5828 u120 120),Z1818,Z1818⟩,⟨(R u117 Z2747 117),Z6832,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3778,(R Z7386 u40 40),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,Z7421,(R u65 Z22 65)⟩,⟨Z889,(R Z5114 u86 86),Z889,Z889⟩,⟨(R u53 Z1883 53),Z5998,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2807 53),Z6876,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4196 u91 91),Z7507,(R u65 Z206 65)⟩,⟨(R Z1098 u30 30),Z5259,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2081 u112 112) u120 120),Z6294,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u124 Z3095 124),(R (R Z7023 u40 40) u110 110),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u65 Z428 65),Z4388,(R (R Z7654 u31 31) u40 40),(R u65 Z428 65)⟩,⟨(R Z1311 u30 30),(R (R Z5427 u91 91) u120 120),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2295,(R Z6518 u110 110),Z2295,Z2295⟩,⟨Z3375,(R (R Z7139 u31 31) u40 40),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z679 78),Z4644,(R (R (R Z7755 u30 30) u40 40) u110 110),(R u78 Z679 78)⟩,⟨(R u1 Z1663 1),(R Z5582 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2648,Z6749,Z2648,Z2648⟩,⟨Z3619,(R (R Z7251 u30 30) u40 40),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3880,(R Z7438 u40 40),(R u4 (R u1 Z39 1) 4)⟩,⟨Z941,(R Z5159 u86 86),Z941,Z941⟩,⟨Z1933,Z6070,Z1933,Z1933⟩,⟨Z2872,Z6919,Z2872,Z2872⟩⟩,⟨⟨(R u78 Z256 78),Z4246,(R Z7540 u40 40),(R u78 Z256 78)⟩,⟨Z1163,(R Z5318 u91 91),Z1163,Z1163⟩,⟨(R u121 Z2128 121),Z6354,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7066,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z503,Z4477,(R Z7676 u40 40),Z503⟩,⟨(R Z1339 u122 122),(R Z5475 u91 91),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2438,(R (R Z6577 u31 31) u40 40),Z2438,Z2438⟩,⟨Z3425,(R Z7166 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u79 Z732 79),(R Z4714 u120 120),(R (R (R Z7783 u31 31) u40 40) u110 110),(R u79 Z732 79)⟩,⟨(R Z1738 u42 42),Z5693,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2692 u60 60),(R Z6784 u31 31),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3680,(R (R Z7282 u40 40) u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4134 u86 86),(R (R Z7457 u31 31) u110 110),(R u4 Z147 4)⟩,⟨(R u4 Z986 4),(R Z5192 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1972 u110 110),Z6122,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2929 57),(R Z6958 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z323,Z4296,Z7576,Z323⟩,⟨(R u32 Z1191 32),Z5354,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2215 u47 47),(R Z6414 u31 31),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),Z7084,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4520,(R (R Z7699 u31 31) u40 40),(R u4 Z557 4)⟩,⟨Z1447,(R Z5502 u91 91),Z1447,Z1447⟩,⟨Z2507,(R Z6654 u40 40),Z2507,Z2507⟩,⟨Z3503,Z7194,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5069 u86 86) u120 120),(R Z7826 u64 64),(R u79 Z748 79)⟩,⟨Z1789,(R Z5749 u120 120),Z1789,Z1789⟩,⟨(R u53 Z2732 53),Z6818,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3738,(R Z7342 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4165 u86 86),(R Z7477 u40 40),(R u68 Z166 68)⟩,⟨(R u53 Z1027 53),(R Z5221 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2011,Z6202,Z2011,Z2011⟩,⟨(R u57 Z3011 57),(R Z6988 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4346 u91 91),(R Z7637 u40 40),(R u68 Z373 68)⟩,⟨(R u57 Z1251 57),(R Z5393 u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2236,(R Z6470 u40 40),Z2236,Z2236⟩,⟨Z3319,(R Z7114 u110 110),Z3319,Z3319⟩⟩,⟨⟨Z599,(R Z4608 u120 120),(R (R Z7729 u64 64) u110 110),Z599⟩,⟨(R u78 Z1532 78),Z5551,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2602,(R Z6710 u64 64),Z2602,Z2602⟩,⟨Z3575,(R Z7229 u31 31),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5091 u86 86) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1833 4),Z5856,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2752 117),(R Z6838 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3787,Z7399,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3799,Z7404,(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5098 u86 86) u91 91) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1853 68),(R Z5871 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2757 53),(R (R Z6850 u31 31) u40 40),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4174 u86 86) u120 120),(R (R Z7485 u64 64) u110 110),(R u68 Z171 68)⟩,⟨(R u53 Z1041 53),Z5229,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2024,(R Z6224 u47 47),Z2024,Z2024⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R Z6995 u30 30) u40 40),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z387,(R Z4361 u91 91),(R (R Z7643 u30 30) u31 31),Z387⟩,⟨(R u121 Z1271 121),Z5407,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,(R Z6482 u47 47),Z2241,Z2241⟩,⟨Z3337,Z7120,Z3337,Z3337⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4618,(R (R (R Z7735 u30 30) u31 31) u40 40),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u79 Z1593 79),Z5558,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2610 u122 122),(R Z6725 u40 40),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3589,(R Z7234 u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,Z7426,(R u65 Z27 65)⟩,⟨(R Z911 u86 86),(R Z5133 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 Z1900 117),(R Z6018 u47 47),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2818 53),Z6886,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4210,(R Z7512 u30 30),(R u65 Z214 65)⟩,⟨Z1132,Z5283,Z1132,Z1132⟩,⟨(R u57 Z2099 57),(R Z6316 u31 31),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u124 (R Z3100 u122 122) 124),(R (R Z7033 u64 64) u110 110),(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4402,Z7660,(R (R Z462 u14 14) u42 42)⟩,⟨Z1317,(R Z5448 u91 91),Z1317,Z1317⟩,⟨(R Z2321 u47 47),(R (R Z6536 u30 30) u31 31),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3384,(R Z7151 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z686 78),Z4686,(R (R Z7760 u30 30) u47 47),(R u78 Z686 78)⟩,⟨(R u65 Z1698 65),Z5661,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,(R Z6761 u47 47),Z2661,Z2661⟩,⟨Z3635,(R (R Z7259 u31 31) u40 40),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R (R Z7444 u30 30) u31 31),Z88⟩,⟨Z966,(R Z5167 u86 86),Z966,Z966⟩,⟨(R Z1948 u40 40),(R Z6086 u110 110),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2885 u40 40) u64 64),Z6934,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨Z291,(R Z4254 u91 91),(R Z7552 u40 40),Z291⟩,⟨Z1172,(R Z5325 u91 91),Z1172,Z1172⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6374,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7071,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z518 u15 15),Z4490,(R (R Z7682 u47 47) u110 110),(R Z518 u15 15)⟩,⟨(R Z1363 u31 31),(R Z5482 u91 91),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u79 Z2443 79),(R Z6606 u40 40),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3443,Z7174,Z3443,Z3443⟩⟩,⟨⟨(R u79 Z737 79),Z4730,(R (R (R Z7791 u31 31) u47 47) u110 110),(R u79 Z737 79)⟩,⟨(R u106 Z1749 106),(R Z5703 u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u124 Z2707 124),(R Z6790 u47 47),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3718,(R (R Z7291 u47 47) u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4144 u86 86),(R Z7462 u40 40),(R u4 Z155 4)⟩,⟨(R u68 Z1002 68),Z5200,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1990,(R Z6146 u40 40),Z1990,Z1990⟩,⟨(R u121 Z2940 121),Z6971,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4308,(R (R Z7596 u30 30) u64 64),(R u4 Z339 4)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5361,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2221,(R Z6438 u47 47),Z2221,Z2221⟩,⟨Z3245,Z7093,Z3245,Z3245⟩⟩,⟨⟨(R u4 Z566 4),Z4546,Z7710,(R u4 Z566 4)⟩,⟨(R Z1472 u30 30),Z5524,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6666 u40 40),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3531,Z7200,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z753 79),(R Z5076 u86 86),(R (R Z7836 u40 40) u64 64),(R u79 Z753 79)⟩,⟨Z1805,Z5806,Z1805,Z1805⟩,⟨(R u117 Z2739 117),(R Z6823 u40 40),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3759,(R (R Z7353 u30 30) u31 31),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R Z7410 u64 64),(R u1 Z13 1)⟩,⟨Z873,(R Z5104 u86 86),Z873,Z873⟩,⟨(R u68 Z1860 68),Z5966,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2762 53),Z6867,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z175,(R Z4185 u86 86),Z7490,Z175⟩,⟨(R u117 Z1065 117),Z5234,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2028,Z6266,Z2028,Z2028⟩,⟨(R u121 Z3037 121),(R (R Z7003 u31 31) u40 40),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4366 u91 91),(R Z7647 u30 30),(R u1 Z405 1)⟩,⟨Z1288,(R Z5413 u120 120),Z1288,Z1288⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6492 u64 64),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3352,Z7126,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z632 78),Z4630,(R (R Z7739 u30 30) u31 31),(R u78 Z632 78)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5565,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2632,Z6733,Z2632,Z2632⟩,⟨Z3595,(R Z7238 u30 30),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R Z7431 u47 47),(R u65 Z31 65)⟩,⟨(R Z916 u86 86),(R Z5139 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 Z1909 117),Z6030,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2822 53),Z6902,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z228,Z4230,Z7520,Z228⟩,⟨(R Z1151 u31 31),Z5302,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6330,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7041,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4408 u120 120),(R Z7667 u40 40),(R u78 Z472 78)⟩,⟨Z1325,(R Z5456 u91 91),Z1325,Z1325⟩,⟨(R Z2345 u110 110),(R (R Z6554 u30 30) u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3413,(R Z7158 u40 40),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z695 78),(R Z4694 u120 120),(R (R (R Z7767 u30 30) u47 47) u64 64),(R u78 Z695 78)⟩,⟨Z1713,(R Z5676 u120 120),Z1713,Z1713⟩,⟨Z2666,Z6766,Z2666,Z2666⟩,⟨Z3642,(R Z7266 u40 40),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4125 u86 86),(R (R Z7450 u30 30) u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,(R (R Z5179 u86 86) u120 120),Z970,Z970⟩,⟨Z1954,(R Z6098 u64 64),Z1954,Z1954⟩,⟨(R u57 Z2918 57),(R Z6940 u40 40),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z306 u15 15),Z4266,(R Z7560 u64 64),(R Z306 u15 15)⟩,⟨Z1178,Z5331,Z1178,Z1178⟩,⟨Z2189,(R Z6390 u47 47),Z2189,Z2189⟩,⟨(R (R Z3205 u110 110) u122 122),Z7075,(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R u79 Z532 79),Z4506,(R (R Z7686 u47 47) u64 64),(R u79 Z532 79)⟩,⟨(R u32 Z1395 32),(R Z5487 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u79 Z2447 79),(R Z6626 u64 64),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3489,Z7186,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z741 79),(R Z5059 u86 86),(R (R Z7807 u40 40) u64 64),(R u79 Z741 79)⟩,⟨Z1761,Z5723,Z1761,Z1761⟩,⟨(R u53 Z2723 53),Z6795,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3726,Z7318,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4154 u86 86),(R Z7468 u40 40),(R u68 Z159 68)⟩,⟨(R u68 Z1010 68),Z5207,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2003 u47 47),(R Z6168 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2944 121),(R Z6976 u40 40),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4316 u91 91),(R (R Z7620 u40 40) u47 47),(R u4 Z351 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5369 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2226,Z6450,Z2226,Z2226⟩,⟨Z3259,Z7105,Z3259,Z3259⟩⟩,⟨⟨(R u68 Z581 68),Z4590,(R Z7718 u40 40),(R u68 Z581 68)⟩,⟨Z1481,Z5531,Z1481,Z1481⟩,⟨Z2571,Z6682,Z2571,Z2571⟩,⟨Z3540,(R Z7212 u47 47),Z3540,Z3540⟩⟩,⟨⟨Z758,(R Z5082 u86 86),(R (R Z7840 u40 40) u47 47),Z758⟩,⟨Z1815,Z5823,Z1815,Z1815⟩,⟨(R u117 Z2743 117),(R Z6828 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3763,(R Z7371 u40 40),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,Z7415,(R u1 Z18 1)⟩,⟨Z885,(R Z5110 u86 86),Z885,Z885⟩,⟨Z1871,Z5982,Z1871,Z1871⟩,⟨(R u117 Z2787 117),(R (R Z6871 u40 40) u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4190,(R Z7503 u31 31),(R u1 Z186 1)⟩,⟨Z1079,(R Z5254 u120 120),Z1079,Z1079⟩,⟨(R Z2078 u112 112),Z6288,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u124 Z3086 124),(R Z7016 u40 40),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u65 Z422 65),Z4375,(R (R Z7651 u30 30) u64 64),(R u65 Z422 65)⟩,⟨Z1308,(R Z5422 u91 91),Z1308,Z1308⟩,⟨(R u124 Z2278 124),(R Z6510 u40 40),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3359,(R (R Z7134 u30 30) u47 47),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z637 79),Z4641,(R (R Z7750 u30 30) u110 110),(R u79 Z637 79)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R Z5577 u120 120),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2639,Z6746,Z2639,Z2639⟩,⟨Z3615,Z7246,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3877,(R Z7435 u31 31),(R u4 (R u1 Z36 1) 4)⟩,⟨Z935,(R Z5146 u86 86),Z935,Z935⟩,⟨(R u117 Z1917 117),Z6050,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2846 117),(R Z6914 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z251,(R Z4238 u120 120),(R (R Z7528 u30 30) u47 47),Z251⟩,⟨Z1158,Z5312,Z1158,Z1158⟩,⟨(R u121 Z2123 121),(R Z6346 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7051,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4420,(R Z7673 u40 40),(R u106 Z482 106)⟩,⟨(R Z1336 u122 122),(R Z5462 u91 91),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u48 Z2351 48),(R (R Z6568 u30 30) u64 64),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3420,(R (R Z7162 u40 40) u64 64),Z3420,Z3420⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4704,(R Z7777 u31 31),(R (R u78 Z702 78) u110 110)⟩,⟨Z1735,Z5682,Z1735,Z1735⟩,⟨Z2678,Z6781,Z2678,Z2678⟩,⟨Z3671,(R Z7278 u40 40),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4130 u86 86) u91 91),(R Z7454 u31 31),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z980 4),(R Z5186 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1966,Z6110,Z1966,Z1966⟩,⟨(R u57 Z2926 57),Z6954,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z317,Z4290,Z7567,Z317⟩,⟨Z1182,(R Z5336 u120 120),Z1182,Z1182⟩,⟨(R Z2210 u47 47),Z6402,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3211,Z7080,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z551 4),Z4510,(R (R Z7691 u30 30) u40 40),(R u4 Z551 4)⟩,⟨(R u124 Z1435 124),(R Z5498 u91 91),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),(R Z6642 u47 47),(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3498,Z7191,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z745 79),(R Z5065 u86 86),(R (R Z7820 u40 40) u47 47),(R u79 Z745 79)⟩,⟨Z1782,(R Z5743 u120 120),Z1782,Z1782⟩,⟨(R u53 Z2728 53),Z6806,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3733,Z7335,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4158 u86 86),(R Z7474 u40 40),(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),(R Z5217 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2008,Z6182,Z2008,Z2008⟩,⟨(R u57 Z2955 57),Z6980,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4336 u91 91),(R Z7633 u30 30),(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),Z5388,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2233,(R Z6457 u31 31),Z2233,Z2233⟩,⟨(R u124 Z3291 124),Z7110,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4605 u120 120),(R (R Z7722 u40 40) u64 64),(R u68 Z589 68)⟩,⟨Z1497,(R Z5538 u120 120),Z1497,Z1497⟩,⟨Z2585,(R Z6702 u47 47),Z2585,Z2585⟩,⟨Z3568,Z7225,Z3568,Z3568⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5087 u86 86),(R Z7848 u64 64),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u4 Z1822 4),(R Z5833 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),(R Z6833 u40 40),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3780,(R (R Z7387 u40 40) u64 64),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R Z7422 u64 64),(R u65 Z23 65)⟩,⟨Z890,(R Z5127 u86 86),Z890,Z890⟩,⟨(R u53 Z1885 53),Z6002,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2808 53),(R (R Z6880 u64 64) u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4198,(R Z7508 u110 110),(R u65 Z207 65)⟩,⟨(R Z1100 u30 30),Z5260,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6302,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u124 Z3096 124),(R (R Z7024 u40 40) u47 47),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u65 Z430 65),Z4390,(R (R Z7656 u31 31) u110 110),(R u65 Z430 65)⟩,⟨(R Z1313 u30 30),(R Z5429 u91 91),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2304,(R Z6522 u47 47),Z2304,Z2304⟩,⟨Z3376,(R Z7140 u31 31),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z680 78),Z4646,(R (R (R Z7756 u30 30) u40 40) u47 47),(R u78 Z680 78)⟩,⟨Z1680,(R Z5583 u120 120),Z1680,Z1680⟩,⟨Z2649,Z6752,Z2649,Z2649⟩,⟨Z3620,(R (R Z7253 u30 30) u110 110),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3881,Z7439,(R u68 (R u65 Z62 65) 68)⟩,⟨Z947,(R (R Z5161 u86 86) u120 120),Z947,Z947⟩,⟨Z1942,Z6074,Z1942,Z1942⟩,⟨(R (R Z2880 u40 40) u64 64),Z6921,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z263 78),Z4247,(R Z7543 u47 47),(R u78 Z263 78)⟩,⟨Z1165,(R Z5319 u91 91),Z1165,Z1165⟩,⟨(R u106 Z2164 106),Z6358,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3158,(R Z7067 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z509,Z4478,(R (R Z7677 u40 40) u64 64),Z509⟩,⟨(R Z1340 u122 122),(R Z5476 u91 91),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2439,(R (R Z6578 u31 31) u40 40),Z2439,Z2439⟩,⟨Z3427,(R Z7168 u110 110),Z3427,Z3427⟩⟩,⟨⟨(R u79 Z733 79),(R Z4715 u120 120),(R (R (R Z7784 u31 31) u40 40) u47 47),(R u79 Z733 79)⟩,⟨(R u106 Z1740 106),(R Z5694 u120 120),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u124 Z2694 124),Z6785,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3682,Z7285,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4136 u86 86),(R (R Z7458 u31 31) u47 47),(R u4 Z151 4)⟩,⟨(R u4 Z987 4),(R Z5193 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1974 u110 110),Z6126,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2936 121),Z6959,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4297 u120 120),(R Z7577 u64 64),(R u79 Z327 79)⟩,⟨(R u32 Z1197 32),Z5355,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2216,Z6418,Z2216,Z2216⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),Z7087,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4522,(R Z7700 u31 31),(R u4 Z560 4)⟩,⟨Z1464,(R (R Z5504 u91 91) u120 120),Z1464,Z1464⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6657 u40 40) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3505,Z7195,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z749 79),(R Z5071 u86 86),(R (R Z7831 u47 47) u64 64),(R u79 Z749 79)⟩,⟨Z1796,Z5790,Z1796,Z1796⟩,⟨(R u53 Z2735 53),(R Z6819 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3739,Z7345,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4166 u86 86),(R (R Z7478 u40 40) u64 64),(R u68 Z167 68)⟩,⟨(R u53 Z1032 53),Z5223,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2012,Z6206,Z2012,Z2012⟩,⟨(R u57 Z3012 57),(R Z6989 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4348 u91 91),(R Z7639 u110 110),(R u68 Z377 68)⟩,⟨(R u57 Z1253 57),Z5395,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2237,(R Z6471 u40 40),Z2237,Z2237⟩,⟨Z3321,(R Z7115 u47 47),Z3321,Z3321⟩⟩,⟨⟨Z618,Z4613,(R Z7730 u47 47),Z618⟩,⟨Z1533,Z5553,Z1533,Z1533⟩,⟨Z2605,Z6716,Z2605,Z2605⟩,⟨Z3577,Z7230,Z3577,Z3577⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5093 u86 86) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1834 4),(R Z5858 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2753,(R (R Z6839 u30 30) u31 31),Z2753,Z2753⟩,⟨Z3789,Z7400,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3801,(R Z7405 u40 40),(R u1 Z10 1)⟩,⟨Z859,(R (R Z5100 u86 86) u91 91),Z859,Z859⟩,⟨(R u68 Z1854 68),Z5954,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),(R Z6854 u31 31),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4176 u86 86) u120 120),(R Z7486 u47 47),(R u68 Z172 68)⟩,⟨(R u53 Z1043 53),Z5230,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2025,Z6226,Z2025,Z2025⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z6997 u30 30) u110 110),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4362 u91 91),(R Z7644 u30 30),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z5408 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z6486,Z2242,Z2242⟩,⟨Z3339,(R Z7122 u40 40),Z3339,Z3339⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4620,(R (R Z7736 u30 30) u31 31),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1594,Z5561,Z1594,Z1594⟩,⟨(R Z2611 u122 122),(R Z6727 u110 110),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3591,(R Z7235 u47 47),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R Z7428 u40 40),(R u65 Z28 65)⟩,⟨(R Z913 u86 86),(R (R Z5134 u86 86) u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1903 117),Z6022,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2819 53),Z6889,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4220,Z7515,(R u65 Z218 65)⟩,⟨Z1135,(R Z5288 u120 120),Z1135,Z1135⟩,⟨(R u57 Z2100 57),Z6318,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 (R Z3101 u122 122) 124),(R (R Z7035 u47 47) u64 64),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4405 u120 120),(R Z7661 u40 40),(R Z464 u42 42)⟩,⟨Z1319,(R (R Z5450 u91 91) u120 120),Z1319,Z1319⟩,⟨Z2332,(R Z6538 u30 30),Z2332,Z2332⟩,⟨Z3385,Z7153,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z689 78),Z4688,(R (R Z7762 u30 30) u64 64),(R u78 Z689 78)⟩,⟨(R u65 Z1700 65),Z5662,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2662,Z6762,Z2662,Z2662⟩,⟨Z3637,(R (R Z7262 u31 31) u47 47),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3886,(R Z7445 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z967 u91 91),(R (R Z5168 u86 86) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1949,(R Z6090 u47 47),Z1949,Z1949⟩,⟨(R u57 Z2914 57),Z6935,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4256 u91 91),(R (R Z7553 u40 40) u110 110),(R Z302 u15 15)⟩,⟨Z1175,(R Z5326 u91 91),Z1175,Z1175⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6377 u40 40),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7072 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u79 Z520 79),(R Z4498 u120 120),(R Z7683 u110 110),(R u79 Z520 79)⟩,⟨(R Z1364 u31 31),(R Z5483 u91 91),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2444,Z6610,Z2444,Z2444⟩,⟨Z3445,Z7177,Z3445,Z3445⟩⟩,⟨⟨(R u79 Z738 79),Z4732,(R (R (R Z7793 u31 31) u64 64) u110 110),(R u79 Z738 79)⟩,⟨Z1750,(R Z5704 u120 120),Z1750,Z1750⟩,⟨(R Z2715 u120 120),Z6791,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3719,(R Z7292 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4147 u86 86),(R Z7465 u47 47),(R u4 Z156 4)⟩,⟨(R u68 Z1004 68),Z5202,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z6158 u47 47),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u121 Z2941 121),(R Z6972 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4310,(R (R Z7599 u31 31) u40 40),(R u4 Z340 4)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),Z5362,(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2222,Z6442,Z2222,Z2222⟩,⟨Z3247,(R Z7094 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u68 Z574 68),Z4548,(R Z7711 u64 64),(R u68 Z574 68)⟩,⟨Z1474,Z5527,Z1474,Z1474⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6670 u40 40) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3534,(R Z7201 u64 64),Z3534,Z3534⟩⟩,⟨⟨(R u79 Z754 79),(R Z5077 u86 86),(R (R (R Z7837 u40 40) u47 47) u110 110),(R u79 Z754 79)⟩,⟨Z1808,(R Z5807 u120 120),Z1808,Z1808⟩,⟨(R u117 Z2740 117),Z6824,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3760,(R (R Z7356 u30 30) u40 40),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3826,Z7412,(R u1 Z14 1)⟩,⟨Z877,(R Z5106 u86 86),Z877,Z877⟩,⟨(R u68 Z1862 68),Z5970,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2763 53),(R Z6868 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4186 u86 86),Z7499,(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),Z5247,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2029,(R Z6270 u40 40),Z2029,Z2029⟩,⟨(R u121 Z3039 121),(R Z7007 u31 31),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4368 u91 91),(R (R Z7648 u30 30) u110 110),(R u65 Z415 65)⟩,⟨Z1290,(R Z5414 u120 120),Z1290,Z1290⟩,⟨(R u106 Z2270 106),(R Z6494 u30 30),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3353,(R Z7127 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z633 78),Z4632,(R (R (R Z7740 u30 30) u31 31) u64 64),(R u78 Z633 78)⟩,⟨(R u32 Z1623 32),Z5572,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2633,Z6736,Z2633,Z2633⟩,⟨Z3596,Z7240,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,Z7432,(R u65 Z32 65)⟩,⟨Z917,(R Z5140 u86 86),Z917,Z917⟩,⟨(R u117 Z1911 117),Z6034,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2843 117),Z6905,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z238,Z4232,(R (R Z7522 u30 30) u31 31),Z238⟩,⟨(R Z1153 u31 31),(R Z5303 u120 120),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6334 u110 110),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7042,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4414,Z7668,(R u106 (R u78 Z473 78) 106)⟩,⟨Z1326,(R Z5458 u91 91),Z1326,Z1326⟩,⟨(R Z2346 u110 110),(R (R Z6558 u30 30) u47 47),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3415,(R (R Z7159 u40 40) u110 110),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z699 78),(R Z4695 u120 120),(R (R Z7768 u30 30) u64 64),(R u78 Z699 78)⟩,⟨Z1715,Z5678,Z1715,Z1715⟩,⟨Z2667,Z6767,Z2667,Z2667⟩,⟨Z3644,(R Z7269 u47 47),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4126 u86 86),(R Z7451 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),(R Z5181 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1957,(R Z6099 u64 64),Z1957,Z1957⟩,⟨(R u57 Z2920 57),(R Z6942 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z310,Z4267,(R (R Z7561 u47 47) u110 110),Z310⟩,⟨Z1179,Z5332,Z1179,Z1179⟩,⟨Z2198,Z6394,Z2198,Z2198⟩,⟨(R Z3206 u122 122),(R Z7076 u40 40),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R Z543 u91 91),Z4507,(R Z7687 u64 64),(R Z543 u91 91)⟩,⟨(R u32 Z1399 32),(R Z5494 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2448 u112 112),(R Z6630 u40 40),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3491,Z7188,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z742 79),(R Z5061 u86 86),(R (R Z7816 u47 47) u64 64),(R u79 Z742 79)⟩,⟨Z1765,(R Z5728 u120 120),Z1765,Z1765⟩,⟨(R u53 Z2724 53),Z6798,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3727,(R Z7319 u64 64),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4155 u86 86),Z7469,(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),(R Z5208 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2004,Z6170,Z2004,Z2004⟩,⟨(R (R u121 Z2945 121) u122 122),Z6977,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4322 u91 91),(R (R Z7622 u40 40) u64 64),(R u68 Z361 68)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z5371,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2228,(R Z6453 u30 30),Z2228,Z2228⟩,⟨Z3260,Z7107,Z3260,Z3260⟩⟩,⟨⟨(R u68 Z583 68),Z4592,(R (R Z7719 u40 40) u110 110),(R u68 Z583 68)⟩,⟨Z1487,Z5533,Z1487,Z1487⟩,⟨Z2576,(R Z6686 u64 64),Z2576,Z2576⟩,⟨Z3550,(R Z7214 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z5083 u86 86),(R (R (R Z7841 u40 40) u47 47) u64 64),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1816,(R Z5824 u120 120),Z1816,Z1816⟩,⟨(R u117 Z2744 117),(R Z6830 u31 31),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3775,(R (R Z7384 u40 40) u110 110),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,Z7416,(R u65 Z20 65)⟩,⟨Z887,(R (R Z5111 u86 86) u120 120),Z887,Z887⟩,⟨(R u53 Z1874 53),Z5986,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z6872 u40 40),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u1 Z192 1),Z4192,Z7504,(R u1 Z192 1)⟩,⟨Z1082,Z5256,Z1082,Z1082⟩,⟨(R Z2079 u120 120),(R Z6290 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u124 Z3087 124),(R Z7021 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u65 Z424 65),Z4376,(R Z7652 u31 31),(R u65 Z424 65)⟩,⟨(R Z1309 u30 30),(R Z5425 u91 91),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z6512 u40 40),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3372,(R Z7135 u30 30),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z639 79),Z4642,(R (R Z7753 u30 30) u64 64),(R u79 Z639 79)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5579,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2645,(R Z6747 u64 64),Z2645,Z2645⟩,⟨Z3616,(R Z7247 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3878,Z7436,(R u4 (R u1 Z37 1) 4)⟩,⟨Z938,(R Z5147 u86 86),Z938,Z938⟩,⟨Z1924,Z6054,Z1924,Z1924⟩,⟨(R u117 Z2847 117),Z6915,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4240 u120 120),(R (R Z7530 u30 30) u64 64),(R Z253 u14 14)⟩,⟨Z1160,(R Z5313 u91 91),Z1160,Z1160⟩,⟨(R u121 Z2125 121),(R Z6348 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7052 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4470,(R (R Z7674 u40 40) u110 110),(R u106 (R u78 Z485 78) 106)⟩,⟨(R Z1337 u122 122),(R Z5463 u91 91),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2356,(R Z6570 u31 31),Z2356,Z2356⟩,⟨Z3422,(R Z7164 u47 47),Z3422,Z3422⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4708,(R (R Z7781 u31 31) u64 64),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1736 u42 42),(R Z5683 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2679,Z6782,Z2679,Z2679⟩,⟨Z3675,(R (R Z7279 u40 40) u110 110),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4132 u86 86) u91 91),(R (R Z7455 u31 31) u40 40),(R u4 Z144 4)⟩,⟨(R u4 Z982 4),(R (R Z5188 u86 86) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1969,Z6114,Z1969,Z1969⟩,⟨(R u57 Z2927 57),(R Z6956 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z321 79),Z4292,(R Z7568 u30 30),(R u79 Z321 79)⟩,⟨(R u32 Z1184 32),Z5338,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2211 u47 47),Z6406,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7081 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4511,(R Z7695 u30 30),(R u4 Z554 4)⟩,⟨(R u124 Z1436 124),(R (R Z5499 u91 91) u120 120),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),Z6646,(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64)⟩,⟨Z3500,(R Z7192 u30 30),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z746 79),(R Z5067 u86 86),(R (R Z7822 u40 40) u64 64),(R u79 Z746 79)⟩,⟨Z1787,Z5746,Z1787,Z1787⟩,⟨(R u53 Z2729 53),(R Z6812 u40 40),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3735,(R Z7337 u40 40),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4159 u86 86),(R (R Z7475 u40 40) u110 110),(R u68 Z164 68)⟩,⟨Z1018,(R (R Z5218 u91 91) u120 120),Z1018,Z1018⟩,⟨Z2009,Z6186,Z2009,Z2009⟩,⟨Z2999,(R Z6981 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z371 68),(R Z4338 u91 91),(R Z7634 u31 31),(R u68 Z371 68)⟩,⟨(R u57 Z1248 57),Z5389,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2234,Z6462,Z2234,Z2234⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7112 u40 40),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4606 u120 120),(R Z7726 u64 64),(R u68 Z590 68)⟩,⟨Z1498,Z5540,Z1498,Z1498⟩,⟨Z2598,(R (R Z6706 u47 47) u64 64),Z2598,Z2598⟩,⟨Z3570,Z7227,Z3570,Z3570⟩⟩,⟨⟨Z811,(R (R Z5088 u86 86) u91 91),(R (R (R Z7850 u47 47) u64 64) u110 110),Z811⟩,⟨(R u4 Z1827 4),(R Z5834 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2749 117),(R Z6836 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3784,(R Z7397 u64 64),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,Z7423,(R u65 Z24 65)⟩,⟨Z892,(R Z5129 u86 86),Z892,Z892⟩,⟨(R u53 Z1887 53),(R Z6006 u40 40),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2809 53),(R Z6881 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4200,(R Z7509 u47 47),(R u65 Z208 65)⟩,⟨(R Z1101 u30 30),(R Z5264 u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2083,Z6306,Z2083,Z2083⟩,⟨(R u124 Z3097 124),(R (R Z7026 u40 40) u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u65 Z431 65),Z4392,(R (R Z7657 u31 31) u47 47),(R u65 Z431 65)⟩,⟨(R Z1314 u30 30),(R Z5430 u91 91),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2316 u47 47),Z6526,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3378,(R (R Z7141 u31 31) u110 110),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z681 78),Z4648,(R (R Z7757 u30 30) u40 40),(R u78 Z681 78)⟩,⟨(R u65 Z1689 65),Z5654,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,Z6753,Z2658,Z2658⟩,⟨Z3625,(R (R Z7254 u30 30) u47 47),Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3882,(R Z7440 u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨Z950,(R Z5163 u86 86),Z950,Z950⟩,⟨(R Z1945 u40 40),(R Z6077 u40 40),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2881 u64 64),(R Z6926 u40 40),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z269 78),Z4248,(R Z7545 u64 64),(R u78 Z269 78)⟩,⟨Z1166,(R Z5321 u91 91),Z1166,Z1166⟩,⟨(R u106 Z2166 106),(R Z6362 u30 30),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3175,Z7068,Z3175,Z3175⟩⟩,⟨⟨(R Z514 u15 15),Z4479,(R Z7679 u47 47),(R Z514 u15 15)⟩,⟨Z1344,(R (R Z5477 u91 91) u120 120),Z1344,Z1344⟩,⟨(R u79 Z2440 79),(R Z6582 u31 31),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3428,(R (R Z7169 u64 64) u110 110),Z3428,Z3428⟩⟩,⟨⟨(R u79 Z734 79),(R Z4716 u120 120),(R (R Z7785 u31 31) u40 40),(R u79 Z734 79)⟩,⟨(R u106 Z1743 106),Z5696,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u124 Z2700 124),Z6786,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3683,(R Z7286 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4141 u86 86),(R Z7459 u31 31),(R u4 Z152 4)⟩,⟨(R u4 Z989 4),Z5194,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1975 u110 110),(R Z6130 u30 30),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2937 121),Z6960,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z330,(R Z4298 u120 120),Z7586,Z330⟩,⟨(R u32 Z1200 32),Z5357,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2217,Z6422,Z2217,Z2217⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z7089 u40 40),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u4 Z561 4),Z4536,(R Z7703 u31 31),(R u4 Z561 4)⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z5505 u91 91) u120 120),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6658 u40 40) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3527,(R Z7196 u40 40),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z750 79),(R Z5072 u86 86),(R Z7832 u64 64),(R u79 Z750 79)⟩,⟨Z1797,(R Z5792 u120 120),Z1797,Z1797⟩,⟨(R u53 Z2736 53),(R Z6820 u31 31),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3741,(R Z7347 u40 40),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4167 u86 86),Z7481,(R u68 Z168 68)⟩,⟨(R u53 Z1036 53),Z5224,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2013,(R Z6210 u40 40),Z2013,Z2013⟩,⟨(R u57 Z3013 57),Z6990,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4352 u91 91),(R Z7640 u47 47),(R u68 Z378 68)⟩,⟨(R u57 Z1254 57),Z5396,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2238,Z6474,Z2238,Z2238⟩,⟨Z3323,Z7116,Z3323,Z3323⟩⟩,⟨⟨Z619,Z4614,(R (R Z7731 u47 47) u64 64),Z619⟩,⟨(R u78 Z1536 78),Z5554,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2607 u122 122),Z6719,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3579,Z7231,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5094 u86 86) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1838 4),(R Z5859 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),(R (R Z6842 u30 30) u40 40),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3792,(R Z7401 u30 30),Z3792,Z3792⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33660 ok33660)
