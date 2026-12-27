import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s28945 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 125906229436579) (lf 7896161325630509187124) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352521) (lf 127558583386206) (lf 5973352521) (lf 5973352521)) (node (lf 8389501029) (lf 140750239809598) (lf 8389501029) (lf 8389501029))) (node (node (lf 1646761) (lf 12483338298) (lf 1646761) (lf 1646761)) (node (lf 105015240155307) (lf 9371909873022863589454) (lf 105015240155307) (lf 105015240155307)) (node (lf 53331750412365) (lf 792711606051405838) (lf 53331750412365) (lf 53331750412365)) (lf 206715971502168)) (node (node (lf 14027202705) (lf 927843783054671900) (lf 14027202705) (lf 14027202705)) (node (lf 4228177943) (lf 1022425976460066828) (lf 4228177943) (lf 4228177943)) (node (lf 118211661586583) (lf 792718203121172506) (lf 118211661586583) (lf 118211661586583)) (lf 3326223)) (node (node (lf 50031738707979) (lf 1144031963700510806) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341871) (lf 124806919127076) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 891803991993270310) (lf 1876069) (lf 1876069)) (lf 3342661))) (node (node (node (lf 1597575) (lf 126452897726469) (lf 1597575) (lf 1597575)) (node (lf 1035923583082487942) (lf 139650057355316) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5167996995) (lf 6493947545257412608012) (lf 5167996995) (lf 5167996995)) (lf 17114718439)) (node (node (lf 7453250302387237781643) (lf 117656804655190) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719405) (lf 14227816532) (lf 3288719405) (lf 3288719405)) (node (lf 6107603027) (lf 6493974571253223391252) (lf 6107603027) (lf 6107603027)) (lf 14020088513050675347516)) (node (node (lf 7748434236364146507923) (lf 1144027563506122780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178115550791936065562) (lf 1044959917650018318) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510288969) (lf 828753601639006240) (lf 6510288969) (lf 6510288969)) (lf 3178785)) (node (node (lf 33537051025421) (lf 12080021548) (lf 33537051025421) (lf 33537051025421)) (node (lf 175925887369248) (lf 1022424879364341808) (lf 175925887369248) (lf 175925887369248)) (node (lf 131407277777095) (lf 1153024870511509552) (lf 131407277777095) (lf 131407277777095)) (lf 3424597))) (node (node (node (lf 1613957) (lf 1105948) (lf 1613957) (lf 1613957)) (node (lf 12416589993) (lf 1135009369000984634) (lf 12416589993) (lf 12416589993)) (node (lf 12249124496039062568972) (lf 7010510422517748121612) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2007251)) (node (node (lf 9961593105863866925062) (lf 15436128358) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12550840499) (lf 1035945568885276758) (lf 12550840499) (lf 12550840499)) (node (lf 46734814781461) (lf 7674692292762348781588) (lf 46734814781461) (lf 46734814781461)) (lf 1153061709118619886)) (node (node (lf 10256777027746147745798) (lf 786460) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8389107771) (lf 1022431474689376278) (lf 8389107771) (lf 8389107771)) (node (lf 16980287693) (lf 7674692299359418548256) (lf 16980287693) (lf 16980287693)) (lf 3244337)) (node (node (lf 105014031999119) (lf 15435874348) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111747289283) (lf 127558584041576) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108541542568) (lf 936852088934760508) (lf 128108541542568) (lf 128108541542568)) (lf 3318163))) (node (node (node (lf 598041) (lf 11678031918) (lf 598041) (lf 598041)) (node (lf 12550758539) (lf 1144026463994593356) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 936825694615896076) (lf 52232104501263) (lf 52232104501263)) (lf 958549)) (node (node (lf 5435957263) (lf 117653515894812) (lf 5435957263) (lf 5435957263)) (node (lf 99517816152213) (lf 16912449632) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 1153024868766679062) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3547567)) (node (node (lf 10268893333) (lf 12080889908) (lf 10268893333) (lf 10268893333)) (node (lf 68723570745373) (lf 1022407286104293408) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690018385) (lf 846777896021753892) (lf 53332690018385) (lf 53332690018385)) (lf 3473723)) (node (node (lf 10805772432) (lf 116559910174766) (lf 10805772432) (lf 10805772432)) (node (lf 118211393151171) (lf 140754334285892) (lf 118211393151171) (lf 118211393151171)) (node (lf 109412288176133264657432618) (lf 7231979464182001549372) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3482023)))) (node (node (node (node (lf 548871) (lf 3441021) (lf 548871) (lf 548871)) (node (lf 1026919682161262724) (lf 963869282746941492) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14027399367) (lf 140753059471464) (lf 14027399367) (lf 14027399367)) (node (lf 8389500973) (lf 140750776680518) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812045835) (lf 963883578881130574) (lf 1812045835) (lf 1812045835)) (node (lf 131404458762415) (lf 13825212494) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396644407632502292496) (lf 1153024868229808142) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1024123)) (node (node (lf 1812127763) (lf 12482723868) (lf 1812127763) (lf 1812127763)) (node (lf 1396149972701069334) (lf 1044959917515800588) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1108004270019068054) (lf 7674692296060883664922) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3277077)) (node (node (lf 102815008776331) (lf 126454441230432) (lf 102815008776331) (lf 102815008776331)) (node (lf 140200551768223) (lf 1044959919126413348) (lf 140200551768223) (lf 140200551768223)) (node (lf 134705812644037) (lf 882806693846089776) (lf 134705812644037) (lf 134705812644037)) (lf 3260743))) (node (node (node (lf 1335443) (lf 98965106622492) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 927843784262795322) (lf 3288670247) (lf 3288670247)) (node (lf 6107521035) (lf 7969687071156861091852) (lf 6107521035) (lf 6107521035)) (lf 17114718383)) (node (node (lf 80999653353768227677749252) (lf 14362402902) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215841098488869093392) (lf 14227865684) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839151171) (lf 720657310548230164) (lf 5839151171) (lf 5839151171)) (lf 17249050813)) (node (node (lf 83417800140907063963435012) (lf 14227767324) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916399648923) (lf 1022420479438716948) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311441764505) (lf 7010555469509138186272) (lf 119311441764505) (lf 119311441764505)) (lf 3195173)) (node (node (lf 33537050976269) (lf 13690830892) (lf 33537050976269) (lf 33537050976269)) (node (lf 13356277955) (lf 140749300326448) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 1153029268558086192) (lf 135805189808295) (lf 135805189808295)) (lf 3178841))) (node (node (node (lf 319495) (lf 1294469) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 1144016568389992506) (lf 1400875) (lf 1400875)) (node (lf 14027432133) (lf 7969786150348663422988) (lf 14027432133) (lf 14027432133)) (lf 2023635)) (node (node (lf 113811198713999) (lf 17046757502) (lf 113811198713999) (lf 113811198713999)) (node (lf 12550824083) (lf 126458199326806) (lf 12550824083) (lf 12550824083)) (node (lf 12544308434414017740820) (lf 1153029266679037972) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1148555360443678910)) (node (node (lf 118208171532435) (lf 1144039658134208540) (lf 118208171532435) (lf 118208171532435)) (node (lf 33539064438813) (lf 1044959918186889238) (lf 33539064438813) (lf 33539064438813)) (node (lf 16913170636) (lf 1153025968949411872) (lf 16913170636) (lf 16913170636)) (lf 3391797)) (node (node (lf 855771900802187406) (lf 98967723868206) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 7822338331541218279556) (lf 1022431477239513148) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108407095464) (lf 936853188446388286) (lf 128108407095464) (lf 128108407095464)) (lf 3473761))) (node (node (node (lf 1253511) (lf 954862085975212084) (lf 1253511) (lf 1253511)) (node (lf 33538393350157) (lf 126457528238156) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405666967751) (lf 1153049057351761932) (lf 131405666967751) (lf 131405666967751)) (lf 8389566517)) (node (node (lf 3288604689) (lf 360476) (lf 3288604689) (lf 3288604689)) (node (lf 101716973625493) (lf 9372081021903331885156) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775721031) (lf 140747555454998) (lf 52232775721031) (lf 52232775721031)) (lf 3227913)) (node (node (lf 10805780629) (lf 13691502668) (lf 10805780629) (lf 10805780629)) (node (lf 16912982202) (lf 1022420480244023328) (lf 16912982202) (lf 16912982202)) (node (lf 1585320401457315920) (lf 7969840206738331500580) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375425)) (node (node (lf 12013838499) (lf 11677728814) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 1044959921408114758) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941707) (lf 1153029269363392572) (lf 1941707) (lf 1941707)) (lf 3473779)))) (node (node (node (node (lf 548899) (lf 3359103) (lf 548899) (lf 548899)) (node (lf 6912548903) (lf 98962489688116) (lf 6912548903) (lf 6912548903)) (node (lf 14564270277) (lf 5903624713299868942348) (lf 14564270277) (lf 14564270277)) (node (lf 16980484301) (lf 1153049061915164752) (lf 16980484301) (lf 16980484301))) (node (node (lf 9597722763) (lf 1135020364721520718) (lf 9597722763) (lf 9597722763)) (node (lf 131404458745999) (lf 139651802185806) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858316945) (lf 1153035863346249742) (lf 114912858316945) (lf 114912858316945)) (lf 2072827)) (node (node (lf 10403094675) (lf 954876376337989660) (lf 10403094675) (lf 10403094675)) (node (lf 101716906541208) (lf 1022405085873045518) (lf 101716906541208) (lf 101716906541208)) (node (lf 1777753) (lf 855768597904474138) (lf 1777753) (lf 1777753)) (lf 3227927)) (node (node (lf 102265185853578) (lf 1135032461027147876) (lf 102265185853578) (lf 102265185853578)) (node (lf 4228358193) (lf 1022425978204897318) (lf 4228358193) (lf 4228358193)) (node (lf 9003074085041039229092) (lf 140749837828144) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3490125))) (node (node (node (lf 1089541) (lf 113258757996572) (lf 1089541) (lf 1089541)) (node (lf 7046832169) (lf 954865382027067450) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 828750301761896460) (lf 13893198019) (lf 13893198019)) (lf 958515)) (node (node (lf 918813498284261508) (lf 1106010) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318457376912) (lf 9371972926716181774420) (lf 97318457376912) (lf 97318457376912)) (node (lf 14295916739) (lf 828759098391920660) (lf 14295916739) (lf 14295916739)) (lf 1720444884832075870)) (node (node (lf 117110136283283) (lf 14362001436) (lf 117110136283283) (lf 117110136283283)) (node (lf 9224227824150620029082) (lf 1022435872601735188) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 977398781112287384) (lf 1153018272367902752) (lf 977398781112287384) (lf 977398781112287384)) (lf 3309863)) (node (node (lf 88521357615247) (lf 1026937269984591916) (lf 88521357615247) (lf 88521357615247)) (node (lf 8338874188302428700867) (lf 103366441852988) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 936845485825196080) (lf 1908841) (lf 1908841)) (lf 3342681))) (node (node (node (lf 1368199) (lf 125353251864620) (lf 1368199) (lf 1368199)) (node (lf 3154468899) (lf 138550948364346) (lf 3154468899) (lf 3154468899)) (node (lf 130306155323533) (lf 7010609501709550452748) (lf 130306155323533) (lf 130306155323533)) (lf 2056371)) (node (node (lf 6420178585566483398790) (lf 116558836432924) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11363716799950764785700) (lf 139646433230938) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14564368581) (lf 828750302432985110) (lf 14564368581) (lf 14564368581)) (lf 17249059068)) (node (node (lf 963857191877664902) (lf 1144052852273938460) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4094074909) (lf 1022424877887946778) (lf 4094074909) (lf 4094074909)) (node (lf 53332690001999) (lf 1153035864554209312) (lf 53332690001999) (lf 53332690001999)) (lf 3359031)) (node (node (lf 2214830105) (lf 102266258800686) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 1022424880303865918) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 140750643200068) (lf 892971) (lf 892971)) (lf 3457381))) (node (node (node (lf 1253509) (lf 1035926879268028468) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307651596) (lf 8412670173988967317582) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131405532684431) (lf 6125012664882062114830) (lf 131405532684431) (lf 131405532684431)) (lf 16980549845)) (node (node (lf 10805715087) (lf 954858784151683100) (lf 10805715087) (lf 10805715087)) (node (lf 6936804533563976614036) (lf 1022395190134030348) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12617996333166656897094) (lf 7674566195271317061658) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3178765)) (node (node (lf 14563942553) (lf 1144027565653999694) (lf 14563942553) (lf 14563942553)) (node (lf 4228341807) (lf 1022431475360464928) (lf 4228341807) (lf 4228341807)) (node (lf 827491) (lf 6936768496512700645414) (lf 827491) (lf 827491)) (lf 3522881)) (node (node (lf 8338730055520019054755) (lf 138550143057966) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 138002668699728) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 936852082894962748) (lf 1958091) (lf 1958091)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 1144013269855109172) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638143177) (lf 7674512144379207122956) (lf 15638143177) (lf 15638143177)) (lf 7449927727)) (node (node (lf 10403045515) (lf 1135023663256404052) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715651726) (lf 117661971955796) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912791167120) (lf 828747003763834900) (lf 114912791167120) (lf 114912791167120)) (lf 1711436586065756268)) (node (node (lf 12013723795) (lf 1026933971449659420) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 1022424877082640398) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510288983) (lf 1153035864151556122) (lf 6510288983) (lf 6510288983)) (lf 3244315)) (node (node (lf 18143888236557) (lf 95663551791148) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926021685296) (lf 124806919225392) (lf 175926021685296) (lf 175926021685296)) (node (lf 57731273252903) (lf 7674692308155511570480) (lf 57731273252903) (lf 57731273252903)) (lf 3260753))) (node (node (node (lf 565253) (lf 125353251864604) (lf 565253) (lf 565253)) (node (lf 15637749927) (lf 117660227125306) (lf 15637749927) (lf 15637749927)) (node (lf 42336231399437) (lf 720652912501719052) (lf 42336231399437) (lf 42336231399437)) (lf 13651140117477859147826)) (node (node (lf 9961448974183116652550) (lf 139646903238752) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959857203) (lf 117654187360342) (lf 3959857203) (lf 3959857203)) (node (lf 963886882651390098) (lf 846777894948012052) (lf 963886882651390098) (lf 963886882651390098)) (lf 14093884496544365527102)) (node (node (lf 7822230218758660702340) (lf 737308) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548349) (lf 1022405086409916438) (lf 1548349) (lf 1548349)) (node (lf 12765696389844703002650) (lf 936849888300892192) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3457325)) (node (node (lf 105014166282383) (lf 737324) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926090784102505085681668) (lf 124807858815046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258153) (lf 140749300285488) (lf 7047258153) (lf 7047258153)) (lf 3473755))) (node (node (node (lf 204817) (lf 139646903238700) (lf 204817) (lf 204817)) (node (lf 11745452195) (lf 963882476886474828) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 1153024868095590412) (lf 1695823) (lf 1695823)) (lf 9224480056518695862450)) (node (node (lf 1187857) (lf 98959536521244) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 17046683738) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307415701) (lf 6936768487716607623190) (lf 119311307415701) (lf 119311307415701)) (lf 3227907)) (node (node (lf 5972893719) (lf 138549069316140) (lf 5972893719) (lf 5972893719)) (node (lf 8389107741) (lf 1022435873004388378) (lf 8389107741) (lf 8389107741)) (node (lf 69825364451415) (lf 828759099465662500) (lf 69825364451415) (lf 69825364451415)) (lf 3522871)) (node (node (lf 88521290481808) (lf 927837186790375470) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217785703672605851654) (lf 1022435875822960708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811083) (lf 118759604600920) (lf 811083) (lf 811083)) (lf 3391851))) (node (node (node (lf 1384593) (lf 1144013269854748679) (lf 1384593) (lf 1384593)) (node (lf 26941189316623) (lf 8412679181188222074958) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074416656526) (lf 6936723447322287325198) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16443416757)) (node (node (lf 11879456909) (lf 1026919677798285340) (lf 11879456909) (lf 11879456909)) (node (lf 9002857884217955877012) (lf 1022413881831981068) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 7010510430214329516058) (lf 119311441748119) (lf 119311441748119)) (lf 3162383)) (node (node (lf 50029725442067) (lf 14228373588) (lf 50029725442067) (lf 50029725442067)) (node (lf 8523341871) (lf 140752723378208) (lf 8523341871) (lf 8523341871)) (node (lf 1876195) (lf 140749837746214) (lf 1876195) (lf 1876195)) (lf 3195205)) (node (node (lf 55528894341157) (lf 112162266251316) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028807) (lf 124809066037336) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 140750105591868) (lf 2056395) (lf 2056395)) (lf 3473785))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 810740302977712260) (lf 954862083492184116) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047094345) (lf 17180680286) (lf 7047094345) (lf 7047094345)) (node (lf 7315693645) (lf 1153040265016705092) (lf 7315693645) (lf 7315693645))) (node (node (lf 7379454317793767374980) (lf 1135009369605242938) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510351) (lf 113256140849230) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396644407632502292552) (lf 1153018271159943182) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 25233883240)) (node (node (lf 1204243) (lf 954865381221548060) (lf 1204243) (lf 1204243)) (node (lf 170428463464486) (lf 1022431474018287628) (lf 170428463464486) (lf 170428463464486)) (node (lf 135804116066455) (lf 1153018271965249562) (lf 135804116066455) (lf 135804116066455)) (lf 3178773)) (node (node (lf 10404224881745549475850) (lf 10603987034) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 105015911243935) (lf 1022420480512458788) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731139018789) (lf 1153040263003439142) (lf 57731139018789) (lf 57731139018789)) (lf 3162439))) (node (node (node (lf 1204363) (lf 2953019397) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 9372080995515052818484) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107537483) (lf 828747003226963980) (lf 6107537483) (lf 6107537483)) (lf 16040911055)) (node (node (lf 1155085) (lf 1026938371845161046) (lf 1155085) (lf 1155085)) (node (lf 3288719377) (lf 1135023662652145748) (lf 3288719377) (lf 3288719377)) (node (lf 5704933443) (lf 6936696429023057936404) (lf 5704933443) (lf 5704933443)) (lf 17249050869)) (node (node (lf 1220629) (lf 963886874261880860) (lf 1220629) (lf 1220629)) (node (lf 94905178124557991190806554) (lf 1022401787740766228) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288921) (lf 7969741125347505913888) (lf 6510288921) (lf 6510288921)) (lf 3211553)) (node (node (lf 18143888187405) (lf 1135006070465789996) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 1022425978875985968) (lf 1597507) (lf 1597507)) (node (lf 135805324288199) (lf 7969849220534656024624) (lf 135805324288199) (lf 135805324288199)) (lf 3490133))) (node (node (node (lf 1105927) (lf 139646903238684) (lf 1105927) (lf 1105927)) (node (lf 15637815465) (lf 1144016568389943354) (lf 15637815465) (lf 15637815465)) (node (lf 14027432139) (lf 828759097855049740) (lf 14027432139) (lf 14027432139)) (lf 2007219)) (node (node (lf 96216999387275) (lf 15436144742) (lf 96216999387275) (lf 96216999387275)) (node (lf 12148170915) (lf 14362083414) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 846758100114833428) (lf 48933972254741) (lf 48933972254741)) (lf 9445881521099734106302)) (node (node (lf 87421443301523) (lf 138546787385372) (lf 87421443301523) (lf 87421443301523)) (node (lf 33539064504365) (lf 1130517865746268182) (lf 33539064504365) (lf 33539064504365)) (node (lf 1736908) (lf 7969840204539308245024) (lf 1736908) (lf 1736908)) (lf 3260721)) (node (node (lf 7010483411371519295630) (lf 16912449580) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 125907840311491) (lf 17181376611) (lf 125907840311491) (lf 125907840311491)) (node (lf 1049465172316979368) (lf 972880885953790012) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375457))) (node (node (node (lf 598057) (lf 11678048302) (lf 598057) (lf 598057)) (node (lf 837765199679471754) (lf 13690994764) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100949364644900102929465414) (lf 1153035863212032012) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 958517)) (node (node (lf 2214731789) (lf 6040158236) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447589) (lf 17046683744) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 891795195900248086) (lf 1761367) (lf 1761367)) (lf 3383707)) (node (node (lf 10805780631) (lf 1144013272002838580) (lf 10805780631) (lf 10805780631)) (node (lf 139100906021045) (lf 1022408385615937568) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690018337) (lf 936849888569327652) (lf 53332690018337) (lf 53332690018337)) (lf 3506491)) (node (node (lf 2617548835) (lf 963865983809404974) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 1022431477910601798) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 7969849227131725791292) (lf 1958125) (lf 1958125)) (lf 3359091)))) (node (node (node (node (lf 155659) (lf 3473789) (lf 155659) (lf 155659)) (node (lf 1026919682362613892) (lf 117659824472116) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14564270279) (lf 6124958620587021942796) (lf 14564270279) (lf 14564270279)) (node (lf 7315497005) (lf 972891875030270032) (lf 7315497005) (lf 7315497005))) (node (node (lf 2885787659) (lf 963883579015348302) (lf 2885787659) (lf 2885787659)) (node (lf 131403519221903) (lf 1144027563506270286) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396644407632502259728) (lf 855762000834707470) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1040507)) (node (node (lf 3422740499) (lf 1135009369000722460) (lf 3422740499) (lf 3422740499)) (node (lf 101716906541208) (lf 140752723214348) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076770979996205891734) (lf 7969840201240773361690) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326229)) (node (node (lf 837756402512576650) (lf 1294432) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015844126878) (lf 140752723410980) (lf 105015844126878) (lf 105015844126878)) (node (lf 134705812644005) (lf 936849889374634032) (lf 134705812644005) (lf 134705812644005)) (lf 3342663))) (node (node (node (lf 1597587) (lf 102258473926661) (lf 1597587) (lf 1597587)) (node (lf 7046766631) (lf 113262180548666) (lf 7046766631) (lf 7046766631)) (node (lf 13893214411) (lf 693631314737446924) (lf 13893214411) (lf 13893214411)) (lf 16040714415)) (node (node (lf 81000833945388945089052676) (lf 737285) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318457376912) (lf 1135023662652194900) (lf 97318457376912) (lf 97318457376912)) (node (lf 6107586627) (lf 1153009475469443092) (lf 6107586627) (lf 6107586627)) (lf 16980484285)) (node (node (lf 83418980732527781374738436) (lf 1144030862041055260) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015911276699) (lf 1022424877485293588) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311374647496) (lf 7674638256163890004000) (lf 119311374647496) (lf 119311374647496)) (lf 3227941)) (node (node (lf 10478020867438799962132) (lf 113256140750892) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13624713411) (lf 140752723509296) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394310) (lf 7969885249331675054128) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211609))) (node (node (node (lf 581639) (lf 1294343) (lf 581639) (lf 581639)) (node (lf 3154485291) (lf 125356808634426) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 1153018271025725452) (lf 114912724033677) (lf 114912724033677)) (lf 2023603)) (node (node (lf 113810124955787) (lf 102265185058844) (lf 113810124955787) (lf 113810124955787)) (node (lf 837768498751226002) (lf 138552827412566) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564368595) (lf 1153040261795479572) (lf 14564368595) (lf 14564368595)) (lf 17249059068)) (node (node (lf 711652314142883974) (lf 15435874332) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 68723570860077) (lf 1022405086678351898) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034775) (lf 1153029267484344352) (lf 53332690034775) (lf 53332690034775)) (lf 3424565)) (node (node (lf 855771900802154638) (lf 9371756733043346669614) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8412634141899923931268) (lf 1022435875286089788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909421) (lf 972881985465417790) (lf 909421) (lf 909421)) (lf 3490145))) (node (node (node (lf 1384583) (lf 963869285229969460) (lf 1384583) (lf 1384583)) (node (lf 33538124849165) (lf 139651667968076) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858267791) (lf 6124985643284297842702) (lf 114912858267791) (lf 114912858267791)) (lf 7852564533)) (node (node (lf 5436088337) (lf 138546786959388) (lf 5436088337) (lf 5436088337)) (node (lf 134702591025317) (lf 138553901154406) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232775720983) (lf 6493974574551758274586) (lf 52232775720983) (lf 52232775720983)) (lf 3260681)) (node (node (lf 12416393365) (lf 113260301598798) (lf 12416393365) (lf 12416393365)) (node (lf 16912982196) (lf 1022421579755667488) (lf 16912982196) (lf 16912982196)) (node (lf 1585320401457315872) (lf 1153024869706203172) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3408193)) (node (node (lf 11476983971) (lf 1144009971320225838) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 140754334302278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 7969885255928744820796) (lf 1941675) (lf 1941675)) (lf 3506547)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154436131) (lf 12080332852) (lf 3154436131) (lf 3154436131)) (node (lf 15638012101) (lf 6493920523659648335884) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 140751984640088) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 1144027564110495822) (lf 10403029131) (lf 10403029131)) (node (lf 7010555477762724118670) (lf 963886874530332756) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912791199944) (lf 1153040261392826382) (lf 114912791199944) (lf 114912791199944)) (lf 2089211)) (node (node (lf 12013707411) (lf 963883575726948380) (lf 12013707411) (lf 12013707411)) (node (lf 12416516248) (lf 1022408384407977998) (lf 12416516248) (lf 12416516248)) (node (lf 53332287348821) (lf 1153025968546758682) (lf 53332287348821) (lf 53332287348821)) (lf 3277079)) (node (node (lf 102264984453258) (lf 15436333158) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228358177) (lf 1022431475763118118) (lf 4228358177) (lf 4228358177)) (node (lf 9003056068993060733092) (lf 7010609521500759752752) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457359))) (node (node (node (lf 106501) (lf 116553869918215) (lf 106501) (lf 106501)) (node (lf 11342766245) (lf 8412670162993851039802) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 6936696424625011425292) (lf 13893197963) (lf 13893197963)) (lf 811091)) (node (node (lf 112159649513604) (lf 125351037239301) (lf 112159649513604) (lf 112159649513604)) (node (lf 11879645328) (lf 126458065109076) (lf 11879645328) (lf 11879645328)) (node (lf 14295916691) (lf 6936768486617095995412) (lf 14295916691) (lf 14295916691)) (lf 1720444884832075838)) (node (node (lf 117110136316053) (lf 1144031961552699420) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224227824150619963546) (lf 124804502634516) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 119311374549144) (lf 846777895753318432) (lf 119311374549144) (lf 119311374549144)) (lf 3326247)) (node (node (lf 105014166282395) (lf 14227767340) (lf 105014166282395) (lf 105014166282395)) (node (lf 1613893) (lf 124807187726396) (lf 1613893) (lf 1613893)) (node (lf 7047274597) (lf 1153035865627951152) (lf 7047274597) (lf 7047274597)) (lf 3359067))) (node (node (node (lf 1630343) (lf 360453) (lf 1630343) (lf 1630343)) (node (lf 3959808043) (lf 139650460008506) (lf 3959808043) (lf 3959808043)) (node (lf 13758931085) (lf 7674692288364302270476) (lf 13758931085) (lf 13758931085)) (lf 1859795)) (node (node (lf 7600770206283894702214) (lf 10603986972) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11363716799950764785684) (lf 15301640282) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16443449557) (lf 7969714098252183502870) (lf 16443449557) (lf 16443449557)) (lf 2105598)) (node (node (lf 1253401) (lf 102265185058860) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 1022425977399590938) (lf 8389107765) (lf 8389107765)) (node (lf 69825498701911) (lf 972865486751203360) (lf 69825498701911) (lf 69825498701911)) (lf 3408183)) (node (node (lf 6509830173) (lf 9371783754641110941742) (lf 6509830173) (lf 6509830173)) (node (lf 47834058006599) (lf 1130517868430622782) (lf 47834058006599) (lf 47834058006599)) (node (lf 909411) (lf 972891881070067792) (lf 909411) (lf 909411)) (lf 3359079))) (node (node (node (lf 1384581) (lf 12080685108) (lf 1384581) (lf 1384581)) (node (lf 90673421238057828838834188) (lf 116562057658446) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071971074416656582) (lf 7010456380421731205134) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16980549813)) (node (node (lf 11879456911) (lf 11677319196) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759972) (lf 1022398488668962828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12617996333166656897046) (lf 7969714100451206758426) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3195149)) (node (node (lf 14564139161) (lf 116558836482132) (lf 14564139161) (lf 14564139161)) (node (lf 8523341883) (lf 1022435873407041568) (lf 8523341883) (lf 8523341883)) (node (lf 843875) (lf 792724800190939174) (lf 843875) (lf 843875)) (lf 3547567)) (node (node (lf 1351717) (lf 139649654702126) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 1044959922079203408) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 1153035866433257532) (lf 1958059) (lf 1958059)) (lf 3408249)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 783718705347707014) (lf 125356405981236) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8560262142083443769540) (lf 666609716973174796) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8523735119)) (node (node (lf 13624270987) (lf 1144030862511161428) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 116554675732564) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912656949392) (lf 6936669407425293664276) (lf 114912656949392) (lf 114912656949392)) (lf 14020088513050675347516)) (node (node (lf 14161207443) (lf 1035941170838618140) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 1022425976594284558) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288981) (lf 140747823890458) (lf 6510288981) (lf 6510288981)) (lf 3277083)) (node (node (lf 33537319477275) (lf 11677319212) (lf 33537319477275) (lf 33537319477275)) (node (lf 175926021685280) (lf 846773493613166640) (lf 175926021685280) (lf 175926021685280)) (node (lf 13208364209916567371846) (lf 7969840213335401267248) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3342673))) (node (node (node (lf 1155205) (lf 229381) (lf 1155205) (lf 1155205)) (node (lf 11879653541) (lf 9371909862027747311674) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 1153009474932572172) (lf 44535388872717) (lf 44535388872717)) (lf 2023669)) (node (node (lf 9961593089371192508422) (lf 1035953267681312868) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3557187619) (lf 14362034262) (lf 3557187619) (lf 3557187619)) (node (lf 1744981) (lf 882806691967041556) (lf 1744981) (lf 1744981)) (lf 141304358953199)) (node (node (lf 954862087049461892) (lf 139646433181724) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094124085) (lf 124806919012374) (lf 4094124085) (lf 4094124085)) (node (lf 12765696389844702937114) (lf 972878685319921696) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3522861)) (node (node (lf 87421577519247) (lf 139646433181740) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926681079912863791333380) (lf 124808529903696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282128667113555558440) (lf 1153049059767681072) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490139))) (node (node (node (lf 335889) (lf 810743599364210734) (lf 335889) (lf 335889)) (node (lf 12550791339) (lf 117661435084876) (lf 12550791339) (lf 12550791339)) (node (lf 52232238784583) (lf 7674701295563557027852) (lf 52232238784583) (lf 52232238784583)) (lf 2007157)) (node (node (lf 1140973581) (lf 102258474057756) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740181) (lf 1144052852273938522) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771093) (lf 1153018271696814102) (lf 134704738771093) (lf 134704738771093)) (lf 3260675)) (node (node (lf 2214797333) (lf 927837191353778222) (lf 2214797333) (lf 2214797333)) (node (lf 33538661785629) (lf 124804905287706) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364451407) (lf 6936768495413189017636) (lf 69825364451407) (lf 69825364451407)) (lf 3359035)) (node (node (lf 10805821592) (lf 927837187193028654) (lf 10805821592) (lf 10805821592)) (node (lf 98531217821732469624815622) (lf 124807723860036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811051) (lf 140751985377368) (lf 811051) (lf 811051)) (lf 3457387))) (node (node (node (lf 1646737) (lf 954865384510095418) (lf 1646737) (lf 1646737)) (node (lf 34637904994319) (lf 8486466157483194499150) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071971074416623758) (lf 747675609777618958) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 17114783975)) (node (node (lf 14026940557) (lf 1035926877187244060) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424645268) (lf 124806918930444) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 828759098794573850) (lf 135804250415303) (lf 135804250415303)) (lf 3211535)) (node (node (lf 50029725442059) (lf 117658348109910) (lf 50029725442059) (lf 50029725442059)) (node (lf 4228341807) (lf 140754333990944) (lf 4228341807) (lf 4228341807)) (node (lf 1892579) (lf 1153024869840420902) (lf 1892579) (lf 1892579)) (lf 3227973)) (node (node (lf 88253503491431971867082756) (lf 9371864822732938641460) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416069) (lf 1044959922616074328) (lf 5436416069) (lf 5436416069)) (node (lf 1663147) (lf 1153049060572987452) (lf 1663147) (lf 1663147)) (lf 3506553))))) (node (node (node (node (node (lf 548869) (lf 3391869) (lf 548869) (lf 548869)) (node (lf 1026913085091496068) (lf 116560312827956) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047159881) (lf 17181728862) (lf 7047159881) (lf 7047159881)) (node (lf 7315693613) (lf 140750642462788) (lf 7315693613) (lf 7315693613))) (node (node (lf 1138699) (lf 1144016568860000314) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 13825163342) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553310987325458780586000) (lf 846777894545358862) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 25233883224)) (node (node (lf 1543675923) (lf 963872580610506780) (lf 1543675923) (lf 1543675923)) (node (lf 170428463464470) (lf 1022435872064864268) (lf 170428463464470) (lf 170428463464470)) (node (lf 1108004270019068102) (lf 846777895350665242) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3195157)) (node (node (lf 10404368996933625331722) (lf 1294426) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 140200551866543) (lf 1022424878559035428) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280644) (lf 846777896827060272) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211591))) (node (node (node (lf 1335435) (lf 8925839388) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 112162668904506) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 6936669403027247153164) (lf 6107553867) (lf 6107553867)) (lf 16040911023)) (node (node (lf 24740957921293) (lf 1035945571099918422) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288703017) (lf 1026937269984690260) (lf 3288703017) (lf 3288703017)) (node (lf 5704933395) (lf 7674566191972782178324) (lf 5704933395) (lf 5704933395)) (lf 17249050861)) (node (node (lf 46731190542357) (lf 116554675683356) (lf 46731190542357) (lf 46731190542357)) (node (lf 105016045559979) (lf 1022405086275698708) (lf 105016045559979) (lf 105016045559979)) (node (lf 103971162662587912732344344) (lf 828759099197227040) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3244321)) (node (node (lf 33537319477269) (lf 12482723884) (lf 33537319477269) (lf 33537319477269)) (node (lf 4765294659) (lf 1022431476434206768) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288167) (lf 855780692532379696) (lf 135805324288167) (lf 135805324288167)) (lf 3424599))) (node (node (node (lf 122887) (lf 126454441484390) (lf 122887) (lf 122887)) (node (lf 15637881001) (lf 12483035194) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082829) (lf 6936768482219049484300) (lf 114912724082829) (lf 114912724082829)) (lf 2056439)) (node (node (lf 96217938927759) (lf 16912523388) (lf 96217938927759) (lf 96217938927759)) (node (lf 12148170899) (lf 1135024762163822678) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623812) (lf 1153024868632461332) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1153061709118619838)) (node (node (lf 118207768879251) (lf 139646433230876) (lf 118207768879251) (lf 118207768879251)) (node (lf 33539064504349) (lf 1022435872735952918) (lf 33539064504349) (lf 33539064504349)) (node (lf 2064596) (lf 846764697184600096) (lf 2064596) (lf 2064596)) (lf 3309873)) (node (node (lf 720663361889681550) (lf 17046683692) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 125908377182403) (lf 17181728952) (lf 125908377182403) (lf 125908377182403)) (node (lf 1049465172316979368) (lf 103366441812028) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408225))) (node (node (node (lf 79791760605869320014184452) (lf 1144009971790233646) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 1144026463994642508) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465358) (lf 1153040261258608652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389566565)) (node (node (lf 3288473613) (lf 6442811420) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447573) (lf 138553766936676) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775721043) (lf 936831192174034966) (lf 52232775721043) (lf 52232775721043)) (lf 3178761)) (node (node (lf 12416393367) (lf 12483543098) (lf 12416393367) (lf 12416393367)) (node (lf 12685099188) (lf 1022413883174158368) (lf 12685099188) (lf 12685099188)) (node (lf 53332689952801) (lf 140749837729828) (lf 53332689952801) (lf 53332689952801)) (lf 3522875)) (node (node (lf 11208532131) (lf 117659421818926) (lf 11208532131) (lf 11208532131)) (node (lf 127008023109831) (lf 1022435875957178438) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941731) (lf 8560145037491505184828) (lf 1941731) (lf 1941731)) (lf 3391859)))) (node (node (node (node (lf 548875) (lf 3506557) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 9298122882434240004148) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 7010402336126691033100) (lf 15638012103) (lf 15638012103)) (node (lf 16980484325) (lf 1153040265822011472) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812062219) (lf 13825515598) (lf 1812062219) (lf 1812062219)) (node (lf 96218744414351) (lf 126457662455886) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396644407632368042000) (lf 1153025967741452302) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1007707)) (node (node (lf 5570224147) (lf 1144016568389681180) (lf 5570224147) (lf 5570224147)) (node (lf 12416614568) (lf 1022398488803180558) (lf 12416614568) (lf 12416614568)) (node (lf 1108004270018969750) (lf 1153024869035114522) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3162391)) (node (node (lf 86871821664394) (lf 139648580960352) (lf 86871821664394) (lf 86871821664394)) (node (lf 139650796044462) (lf 124806919143462) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108474179749) (lf 972878686393663536) (lf 128108474179749) (lf 128108474179749)) (lf 3440973))) (node (node (node (lf 1597603) (lf 102263507337244) (lf 1597603) (lf 1597603)) (node (lf 3288670245) (lf 9371873833230728282170) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 1153006176397639692) (lf 13758980291) (lf 13758980291)) (lf 958563)) (node (node (lf 81000834017446539126980612) (lf 1089626) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879694504) (lf 1144030862041153620) (lf 11879694504) (lf 11879694504)) (node (lf 6107586579) (lf 828752501322055700) (lf 6107586579) (lf 6107586579)) (lf 9445872513900345131196)) (node (node (lf 83418980840614172431630340) (lf 117653784674332) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911211163) (lf 1022425976996937748) (lf 105015911211163) (lf 105015911211163)) (node (lf 977398781112287384) (lf 7969786161343779700768) (lf 977398781112287384) (lf 977398781112287384)) (lf 3162407)) (node (node (lf 10478020867438799962124) (lf 13825065004) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13624729795) (lf 140749300523056) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 1153030368069730352) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227993))) (node (node (node (lf 1171591) (lf 1294471) (lf 1171591) (lf 1171591)) (node (lf 3020251171) (lf 9298185936127558189114) (lf 3020251171) (lf 3020251171)) (node (lf 15906513101) (lf 846777894411141132) (lf 15906513101) (lf 15906513101)) (lf 2056419)) (node (node (lf 113811198697611) (lf 112160789856284) (lf 113811198697611) (lf 113811198697611)) (node (lf 1482805) (lf 139652339056726) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 140747421237268) (lf 119311307530437) (lf 119311307530437)) (lf 17249059068)) (node (node (lf 7895918115861830975622) (lf 16912449564) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860061) (lf 124806919045146) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690034767) (lf 891800693458386976) (lf 53332690034767) (lf 53332690034767)) (lf 3473717)) (node (node (lf 855771350710796430) (lf 837765194242801710) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8412670170696942895236) (lf 1044959920737026108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 893027) (lf 104465953439806) (lf 893027) (lf 893027)) (lf 3514795))) (node (node (node (lf 1646727) (lf 98964972716084) (lf 1646727) (lf 1646727)) (node (lf 59926403915789) (lf 954876376740692046) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967695) (lf 7010429358823966933006) (lf 131405666967695) (lf 131405666967695)) (lf 7852433461)) (node (node (lf 5436219409) (lf 139646432804892) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025301) (lf 139653412798566) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 828750302701420570) (lf 48934106488855) (lf 48934106488855)) (lf 3293449)) (node (node (lf 14563877013) (lf 113260301647950) (lf 14563877013) (lf 14563877013)) (node (lf 1564735) (lf 1022424878290599968) (lf 1564735) (lf 1564735)) (node (lf 1585320401457250336) (lf 1153025969217847332) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3440961)) (node (node (lf 12013854883) (lf 9298185929530488422446) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489772093574) (lf 1022435876628267088) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958115) (lf 1153030368875036732) (lf 1958115) (lf 1958115)) (lf 3539315)))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1138821) (lf 1138821)) (node (lf 6912598055) (lf 1144013269855060020) (lf 6912598055) (lf 6912598055)) (node (lf 14564335817) (lf 828743704692031500) (lf 14564335817) (lf 14564335817)) (node (lf 8523735143) (lf 1153049062452035672) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476770955) (lf 1026937272199315540) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 963886874932985940) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 941365585509941392) (lf 140747018584078) (lf 941365585509941392) (lf 941365585509941392)) (lf 2056379)) (node (node (lf 14161191059) (lf 113255738097692) (lf 14161191059) (lf 14161191059)) (node (lf 101716906541208) (lf 124806918946830) (lf 101716906541208) (lf 101716906541208)) (node (lf 5973401685) (lf 1153030366593335322) (lf 5973401685) (lf 5973401685)) (lf 3326231)) (node (node (lf 837756402512576650) (lf 16912728188) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228259873) (lf 1130517866820010022) (lf 4228259873) (lf 4228259873)) (node (lf 9003074083391570215076) (lf 7231970450385677025328) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178833))) (node (node (node (lf 172037) (lf 8926216220) (lf 172037) (lf 172037)) (node (lf 11879653543) (lf 116560715481146) (lf 11879653543) (lf 11879653543)) (node (lf 927853687049044106) (lf 7674566187574735667212) (lf 927853687049044106) (lf 927853687049044106)) (lf 811059)) (node (node (lf 112159850864772) (lf 786437) (lf 112159850864772) (lf 112159850864772)) (node (lf 1466419) (lf 138552693194836) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 7010555462912068419604) (lf 14430134467) (lf 14430134467)) (lf 1720444884831944766)) (node (node (lf 810731505810817156) (lf 6443188252) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224218816401005428890) (lf 1044959918052671508) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 119311240331416) (lf 855785095008075808) (lf 119311240331416) (lf 119311240331416)) (lf 3375405)) (node (node (lf 88521357582479) (lf 117654187327532) (lf 88521357582479) (lf 88521357582479)) (node (lf 55530505150531) (lf 103366442049596) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273498697) (lf 972874282844225584) (lf 57731273498697) (lf 57731273498697)) (lf 3391835))) (node (node (node (lf 139269) (lf 1089580) (lf 139269) (lf 139269)) (node (lf 3959775267) (lf 9371873843126332932172) (lf 3959775267) (lf 3959775267)) (node (lf 15906480269) (lf 7969840193544191967244) (lf 15906480269) (lf 15906480269)) (lf 1859763)) (node (node (lf 7600842263877932630150) (lf 1294364) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363716796102272647188) (lf 15435874394) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564368533) (lf 720658410059857942) (lf 14564368533) (lf 14564368533)) (lf 2105596)) (node (node (lf 1677910037) (lf 10603937836) (lf 1677910037) (lf 1677910037)) (node (lf 4094009373) (lf 1022431474957811738) (lf 4094009373) (lf 4094009373)) (node (lf 69825498701903) (lf 1153040262600785952) (lf 69825498701903) (lf 69825498701903)) (lf 3424567)) (node (node (lf 10625756950164750401552) (lf 112161863598126) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 56630687948871) (lf 1022425980218163268) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 114361558089808) (lf 909387) (lf 909387)) (lf 3457383))) (node (node (node (lf 1646725) (lf 1135006071070359604) (lf 1646725) (lf 1646725)) (node (lf 1433647) (lf 963883575995449422) (lf 1433647) (lf 1433647)) (node (lf 936862535504150670) (lf 1153006176531857422) (lf 936862535504150670) (lf 936862535504150670)) (lf 16443547861)) (node (node (lf 14026940559) (lf 837768490630152220) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759956) (lf 1022405085738827788) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12617969311018801217558) (lf 720660609083113498) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3244301)) (node (node (lf 1269787) (lf 116558836531284) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 124805307940896) (lf 516143) (lf 516143)) (node (lf 811075) (lf 1153018272770555942) (lf 811075) (lf 811075)) (lf 3424579)) (node (node (lf 55528357437477) (lf 837768493180338228) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436416071) (lf 140752723771472) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 972880879913992252) (lf 1859787) (lf 1859787)) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 126455917625396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 1153002877862707212) (lf 1663051) (lf 1663051)) (lf 8523735087)) (node (node (lf 11476885643) (lf 117656670388310) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 1026937269984641108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 693635712783958036) (lf 1728595) (lf 1728595)) (lf 1711436586065756220)) (node (node (lf 12013756563) (lf 13825064988) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 1022431474152505358) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385289) (lf 828752502127362080) (lf 5973385289) (lf 5973385289)) (lf 3375389)) (node (node (lf 15944730714125) (lf 837768490630152236) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441185969645944864) (lf 1022420481317765168) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 13208364209916567371814) (lf 846773493277622320) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3375445))) (node (node (node (lf 1220741) (lf 1089564) (lf 1220741) (lf 1220741)) (node (lf 12416524453) (lf 102261024571450) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386436) (lf 7969732107153134878732) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2056437)) (node (node (lf 81605370723237347941498886) (lf 15301910628) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 483379) (lf 1144031961552732246) (lf 483379) (lf 483379)) (node (lf 48933972369477) (lf 936849887495585812) (lf 48933972369477) (lf 48933972369477)) (lf 141304358953151)) (node (node (lf 954862087250813060) (lf 125351037239324) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4094124077) (lf 1022424877619511318) (lf 4094124077) (lf 4094124077)) (node (lf 12765696388194831515674) (lf 101165807943712) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3408175)) (node (node (lf 105014032031895) (lf 786476) (lf 105014032031895) (lf 105014032031895)) (node (lf 97926681115941660810297348) (lf 138002669437008) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608659657) (lf 855787295641944124) (lf 128108608659657) (lf 128108608659657)) (lf 3539291))) (node (node (node (lf 598033) (lf 837765197128482862) (lf 598033) (lf 598033)) (node (lf 11745452171) (lf 112156629221452) (lf 11745452171) (lf 11745452171)) (node (lf 44535523106831) (lf 855760901323079692) (lf 44535523106831) (lf 44535523106831)) (lf 1024117)) (node (node (lf 2214731791) (lf 113254932512796) (lf 2214731791) (lf 2214731791)) (node (lf 103915996995749) (lf 15301640288) (lf 103915996995749) (lf 103915996995749)) (node (lf 14295802005) (lf 846777895082229782) (lf 14295802005) (lf 14295802005)) (lf 3416479)) (node (node (lf 5972893717) (lf 11678236718) (lf 5972893717) (lf 5972893717)) (node (lf 68723570810925) (lf 1044959918455324698) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364418639) (lf 7969786163542802956324) (lf 69825364418639) (lf 69825364418639)) (lf 3391803)) (node (node (lf 10805821584) (lf 113261375242286) (lf 10805821584) (lf 10805821584)) (node (lf 98531217821735768226848774) (lf 1044959921273897028) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1007659) (lf 17181376606) (lf 1007659) (lf 1007659)) (lf 3506539))) (node (node (node (lf 1384601) (lf 963872583764852794) (lf 1384601) (lf 1384601)) (node (lf 34637770711055) (lf 117661569302606) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071970524325265550) (lf 1153012773601722382) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 17114783959)) (node (node (lf 11879587985) (lf 12080021532) (lf 11879587985) (lf 11879587985)) (node (lf 4228276247) (lf 1022420478901846028) (lf 4228276247) (lf 4228276247)) (node (lf 119311441649815) (lf 6936768489915630878746) (lf 119311441649815) (lf 119311441649815)) (lf 3244303)) (node (node (lf 50031738724379) (lf 117658348159062) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 1022408385884373028) (lf 8523341883) (lf 8523341883)) (node (lf 1859779) (lf 855775194974240806) (lf 1859779) (lf 1859779)) (lf 3260741)) (node (node (lf 88255274378863047984037892) (lf 113261777895476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286981) (lf 140752723837016) (lf 5973286981) (lf 5973286981)) (node (lf 9224444023323630321834) (lf 891817186132803646) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539321))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 90119) (lf 90119)) (node (lf 8412526037914533249156) (lf 963869282344288308) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 17181925470) (lf 13490512069) (lf 13490512069)) (node (lf 8389501005) (lf 1153035867104346182) (lf 8389501005) (lf 8389501005))) (node (node (lf 1006739467) (lf 13691297868) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155279) (lf 1144027563506221134) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396576851988690042896) (lf 140749837549582) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 25233784920)) (node (node (lf 1812111379) (lf 102260621656092) (lf 1812111379) (lf 1812111379)) (node (lf 170428463366166) (lf 124803965763596) (lf 170428463366166) (lf 170428463366166)) (node (lf 972895731106496662) (lf 140749837647898) (lf 972895731106496662) (lf 972895731106496662)) (lf 3227925)) (node (node (lf 102815008776339) (lf 139648580960346) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551866527) (lf 124805576376356) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076773038304280612) (lf 855785096081817648) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227975))) (node (node (node (lf 1597579) (lf 98964972404764) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 927843783860142138) (lf 2751782949) (lf 2751782949)) (node (lf 6107521091) (lf 7674539165976971395084) (lf 6107521091) (lf 6107521091)) (lf 17114718415)) (node (node (lf 42334217805837) (lf 14362386518) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288702993) (lf 1035944469373648980) (lf 3288702993) (lf 3288702993)) (node (lf 6107619411) (lf 7969714097152671875092) (lf 6107619411) (lf 6107619411)) (lf 141304224653501)) (node (node (lf 46732801187861) (lf 1035944469373550620) (lf 46732801187861) (lf 46732801187861)) (node (lf 105016045559963) (lf 124806918995988) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311441764553) (lf 6936768493214165762080) (lf 119311441764553) (lf 119311441764553)) (lf 3277089)) (node (node (lf 33537319477261) (lf 1135009369000722476) (lf 33537319477261) (lf 33537319477261)) (node (lf 97322144410151951708749891) (lf 1044959919931719728) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 128108608413863) (lf 1153025970023153712) (lf 128108608413863) (lf 128108608413863)) (lf 3490135))) (node (node (node (lf 188423) (lf 1294341) (lf 188423) (lf 188423)) (node (lf 8560118009301034123428) (lf 1135009369001033786) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980237) (lf 7010555458514021908492) (lf 13758980237) (lf 13758980237)) (lf 2023651)) (node (node (lf 113810124972175) (lf 17046741118) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550824099) (lf 1144031961552781398) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486623764) (lf 855765299369590804) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1153061709118554302)) (node (node (lf 118208171548823) (lf 15301640220) (lf 118208171548823) (lf 118208171548823)) (node (lf 68723570860085) (lf 124804636852246) (lf 68723570860085) (lf 68723570860085)) (node (lf 2064588) (lf 1153024869437767712) (lf 2064588) (lf 2064588)) (lf 3375413)) (node (node (lf 855771900802187414) (lf 810743596881182766) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 125908377247941) (lf 1022424880169648188) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108541313192) (lf 140750106329148) (lf 128108541313192) (lf 128108541313192)) (lf 3440993))) (node (node (node (lf 1187975) (lf 927840488210939956) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 125358016593996) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300559) (lf 140746884366348) (lf 114912858300559) (lf 114912858300559)) (lf 8389566549)) (node (node (lf 5435957261) (lf 126450682658844) (lf 5435957261) (lf 5435957261)) (node (lf 134702859493557) (lf 139653278580836) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106587159) (lf 1153035863883120662) (lf 48934106587159) (lf 48934106587159)) (lf 3211529)) (node (node (lf 14563877015) (lf 1144016570537721914) (lf 14563877015) (lf 14563877015)) (node (lf 138551150198964) (lf 124806919094304) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332287299617) (lf 7010609514903689986084) (lf 53332287299617) (lf 53332287299617)) (lf 3350935)) (node (node (lf 11476967587) (lf 11677679662) (lf 11476967587) (lf 11476967587)) (node (lf 7896134315035445444742) (lf 124807858077766) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056429) (lf 1153025970828460092) (lf 2056429) (lf 2056429)) (lf 3424627)))) (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (node (lf 3154452519) (lf 9371909858729212428340) (lf 3154452519) (lf 3154452519)) (node (lf 14027399365) (lf 5682263784414951669772) (lf 14027399365) (lf 14027399365)) (node (lf 15906676941) (lf 140751447769168) (lf 15906676941) (lf 15906676941))) (node (node (lf 2885902347) (lf 13825531982) (lf 2885902347) (lf 2885902347)) (node (lf 105015105904783) (lf 138552290541646) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858317001) (lf 1153030365788028942) (lf 114912858317001) (lf 114912858317001)) (lf 1007675)) (node (node (lf 10134659219) (lf 13690830876) (lf 10134659219) (lf 10134659219)) (node (lf 12416614552) (lf 1022401787338113038) (lf 12416614552) (lf 12416614552)) (node (lf 1108003719927611542) (lf 7674701303260138422298) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211543)) (node (node (lf 102265185853586) (lf 15302115428) (lf 102265185853586) (lf 102265185853586)) (node (lf 139650795946142) (lf 1022424878693253158) (lf 139650795946142) (lf 139650795946142)) (node (lf 9003074085041039229124) (lf 101166881685552) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457357))) (node (node (node (lf 7158066364012550996100) (lf 102258473926663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 954865381624414266) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 6493974566855176880140) (lf 13758980235) (lf 13758980235)) (lf 958547)) (node (node (lf 79174300680324) (lf 737287) (lf 79174300680324) (lf 79174300680324)) (node (lf 11879694480) (lf 9298185950421209350228) (lf 11879694480) (lf 11879694480)) (node (lf 14430150867) (lf 7010510426915794632724) (lf 14430150867) (lf 14430150867)) (lf 2089087)) (node (node (lf 83418980840616371656237060) (lf 117654187327516) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9224227824150620029098) (lf 1022431474555158548) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 119311374647448) (lf 792721501656055840) (lf 119311374647448) (lf 119311374647448)) (lf 3227943)) (node (node (lf 88521357615255) (lf 1144027563506122796) (lf 88521357615255) (lf 88521357615255)) (node (lf 14161600707) (lf 140754334122032) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 7969930285327948841008) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277145))) (node (node (node (lf 1237127) (lf 8926265388) (lf 1237127) (lf 1237127)) (node (lf 3959791659) (lf 126456320278586) (lf 3959791659) (lf 3959791659)) (node (lf 14027432077) (lf 140749837533196) (lf 14027432077) (lf 14027432077)) (lf 2056403)) (node (node (lf 113811198828687) (lf 113260301500444) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538661720085) (lf 786522) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295916693) (lf 1153049057888632852) (lf 14295916693) (lf 14295916693)) (lf 17249059068)) (node (node (lf 963853893275631750) (lf 17046683676) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094074925) (lf 1022420479841370138) (lf 4094074925) (lf 4094074925)) (node (lf 69825498701915) (lf 936836689732173856) (lf 69825498701915) (lf 69825498701915)) (lf 3522869)) (node (node (lf 1318945) (lf 837765194645454894) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 140754334220348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 893003) (lf 140750240546878) (lf 893003) (lf 893003)) (lf 3424613))) (node (node (node (lf 1187973) (lf 1026919680013271092) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307651620) (lf 954876377143345230) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 113813078204559) (lf 675618015739559950) (lf 113813078204559) (lf 113813078204559)) (lf 16980549861)) (node (node (lf 9731956877) (lf 927837185984806940) (lf 9731956877) (lf 9731956877)) (node (lf 103915996881045) (lf 139654889193596) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641372183) (lf 6936696432321592819738) (lf 52232641372183) (lf 52232641372183)) (lf 3326217)) (node (node (lf 12416458905) (lf 13825720398) (lf 12416458905) (lf 12416458905)) (node (lf 516155) (lf 1022425977802244128) (lf 516155) (lf 516155)) (node (lf 1585320401054597152) (lf 1153040262869221412) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3473729)) (node (node (lf 12013887651) (lf 126455514972206) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489704943750) (lf 124808529166416) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056431) (lf 7969930291925018607676) (lf 2056431) (lf 2056431)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 12080382004) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077641) (lf 6936642381429482881036) (lf 15638077641) (lf 15638077641)) (lf 7449927759)) (node (node (lf 13624254603) (lf 14228168788) (lf 13624254603) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 8412679184486756958292) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912791199888) (lf 5903651739295679725588) (lf 114912791199888) (lf 114912791199888)) (lf 2072701)) (node (node (lf 10403111059) (lf 113256140750876) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 1022420479036063758) (lf 1531963) (lf 1531963)) (node (lf 53332287348809) (lf 936833391197290522) (lf 53332287348809) (lf 53332287348809)) (lf 3162395)) (node (node (lf 18143888236565) (lf 17046945918) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094042145) (lf 1044959919260631078) (lf 4094042145) (lf 4094042145)) (node (lf 1892455) (lf 7305757426680649449520) (lf 1892455) (lf 1892455)) (lf 3244369))) (node (node (node (lf 303109) (lf 6442680327) (lf 303109) (lf 303109)) (node (lf 12416524455) (lf 963872580879171642) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 7969714092754625363980) (lf 1679437) (lf 1679437)) (lf 679987)) (node (node (lf 1171471) (lf 1089632) (lf 1171471) (lf 1171471)) (node (lf 434227) (lf 139652204838996) (lf 434227) (lf 434227)) (node (lf 14430134419) (lf 1153018271562596372) (lf 14430134419) (lf 14430134419)) (lf 14093884496544365527102)) (node (node (lf 954846693886673028) (lf 126450683035676) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227823600260169882) (lf 140752723279892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696389844703002698) (lf 882806692772347936) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3391789)) (node (node (lf 105014166282391) (lf 14362001452) (lf 105014166282391) (lf 105014166282391)) (node (lf 46734412161093) (lf 124807724597316) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274537) (lf 1153040263674527792) (lf 7047274537) (lf 7047274537)) (lf 3440987))) (node (node (node (lf 335877) (lf 138547391594540) (lf 335877) (lf 335877)) (node (lf 3959775243) (lf 954875277631717452) (lf 3959775243) (lf 3959775243)) (node (lf 8707800064226900869260) (lf 846753702068322316) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1728691)) (node (node (lf 7600842271574514024582) (lf 139648580960284) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103916265447603) (lf 16912449626) (lf 103916265447603) (lf 103916265447603)) (node (lf 134704738771141) (lf 1153009475603660822) (lf 134704738771141) (lf 134704738771141)) (lf 3195139)) (node (node (lf 2214797335) (lf 1294380) (lf 2214797335) (lf 2214797335)) (node (lf 8389107757) (lf 1130517866014703642) (lf 8389107757) (lf 8389107757)) (node (lf 52232909938767) (lf 140748226543648) (lf 52232909938767) (lf 52232909938767)) (lf 3473719)) (node (node (lf 88521290481808) (lf 7896134300734210031662) (lf 88521290481808) (lf 88521290481808)) (node (lf 98530627489893313900199942) (lf 1022431477776384068) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 140751448506448) (lf 909355) (lf 909355)) (lf 3342697))) (node (node (node (lf 1253521) (lf 1144013269854748677) (lf 1253521) (lf 1253521)) (node (lf 34637904994343) (lf 963883576398102606) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781587041621250719886) (lf 720654012013346830) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16443547829)) (node (node (lf 10805715085) (lf 98962489376796) (lf 10805715085) (lf 10805715085)) (node (lf 9002839869819446395028) (lf 1022407284762116108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 1153009475872096282) (lf 119311441748167) (lf 119311441748167)) (lf 3260685)) (node (node (lf 32437539397651) (lf 1026937273877037140) (lf 32437539397651) (lf 32437539397651)) (node (lf 1040447) (lf 1044959918857977888) (lf 1040447) (lf 1040447)) (node (lf 811043) (lf 855785095410728998) (lf 811043) (lf 811043)) (lf 3178821)) (node (node (lf 55528894308389) (lf 102266661453876) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286983) (lf 140754334384208) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 1153040264479834172) (lf 1859755) (lf 1859755)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 125353386082309) (lf 1335431) (lf 1335431)) (node (lf 1035920284480454790) (lf 9371981916323250487348) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302231115) (lf 5903651734897633214476) (lf 5302231115) (lf 5302231115)) (lf 7449731119)) (node (node (lf 13624369291) (lf 117654187327493) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 1035944469373599828) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1153006176934510612) (lf 5839167571) (lf 5839167571)) (lf 1711436586065690684)) (node (node (lf 14161240211) (lf 1135020364117164060) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 124804099981326) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385241) (lf 1153011675298037792) (lf 5973385241) (lf 5973385241)) (lf 3490077)) (node (node (lf 33537051025429) (lf 98962489376812) (lf 33537051025429) (lf 33537051025429)) (node (lf 175926021586976) (lf 1130506872374657072) (lf 175926021586976) (lf 175926021586976)) (node (lf 135805726957799) (lf 8560136023695180660784) (lf 135805726957799) (lf 135805726957799)) (lf 3391829))) (node (node (node (lf 1351813) (lf 229383) (lf 1351813) (lf 1351813)) (node (lf 15637749925) (lf 12482986042) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531386380) (lf 1153011673955860492) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2007267)) (node (node (lf 9961593105863934074886) (lf 1135032459349426276) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 417827) (lf 1026938369496318038) (lf 417827) (lf 417827)) (node (lf 48933972369429) (lf 140749837598740) (lf 48933972369429) (lf 48933972369429)) (lf 141304358887615)) (node (node (lf 1237015) (lf 126450683084828) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 1022425977131155478) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825607806998102042) (lf 140749837697056) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3457327)) (node (node (lf 105014032031887) (lf 15301640236) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681115943860034904068) (lf 124809066774616) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108541542600) (lf 882808893406216252) (lf 128108541542600) (lf 128108541542600)) (lf 3162463))) (node (node (node (lf 335897) (lf 963865986829303854) (lf 335897) (lf 335897)) (node (lf 12550758563) (lf 13690945612) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784527) (lf 1153025967607234572) (lf 52232238784527) (lf 52232238784527)) (lf 958565)) (node (node (lf 3288473615) (lf 116553870049308) (lf 3288473615) (lf 3288473615)) (node (lf 103915996995733) (lf 15435874400) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443416725) (lf 140749837615126) (lf 16443416725) (lf 16443416725)) (lf 3514795)) (node (node (lf 5972959257) (lf 98966650486836) (lf 5972959257) (lf 5972959257)) (node (lf 68723570810909) (lf 140752723329050) (lf 68723570810909) (lf 68723570810909)) (node (lf 12913288357932668993614) (lf 1153018272636338212) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3440955)) (node (node (lf 88521290481808) (lf 8412670156396781273134) (lf 88521290481808) (lf 88521290481808)) (node (lf 118211393167559) (lf 140752723673156) (lf 118211393167559) (lf 118211393167559)) (node (lf 614443) (lf 140753059119208) (lf 614443) (lf 614443)) (lf 3285391))) (node (node (node (lf 1646745) (lf 1026922978548154426) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 9298122896727891165262) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 6936768483318561112078) (lf 1712209) (lf 1712209)) (lf 16577781975)) (node (node (lf 14027071633) (lf 1144013269854748700) (lf 14027071633) (lf 14027071633)) (node (lf 3422871575) (lf 1022424876948422668) (lf 3422871575) (lf 3422871575)) (node (lf 135804250415255) (lf 7010555466210603302938) (lf 135804250415255) (lf 135804250415255)) (lf 3260687)) (node (node (lf 50031738707987) (lf 14362591318) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705583) (lf 1022413883442593828) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 1153025969352065062) (lf 1859747) (lf 1859747)) (lf 3293509)) (node (node (lf 88255274414891845003001860) (lf 9371873829932193398836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 140754334449752) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 936853182406590526) (lf 1941613) (lf 1941613)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p28945 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x59c0a546f39cee1bca781c305102e3c063fb87549dff0d444d1c35513451f9e3fb87e70c711d2640387488f5b1fbc3d64efd8e423bee3ff86f89df3075477bc7ad1deb1fbc3924ef390021bca778c0ff01053bbe023870f02811bae03286eb0f5d3bae77586e89ddb1eb4775c7ef0f2d3ba6026829c8e571fbc3954ee781ea020a3ddce2307311ae60b980828323156425385390f761f343b1881b063e175c35c418f8322008c0c74ee59c4e199c2e786989dc701fc24c4eab8d2618a47554ee18eca1dcc3de46c38d2619ec31086c28d6b1a3c1be86b49c2f385c3d94edf81fa077a3d2c7f70f493a1e3b987648fab1f843ea45e18bc23a1c3b04e838d1e0df4741481190223a5276ece1d10053b6e347836f1d053b66253854b0a6d3b5e080849b1dab02041594ed38c2a1ac23cec7cb0f393b462e08ecf84820c52766c41301051c5e3ff87169d971c9c764c6eb00c93b1e11f85c69d8b1a541c286c69d87169c2e24e858dc61ac23edc7db0bc120160538c668f6b19f436046dd8dba2012371c68d1022205437186dd10061ed474285cf0d3d3a5e34684230c0e3a5a760c25b0bf93afe34a825b070a18a4364864b066d3af606784789d771a5412d83850c520cbc32586c89d73204c3d9479d8d1a1e7275bc5d50d611ade34586b69d6b2014403876a8f971a2440888150dc61b7440187b51d691b7e36f87ca9d6b14ec29c85cf0c5e1a62297c3771c0114ae28984f28a1b14ac03f852e896312c4259802e855f1a541c386c8855b0abc03c82ac8a0f143432485068d67187434583810d653ace2198431005d3ac67448eaf8d1618543594ead8af6188c1f2867f0b5d3aae1c286c29d5308e411985909d4f15ec2bf821c8fb3178413f87d9100e1cf2752c6df0f753a8e3038ea18ab61a2c74f869910061b8c40887709d3f156c212861b0d1618bc35884970a6d3a7640387b4885b10bc216802e892f125c3da4e9b8afa15fc0174e998aba1ac23c7c7e10f1d3a5e40a86dd0f6a204437188030d3218bc29b4e958d161aca749c60f0bf93a462bc866f0c1a1642747c68b06ee1aca746c0cf04b60e0c14c4e8b84b60a62744ce7f10213a1e3f087da9d0b1a3429b862f0d393a0e15e831a8d631a2c3584e818f6639fe40988028e7f1f8439f4e7d8436189410f46eb8fbe1baa17dc3a907d10bc6178864305f539ee07e81e09cf31c1473bc8010e4539d608a81130cb1015e02d8057011202a2739c2c1065d39c632586570a0939be01e816b010539b633b82f49cd70bd41788677047e1712734c2f50cf216241e643ad80a60eb421583e69ccf15e42be83ca9ccb014411b80829cc7044409a4e61822205ac09a4e5f80a610340414e5d8076396272dc57b0d2619ec32c4e5982220ba409a418b864e062a057c03b015d1ca640087289ca701447294e558466395272bc16f03bd395602881e5043d394e10f8019010500060068007000201941eb86e50f071ffc3c146a18dc6200c3504e518d22183433786ac9c9f393c35088030dc61d6c3f1831b0bb618e2727c5cd0ba218e418d8e4d8fce1fdc3af4e4b821e04ea3eec0770a591e463c885e10dbe1f72724c49f0a2613c20d5c1ab15a939060e9856a9c4318ac23e4e1d90261d6a70cce430ad1385e40987c2892f1b7440a4493892601ec24b4ab38902107c21f4a8d87c200ba534c4810ad906ae4a5899315da2a343718769035605d40be8a4f0d2a385c0e98a69066e096c4f783791565385e1b6838313de2ace4e0871d854238620d5caed12962a34371876903561c74527475d8d161d743b186dd0dbe20543dd879d8d62175429d41ad8c1606b238ec1d3067e0dcc1cd41ab95da252c54686e3100606ac7108aea83572bb44a58a8d0dc61e743b4871d0356074c53486a90a9e1a2c70b836d1c76205436e87b51c3929a61608a1d06a20ddc1cd471d8cb619cc3388a1d1566146c2508127098d06ae34a894b151a1b8c38e81d314d20ce41b189c103562872534c94b0d5a39045344a8d8a9e20443d9868b0d6a1ac41b685d5151a14ec0be8a4e9c8f0b0417c458f8af2163a722c7110fde1bf23b8c68b0c361ac2370c6e10ee1390e70f87c294d3252c46086110d4a29a44e08d47014e316407b80b49c830d544e04e218d1638844e04e3f8af20f1c2ca4e3d8cd218241ae869a9c771a2c35a4e1b902a09ce403875c835b029c13941ab835606b409380a71c3538e615c831a9c6f0c3469f4e35890215a2719c4130b8d38c634587b30f6a1b8c36e8803102a1a642e586b0951b1a5434586b1151a175430e853b13de05d412d83369c5f1be43ff87949c2f1a5470b832e861f146c342430d861e01f41864e2d8cba181c34d4e2b8a3238a633186849c4f1a3425085369c4b0a8430e837907321acc711c7691c3f204c4084e178d2a0cc40ba89c10be61a3470b8aeb0c12388440186e30f6614ec70f85389c43182434f83611295387e2ea868d094e18bc564869910061b8c40886b115da19f43644e178d2a0cc40ba868d1c2e387629d85390846128470dca690a822aca70bc9c104b627bc3d986e30ed20a8470b894b1c33074c1aa839c9c2f0dd44f74a8d858e230c35a86b106da0e04309861b132627bc546825b019e0a7414c8235043d07761aa80a70359076e0ed807703b9170603b807d056516fe2df80810b81) (q (ReplayFast.packedGroup 6 0x1d9c0324f738d021e663cc87f0853b096c14e47759d4a1dd27adc60d1eb53dc604c80d09edf1b743f94f6d848a170a7b5c65f1ed316cc3414f678f421eda7b2c2990536096410f4f6384b60cba06bc09901ad3d862bc83c709c23d7e73a81348feb3a7436e87f49ebb1c3436d4f5b8cde163a7acc09901a53d5e21187de8f6b18a43da4f558c521b1a70bce170ad53d4e30386989ea3183c33a83c70b1d3b963038ee51d021a627a7c6110d593d2631387b49e2303fc0ec4ee5894e3b6621185369cd315041e64e59884a14da71cc0f10105389628c86809bcb189c3604a8384961f5a23ac5f108e9204e1d483ea900f1454340480180963d223ffc0411cd11fde3448e4e83231a3c0c847f58d123b923f7c68b1c491fb62ad87708eb706943ad47eb8d1e38e23f4c04715051f8e2b98f108fc31a2c6f247df8d1a3b623edc16506151f4e0b58e588317024c0c547cd81f20aca18fc68f063d16162b88584825300d4094459b8ae6166a0fec03703f907fe01b81fe83f700dc0fd43bb80720eea1dcc03907710ef601c83bc815b00cc05640a9806602a2055c033015505060238140825b00d409640b9808a02e205ec0450179030602280c0817f011405f42178092085a097c035025d0efe01c83be825700d409543d980960f621edc04b07b50f5e02583d687bb012c1ee459d8ae6167239bc8070e6d1e7e403879e8ddb204c376479990261f4a3a8c8130ea1004e3ef80128efb1f7c3be46f78fbe1bda3a1c7df0e851bfe3ef86fe8f131f7c3cc47878fbe1e2236cc7ef0db11dee3f7877a8e5f1fbc39747118fde1c42383c7ef0e0d1dce3f787868eb31dcc3ac474f8ee61d3a39dc7730e751e9e3e687a68f471f343d1471f8f9a1c7a3ebc7e10fb50e9e3fb83a68f431fdc3fa474b8fee1d2a3c0c7f70f411d9e3b387808f831d9c3eb47b18ece1ec23cdc7670f351e2e3b3878a8e8b1f043a247318f821cc236bc8010dad1de640087788f7f1ffc3df472d8ffe1cb231cc7ed0c711dd63f586388ddf1fa431c46ed8fc618e21d3c775074d019637780648dcf1bb403246e58dce019236dc6e500c9004e36d80128db31b6400946d78dae004a3b2c7650ee6207435b431b8d1e0c6a191c68f06450c76347831c86431a3c19046998d121a6234fc6890d3d38b63448e2c8a771a3429d453f8d1a14fa29bc68d0a6d14e634685388a7b1a3429e45878ae2161a73bc04f1ced3b163148ec48f6b1a4c3da4e7d80a239f27a6c0f9015d3aa62bc8ea885f7014c17d4e8d8c563a3274cc61b1d3139ce34a8e729cc300f47304e63807a398a72ec16b1cb93d2e04980ae8437014410d421d80a2087210fc051043d088e028822287d7014c1f543ef80a60fba1f4c05307d10f9e02983e687db014c1f646c58d261b12363c6930d8d1b0634986c08d931a4c364422180a20882102c03f04090cde34a8336816700ec05941f18afe07c21d8c57d076104ee01e813a826f00f409b4135807a04d206ac04d01a9035e02680d68b5f15ec2d74e4b807a392a0a6c04f0299053e027814e82a3013c0a840d1809a0342069c04d01a502c601d80b0816b00ec05a4139807a04e20a5c04f029504f601e813c8b2315e42c845938af2164a2d6c57b0b5916ae2bd85aa840700fc101420b807e082a103c03f040d082601f8208879701041e543c980820f221e7c041079d0f3602083cc865f1a5419743318d2a0cc2199c69506650cd634a83349c7b1a2471e45958af21652356c6910d59026e026809a94831a245204f3b8d123cea753c0511d4d399e0208e66987f09a41328c3e9e9303b41fa8f0e9e8f019409487050dcd3d164f882a113853d0e1f5857d075e19627a0c6590242119a79fc5f704c2097c32c8f3d896a12dc01744678bee17d40508e9a813703d4233809b01a52906346868f148109be30281f904dd3cee346868b15b535fe0298506991b323413c8d7e9e73340c0cc8c4a9e6f32fc0cb8d069e6b12bc2704f338866032c0504f3182e20782797c173061537fe21584789bfb322c6ff845d1bf93cb600d801d03191a8634486a09e5715cc30c8f2a9e530dfc7944f2b842a1672794c61d10231a244084f278cca180434dc6890d351d563af87f70eaa0c1239cc7e10e71389e2128e269e4b06745a54f2399d632840ce8c2e9c47388c1cd4f2184a63b6a34ec6890d3938e61298e389e3f32ac0ce8c3a9cff32ac61d819d19ed379625385590a71204634d8e7f102137866f08de48f271f843c94de18b063782619c5590d6130963ad8c33033a33ba3adc19703463092350c6a10eb53c7640786e107313ac63448eb10d3513de27b86588e9b07e43a647d1859619623a6c6050ae219ac1a782b70b0e0b443e887e10e993c6e127833d1db53c6615b83029c9b393431c4b97844e2e5a55ccab900c93c5e6b285831ba13c5670e87688f671ecc40987c30ad11be63f087d0817701143ff86f901753c4e02280ba9e2318542cd46e98fde1ba40324f0f89163bae77580648f9f1f3c3fb88089e1b05940414f0b89fa072a784c7a90e1b1ffc38647e5900e1f9431c4f0789da222a77ac1d51dea1c42563c7ab0e0b20043824ab99de61b9a541c10502812a06541854b0a9a153c5404a8395062a2c2ab8ac6950715642ad8a768abb2a0c2ae8ab89e0b2af42a88a8694eb154c2aa8a749cef) (ReplayFast.packedGroup 6 0x3a0472c51378c4e0aba89ac5190d3244ce7b78680a2630f94804912f0a1e16bc73b82390052086a897c3e50cfe1412896c3771d5d3de67028f791c2544ae743881d1d2938fe33a8e3e8b371a043cc859aa253189c23951279d2a175c18d51258e961e843f382d3097e1a1218cc5db06321f92891d0491d293f1e83682b71f8d448615b86eca23f3a94406869ea23b0dbc78d8f159e2a0e6288dc24f06354466752881b222f0ddc71d51158a321a12889c2c11c8e0bcc0b58136a223192c19a510f8b1a13821a3c669068e1a6a886ce430d613fce34a8ff2a217199c34c510983562b7a883c493093603d423e51058052008c0a29050a20739d487751018236046432c50ff812203bc05750fd87ae1c063c58700a1f7038405586f50ee611741eb50f989aa43ba87bc16709fa053287ac4c321e70414096445588aa111c2fe50f1858e097c19a476787e60e940958767077143be0b48136a1db166410b50eb8e4a0752874c0e30066056c09787090dee3b2400380aa8e67166410b83dd0f161cca873c03301ce1b6a872c5a309f60faa871c029004a064a870c16f01e23b3286fc1a3025543763bc83bf0b02082a86dc107032e04aa0fbc7790e0a018c02f812b025e003c0fb83bca1b31e2c38a447b89860e941dc447588ea11ea3a2c6210d911b9e37387450551435e2b38e12a19b43342e350d58202126a869c44f0935434607d8498a19f0204866c07d0a65407603e901ca19709042e08312a19305bc0f04dff8c4e37fa863c17113c6431603d81e0a18718a41c486c6a18307840b78d908ecf1d9c38549e382e214ca4ecc49900fe07824ebc9d70a9615444ec49d793c615344eb50bf9c3a1da41cd50bd82e60c4a85dc70d0fd142e60408079093102ee04680baa16f045c73b50b581fa0ac403e81e0a16703dc79850b189aa14d2857cdb90aca36ca856c3f90dd142ae08084992153020415844d7888a11442fe44cd899a135c32c50a582aa041409590a51e251bbe3ea86eea14f0b1418850a58e0e1bf2851c58d0799428608e8658a13f0414095509d83d2081a84dc58b040d4266119821aa12f04a400580a8a12b13f40a750938b461712848c4e30a59423e0888136a11b169c2e3508b820e06740955089812602c2843c5890b91421604e818ca107021c78980ab21033bcc37d507f825240cc0a040bd810e02f283ec4d5026d41ee084818502821c4438c50798b12135c1e65077812203bc06950758c6a41ce74a8e1b063541c607d80b0951b3cf4828850502922a32818ceb3206141be11e8204a0db0adc16847cb8a9e1f2a835c1570912042437e871102813b360208ecc9e1f10042b380eb1e1d38c62ac8e30a0d314642a584f0a0cf37d46f785651a85419633c84b109c1418e2e58e94a0c31bb43f847f7857a1fda3e7c7cf0b09417e0b582e5062912260468f128907120c02e8488a0bb10045f9505b82d60be282cc07f01020c4a82bc5b30a2a2a92826c0792099415603c80770629414e0b28312a0a33cf4284504f8c96195c284504d80ee0c4a825c07f0625204e2038812a0931e8440b41fb83c607ea823cb35059e2e22822c33b069e0d4446d5043850e03cc155504186ae0d041a9899c9f4b0b0419a8fa5066140fe0b6813ca07b0d446a3503b9d121a7a81cce890d3940de2898127093e131a71cce39053140d607b80b482a3058c0a850338e0a1c3a818c6230bf940be049818ca05b03bc05a502b8ce60d8c16086ad0bd60cd2814c2b7204f049c16950258902296a811c65d0d39408637b8708a03f0cfc1aa89a4a03b01dc158501b8c3a27a280cc7c70ad5405e28c851b15313cfe79f832e9ffb0adc1a78ffca02b045c0a65013856e0c12808ca2b09022892807c1db031e33da806c5f3066d402e33c8658a013188c33f83e50b55401e20c85c88b0f07e43358586a00b18045255003868e1faa800c6730d593ffe2e8869a9ffb07e41684fdb8c0e3f6a7fdc6010c1226fa7fcc4a10a713fde31483850d913fd64fc848113f93fce1608f3f1ce53fc636e869a9fdf0d4c1cd4fed865219627f5cd49064e33da7f4c6991d1238ea7f3cf3f06693f962158f978c463e5a7f1c6770b1d3f862ec853693df18744f7419182fa06427efc16102953f7610a827e9fb718244d44fd98ae61f9a7ebc2c106611f2e3e58e3a9507187c5414fd584c20cca1afc35f0cd21a727e9c7a10d093f4637486fc8a57127c2954fcf8cba3d4a7e6c2bd06393f2e0b381509f9303dc22b4fc78e9e18e27e2c23704413f0e03c807d03b13f0603d83ca9f7f0a841cc4fbd82de0c4a7ddc3590d3d3ee603b849a9f6f0b0417a4fb58cfa1b227d9c67d0a113ec60b1814a9f5f01dc29a4fad867a093c18f4fab8c5617f27d4c7a10ebd3e9e16086589f4b096c1c74eeb9dd6121a7d1cea51f43206c71d4f9f902a1b7434c4f9d8c02199434c4f9b84be09842584f99812a02ba7cbc3e508e53e5633d86210d8138c632e8e309f2718241ab869a9c6338c429b85cf0baa1a6474486b09d6f19b43f347f58cce1fd47188537102a3ada7c8c5190ad53e3e70f8eb70a6d3e3601282ca9f1716c41e885aa9f133a9429c4f878b6214443404f859d121a6a7c1c1e904053e0676e831c8187097406182989eff08e410d4f7d82d60c2a7bdc2db02693de62618ccc9eef3a7429b4f758772))) (q (q (ReplayFast.packedGroup 6 0x16e11283130052458c1128d9f045635c410f8597061a4a041178d5b05d232cc1668d9719b2018c02f805b020600ac03f807702e605bc1e48d9b1a4e10dc27692a7188a068c09487030e121e0c37b924b07b54a9e01180aea2d745ac292529f844a367c1158d71043e39f42d54e2f9c5e122a94ec4531889459e2d3821ea2c7017c02d8225020600a45ce8b9f253a366c94f916719663ef41868d27059a0b1417c92a71b3e08ac6b8821f0b52196408f92a319fa065c8b181d4a54f4a0466c805f020600ac8518d9521ea1c0c386919d25023364952c4eb1b39459e1128029173a2e7c0b58e75062249248b38d70a547158c6ce529fa53e0c32950c21b1ae14a7e320863b173a2e7c16c86771ab6089c1178d711d86367a94ec22521794a6e0318225074a0f5c1ed83b90b2e12042e284171b314a660ce926ea52f104c1e6529582e64a4e20c8532a5230674947cc4501ee4a3622980b0a5174a1c6225289803a005c2078ef0a50f10dc942c0f701614a0e2748d9ca50336140b28225062549fe07b80aea4fb02c4622527b823600a488082d9213549e610f8d70a4ef12ec26183c91b2949d61d48407079149ce208852ca4e3039c21d80aaa4df0224055526d8cfa484a935c3f507ad3bd60ab8ef5028149a61228082a4cf05c4932c0f103bd498e21d84d11b29498606d843b08be420a80ac1af2029497e043925d81b63c4a92dd0ff18fd496608b814ea4af0c4c6e3525588b211ac6cb83a524a713bc1eb5251821e4252927ce450911493631386c6a49700340555249844e36141748d5aa48f044483e50ad809642b2922c017003a020a921c1e90595490600a801b01050bae73a813685b30bac16c8658a47f0fd422d8484a12f3bcc84b523d80ee01ec29984af0a6948ee20a80ff092948e61d583caa46f114c91ac4d1079148ce02583a51ee948c620b849a827304e416d82ed0cb148be31185aca1b7056c86d522d85ca398204ac095012e17f2915c58d079548a622f8f12a147104c851522784fa02e28aec23322b9489622e8f12a44709e405c51ed806a47b2910c03502ba10048f6521f874a16641ec4f71837e3dc2056c087087602b290ec1672029486e257850ea43300ec07b8082a42f0fcc1d283d7242b0ee43bc8784a427189c36447eb86760dc43f5428b86ee1eec74a428385060a2c2fe521187e201ec3bb847b086e02c2907c4ed0281483613380ac9dc701dc771508d80fa01fc8464ef783aa3bdc2924ac782562b1c292520b8d521b3a83ec16d20f91f7603d87dc83ff089c0f181fea4131e1c764800507ad39e60ea8e790255481e01c83fd1d9148162078449240713741e45201811a02e2607c2ed09be460a3adc75b181e066c60b4b4989da2d228ffcbfb0ac630028fec0991d3547ee8238bcca3f32f340cd8b5ca3ef0dbc4b351f597022ecc1678b26a3e7037458e51f189aa47928eac57914352e5e8ea8bdd07f62fca5becb7d172e2e228f7c15f02b62cc28f6cec90e1204aa8f5d0bb0db547a607191e7811202a25cccbb3072e2e62858c16d2161431603f90c49cd339a41e551e582c2043c09b51e381fa47860b481e0a3bf0e2436451dd82d203dc0f051db9792159c5e5504b8af615e4122904b0b89476607a809123af113c058505b861a416c1894b7d845e08ac5be51d588060ffc5eb51d3a3a606940cd8b22a3a72ca40cb8b4ea093412475751d181c603ac58150978e0a425a8e7c16b0625473626e8453079d470e8e18afd03462ca28e1c1a5238545f6174917ca39705ac8e4c2410625471e5f9856717f5471604880d4a387069c57951c185f20c328dfc397179946f68dd8b7316ea15845b851bba3762fb42b18beea377159c2b28bf8a37305cc2058534a36f1c4c0a051b596da065c5a851b3a32a30228d8c07f01020c528d7c1b703ad46b60b4813ca35705047848524a353044409d516f82c245ba379c6f303a9469e1fa86e4a2fb15e42bf917c927f15e42bd893f0b6624f28d2cadf0b662b728d1ce1d0e8d468601180b0a33f160c5b6519d82ae05028cdc04b008e2cfa8ccc6a91811465e32386530a1146562bc857b129616cc4a35193818e11e28c8c1d311a9463e2bc857b0b7d463619085df0a79462e2a59189894e14e2733c5790afa0f342a08e66a30f15e42be84d1079920a62cc894a904f209c4148082a30b112420783caa30705ac09e5181881e03ec225849a863b2054139831ca1a703ec869517f8e5a1b6a8bec23d040d15763578a810ab92d1e5f38bf909da2d1a400c45d100145ee122830aa2f315e42bd807f00fa170a8bbc07903c145d626a903ea2e7109429d4ec3881a3b0a375c6eb0a4945c60f682caa12b059c84a516f821e04d28b4c16709fa45a2761c2391d8545b61d483cca2d71df43d75169881614c28b3c5a9043d459628085030cb1458e39187050251458611b821ea2bf043c0b0814ea2bb0794101515b84fa35c2834c4a720d14566163825f065d455e0b48134a2ab16bc7bf85aaa2a7165411f858ea2a305b47314fc981fe3f22886d10d0ad5453e027804d03994536253853ea2970ddc71d8fd3102d45260b783148feb12842ad87f4a28f059c29a51458af619fc805514388a613828a0c6ff0e3544fe1b19000a01712bc8054f859f0a1ac27e3c1f91f8d44f62539138a277058c0a651398d32) (ReplayFast.packedGroup 6 0x4748748d9b24c649fc20083fd1b3236542249070a4ff0554023803500b6040c7648709025a0b341868d84a4c703640759089089e3662874cd2702aa011c01a805b0206008c01592371b2a43a46cb83f324c602c403b80d91d921c4c299927b89c64672931c3f3086e113c91980eb1b3143a65ce8b9f0056439432c84d3214e14d27beccb30b521d9c66c8155006a016c5ce8b9f1efa33f408f811d21d231148b4924501b203fc6cc927b1b3614d429984d324c6134432c8d9509f60fec9198d96a4f703fc6cc80d902aa011c01a805b020610047648709025a452616691491b0945a60b78d84a1d3008c93f4f7d8046067493f8c448ecf007408b8cfd032e06746938c4502c648622d4c07b07e2103420b84190826365c6cc8d9b1b2a057403185a919b1018e20c8d9b02ba10346cb83f102064a0403145a9806a016c011811719fa067462290ff016231fc21b927a876f32cc01a805b004600741db8cd9022e33f47be85a91a4e058c87491690ece0674622921901ee43fc058844f2522103463f84371b3236546cb927b81c248ca8b4c163005612ec8518d950986366c735c4190a691d9e65983b719b243a476685a91a4e058c7be805b0206008c00e80171cd647b46ca80d90106397c20b8d971b321d9c073843724f943a65ce8b9f02ba366c6c2927b212713fc94a4ecd80524aba735c3b719b216a469381631efa32cc02d8103003a2e745cf90931d9a365c06c804b23d916a67be83b719b2045c67e811b1966016c014802b032e39ac6ca84132146163491585a90976081c21b82cd0cf243a48a18c449cd732cc1db8cd9022e33f40cb815b1efa016c081801d002e00a48b48e6b1b32105c04181671b36130c95791ed01c6037492dd25b18894abe02580491b2e459c6b84e6b876e336408b8cfd196603ac84d8d9b02ce1064735509b81d6065c0ad8103213545a665983b719b2045c67e819702b63df4081807b00ee03649578d991cd6366c84dc4c30ace39e2735ccb3076e336408b8cfd032e056c7be805b020639ac25d91ed0a66012c27e8d969cd70edc66c8b9d173e3df408c8cb3006a016c01491690a62365c27184ff0096440493d8d9d0db6426c735845b0f06165c1ee52af81b201dc03d811719fa065c0ad805b020603d463f804523da12ec954c4c30a6a366a7bec3b719b22e745cf83f11efa365c8498d9507fa366c0b3858b89fa14ca1dbccb30206005c5ce8b9f2552365c20690931b2a162c1fe83fb1b3636646ce8e6d1a4e4abc1fd8d9900ba055407a80fb18fe31140d18087076e1c8c37d870f03aa3c4c2a8919c876f068c02e8ef30e0a02ac1db90de9cdb05c407f92448b174aa46cb840d005200ac2c590e5256201dc9598203040a0b1473652b38046007400b8029173a2e7c94a8f3d05b20c42958c017255f429c72f458b8052366c2c58202a55b01dc90c80ff188a10ec6cc458ba55a162c2c08cb3173e2e749548d97212636542618155008e00d402d8023002e0b3416290f505ea1c243be8ec9077e036421b8e5f016205bc62280e31a4d4ab65cf8b9d2552365c8498d9519660554023803500b600a410382cd21ea1c247648d85002e036472f8029040e10340158b9d173e05bc69385c501d603742d18d9918fe0b6423584b707cd4196011801d002e00a48325093881a008c00e8017005200ac851858d0962081c162867921261962954ccb302aa011c01a805b0206008c00e8017005200ac7be92491b364aa46ca84132146163491584bb0962081c1668679025a450c3848449188a3b24955c0e71b314aa60aa810300520e94261929f21ea0b341038581077a4a043bb529f82061c0c940c70d241d492e8538082a493429c887c3131b09429e0b98d849efb0fdc1f98d9b0b5236523ffc4ef1b3916a620c80290056428c2c68207058a429c3ff42e9859a04b2031c155008e016c0118417082636646ca90e72422311202dc05b1b09017e0b8921880b70ba46cf822f1ab600a41128203044a00a41748d9f045635c410f822f1ab6007400b802300b612c425d806300be040c5ce8b9f059a0b1409882d9228a32cc2d4812d1b2e1c0c384877d1efa366c0b9853300f6104420a8d951b320e941dc843724c649f27bec70d2502336402f8103241d0ba600e80170052008c02d84b1044a00ac5ce8b9f1efa32cc1748d97081a459c6b882271ab6492433c82d90b46439488785c4a4933cbc103909b221d3df60988f7c85d30ba48b1c2cd06190ba6091805b09764a0466c805f044a040c09687030e1a0ba46ca90a7241e366a853c41300562e7c0b9929520f23cbc85382f9228a16342e242e98206017c02d84bb025a1c243be928119b2018c1128b9f074a0ba41de8d9b0b0205cc94a84191e5e1714853914480b74a0466c82250056458c6cb830d059a0b1402d92491966492c17c90a31b2a4aa4174c3a500c6017c17490f509861604384877d0779492e9248cb300b60c3416691631b2e4a0466c82250056492a94dc597043d492e33b92971b2a0ba4954524980b60c34162822500522e745cf811505da492432c85a59ae2169410f42e989da018c02f90f509861c0c384870b0f061df43d8929b0a49016e0149163253e08946cf822b1ae2087c33f830d250208bc6ad82e91966365c66c805b1b2a492c954d0bd1b35492e27684c31531)) (q (ReplayFast.packedGroup 6 0x1c2409482cd23623612873c405006a016c015927720e210dc2248c451b32038c2b390ad0f2e1232870c405008e00d402d81030056365c2039071188a038c7648d850e12421e8b181288617008c185928e9e8f008c225430b817a336402380631b3e49246cd840504da32cc01a805b020636148b492890616366416680e71e8d3b0e2cb859924f1106e21b80aa817b336402380631b3e49246cd840504da32cc01a805b00523b0c6cb84ed0836349c8708d95210e036407b80f101fe42b436d8c4518fe366437e878308ba02f41ee82750b324a82870d2491b3609b4659929f229243d2843d0871b32429e20790a58892126a225c44b0161421e0318d9f2492366c13690871965424e9468c44a10f011c202805b00464a3462290bb21cd106e6cf8d9b080a008c0d1847b210e311420d807b25193b0e66c80631b3e49246cd840504da32cc7618409080e36646ca84c3254a424a1dfc3bf059a16042c182071ab5424e6ce85610a4a42ec3d44ec399b2011c0318d9f2492366c202826d196600d402d801d002e3b0c27190871a4e424c3898ec901b245a4041509384da1fa46595087806a016c011802b032e068c23d8cfd188a366493190710ace1baa761ccd91d8600ac1f3804700c6367c9248d9b080a09b4659803500b6008c00e80170e263b2406c8083210e36642358c7f01b642468eb8c44a10f03ac8b48d269efb3664766c0e118fd3b0e66c92491b3609b40818e6da54a050272fc0eb0aca011c396cec90e4e07522d4c6fd091216262308d9c88f7068c8748c44876f12ec848426d80c6367c659802902a601840ad815502ba349c66c8d9b1b0a045c08d8cfd04da31140ce808908f636542548d97074a0edc6cc84cd882a39b2254c40b0b1511ee08c802b173a2e7c208847b220213341e68677062111ee27f8532876f2e745cf843b24e21bd43bd83bb077216042c184bb1ab6081c16c84ff0a1909b6659815d1b36056c693806102a6018c6cf8023003a00a490c840b082210546cb8d951b320e941369287076e1e143bc83bb0b02160c1028d5a876f0e9490f83d9253635c2136c45b1b39018e659801d04da018c0ad815d1a4e4abc6cd406384da3b340318cb3006a016c081801d002e0edc6cd8419214e020c29980d901de03ec2718c7f1b3211ec3f48cd9022e13f467e8d97011a0fd47e8922488f71c3c382812b084312ec29a43b784da3b340318cb300b6040c00b802b076e04ac38187090e5a1df421084a9086e114c6ca83fd240e11ec1df83b91b2e1604008840d1cbe3b0c2e28d710b2e085c13a91691a4e03740758c7f1b3211ac8e244a99966018c766826d00560edc8d0842180b6040c06c80fb244236621dbc4bb098636542098453079109b665980631d9a31142c4826d0952366c0ae9087020604ac384863b00b63df42d492451b36057407180e701b6349c6cc8c7f02c60edc2108d96a10f016c08183f1082e4aac8f64f7d8206057409587091d9a016c06c85a9a40e421c6ca44a99d9a016c081801d002e00ac20c90791b2a12a466c815502561c0c38690a7010614cc06c84e323da0fec6cc8e6d233a349a254c4191d9a016c081801d002e059c04180d9095247b41f9858b1b2d12a608b8cfd0112005c20c801d02ce020c030815b1a4e361473692ad01e24a546cc8c7f09c613f46cb83a521f509b66598b9d173e09b40aa815d19b2366c6c29093220109b6622858900c632cc081801d002e00ac095826d01b2038c07380db1a4e366463f84171cda020c6cd81630842365c23585a9076d108694f8cd8876f007400b802b08d60e9e88283e684db31142c48063020632cc09587090dee1c0c3868ecd076e356c01a805b0046007400b802900562e6c5ce8b9f23da0fc47be843721c248841fe83f71b3236546cb83c909624294880865919b2047467e9167011235c405481e304da004c210843d0f1a0e9c2548140a14b2e745cf864b0b460fac1f4916508b211ac66c8c7f010e4292870ccb300c631142c48f7d086e3b34081805b23da0fc409587030e1a00ac6cd90e1246a3652870c3f1020600ac5ce8b9f07e60fec6cb8d9921ca39b48808d2719b236148ce84e325293df6766810300b647b41f8812b0e121bdc00e801700562e745cf80ab0112021c67e8c7f022e047c08e8cd90cb23df46cd90e51b2e0fd46cc80f524953df6081805b23da0fc4095802b24424a7c6cc8d9708d616a62d183e88b133b340318cb3006a016c00e802b097616246cd815d0986365420983c9086e11246cc80e708021b943748ef30f2e02ac0438d8518fe438469385670919162625d8063196610642c4914719b116260aa81030b1204a41668d8502e645ea2c4c41902061c0c38690a70b4a349c93d853080c70edc6ad8cb30b5212ec092812725023df4622819d19fa045c08f811d19b2018c2c48d9b0b4b05c429a458980c6011c25d803500b600a40158b9d173e130c93b8d9508920f346cc85810b12039c20086590dca1ca40ff85a49efb008c00e80f701624abc6cd84c31ef94abe20c805ea503049425d803500b6040c011802b1a4e065c0d18cfd188a045c9318cd9008e018c8388d9b246e36548748d9907f63b24389919d24ff138c28650e981f602ba838c4c324ee3df62298d948b5332cc01185a90ece33647be8d27032e068c67e8c45023e) (ReplayFast.packedGroup 6 0x13346cb92051b2a00e41fe92070db61c4c77d826c899b02f4693858d18fe0374031810f19b2055c023805b0206483c3899207099a36523b3c0bd1a4e163463f80dd040e3664031810f19b2055c023805b0206102420a840f1b2e366c6ca920f240e1c4a2c6c2071b3203d42c691d91889163603182071b321bdc6cd810f19b202f46938157022233f407181990b1a4a8c0ea46f7803a005c0b68415010516362668d950072018c0878cd9017a349c0ab804700b61c9439386e9240e0fc46cd816d248913361038d9900c600ac9024207817a349c031810f19b2044467e81150226016c08180230056050c1858c45099a00e46ca820701de4a32103c4cd000a081c6cf802b00c6044c08a8143017a349c075811119fa00a463f858d1b2e0efc22e86fd0ee63b0c1ec458d899a00e46ca80630056101c90184cd00723654081805b00c6044467e810f19b202f4693802b022604540a1830b253913360158063022604540a180bd1a4e03ac0878cd902ae044467e804700b6040c36d8efb0e1a050427184cd1b2e163463f848908b20f9c03f910e8b1b018c0878cd9017a349c0ab80470056044c08a814301d6016c36d84cd1b2e040c0888cfd0616311400e801701de16346cd816d0de7102c041458d8206016c031810f19b202f4693802b022604540a18157008e03ac36d870d1cd91336031810f19b2040c05e8d2702ae1c343ff8140877f023491242078056018c0898115028602f469380eb021e33640ab804700b6040c10386db0e1a0efc0a08d9709c6483c6cd841b82da4a4a103c063005200ac01c80371b2a356c851858d0262081a1dfc40d0206016c031811119fa043c66c80bd1a4e00ac089811502860c2c62280eb02ae007477d870d0282138c1f38d8508b239bc24480ef18fd050e1f8840307ea367c0a18d9686170664044803301d6055c02386db0dca397c38687171de605040c2818323d202ac2538f1b1dc23b620a1cb9d173e0fec2008d95077e366a05ec063022a044c00e802b173a2e7c0b480bd1b32050c9229219188a0c2c20183fb08020fd46cf8d951b36365c1dfd07921ca1962185c11119fa043c66c80f118fe022401980d9008e016c1858d97244a1bf437481592162366a185c11119fa043c66c8033008e016c081802b2162366c0ac86db1df61c34136c4890282116427183e6828701ec8f08062817b018c0b4810f19b2040c00e80170052133407f92891b36020c6ca815907e2105c2048d9f1b2e13b41d2920f0e261e1c87d406380b6040c011801d002e32cc01a80631b3e09b49248d9b080a02f408b8cfd0616050c0b183bf1b3203fc94480831b2a10242618d97009648cc8f68437033a49f21dfc0bd0286058c9248d9b19660efc2618d950836012c0228d9718fe101c0789244890710dc937441b9966040c01180bd022e33f40a192491b360efc2618d95252209b40318d9f080a016c18580351d921c2409482cd0fb636121dfc143061602f408b8cfd00c6367c9248d9b080a09b4659803500b6040c011802908361d9c0ce807b188a4a1487f928d086e31fc6ca80451d921b943848779077e04b220dc0bd0286058c18580631b3e49246cd840504da32cc02d81030046007400b91ed0256012c022800700121c246cb8c7f0dee1df40788083080e3654938928b0771050e18580bd022e33f40318d9f2492366c1368cb31a4e050c6cc841b2136365220dc567022e33f40cb81031cf2159c08b8cfd032e00d402d841b080e365c85690ea8837159c08b8cfd032e00ac93b9071086e311404483a78de602aa0a2c72303a9050e65980bd022e33f469381970616018c6cf92491b361014136803500b6040c0158143188a02241d3840f028a1b948f68ef3083649da0a2c01d002e00ac02580451b2e31fc23580f507ce051404143a7861602f408d80631b3e49246cd840504da32cc02d8103003a005c0158d95098647b402580451066365c63f84e1081211ac07a863b074e020a0a1ccb3017a045c67e8d27032e0c2c0318d9f2492366c202826d00b6040c011801d002e03ec2418d95098647b402580451b2e31fc204846b0106050c069448381f63d1a185c0bd2492366c659802b0616130c6ca84831a4e03ac0718d99188a103c838448381b2008c0b19289251a3df2185c0d9017a007400b84831d9a0c2c6cb80bd022e33f40318d9f2492366c202826d1966008c014840f1b2a0e948708c4524221e0c87a90fb9d860f6a87ad2491b360c2c873d2831b2d438606c80e301b6422c6938c7f0e0606d4069878308b24a0c1eb4ecd9b32039c070925a8617036405e92491b3632cc011802b21760c2c0a28149248a10241ef8d9901a63b3285dc4bb09863654203927520e211247bed2ab18890c2e05e811719fa09b46598103061604ac8458767188a43fc2048f7c8617036405e801d002e0c2c6ca84070907020c0b28d84861702f408b8cfd2492366c659802b0616349c84d80dd1b3231fc204846b07cd0c2e3848789017a367406c92491b36008c0b192450812366407380e10ac2311463f9287036a41dc22c8482817b49246cd826d1966040c66c80bd0616365426192a521750c2e05e8cd900c6367c9248d9b04da32cc08192a50616349c87090bb825642ec38150e1880a43d487390e0a1eb011c01a805b0206103c6cc80eb1d92)))) (q (q (q (ReplayFast.packedGroup 6 0x43861bb91f68e670fe439950578a32415a787c15f1e1d3d0e0298f429cdf0cec7374ef582123bd2185c1090615437e04692229fbf01c488245dd821e3f7a18cc5dd0631433620c90cca0eb174c83a4f7d857a3df27acc6211eb1365e0b38d9688f7013c23d43bf81c20efa85dc0e5241942960709224a147038491450a187fe487a056c0e10159427e0ad90dea107036c841509b845643b26ccc1671b3141960989064a133104c91541fb844e07ea849c19923d1424611d82048fd305543f447d3807a1f4a83cc2410f9941c60b4908ea0d7101c8b64fe381de47127d3c411230d1d1633d874485f7101c17d4f9f86fa44ac7414f7d849e0df418d4f598cf645527a3cf9f1d291636162858c9de3068c65c4ecd9d4a14f2761c6af0da52b1e0ae8ac69cdf0dc478a87ea9cdb05f429d4e5f8b9e14ea71fc53b092e1ada6cfc5cb0ba241ca35cc2410d71366627f814e9b2f13e40a74d9582d604f417682ea9ab703ec05a45938cea164a254c33b09512e7e0dd8f58952f011c0ac86e89067080c7f182048ef7020403d82b283fb078c0fe43b98bd211e2004c0390ef61ba400483b88fff03e47a547db8be617ec23e476781fe0782385c0fb089e422237bc0ff1e61027e04f809d0bf91b0622484d124e916a607f849a8b1b0b0c017458b83ca42622c4c3a92409133607a849489530ae43f591a305a511ee0b18ef0889745ac1dc43cd8d2a3e9a1d5c33d22390a6e16182c51d650a4e20f843c84db15f42bd86530c8e1414123c40907d1046634986290d82191c2fe411581ba1bf41bc80be81a70a6c2f98292818315f42bc83cc817b03dc7a5406387f60e9422d925280c3055484f405d879249d41d5847280b7018c040807d00b6138c2c6805b21ce018c2c580bd00c6034c03180810056016c271805d19b2043c08c824704da133202dc063022a16246ca847b1b3603046cb84a900c2017466c810f196600d408b8cfd00c6020402d802b0b5242ec93b843708a6311494c86f50dd2012422545a98b1236542d4847b1b3603046cb84a900c2017466c810f1966018c03c8081020604ac38587b10a4a36742b090a51b3116a602e8cd9021e32cc08b8cfd00c601e4011819d212516262c480630b1708f46c2458980c6034c2d88063048e03046cb805d19b216242818b9f02322e740a4847b1b36043c65984c312f2402c186458988f6366c02e8cd9021e32cc26183b30b6203046cb811b00c602040158589099a18ec2708d85047a356c2c98583152d1626069806288f7030423d8d968953017466c806300fa020405e8d9f080a162c6cd40bd817a018a23dc05d19b2018c03e80810b15030602e8cd900c601f4040802b173a2e7c06083f707e60fe46cd8d951b3e41e429984ff2201030603180c1089735c4069c2371b0903066c280c118fe008c03180790096112c068827501a6116402d823d048a356c6cf81e30e65112e030805d19b2043c6598035022e33f4031807d0102016c0818149036a3674693819708963b248f68727097607542b1852d1b35112e693806300f2008c07580e321223662060c05d19b2045c67e808d08f612a406e8d27036e36746c9846104fa112c060801121f912a602e8cd9022e33f40258061021e32cc01a805b0dd216a223dc58900ba33640258061021e32cc01a805b089600441eb87830db603746938fc300c5112e031844b07ba166408a444b80ba336408b8cfd011a012c030810f196600d4031807900b6040c01187850f061b5c36d83a501c2036c6ca8d9908963112030c05d19b2043c659811719fa018c03e80790102016c011806100b205746cd8d85046e12a411e82451ae2365c6ad8d9f0b32078c29984e30292367423d8c7f011a1184789870107b911ee06980d108b209d4399405d80ba018c04084e300fa11ec2c6c5331b3513361f3922f07d5120e08f90a088f74a9402e426d8c7647020a1c0870285017602e826d1a4d0a463078e3e84db018c103c07d22ed050e06d80aa823b0e9493541159b3e02f61228d8480bb011c02d802b02ae017467e811f023a04446598035017a3664075814323d502f602e8cfd022232cc0ab8103004611ec8ce870f0e0a04ac25d8115017a365208ac4bb00c601f404092a8817b018c040802b08920f2202ec10302ea467438787130e0a1e1c05e8c7f022a3664136805d0522120c1038d948523038c62281cf027e018c03c8b9d173e008c06a80d3038e0a4414784d70161120e92a8d9c84db04546cc804702ae040c8ce8713017a31fc387870500c6016c1038d9500723b241f98d9708d642e2103c063010200ac2249205079232cc25d90da822b011c0ab8103233a1c4c08a870f1de6018c040805b005603ac77a85671b36081c6ca923709a2311424183c8840f00e41fd8ec8822b018c03c805b004600ac0cb8199196631140898115251a02c46ca844f007236640758206817b040c8ce871302ae011c031807900b6008c01580dd017a065c0cc8cb3188a044c08a928d0162365422780391b32081e0a18ec8817b040c2668d9c80c702f46938063022233f41038d9904da366c37b80fb188a06640b687670b1a31fc0878cd902063674266877d89c614ca266c08d01ba055c835907b0a9a3bd2136c767017a349c2c68c7f01ba081c6cc8063021e33640ab811119fa011c02d81030056) (ReplayFast.packedGroup 6 0x16c669851b243e494c509812706a20b4c691525383a6146c36a86610942348c4d0925306aa385c3548ebb13ed494e15686d513424a6c18683550d523612169c63705a61a12691c661024e348a90fc9390a361b54330868d094223f4474834f11fa0c342ba86a9176146363548eba99a72b3c02d86d50976285c4a0812706a240745228cd3070a096c354921f065d334e4de8941142e0d4436a89e9055a0a843548cd2a03b0cfc0be84a10cc20ae48c69280973719842508b9a99a736148c1901d196506061aa8351133d016e33084bb00b6146c669893903a6060451f833f1c2d060649c88b1115a1b5433983630582060494982ad13720d546cd8d270a1a4b3c0ed4e1786de4b0c3424cd382fe146c36a925303a6385c3308cd31f522594964868514721fec2a586df1f21385e2a68e171c4d334e0e9851b0ce6198466983392541334e0e9851b0cc2334c950d2d30d0a1fec3fe86df0dc215ac7df92a10a9627444ee92c113c94b4e4cd868506ea4b0e3fe86e10735334e1aa8cd31349494e28d86d50cc212ec48483630582060447988e9055a0a841ba86850fe63a74713891d11aa0e1c6d1926d0a19444e1c492129f530d8c961405b80b635c6567866109422e6c4a04cd98b8239ea5cdc33f02fa1db6347836f057a494a12acfa904a90bfe04f927680b72b3c36a8673148a0d8c1608181137a0ab425d82c1030227a4150894106aa016c88984a10d1a19844f482a11b0a08f45cd858b06263efc6b881650eda336417f87e6a5a306a460f52cf8cfa0e1c79f51c1a09a4322691d1c1098d334e16084a10d1a198434287f31d3a1e7c2638123033e0be47db853d047a162c1898fbd0bb205cc0b287e51a460bfc66952cd855a349a965cf3102e201ec29a4fa99f521a12830c4bb0a853d9e4df85b3138115d62ba86849ec73d9c7134eef82e2077a2bad1210fe106061c28f6282ff146c250866106de0af47778fd30bb617643af87b706461f7c0bf81810ae93bbe34782bd20c21a122d5c6210b551e463c882928daf11fc23a4575894219841b782bd0d0a1fcc3f8879f22f61d4426484c70aea15dc181830500921b5c0aa8eeea59319f48ef52c78cde18342ca52c5808200fc2ca52c3870a458a882c34f22094b061c3926c9c4f153471351df8c52477a7e9c6611fa5495624f92548b1f20243d09282898b1454403858f09894afe3a7880e9f7f0dd47df4ecb84960a84919451f812a02ca183c0e925061a0c3428ef5080a08c428f830703aa012476552bd9d023e72727c3410d120dbc15e8e4ea577387431a52b982fa14f231ac5db0c6a0c6a95bc37511e54ad63078456a56718ac23c458f8b620ecc2c752b184b60e0c19952af858245a287ad0f50d394ab630f87d6a557014402985aea55307cc0f852a5a5224a8e404869ca5434a841ba895ca5430e6494fc9570542257294ec35706b223a294dc9c905422682949c9b90542279a948c2b7224945fe1828307057e01248bf82169dfb3bf40ea43a78112038c0cc83a6a51f041c09444c9806a00e4264528b870e1d12944c36d0e89393673a813a8fa300ac01687d089471a3c15e8e4d1e350c660be837104a60c7a12ac36f1f9905de19f8661057a0dbc1cc876d0ed63c043d08273060a1a149418edb1f9a147c12a825702ee0c640a084a300261c4a943c02d078645aa403c661100d4a0e3309202a31b46343a352818572409a8c6ceb91c3a463293ec023026d49ee0d981d6a4f318ac23952778906064a938c07f00fa172278ac33d1e2a0d0a929cfcd24a61d7c29e85d90fcd498e0be8986a21f0cec887525b9eba467292ac515098d494e34787b70f7a1f9c74385db064544963309124a49710441e452498942109429e52379e2a3b6a85fd0bf1f9923ae19f833d11d548d687f81c8a467029c3058270996b32d467f819d188d48be30587d6a4570904155522982d6423a4acc35512b1489603c9052a4470d3c6c24ae595ca16cc575521f859204ec1868cb8a423108c29e520f9b7a361c1cb8d34a41b03e405a42d38fe61d241695207a40e349a904c38322c533ae67581a1185d481e622819919f9480e28a86848b2316c40f98590a3d747ac4e251f78d520daa298c0810a61407680e8ecea3d70a844f9474d8b661d328f4c04f009a072a8ebc40d2341471626291c18f461fec34251a382020aca8d0d1530b8e163a8c3cd9b072634b28bdc68d09421f92719c5911c6616528bbc31305ed45b606781c8a2d716548a982029d7b18ac75e516984b60e0c19b4f779866129c2ac8f771029459e04980b291bf0cf419f88de8eaf0b043ab81111c8e41bc17a47578582444c102807d047a04dc17a473f84a60af410a827f860609fc39f8756829b05940a6516384b639ca063c0c708e94556087814ca293387c70e8e950bae3b6a1cec605054209c40cc839ca25719743b587690dba387c831869aa23b00fc039803d00e20c4c178511ba0b60bca1d7c02d075e3d62878d00321e1443e1b78dbca20b0dd46de50fb8682094c79390f59dba3b6a876c5b31e5543ae1a0869b100638741b98edb0bae2042873c40d07cd400e0128029031909be137873b101d0d1e1a38edd20050d0e15c8343223540c62bd90309fcf1a547f34f3f8d2a3cfa7b0c6751ec1112e1fe844a9cf3056c73c413982d604e2872c04b2411)) (q (ReplayFast.packedGroup 6 0x5de0d5866106fa0af445588af12720cfc0bb9075229218e478087a10ed2129424f830506061a1428e839a95bb06ac1be8f8b1d2a186c5428b9b25cd10fe33f92ec83573e2c35a81ab035b2a842a78aa883573d1c35781ab0a821b4c728843f14c62b3c4a08add035a26f221fcf8b0d6a153c9788a5f127210fc5694a6d94da153c5374f479e8e3e2c35a8aab95ae153c5704aa39556153c5514f8b902a09cc78d881d0dc20df4474833f1d060e6c0e98ace9ebb1b4c7284f4786820922741c33f1eb929a61d483ca93eb2abc187c661061d1d762aa8a688e871fcc3f886dd1c3e3e2a220c54f1fd10d260ac91aa8613012402383088647198c34141ad8c06197c15e837d064605f412792e3069227d40d68f9f0e8618e454485110c2a2b0c24e912f15bd10fe301824f25c60d2405381ad1f3e1d8474385d50f1e207421f85610d690c8e0be854f0eba0c8a0d6c65f049e4b8c1a480a71f3e1d843af85d50f1e1ce43d08441035a160c34049f58c363d1c71f89f5103138fe7a3855b22490c8e19185d70bbe38fa4fac633245d266602d8aa890a718ac4294955880a1ba20d5c1ab062e0da23a1ce87103a1d8c75284a70ab21adc2ea853e8493197474441ab86720df40d5824922921da41cd81d311d113962a78ed8849306ac272862f06721d0c1be91490ed20e6414f82bd20ea3c04181820d11d20df415e89f5102a09cc7e68e83133205f4124862b10a625524fad1271d2a4bcc4fa89b88e870df419c91490ed20e641cd80e9057a41d4780830502ae0c0c0d5837f24b620541398fcd0e86075495cc17d159d496e74a861b13591d0e11487270e860aa20d5c4e50cc60ce415e837f0d22496c357824f1efa3e7c74386150c36207435a92b90356154c2a78a851542284c55d89e7116222b497b8984a5730ce47be87631d4a093c7cf85d509ca18bc56792b912813d760be8fcc90a7033c14b4823859a0d92272c33906fa0af431c90750f423c0492d84e522921a14341830506061da4202822b008e0434273815907320e6c074885303a605044118f5c90a7214c37544e586723df47438e1d103a1da435a833906fa0af483a87a125ea1ad419c837d057a18e483a87a11e02496c342868307360c1420284e502ae04348d552f7a28a0f94067829b1c414bd6342856307354bce4dc817d11d14bc635a854f1371496e330833906fa0af48a4863920ea1da43f884a50942127c780839b07321a1418283030a3b08a4074851d008e055c455925aa5df146c02d4e358aaa38d2976c3e50a1d4bae7579108a5d3186c4fe52e7927224747a3c61b0ab61ada4ccc37d1f9a3df4741817d04a62662744c2bd1b3f0df46cf46ed989a34cc0cc8d048aef068461d42bf8aee0afc37644c58cc213122e6c4a10b991f867448f9c8b9b1f842e685d31e8d0b463a582d0a4ab198492a50858bee17cc34a91c50cfa120c84252e58c362a22971c3491ef94b861278f9ea5bf08543af8f010605031603c80c51ec93f8640488030fce3ae47f052dd828e39aa3b2c76506454b6e5e19120a5af0d8c73985eb227d48be347824f1867107c91747e18d121f943f3881510123e2a24bc7e1092e30ca7f9c67306c63fca96ac09f032541ce2bd85bf1811131624f84c486ff0dfc30e825320e54ab6067862b25233af42fd8298a43f10949565063819e072a7c5d0630d313e1e8048f87225d3ca61a586091e51201e2ac897c89e31edc28a849f0f4a1e842788f8b100d06560498194a2ab1aa46e050298cfa19627eece451e25204630d881085bb0b7432c4fbf8daa1b12766c24b05423f7275aceb51f7d35c60b09154948f4a4440447d98ae6186410a87d893eb1d8c2ea8ecc85a70af41b786610c6a1d4c3b587f305a5016e02d9060938f26f44afc2a113d123de1ac833f148d0c9607b90c880b7016c192835112810c9696a8a168303487c4fa405b938e184434892d5061a016c6b890290d160ddc96b818112be2f145e18dcf25220c9440b8e3b1d2a184c2fe842b25820e0c47b495f80b61b4a0c0c95f03020e0c96cc6a91b9d4b5e96a830d00b64b5a814c05b15a21284346805b25aa28644e3830d0cc24b644a290290e8e44843548bc2a5b3016c96a8a19061a19845d891210e8e40a44a252d78da6371a96ac05b138e18446b890eb8da644fa6b8cd71148918e634586389b3f367c875501d893e407431ac68f04e618d24edc5591f461f824e3c4bb0a89267e30e8e9491ef18744ed47ef86b21a720c0c8f7133e271c0c087eea5a70d3c3f75125892e39622edc3730d160ae419d85db224a41d63af90748c73176c31c87e71d0e41d640b91268bb7176c83a52cf8d5233ba4e7c379139d4b0e0e581c7013203524edc61b13b540e630e837906b240e474a52c1931a260c2ad896ca543156c51452819bee37a42618cc4902318241ab8810a153104429a44b58a12141c25a83e893d70dc44f54ec18d2618a4760501d8fe64a0a691c07b2151016e940901d00b62b3c52284a1137a250450b81270976348c28a8ac30cfa3aac4f482ad054236448c18cb6a03b4a0450b8acf203a2502940d28100b635c45708a450c2244fa940c4bb0d2e1512929c3870d89487e19d833f11ed43d612990f48c6b18d43f251c58cfa0aba7dfc3571f7d334e33091c4860f10ac22b42d387360c1c1cc405b8cc2) (ReplayFast.packedGroup 6 0x43ec4f0453f8c6e14fa2cdc3d50c2e166a4a8c9b10cf225444f049b195620b9c3a186790c761804344857112522a841ac8f27101625e489b8a73084a2a0c4d9495185ce18ec7fb48f1881a0fa23e7c6010f9e3e72366c3750e390b9e3a188f105ce1b322c7c9510fe50b9e1738679156e25cc3a1867905ce2adc4788ad90c86163c54889b1249205d44cb8f9d1016109430086890ae245a44e28a8313e526c63a192bd11e1163e3a182e70b662bb42d89009159a19e455b88f10b1e3e7243cc8791361289e6d485831abd25ce02a8a5291e30b9c3398aee8fc716cc3f142ed82ee289a173c2e705da2612173c17705cd166e2d9859a85cf0bb417389728fc30ddc824868285cf0bb417346cd9f3a20243d0865b0d050bb647882ed0a9e016a173c8f10cb60b9c366880910061e8470f83770d063a5475792830b62186c5278a372012289a366c7ef120d0b9e3f082e72412279a173c9e705ce19cc1c186af06ee1b346e7481186ee20423f0c7430fc225cc17685590ab6196c35988170f421a0c33b8673151e2b2c5e18ae492e719cc56b492582ee28c2478c2ed0ce619e455189250e8623c4793492590121e8417687430cf2196c32089250a9e156c2ac897514de2a545748f69154d249617687430cf2196c3208a9b0aaa154c4b98a6d15262ba47b48a9e91e30bb433c833906820d644788925145e48244b949258a9e2492478c3590e8619e447887e18fc21aca176c2ed0e86180432d8a7084e32ad42b680e901c609c255ac0ed01ce09c2176c65b1562452c28886af0cee19cc33c86410c762ad4282906b0d9a37741768f78956b196c558914b0a2a19cc5654ab18ce619e455a4a9d9d723e3a538c3771fd1277e0be854f0f3926c6300910a9323094c90f49779bc2359a3a1c6770e8619e432d899112ee277c4d88a339d6a3e4a4f6ce810fdd25de33c86770e862a7433b87430cf225dc3a189910cee19e431d89ed23be2ac24f6c1771466482419c8377225626c41cc8609053e3a847468a708e8727b43a1805a9787196c3208f86976b14443424ae9a01244bc96e843e944719cc36a49ed93da288a557c6d51f2929363119130944719dc57349ed8ce61b5433b898f0c7619dc92989ec93eb44ac1cd47439322196c18783770e8521e643c880893db015452549918cee19cc4c886770ce627b45748679155e18ec7df8387144527b633b86730cf22abc02d8a4d13da1acc40b87a113e9293633b8673132219dc3398679155e1abc02a8a4d0706482436782e706ee373a511c0551499287e20583ea93ff03f415949fba04201824e5c41724d11b5e2b483d10dad258e1ba839a92a31b747ce4949894e38c247fc4250c363dda43cc7a1061d21de2a7910c8ffb033c31580ff01fa4a423cfc54f0e9f3e8c29d40b9810e02e235cc4110082013407986b88e9336dc65b84c31b511d1e6a58d55098632aa2c8c6630e961e8483685910645131e0b48e62873f0e546e742a389f611d2092c125144107ce3548d64824b131c09283390cc20c3415b839f0b621d1c151906d11da07cc0fc8e9112911d1e3a787fd0add0e7e33086830fe61d2415b82a3073d131e33084c7144623fc3f788090f4215be187805a898f131c15b81250d9e0ce4330830d0d1a12842b7895105464b6c3a3456f8d1a19845e192a4898f1b3c0928339061a198456d893b1e761fbc5e18a46824b049421b906085470d448134125861a0494151805b061e1fcc15b8661073f24ec8bd86d317850a8e47f81258cc20c345da89fb10ee21e402d81d30a360c3c3fc87f30ff61ff43ea8e9d0f3e1b7c370856f08fe28542508e271ff2334c26389ff141e258c1fd812508563af47cb89cb143e0dd479585b7073e0a8c7754bb58cc212ec1a882b7024e2ed465c8bb1204e40fc8d6813d027646a43a38dc31a6601dc0a980231a0a448428d83a7097a40749468dbe9ff3152c28a87f30ff63a743cf86df1ff249540cb856aa0f702cc8b38261066941d60118077026941ce2b08dc0a03b31340cd8c309fff004c38d818285a338f41ae81f905a220227d5c25b1f553f7e25385571cb13f360be8faf8a9a45ca3e4c7c90ad13e7e7a3817704ae0dbc7cf81d307361dac1398f1b1d0626ea7cfc17715c53e2e69f8f818d5234ca55ccab921253d1e0bb894e84af0cfc12b4e17820a47b2273c3411c2d0c1627383049db7108c3eb4ecb8cba1a143f98e1784e61b747ff8eda9b2f15e48394b9b86aa3b2a56ec60f250d23ae1a088ea935f037c86f48af80d23f7a302c67d0d89161e30285868237046c6cb479180f2126a3b6c0790b911d462d98ae68b570af496f8f20892b105424a45318cf616aa188c1730a620c4231cce9d0fbd13d6025804709e913163c087a1098918d630692c48ba7029c4d7451d80ee1252252c07b1f5d127e0678e20883f107c3c84303820a41fa0d5c2530635015602a805b03560b4e19f833d11c501565cd805502ff0cf4474405582fe12845cd836f0cc20af402a4257867a23b212ac3411f021a720d5c17f057a0dbc18787f10ea20c143f982730a3619840d58e1704aa0c6c0ab81d304ae41ea0d5c6612039015631a876d0ea61dac3f982d3060a0e6c94180551de905de0d58add0cc20df47c58e950ba63abc35a82bd02ee2e6c250917b0ab218e43f9833d0d0616c449890091381))) (q (q (ReplayFast.packedGroup 6 0xd457f906f1571035e8218ba122922e3c01a80491dd24164114895b16da056c5eb839517a226bc13c8b19009a09d4382857f0afa06fc7b8809901ae01ec037807701de00bc22c8aff02063c3c84f842117b126be5cb86e90dfa1b9c1cb906f17be2f1c57f90ff163248045a883270d520da24add0c920862e848a48b8f135e2f4413b85ed0bee0a5477490591de603dc0788aff163241bc04380a9033a2d444ad81af2249256e58c8bd70bda17d45ed847908be256a4d7c123135e01bc03380f701e23e3c0ed49af82de45245c79043174208a482c8049172e00d493d81d716a206dc0dc8b3d163205547e889aea0df15e42bf826720de2e12821d04316da05bc73d5079952e1bf2821d043163241e457f80871dd245245c7905900922e5c5eb8ef3006a056c7bc81a3170a050c11386e90e4a1bf4789848103a9091e0838246a08745245c7824120862f441809163167941665eb80ed01c2039c82c8ba0972f0fc45cb4ee9a2923ba459e870f0fd2287c5ed4f6d89c61fa27a1c3f10c8e1954326857b0c7e2f641fb91971e852e5e2bc857b172d3ba6774916317413ba67748bd102ca2e3c02480350bda17dc2bd857d053e08a48bd82970382460c7b6807b019203c407a83e916da2f5c5ea815b234d3db60b28ee917a217dc2f6829f22f60a5c0e09183171e08a402480350af215ec8c28b6d02b63db28c2c1651dd22f442fb85ed053e45ec14b81c103bd460e06c80e903be2db28bdcee917a245ec06c80e501d2037c57f8b6d163202440db80d0a2f72e3c11492251dd22f445c78049006a15e42bd917b1edb1b941f891311eda2f728bdc16502b646bc5b64b979eda2e5a774c36d1dd1458e0b291c8943f138c2bd857d09d613bc5ec8a1f17a944c61f8916307f240ec5ea505996322bfc0488f4c848f056c09440a39632028c82c9183037a2cf45ed81051656091c37e917b22622e3a123c0870af615f4851925d17ae1164230824717a945ee395917b176d3d0e7a18bd4a307040c5a8810702122cac59e803d009e119a8bdd22d178e1f4c7308b85059a09ac0fd5131a2922eda892c301167941665e88ee98c8e17b436483770e7d399e2bd857f046a087a576caed00a217b42fb83831dd22bb632a913091af00f42bf857d013204440174751a4c6235a39fcaed231e1d445e04121838204821bdc61906f61cfa576d059224a399c57651739f3e2432825d17316dd2bb682586cf18121d462bc857b0ea22bb282ed05d080a100c5f6505da0ba2fea8bbc5790afa46125c9cbf30b322e4a8b9cb630b322dda8b8c23d0afe15e4102516387fe10145ec51498af615fc8b05131a24245a2892c57f0af241bc892512b8482468a893c2e5230544963699124971730245ef85831715407680e8b76a24b412c2bc8c0917be2e2c2c18ae6a243061c0c48e9aa21b10648854f259e4a068c0cc8b22a217090c51b50ed96ca09945b450df8af215ec12290de97932bf45e3843b1791437e20985c4a0ff2bd45b2826716c13c967928b24a0db01cc03782aaa0930ecc270503b8af615f427e83eaa04f13647c34f1d9e3a3c9a80ed19f16c13fe606584789f470ce40d291f9248e2cd27cbcbe317aa10ec5804bab97162eac1338b0a9f1f191c32986550c9a18fc0db81b31e8123c62bd857d11e13e1e20880c097332e645b34f798af215fc8484ab996da2bfc5a880e302b62ae27b9c00b213d3da608b91fc9ec7197c2d98f730b3938e62f685f71c723a9a2e1c5790af601e42e14f3b882a1262556c05b15593b9e07e922a9a3f1054773473d9a3e30ec1338d308e6f1cdc39e43b98bc60ee2795cb0b166e068c5bc4f0586ba0d844134eeb8542218202ec41300b9381e64884611c0d3b2e7078e0908ba325275bc627085611f275aced3149d3abe034806d0a653a56310867b255538c675e8a9b093d3786205909509fa00ac1f34d9f9b3e154c2ac8ace9b3f2b0c2a78aba9b2b0ddc78c499f86ae18241bc903b133d352e02780530a1d334e447888d005d083610692a88fdf19a481392bf0fdd2f0e35486d495d713a42768ce895d3117c8414ae5872e0e546f346f380a61bca3ceceb90f392ad682a90c895630d8c8b1449782ea125a551c60906c21a6a54fc42b25652a6e20483ea9527128475b4a718af619fc1f28623087e19642d7910122e1264621980cb08f91a3e347869b1016200c95d899094db200c34f46a18d420c8251bc57b0af2171235acea510361ad2518c2c704be0cda517c2e705f20bd411e8fbc9363189c4d84a2384960a843ec49b18daa1b1a4a8c3870da521e636986ad0ce2150a3dac093005d0c6e127833d06351d0e31b862f0682367a33bc1c70132072a339c2e7007e00f417b465b8922464a30bca811e09166e1738073007e00f403891768b1f0b9c1798d9505f113c63548d9a85cf1d0c30b867705ce196c2c7920285cf185c02d86770c2e145417387430ce6196c31d86d51bca2a3c2cd8ad70f6a153431084f08f6b2a3c7138ad68b372bac2cd8a8e8cef185c3a1805b10f219da3ccc3871f7d0c3e7b1830e8cef0b9c3da87430cee19cc32d8a231f2a2bac57286830f3243b23daca230c2e0b9c31d87b513ca3aac02a8a388f6b0b9c30b863b0f6a01544e8925312b919e61a08eca8c2f254433c8a3515620b9c3a186790c76185c8ef89788c2f) (ReplayFast.packedGroup 6 0x16453a80590f2a17d41e885ed016e11fc23b81f51f4e191c3298505165629da233c4dd20e107d602c83d10bea17b405b847f08ee20c4020846714f614543238653020603840228fa703ea14145fc891512261564467873f1f1e1b220fac0591f4e12ec46e857912320f4432386530afe141448984e91666488411281f5040a2e1a28ac6470ca615e42be83cf1f0e244421b85051226145450f4a7b87a2191c3299027021e142c53bcb3d1225287e8418b048f2b016450f8a77168e29ea05dc48501761e525a3c5790afa114c1e5807b016929ee5a58af51e4a06845b484dd224e2d9a53bca1f00b229ec53b8aff89ba030403d91e094ef016405b8b4715fe2d6c2fa91770bda11dc53b8b5096db01a40f04a7780b245dc7d38b6d033a2c145818a77160d2db602c91771f4e2cbc5998b3114ef117453b4b5b968e3e9c32386530a092d46580819d16592d1e8bb8b198bda17d42bd8a7e95ff01648bb8b55016e2d4c22e8afe94ef13a42b08a7695ff2d4c2fa805922ee17b423b8b551f4e2d6432386531632141457f8b5a963315845ad4a7f88f20bea53dc05914eb03dc22980b4943f287c58c455d94ea157250fc0b700b217b42fa857b22ee11e417d8a79143e2fbc22e8be694f301647d3857b05f6194c323850516562cf42bc8a7914f629dc2d980591f4e194c323857b05f614142bc8a7922ee15f45a384131cd229fc3e7c6650f9d2d1e6008bf30ac22fea59fcbf5180a15845fe4b3d968e2cf427484eb167d2cf65f284ef16892cae0b19014963302dc02c86470bda17d4329857b16ea45dc23c8b7105f6117c5b78fa716e646f42828aff89d229da562c5790afa024c2298fc12519048e027811702452b0607b81d8957f044426e80c100fe04da54dc1af03b1287e22f846117c526d68a0818492db15e42bd91a491af02bc22b4823a4fa02ba2e1c4d5224d0296166916e8147113c6ad40598146016459580a50b0b105485840a5814a028c5ed805916562f642b18b6d050b05a43b3426d809a235a052c28517b2028c5ed8059165600f432386530af215fc05284bb0b0a138c2848d4b04da14140b0810f08d60f7c74d8b19008a208c2a08d5b15fe00cc06d896d08f608149208b6d170a04042e1815f17422f7411691310dd525b66ad8aff01b600cc02280591656058403c822503c22db40af86eb226248c45ee48238daa2f7a2c2cbd9113e2f54274892f10462b144da8579157e1804332857b15822a8c40586f90b661612411c92f0a82356c4118afe913f15ec2be8a9a904726d40538a58814b0a145ec80a317b6016459586470ca615e42bf91e50f6a2cf47a1850915fe011c50f815907de227c4978abf136a1ebc0528ec9044a07d41028b84850b028c02c8b2b02da0a143b38b6c850b016459584d50f6a2bfc0b684150a5a138c9238b51050a038c77a91f116791ed62278542850b06642a1844f15fd028e5ed805916562f5c411896d16da03ac0518b51050a2cf40ab8a1f172e3bd438a819b0f622f1c3da8bd909aa151489389af8d522f12142c96d16da028c5a8882300b22cac01e804f021e3a6c142809115fe06644d7907d17b126be5eb80eb02be3be43da428580b22cac087803d009e3a6c042896d16da208c5eb8bdb0bda17d458c847908be428c48b86fd23e207443d687b517b1028e4b68b6d10462f5c5ed8059165600f4088924717b2057c14287b50f523bec38680a3009e3da45db8e9a8147016459581110c8e194c59e8509014646724b6c82317ae2f6c02c8b2b0c8e17b42fa86530af615f40b481e100f603c44d78b1908f22d4422f83e912da2f542878b3d09de29da411cbd717b6016459585650ac22db44118bd8814722844be812311ae028c57f496d97ae2f6c02c8b2b007a17b42fa804f1ed206bc58c847908be25b24d7c05916562f5c5ed803d02ea208c5ec89af0f6a1ea477d870d172e2cf4027810f171e3a6c0488bb7810a428c58c4b978212287c0a04b8f82d200f4027810f08ce2ae60da9264935f01645958159167a2edc8b7917d05ca2e145e389af15fe068413588e4935f01648ee8b2a904717d42f284d521f2150c01184571f9202ba3dacbd717b60164595840107de287c142810f16790fbe9778524850b2f6c02c8b2b007a17b42fa857b0afa138c50f84e9167a2f540278d7107de3fe474d405980b22eda091c57f0afa00ec3da40d7846a0a1475340599dd23bcc06b812317422ae45b689af01d22e3c02c8f4b00b2048c5d08ab916da0e5c5e3839517a20c9c07489af02b63ba457f906f1046425a5c7c0fb01ea2bfc58c906f010e02a255cc0d701fe43224d7c05901ae068c3858afe92b70a1c7b84123a256035a02cc9af12b62db47748ef316a2048c57f819d15722e840b7810701ae1c142f685f5025201640ae815525322f6459e8437082a48ec81d847d1dce033c76f49af9dd23bcc5a8812315fe067455c89af17412ae6072906f23cd26be4ad8b6d059a05bc767495b96a2048c57f80d71dd23bcc849906f22562e82091c12301ae03ec864412396a2041c774870516da46d40ad90868243105429a40d7824600d432986550afe15f48a48b8f009241648218ba10452256c5b6815b072a2f444d7827504f22c6402680d7157200ec0778091005e04840684ab981ae256c8a48b8f20862e841148049172e)) (q (ReplayFast.packedGroup 6 0x5ac582908f16b20c2c8f28b44800b00040058be511de010c052805922ee2fb40758bfb20ba15e42be91ef166200d485686e50dea1c1404284bb079e10dc2298005160902160008b31014a47bc477800b008601648bb8bed01d6417448f8b59010a2b1458240858002029402c917723de2cc45f680eb001600d45fd8be5215a1c9441081a303a9002e41080a500b245dc0008bed01d641742bc857b0afa0bec203906b08b20f2c26e843708a647bc5988485160a035c0d18797106e1ba2000c82111de01648bb905d03f6010c09180a502be15e42be8001086e0f3c25d84dd0016021406b86eb01622cb42748b328163010c0af84bb01ae1bac8ca81a3160213a4583408580b245dc82e88ef03f615f42bc8001086e0f3c25d84dd001603041e5807b008602940af8ac5205a02c4042848d006a247c3748b53161e1bf4852448d965a2c8c586845d1c5e0efa060c043014a057c02c9177124e2cbc01a86ea801701648bb80a5105240b48e8400180b245dc052852500b245dc82e88ef024607ec0008043014a057c06084ed01ae002c37280651de61e6c40f848d165a2d4c26e9228891b45dc45984dd02d6123445d48b3965e116c599400b808602940af80d700ca1e6c00544ed80b245dc2bc857d239a114c5978b2d08ba40b458640c180b245dc82e88ef03f6010c052815f0af215f401a86e500ca3bcc382879b000a002c22983cf09761bac2468926801701648bb8b03160248fc583400591de029402c81a30156002c84f812909760b348d880c08003010c052815f00b245dc02085790afa001425d80c1079e01b403f845323a2035c37280651de61e6c2428be31606207c45d8b55034602ac0a18001163a13b47b48b40903f066493740d7806a00dc019881f15e5010e8a48904800b02940af805922ee01042bc80d71236249c24287970f361c1c021800511661374596803521b601945a9804523363da458d48b38af215ec82b8aa6800b1dcc856800507b216cc459492780b245dc5f184e917dd247e0cb895a923701648bb80a50a4b036441491d101224a3206bc15f0a4a1ea43c1891b01d603a44148be3174a0f7406b8b92923714943d7891921ca2f8a0fdc05922ee02942bc857b0afa0bec203881320d611641e584e30976137421b8453104247440af852512321ec45818b2f0066068c41b8064824702940af805922ee15e42bd857d17e6471c075812305f6101c409906b08b20f2c27184bb086e2462091c0a500b245dc5f980eb238e057c82e8be90096048c5848033123e1cb2091cbe90096029402c917717e603ac8e3815f20ba15e42be91cd08a62cd41e7803509761bac37281fb0e0a048c86d8b5c91df0164493891b014a23bc8bb905d0af215f449f84bb09ba2efc5dd8afb164e159c0758453006a0f2c2038bb900961bac37284ed0e0a2cec86d81231699256e08391ec927f016448d85790afa0f3c2298afa924f15e42bf8225178208bc1028b809237246c5e0491f814a01640d18199166a2afc5ae491b814a016448d81a303322c9c55f8b4c9237208449f48bb965e423c5aa4821814a01648bb91ba903f2bdc8be8afa8b73248c49383d51221010e02185790b7216cc2db881f00c916e602185790af622ec41085b900c9246620084851dda1492489c06b146d24160258049172123be0af8bbe90633bf4900482981d647ca3cacaa70b662a9235cc05b140507ee5fd8b4917d103ce0bb8904814b0294079879500b2191c2f685790afa431473486cf03b606e436441f58af647542d98a1c81e701640fa80a501e607ec2bc857d11de07d402c80a522ee2c7457f8b0d0bda17d42bd8af1033a2c3c58f847914f20bec22d8b1a83f745dc7d38aff0082194c2bc857d0c7e431458c80c107962c6c8a181fb0d7205bc58a46b9964215ec0f0807900ce03f471c8829162509b6084834881e701640fa80f321be2c520fdc1db036e06cc7c7891316d903ce05280f122f20782052c1f500b22c4405290df16cd02968bb8b7710622d841178037009a01042bd857f16e2100c079902716e61ae45b28b6701da09b43958a971672043c74d809120fe45845b180a503f509b61368b4b0dea15e42be84dd239a0f3c57a8437011242ea467c373149d1ae607991cb16cd03ce5bb8b7108062c944678af501ce246c079815d16ce1ae45b940f390622d8406b8b6300922ddc1178037008215e42be86e51de61c140798b4b2532246484540f381ae2d8c079804d1ed22ce4180895b16d5246e4678b77106215e42bd907f1ecd246625d8437079d233e229902c906345c45b3479580b220c48c78fa718122cfc4b641f58f2a07d402c88310af6116417d8579119d244e32386530caa193431f806701ee3d02477c453218a0f2a467c5bf232a2fcc22e8be8906345dc02c430382aa0c0a121c4590aaa4b020fac79503ea090a39fc5ed0bea11e2121c05922ee02dc02c85ed0bea15ec53f85f50bda02dc23b857900b21cfc209857b0b8a02dc2f685f7048608e45d18b91052e09e4477473f816e17b42fa8b1908ee2fa42bc857b0e7d07d63ca80b700b217b42fa85790af60f440fa918f22ee11dc5f9873f923616cc48c451582aa385a0fac3d10f2a02dc2f685f508fe11dc0fa80590af215f448c85150b62104c73487cf123d14562bd891b0af224642d98b7683eb) (ReplayFast.packedGroup 6 0x1c418a803120da01d40fd826f0b8a377c01d803f056a0e541538c4f04ce359215ac03d007600fc0208cb1188636246ac81a30b0620e2137c0730062006410d826f03f601d4310867b0b9216b2149c03d00763c8a137c1251172210c0e9807100de0784137803110ca216483682a106aa1aa4693426f824a2164018886500e201bc01e803b007e41b41508cb71896210c0f081a30e79049609281fb04de0a4c40c8815103a1ce413986e106f222f41a282b511024474129885506723eb41ce883c868b0494137885525a621cc1b1911c856b09bc4408873056a0d1441e4125824a231218dc19d1a050b461738e46856b0ae41bf42a7904a01c4037803d0076213c0f081d31e3e3faa137c03110c1049609288730cd209bc7a988031c3e0a4e01886b310c1049632e82e70062218430e8125112e09bc357803f008222dc7a987cf100616c470f85930d6213b445e85530c6a2232137c855024a00c401e803f04de0b9c44b8861110e0a4445e86651e522204723833905420de478e426f824a00c401f889710c2221c439824b05220d4c71e82a104de22f2092c125052621b41a982b70fde20d2149c3770cce00c4038806f00e601d42e682b710b640e441341258cce00c4092808b10ba40e441641258cce04920fcc4fd0a5907ce42b81fb10a104961a08e8880cb0a7c7464057808e1452018c12500ae07cc32e8855006201940bb887b01160b44434406590aa07cc038806f00e601d40328f0500ca022c0f9885506c204940bb882c80cb00c40f981251e4e20243d0868b10aa15c4032865d0d063dac34292830b6207e43f382b5052619cc438886b201221b43fa8866852701c4039831283f301c401e804100e612fc25e83131975019671e835d148d00c609281f310aa19747c9880f0dc220243d08f0106ae182413a803106ee1a0c342879b1d620e6c202815f04620a9c2dd917f0f82011c03241f390aa04940f98057113207e444185db0bfe21d20fcc1f303f2022c43a41f983e6015c44c807100e60b341a7831506d61984092868b007a01045d88dbf1972130c260857483e70a4c039807106360b3418a81f9007e07cc1a78d6083e700fc0f9431b86364474439431b863621cc1b18880863705dc092429383f6015c44a829310de44741b183ce852707ec02b889500e201cc166831503f601bc01e803b007e01cc41c8127182a32b413382b31961015e02b8441110d015e02b88ac81170b042cd4057916e108c3ce86030ae2049434582750062153c292831b0b0e144428c85210a46190c30d84810ee2206440a881b0f1e1e4c3eb8e9d0dbe2acc149846308ca022c272853b0eba066407183b50096480425686fd0df61b643748ef3049a015a321c03d0082224444486711e69161e18d81250a9e223471a8e430ee10c6e29281250a9e1e7432f8071007a010403a88550b0e0db471d831b1032205c40a83830df21d2c3d08e9d09ca127434085b10b66190c270853320122112321cffd1051161e42a852508461e7432f8643063620842d88683024a153c3ce86af007a01043fc87f30fe21fec37c8e9d153a1b7c2c3853b093a05d441484e10a2215ac0e7916d21c1208618d8855024a1e742a785250cbe20dc2728a9d1d4a1fc440d8ed310fa44544104837824a1e7424e84a7104220dc43f8ed310f921fe40c88170df21e84340487d919e049241bc79d024a16cc467431b90aa04943ce854f0a4a38ec40c8817102a1be43d08e9d04e613947ab849d0c6e1a042d885b310420c6a340c65f007a01042c386810a221384414c2e70ce221d2410c125201205dc43e431b8636293a321c1250a9e190c4108e3a8c87096c092854f08461e7432f803d0082205c40a87a11d3a139429d849d02ea0cdc3218bb509c120861bb81248a4b04942a7879d0cbe1604357807300ea3a8c7728e971da622342e485248f3b22dc092879d088222f40fd8675110e23143e7c03d008219747e7880910061e8475c86811c4a1444270849d095e139444e479d807e01042d8859311791e6e1bb839889db15543b84441824a1abc2a086cf0a8200fc1488071008201cc2768441117e0c4c78b4441916e00fc14888ad0cba049445e860106ee110231ac5b10b6614964539009221113b601f807300ea0a442e4803d199e00ec6348541024a22dc46288bd0cba180434c88ad107a200c2a7819d0f39049609284ed118d0b4615b82d089db149432484ec8a4b1494038803d008201d42708533259221222ffc3692239149631d84eda3be2122246c5ff0c024b1445e448583a630ea209cc171946066464d4125824a225c02a8880879f015443f81fb110504960928629070a096c038806f00e601d43a28e53052a01bc03982b28797197489a4125913604942cd8f9f058222120fdc66f0c69048e2038a6881af061c16491688183113c2a340b1882e442a052c3a507ad021677987051ee602aa02cc0e321b6408440f4043820e39e2005c1051cf1000602c8fa700b2000486f80590002104c05285790afa0f2c229929709ba39a432a863f0016470c51b823f05ee0daa005c0010b62002c3e780a500b245dc2bc91bb1279002e052805922ee15e42be8001082639a48dd89428003000411288ef0af215fc102914916f900160cc8ef4800323bc02c917720ba02942bc857d00022fb400284dd239a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x301a380c5e50bea115a22ec45d077e1c0405248bb986e068467948b985ce0b8432c48b79faa00ba337c66f0c1a475c7ad475b8826069c3ad48b3a08a23d419e88d8915b067c0d08c108827309420948a78332065c60e431588c20c5244ec3f508b60c52405c9fb01511ece632843b1c051d7e641845d1b5916ee765845f08b6323a003c3fb000d00ee01d8c3f0b750c6e18d8c4a8d0f153428c87b31fbd14c602a8910854f202c32588e9128205dc4a78f1b07561d7c15088d50f4a1e8447992c9222624c449c891d0a3241a4153868707a2252c2d885309137153c496480b858224221e0c3c1005d0e2e13a838a8c6718241258689084a187c31987d70f72202c72c862f1f2518ce319862d2271224695b82c106de2244325837723be243244cc5bf081a0bec8d04897875239c244ac40f093522461b782c111951a0616d8e608b37153c88b859b1029148e340852286bb05bc07f835c85bb0b9c16e488d8d5233da444c4af0a4e138200ac04d00290a660f3820284db1004977826c813b026404e8298910f057c77b4885886e01620a6c1170299220e0b8852c8f830d6454e88030f8122064d280551365098e014802304c507be0f785fc85970094165487f82fa25923a8c75112cd21f64978559126921ee014813490eb28ec2a58a42900f20f4403898c90e7453c0e681c701e2020a0f7c1ef04c60b2e01182ca90e31f0c2b5486f80a208e4041486d999a065c6ab41e983d20822435c4830cb23e340c948699e9e150a433c1a9034e32a2432c5e90bc60134029847c90c321842a78553140d218650885591411217650c8a150a96283a403c8071305216e86b8e0e90b3120448e485798ae330c0d18d4490ab192c197485184d6213e2c189be90934044522484584ce3152421c37d151520f641e89870a96260241ec5530a9e25ea41cc5650ac6383241bc83713d6292241bc37d139d1576540855c906b05f43e742438486153c4b54617a48249140c9455d8aba185c568428f851e026c2fe44c984e63a740be8e6d0a72177c264483186a20a2a416c5cf0c5e14da414cffb1f75209e164818706612096088818c8f031e0480c4575884615d2410c07f1f71207e303911f1ead206e30a89ee8ff70b8c10147f985ca45ba3fac3771c46445a3f7c54f0d61111e2f485f1088e025494247e7821206123f2c2a113a91f3e3c7854f1f111f0634f85cb1d091e7e2a78e3a8f3b05b426c92728f33036c77e80b88f2708ec179478f8a9e3e82266c40908d61332347c37106821a3a3b8c17d03a60cfc967475d82fa24823abce4524bd1cf63468eda8e6704d401482028df3183c34a85fd04c22b7401746f386ee38fa264c6370641128625084c88d2f1a7c7408fde802b005468f4681802a2bb2339c015224119ae00a8f8e8ccf0054379465b802a3fca23dc01508f50a6e00a829a8b1b00542c64643802a3e6a31ec015206118d600a8a8c8bff00547f345db802a41422e6c0151e7d172600a8eb2885b005421644b1802a12c22e2c0151cc900be00a802e8107005404145bb98b2099c6b545ab8d2640a22cdc5710cd60adc3f245938a9644f22c3c67d0f3115d61bb879e80831004020453d8d1a2a4a0efc16f03bd021607180848a4b016c492434f832e0d3a291c6951f5514860b18a9a84871abc12145158856196a004c155001102961f980a4848f065c123408b8866022a03ac2e700e900c6205803089db037490040b981b602e2272c2e71f6d0f3617383cc85e70b9c17942f985ce0be217ac2e705e904e631e863f0c8218ec26d813889bf0b9c3ab44c18d1a3f8225fc67f149912f6346921e825308ac3994019a146159477e400d835e1772004c1050251001e21d80090dea02ac003800d00310c560aa810509de0c548db40418ac201021a2c35906891236336903688cb057c342446399c61174672444180a601346a78c7708ba353217bc2e705ed0f3e04680dd0e061c1477d87170e4612240c2854d03a9077e82a81de876b3be41f7439f85ce137c725439d81ea12621bfc45904864b042a6898686bb00544e5434f81ba010a1a3c0dd10610d161a9835711b10c5637f87871e2600341eb42c5874a0fcc1de416b82d63dea0c5c117037a062a15ac69505824512153c3d520d10a7603d80790b8d0a4e067862b07060a72137c0150c5619fc1f285af093e264410c8eb31e7a0524287425d81c6207a0fdccc5034631620f9c0270056064a092c39f1a7d033617382c505f102860ac81408117097406680a080eb0d8c72340738ec63a1c752880f0a7a01c62e7869e80df3a0c77092108083057427583ef1e121fa201fc015009e3c32018c4fd212a00ac1f54019807210ec1fd8f74802b00c400c80150bfd00c6045801980320494463401990920054462887300e601c418a803f0062218400c8387110243ec02a8347117a225c33a848c803301cc0188019043621846bb8745042a230201fc03106ea218201ec5191bb500ee6d08c4b04d6357a00ac855002a01cc018806f056244747758071062a488c43940158d52005200bc36f0b55005601d8363002e00540c9803120da01c403781e1007a01cc189883d1e6e0a4c775885480770d94354807100de0784018906d00e60c540fd8697007600fc020807504de17146ef82a71a4a34746188d3704ce160c0f942a780e6) (ReplayFast.packedGroup 6 0x2802491c9231a7520e64bb8839166525de41c8d54919725dc6b388cb18a12ce6227838108a92cce6ab85611aa12cbe5978d3295cb2b946d083931b4d2cc667d83971a091f9e3f391410911248e6e183931b951b2e3658df889af146449140fb81f6135c6ad4845966235a44228d9a89af3e6426b476d80f61db2598cb31189209ac6ae4b3184d2099461e421984320a5a4d3c65d1fd10d5e4d383568a3b01fc28e4b2fa41e0e446924b2d81ea12524b9c973156d2c9e4b68d9696473444663819d18b9025e87f80b31ab6025c23c4b219f3e294a58fcccd18ce068c6ab4b1d9e8e242258dcd1b18ce06746664b1990b2243a58acae302ee291227bc4f7195230e40ce8cf4947b4a8451e48c594d61204548489b918a226c13b827b1815226e44d8c0c918b23140ce8b1504ee09ec6384b1598e609e467c48c5918a32bc13c8c6c89ef13dc64e8199183513de0d1819718550a8e15184f6925724ac02a890c962729141b98ae2962301340298474961f172423c4b0d930a15344b74b07870e1812582ca3f1e42279a581c7eb1dc2389a580c69f105a1a723a1c1cb064e0712038c74306e6153c3cf86b5102a14dc36e807083570dc40d547ed9d3e1a744018e1f0fd92bfe54e87c2899313241b98af895f71b8c88b4af9902a1e7a562c54f130928a65628cbe9087210c51441438286420405c4af387c200ba144c5c1094a3b5429a428185020a242fe4af18ce214d2143c2871c412bb6646827704f631f218dc31b196d295e02d8a56924324840bb89008033023400c4ad181ea290a562c1a3189d29de53b8cb6957f15940ea4ab3a1fe3d2c0e64aad89a242a2552c10923392a6e21591288ca33c2c23a41ef8ca207ba54bc0f71ddd25c608b902e86ff016c4ba424386fe4b041218970921703740ea400781ce001a00cc0eb003119ae0dc866a82d7061c485400581c60012089c11302d52a4e0aa90f2951b05a456044478bf2111a0fec22703f91fee11e87fa94470dd45114a87839647a408b802e8bdf17bc2fc847c94cb19f490981c12435015e0aa805694bb03fc24c45258a4a2ab23abc7570fd104960928d9094b303d479d44f788ea1cfc27b49458cfa1b4a339c6951fd90ca634a83290ce6196249ac935128a24842a78914928b15342aa893a926b251448b855b12691f9e04687e6913709e4620487d94ca29742ac8a588d9f21f44a286cf126521f643e86cf113529ee0bb89068b7f10648d085be82333d541408118943f287c69845bb8b76381c76540ed81c203b46414a4994f61b120fdc1fb1a8d229e73f88a71492327a540c38706c929fe1c3925314f71b1c325900c94f3069c0d28c1c897309047974477824648e423b43af875e12e253bc1a31895242e0c482c7005d23ae334859286af23ac46d8357121507ae0f5821a94eb065c0d28d0c8b3316646dd42cf859e32c2534c19d033e3162526c64708a929260d18c2c8b3335d42cc8dac933b41141aa899c8ebb17c42f1875c919f233c6c84a47944e36ea521c415093528b611f8f82943f32dc0cb8d0293070f344c14a1988ae151a508ca191422304c0d38cb29433349c61781a91941285687f862708f237fc21980b29423068c0d28c4494130b0483d49a7867e0d641aa89a6828b19dc0c981c6810b02140a241ed8b5e3d640f68e5a878310b41e0897a916f456441388b6924f0ab449349cf8d26120c4e782fe9407163417a49fba2be071a167cd85059e3562456c2c305ed1d6e65281a91869104e3ad8413115a4b4464b49ef834a069c60c49eb99620e5c65c4927924e34e24eacc35034233c24e7c3870319273604981110325272e2a086d493230e1c0e5498788160fb24c1c16d1ebd26061ba8d8692f700bc25883b092d734e44b3cdc9072637024adc16724b1250e6b18cbd059e370249fc4191d8d24f6306916a9223080c84e8910925f42e48d1432b86561962463c00115f22e745d3885116fd1f461808d208afb15f43e8409181de02444639076924f37041cb8d8a924b189c1f5c47908ea10c41f5491f8e8a18a47b2491ba4da19f43a282fb0a1d07a60f48209122315fc32c490580a208d4041485b8aca159c6da48399072216a178c051010508ee11d824105e123d62e48e2091df01340778082919f371c1cb8d3e9197099c4df484f84ce213a463d1df01a9231613b827b18d522f607d849a8d9f154c2a5893a87030e0436788bc90c310dc94c485d90c2217202bc047006a015c36d84bb0e1a3db429648c18a6614d427188bf897621d63f4903300c1179e0b3853287031b3c1c085e70d2617e42f78c070ac215745ff847902e220f607881e08bcf0e0434885e70d9e151c2a28437180e12ec271856117fe13f42688beb17c2116c90b46cf8d221a4c36742ed8a9e155417645e78c9e19142848f310bf2179c34885450a8e1d762688fc887032fc43ae883d117e06d40dc8bd30bf23af41b78bf107022d0c349864f0d2a21d4180843f172a3f145de43818d2a153c1be8381139922fe5f885f90bde11e43aec75d0a9a155434986951f3e290a3aecbf10d2a1d742a782ec8ebb20f43498695150e28b445f875d16ad22fe3498695145a06cc1b78bd2907b2fc4349864f0c8a17e42f7883d118214240b89265117d23060b1926517e21a4c2fc85ef117f11e4121837f12e122f65fb8b7b0aca)) (q (ReplayFast.packedGroup 6 0x19cc3378911059e250c3dc8351189a10ec6df44c986c21aa48628017040e0c3433e84c9035e45bc048851ba08a2cea264c67d0e8a12d40b8853515e219f436485ed0d2612bc90d850910d605c4205887286c3005c33e8fbe802f019400b836103a638da00bc01700c906464d089c9143a064439b89f8802f0d8400b8ab510ba37721b0c36106aa005c4d043618daa1aa403281d306c2132436a8065156a074c36544c98daa01940e980170992150455a90c70a36370a4d1d15b18fd2176509854b1415024607b809103c2058c0e644c98a82146c26447e59f3211520c8c3751391005e0c887e5061a005c11a81d31a7e430c7ca81b30362081c9268221216a37746c88aed13ad1f9636a87e500ca074c1a8885c8fcb2f0c4d18064802f005c0c8830d0fca08d44dd8a7f06ce150428689ec93771f9411a89bb03221f941868017218e272c4fe838713e527f652489f386ce15044f6d0171bb5272e1a88dc68fcb0c341a8819100ca074c4e58d330daa2a043f247358392024439a49cba3ee268e863830d002e0d444e589a2907b45bc0b4883d039926ee0e9903c833b32fc683819d189d268e80b8dc290e305a47af46f3996631140ce8cfc8c7305cc2964017802e01922d4c9630d5235142b08d42802f074c00b85a910e2124c31c86f3156a375a4b1c6a91a8121c62a381d306a221c455a86ca90e3074c42ec6a906c11bce24986391aa1005e0e9854706a2064418685a90d9649347ca90c315920e1c4f2801714711b2e7c090c70ece1aa46e290731b8516a62a381d306a216a41868e37218e00f22d4c6a906c2431c18685191b850d861868d3286bf10242d4419186c228841b08acd032208d41b086cb0a962b6c1af86f310111b2e0c886cb03220daa365c3510d95139e1ba8fee86c3139c1b047699c3e445a1b0c769032221745068361140d139e3b4887109ce284a438c191046a1da442e81d313461fd23b4c2350ed2153c2a98aba8ed326ec11a4191832208d2291c06716d913262868d42891b0cfc26441918a4628842918191159a2b642a5848d14d63d5c3de8eb90dc21f0c1a881d30ada23143b4896313e51da61a88e8d053e0e82246c52315b22b342a581d3091a150455b46f38f4238aa291c871141621c442e8a13094e2a743b4852313920de438e89a08a4721c4509885d0a4627e488c8f568a4721c450984a70322184429186f313f927a6308852290e3074c1a88d9f0fe906460e9819113d2283c51d8abd06a221c24f4c191141628e455d8d9f06a213223b3c8210ecd276607f89d883230644510819114a606441a881d313d906464f4819093db2b64438c17d10e127a62a989bb83a60d443fa487186de42fa3c0ca9d10e10646509819113ed123624685130f0118e68128a7c8b9f37c42b38d44879738941e587f30b9e18e24d4c1751f5d257e7908edd204523de0bb8a3e90fb14646fa86a91c2520c63548c628d871b0c4dd47f7816641d405a47e5a46a1cd23e0cceb0336069c61047b98fca26a23b0c2a1136d1d4e6268ef11a651cd60e3916f16611b0e0538a608d6b18244dc46a186ee379a33cc6090d2d156e127825313350c7630d817d084a156c18e4191867e0dcc0c8406f82fa01ba12ccd4718b20664686421984b2086229fc64909c101be1b7806e89cf156425387c0863b0cfc35a853f06390d861ac8afa83571d840d54319867e0c6212ac17d0cba0dbc15e8254860b197427386791c9e0af41b7875306090a4e32e86a0846b2504032c06506c21cd41c386c30e8a1ee474682931d7e170411a925913fe418a3dcc05b10622aa2361c06506c21cd41c387f70d86430c02d87b90a822aa23dccac3159e27a45448adf137a298c34686191fbe15cc1258c330f711fde03283610e6a463402d8aa90fee0d84418c54113d22b7c53189bd06ea186439b47f780ca4a2c39acac3148a0d8402d8aa9159e0dbc253817d00de150453146a193da05f472f85d686c30194551836086b7183c1ad436186c22b822ebc69b10063ae40be853b0a72177c31b86a086c3019447b8a450cba2b0c5208acf094e0db43fb406592820194571435b878e19d48b54065962a0d84032836305ce0d6c24bc6d31e9d02ee07080ba86b72c54032836106c648244e382ad141226f41aa8c45014e21f46ce406595862c546cf8361142e26f41ad80650c22125c972901b0a4710ac2914497937a0d6c5678d9f0d62205c780849706ee20c480987f512be04fc0e78383038d019656784a714c62a7421187351eee175c972901b00ca48ca1b0cac315c2367c4de860906c22b3c2538a9d14d92d4e6fb8ce109d637e239bcb9b0e6e3b32551c38715862b8456789bd0cba2a8c4018eb91fbe26c45444a4194822b0c5708a45159e19741a682bd094e1d1456f8fd925452d4659888a6969b1974899902293071a544c14b49a3a62da25a3ccc51a8e065c6864b318d52104a4f5c9eb032e2cc235bcf391a610c761b9831d0d6d155e2ab8a8890db21b468d48678d52215e42b88671872069460d4b459a8e29d426a8cc4866f195c19b4b4384f609f46b940c39cfa030a5a0d2b91489232e4658d92967f19c43564b3b989a32e40ce8d04906f20dc6f3489b913632d2599c63f0ca641240004a01881a4234437470180020ecc38043378c860cda4bbc6551ef20be228dc51b0a32) (ReplayFast.packedGroup 6 0x97c2fe81f10c1a082a0dfc07700fe15040df8735167e126c1dc4135889604d40d78017012202f40d8883d09c627646ee8cbf19be321c6278dd70fd2117c04380e11fb904d600b8091089620f429190c5040e04d44a180f72432051c5594135889602441a28017107a2124965820709c606dc0dc873710d20d941c1894301ee0aac09a866e9093150481a819c907b138c8b784c70a4b05a4142883d1cf606e4337444b8122005c29283451236112c1b587ff0249112e8b78849235204ec25d85410895246e0e3916f1235149604880170a4a2c1c1b283611b8d14964ce89bb235206fc0de80910a4a1d0c49349bb933a06f41a28091002e12ec257854122ce0dac225c4e322a2398c283850900fe054c28e867f10720fa417d83a3189e375c6ed8dd10876112a4cec91b01220d1409d89669237024448d4757997e313c66f8757190d20f6263883c930700d401c8cc8924f249c46745258a4a074c69f496b860235e22bbc96b0aee33da4b5c19b034e30b24b3cd3f1a0e0664627494381220672493c91b0ffe0daa337cdd71bba03b46838cdf124e321a2edc66f036606248ac832f0c96176a337c50700a619ba1b5ca291a7d0d161b58344924f042422f84890dfa1c4405087e91bb645d465f4345868a02446e3491b9e6e34fa462c70b112d22be53a819f19ed225e0fd8a79187606a4655487b895e102420785050c762222438c1a3199521ae0cd8c9e8fcb1f946d9485d814620e2111c221044601f443d48498c82193c3248653095e39323fbcf4b0e16129441c47e59b5a320c6d4845d1a0504ee3fb8541027519be88887e486670ccc337413d827a06840d48c98827b30540cf8c22827704f409d8077254d0f6e1d283f3242a0f6a3f2c5090e6e195c2ff475d88762462199c4af0665173e3ae85cf18611d760cd81a718451d6e1bb83751f3e274a2e7c1a119d9142e257850a84f709dc13d42cfa0ce0b3c2e745cd82d617322bec57d024d1d4e5888af308e9146e2b0851a8bb7141c02985da86630cc444b88b68e6f18ec320850883d321241b981e88e6b0c9c1b2419181ea064209ac44f117a43a48c085431042008c09a88888de7068461c46eb812602bc8b3854109491b2e2b08d2c8b4f28042d3829c8993350c2648d0a832311ac0c846739a1e068462d409181221b4a2bec8570afa15942b08c370352329a2dfc3771e063a3a2bec5a90ace419a1a2c3451dfd049e09389ef0eb513260cc8c5484f709ec63c41279982049c4b142cb859627540cd81a7184d0b2e6298d090332258a0f4c8c515c5049e0d18c5281231b5400b81270cfa44dc186862701224b2434986a90d4a1a8c0f482ff055a2e620f4c127002e1b540f485430cfa0ccc0488b31089e28520f4c0170d2619f40939137095e1b543388a7103d249b4048866f05961aa435281bd10d614240fa8fa70b7e2ddc7d18bcc83d3005c33e8127226e024436a857d0cfa0ccc18686270d261aa435286a309920bfc2bc865303d11326354867d066613222bec6d50ce2005c2578127061a19f489b86930d5219bc33982ca83d307a48fa42cb8a82049c3138091012e2cc20f7c9d100aa2782093c091024e0b2c36a830d0d7215f41c381d303de3e022bec12705961b54048801725921b2c0a386b903a61aa435c830d165e348c855853512d6248c21ac5611a790b2e36a830d024e024400b92c90d5215041658493124d049e36a86a90d4a1a8c21a8127070e1afc00b867d061a1a4c1a88bb305fd049e21a86d50d52005c33e857d0666024436581bb061a0d443a98cb91b8a3214699870b024e259c0e9845f14dd1b2e3a292c90cfa4b0c03d84a5096910d636a86a9002e19f42be83330869132618684c88afb005c257867d0afa19be8b791750a1115f636a86a90ce2005c257830d0cfa1a4c2be83870cde19ce43590e30af208248fa466f8daa1aa421ac017061a024496482ad06a210d22bec6d5061a02442be86a906a23e046de8753072a1ffc6c2457d802e19f439a451b88021baa264c3511a0a32e40cb8d32886b27ac6994333827a04ec81f88ae859f158c2b08d408123005c964867d0d2602449369137036606e40db82cf0daa42d421a91ad0d52150c6ff844f066510d685a84af0ce2142437b90b30e7e21c4354833386c24a6c37942cf802e024493681b3061a06dc0dc867d226e1b5416791ad0d52150c6ff844f0a350b3e186867d0d2612bc33885090dee42cc39f88710d52146a165cff5142d0646204849881230b3c04883870daa064400b81b7259607bc33e85090ca646b435f81b3061a1a4c3548543167603dc3f241ef867e27da0c8c6d5218a005c96480910d7e06dc1c3867d0d2612bc338921b0afa0fa42bd8e5b05961a942a0843503dd024618680170cfa1d1436486d5218a06448d692cb096a06bc04886a90be60ccc59d8361867e26720c8c6d5002e1d1496482cf0cfa1b24309854103210b3e1678387036606dc18686d506c246b4965836506a2150c59d8dc31b8a337465c844f008245521b0c2cf070e06cc0db86d5218a005c186867d0d2612bc338921b0a1215f485983e90af621c4354835116750b3e00b867d0d9217cc18684c906c20b3c0d786a906650b3e00b8745040e431496490b50cfa1b242f68693096a05c437b8f31216614d491e8af110e6486c3ae891b1306))) (q (q (ReplayFast.packedGroup 6 0xdbc48645f785ce446a2fac60b11d10c663de8e87063117b619c900103011796462836a8a6314c4480420b8cba3ac2000c0010415175e0008b388b57000445c40fb800203ea140c0010501167600089ce85ff000417f42dd80020b72147c001051d166e00092d4888f0004223458f80021be22c5c0010b55160e000858e8aff000493b409f8002027a2bdc0011d810f3600083cc812b000404a428380020a0a241c00109050bae00082ea85b3000416c4579800245922a4c0012015147e00091008987000488144558002115225cc0011ce911c600085fc876b000432c439782ea4aba1a7c34d0bad0cce3138b0e8657000434986bd06550be61e2820485c7101483c41f1a2b207c2143c35912b109ae0bb8a24845723dc56c421994a63a84515421184221672059c0b5241a01e405940c3a41a229a059d02d016602d40698025018507d630d891c8347000428f419f882a21ea038c34100e106061b088b28277189410c40c18d1a166a058c15f0769005e54381c8800f19145264001800e148c000400780021bb40298051009e191c32985790af6352c7578b3d1142228c45285b323fe412a000c0170002478c05880170002191c2f685f50caa06047bc800722560bcc199889f055a1b4c49782870d91001e00b819f1ef202c48c781f5000219548de80c10f2a0bcc09d864d1cce08ac02d858312da2c240d380068183005c8e580008163005c000888b135e02c200bc00103460a14060800103460be441185e50c7e1ab417186470bda19542bc857f040e076c3698205055e160c7de904505e6005c13542f98002068c06086a9178a081c82f42e38e66068a132c0810f21068e06081810d52099405181a28303463c0c0426583ea463c8de896d174e2ddc8df918f03ea46f44b69199018107d600086470ca61524858840b23e2143a060c001033e0a14060858a8347463c00088490af20e5a0cfd18f0daa060600088b716f216146028c0917fa158c4b640c1800247740604001830233640004181800215e40c0819f0346130c463884f10d6195426182f910a220f20d1c7330001067e32a85790afe03dc05e90c905ea08248fa873303ea2e9c5e68b89166a2d74132819f1079060600081810d520b8c8c781a285c71aa41928bc48303000432385ed0302463c0d1920b0cd6076a0d1c2e31789060619280b18daa2f12000c1810346000445d84711ef225dc43489771ef215e42bd912b09722ccc8de873723f61ae2000c0010766191c2f685f50ca615ec88680b122162ccc8de8701081a016c5538a570a0a11cc7cb8a9507aa29ba0d1c1810af215fc84881a3231e195417c857b0ffe028c87f8757069e47d447c88fb0b662f021a7c7570bee195419a82411e5e22cc1a740c181821b5445b41a38302028c87f873f11b22f0c0d148d98c8e194c88688f1166646f428288ad80b608d44ba41818af2463c45d818109860e5a41ec579137e15ec46c88e70b66411a0c0d18f1176130c8c781810caa22ec17a883d23ea028c0fa8ba718022f345f98b89166a09942b281a511c9060645d918f098622ec8c785f70caa20f417c80a3115a0cd43ab919518022f345f98565208e0602456c093115922ee5e1918f116e028c79591b2916f2c9c6028bf50aca2de2434d1f504d7465446c8bcd171209ac584482382d203dc81a8541104520f600083b30af220f2261c6550af215fc2618208869f2da48ed834e8e6743141038a368347068c8d942e385c61cca261c86905e90d3e0008b6917962ca45a78b1709860d3a457c1b50bb9001e0008bf3000e2c222c1c70100020ecc2bc8bc90b06299a456d055015d222e120905e8b0700045c18583179908ae5e0822b171921ae132826915ed1cce00083b30af21cca41ecb61203a43b44df43978c9a0e5c463464d800215e441e4397872e213a171c6470ca619342bc863f047a0b8c488484f800215e457e8b83109e2f32434c001076617942bf823d10651e563ca8bbe90a302440ed4849a2fa2e6241ecb6116d22bd44288b768cd719ac36447f78aa6155444547c1898604b23cac15f16cd1d5e5a491d31696067c592474f80da019c24d473780b61e5209bc01d00d204da399cb8b175626fa376c06d1225162e00083b30bea179450c41a396f22cdc0cb81a316be1ffc585421b8b1622b410d467798be35b41338da68333344c6a4819918bd19be211874e8b9f40cc549457792d6337a2a4c4d50a1914fe26e84490a9114960b990cf062513263e09206898f173c3764471a3862bd45b481a9164911be20490d08897074c597436b968e22bc4358caa868b405c4cc42ab899222ec0d3819b185109662bb825884f701fc39942238c7614fa105c2991d26082a09ec13d167506b60d68ab683e322dc0c4802e837f09ec4d14135a2461a12048c30d002f06fc0488017026a116427181f1035e131c0d880bd0ead07c60df8523218a081c048801703e246b496589432432051c6ee80a3197e337c6ed80411bad07c600b81bf01220d142718541206a250c8b78524837f024409a899d037e46a40f8836b0ffe1c2c3fb92ad138e36420f8c3450122005c0de8735112e459c37587371e9d06fe4ce8091002e04d41a2854122ce0dac257869122de45447318111087e141c284807d00d20f843258647037e19dc0e59063032600bc238846f0446) (ReplayFast.packedGroup 6 0x3c4c55281830c3e0af4009825304fd04e665b810700be34c40ad8175143e03b404680dd03aa04e437e87191e26060c0c2816f0e1e1c1486d8b03251d05be07682530c3e05d405b805f027e070c1b681071a62056c01a808d01ba011455282bd1cde091c384827f0027138c22c820f04263b2400983f107a60e8c1f38dac8273017c6988cb702b605d450f87070e22436c9478aa50976144c16684e31b6e0c446c840ed80be03b40ba80b70389046e02f8d310122066c1728da081db017c69884ed1df61c845d780ed1b723644089811b1b6e057c2b1890b0ff2066c6d0411b821e04e408d8d99076903b602f8175143e34c42768cb702b61bf438390db09760d1c6dc80190ac636cc6db8415228d017e6dc876519b600c45d7816f1b6e05c402f8c83009a03c400a81b90cce020c6d98da71b5a10442778da900c61e2c38a87e91b2232dc18090f909aa303c6ba80290972458433f850c80bf03b4681816f1b6e05c43b28cdb0062086c27184ef1b5a014c205866700be220c06c82350a9615443f384d50635086e05b80ed02de36dc10d8227882a104420587e484371d9466d80ed1a0605bc6db81710062086c04186f701b236cc22f84890dfa1c443f487c08437019c86040ed82de36dc0769247196d03b60d88c83043636cc22f80ed02de36dc0b8876519b600c40aa8105113a36b4029840b0cce017c625925f0dfa1c1c388814109c636443ee905509760ba210dc1b31b4e05bc6db81710eca336c01880ff082a0bc41808d7482df1d9466d84eb0806340c0d881b31906089c0b4816f196e1fa4020870f0e2636cc77986ff04361ae4625421b9b4e336c018808701b6497c05c830108b209d46ba851d086e02ac10d8090844f431429184031a061d9466d84eb02b2011c018827d044e078490c9071050a036462584bb1b6600cc28d44038eca336c275826d1b661d9466d810901421c3c38280ff02ea144486282850f2a32dc03090a70e9109b6275856104d9089e6c8827d0a221d943e98d5f045e089c6dd8d7500a20d746d98561046a169c283427d8366369c0d88c830eca336c2758511006232dc08280411b6603fc3c8808305e218b46ba80d304fa217a1ffc2cd0b9d0eee025822500f2020476483f5093636ca0ffcaad1b5100c603e8079010236442e2823d048a35d46af8dbb03c6081c698803107fe100c6d981ff1b5a166421b84531b52291c1d283bb0efe1ddc39887832136428413a84591fc61d7a2cccdb3048a0ffc11e8d5f00f2020403e85c51aea089403c90891a061bd4075803700921b6c77d83bf0df107fe0188079016a364411e8245006236ec0ff8453144d07fe6c8824500620ffc11e8d5f006e01e4040807d0b8a35d402482071a62100c6d980eb044a1664372872903fe0b34048872d0b8715946dc459982ae057c0ad8cdb1b6e494465b44038062020486943ff9b76100c1ff8db3230236a2018cd91040e015c0188db880af312c6988a770d6e069c9168da0806336441038d311896038c11e8d5f006e01e4040807d0b8a35d402482451b7608942cc8db70062100c1ff83f91b6636a43608dac806308946c882451b7601e4040807d0b8a35d4024823d1abe00dc1038d311896038c2cc8db700621ffc1b68ec90dca1c2438d8ef30b86340c0de924719b6015c65b45c39896364404490930076170c65b8107048e3c540c147ff9a621bd60ab815f02b61bd466d40319b4e0dd4018459982be10142b1872c8063369c03c808100fa17146ba80310602336a018c22500f2020403e85c5048a08f46af8d7503c600dc1038d311896369c2cc8c8303761adc018815f02b61bd66db91f1196d00c61128079010201f42e28245047a357c6ba81e3006e081c6988da70b32320c0dd8d031b72038c6dd80310e4a1bd40ea825d0ac6159421b8db7148636ca018c0490e5e1ba48568217080a36b42cb80311b6d16660718d75009236ec043827d244e1bf439782170602165c2cc8cdb006236dc0af89548f8342c465b4795a1a60c6a3c8ccb707e2105420784091b6e36a43a48dad02ba0e9423084e907ae1e14382812b0f821e0616680908ecb1dac641816303b607843b28cb7035e340c6dc80d901ee03fc625831b1b66117c9308ae9091236a421b85430dfa12ec26887071b6e0574845476b82c62ae23b2c00d1a06043c0b190f921de13746db85dd1b5206d46dc83fd1906078414280f71b66312c22f843b0ac202ea3abc9b51e2500660ad819700311cfe08b81af1f611cde3338dac8e67491c6814701913a48fc641843720591be68168c82876f1c84391870d0e0a1fa41db80608ddb177487f8a768dc7055c0ad8cdb0bba32da364d0ff19051ae603f90d288c7118c637468f8ace3762335c5650ac6374a32ccc671876158c63246578c463ab42388ea903d519560be88350f1e18dc7528e6d0bbe17543b24653813e0632232c51f1ced0e6e232839a8b9f173c3f4462d809e35fa2c5c4af0ce2162a25ec3870122194c03241ab8682094c347862d0c6212f40d546538cfa196a1ccc34d0dc50d4e23f927885170d4c334828b0732172c7f8876a891b153c246464d8a9e1e02323c34112bd19164e387b9090226b415089dc8c7f195c26782f4894715c4253868d0672128c48483631f8e23f2251c4a7094504d6331837702690a5e04c82968bfb)) (q (ReplayFast.packedGroup 6 0x21c21b800f1b6e00c46819247196e038c02080050dc60414005800909c6050438986ff1e2611642528494801310540e7852d0c72147422c88cf024a0c9c004400b808a312c043800f1b6e00c46819247196e11fc0718041175a2ea425d84d10016018443a880b1b521c0c30584391df63c4c05c855115061f2202bc38b0285011602080311a0600143858db30b86234a020c0311a06003c6db8005248e29dc3858db91b6600d62b2898a806300d425d8175001e36dc00286e3006236440b9804119b604242868535155a46e427184151b5236b411381411b660e9483b871308b21e1c93540319896003c6db804519b6364402b83f1082a36cc018830a80af003c6db8173084200d2022c035097601060078db702ce00141bf8535082a42ba01ac03501c603740204035801e36dc01a800509aa2aa40e988d0806b05d40078db7000a1b8c0e78cb7143e00d408390db1cf21c0c38487171b720f3c2b28c831b66013407a8415073a11ac6d690d31896022402c8185086e152c1dd88750106059c66d40418d92312a018c225217a3642009d0fd0911003e0e780051b72003c27184eb19b635c465b8013143e29dc0d2814d1b42062c0924013800a36e42b188d2801f36e42b18511000a1b8c4be800f1b5a141c1fb801301620fbc07580e301ba1ea46d98c4b19061e0c8c090771b521164052400f9b72158c00283d111a636e42b1800512fa14443718bad1752004c66d803106fe4bbc26784dd0a1236a433e867f07fa26344c483ef06921eac007810b021a1de41de87e30cbe1bba018c1cf196e287c53b870b008236ca009c1cf000a1bb42ee8c83196e287c53b81a5022e1c2c0ca8da11b660c9c08a8da6800b004c64180311b6606440028db7008a336c6dc84eb00be34c42b180b71896038c6d6850707ee01940584031800a36dc200805f1a62159c05b8c4b01c6011466d8db909d602c402b8d90800b001402f8d31215e004c6418031015100160098c83006200146d980a9802a05cc6c8400580be34c40228cdb02ae004c641803101d6001465b8db91b2205cc05487e90e261c343c4872103aa29dc07787010e6d02a60228cdb000a32dc02f8d3101d636440b98db902ae138c27780651b5a075420583b6800b36e4399816d00be34c40228cdb02ae02a46258005074e138c21d879d1b5102a60228cdb0026320c02f8d31006203bc4778667082236b46d484ef00c643645524045808a32dc8f88045196e004c6418db90376340c02f8d311b6e057c2b180a9015636cc20080b718961adc1d380b1086e10ec2748da91b5a137493a40b780261b22055c0a90026320c6dc805f1a62158c0228cb702c206ec026803101ea020c1f884091b5a13a405891d90d6d02a60098c8300be02a469840458026320c02f8d31008a02a607580e31b6647646254045808a004c64181bb1a06017c698819702b636e40e0803103aa04942b1856502ca36dc00a8db2808b017c6988013190606ec68187230e0a436c02292ef1b6d01160098c830376340c02f8d310e0a436c6dc803102ce00546d9856500b5004e02f8d310026340c05b804519b606f457240459b7202dc02f8d310026340c0549247196e011406e80ab02e623041f8840b062a36b205bc0ed09c6017c0098d030152491c65b8045016e046c66d81cb06060b3439a411b8152004c681805f006206f485e812481db02a40098d0301da256c66d40ed9b7204fc11a80131a0602a402f8d31248e32dc02280b70aca1d0c6d9870b1896002422c84610aa215546d689331f2a261a004d25f0dfa1c1c1b282cd001102ae02f88ce815336e402f8d311b6e057c022856312161c943d680a9080203b2054c05f1a6201146db815f0ac6242c39287ad0e463bcc3908efb0026340c06e8bad175236cc3858c4b010e02ac054879924be182c125861f083e0ff4076c3ef09c608d2022c0131a06017c698804519b606f46d38db901da36dc2b1806509c604546d9870b00ae049208ac56302be117c20083ef0f521eb43df81150abd03b60098d03008a336c6dc81bd1b4e013c04882e700be34c405b91f1196e29dc0d2870b1b4236cc2b2845f00ca13fc27c86050ca20ca4421404581220b9c02f8d310026340c06e80b7175e04fc6c8805701261c2c6d980451b6e491c65b81a51b4236e43a1889d0aca15fc6d684fb00c901160098d0300be34c46c880570e1636cc0ab809105ce00c42b3840100ca138c1f787a90e1a1fa465b8e5d245a1a0482d4013816e017c0ba81c500264794022801300be34c406e84bb1b72043c0b0805f1a62135426e8db71b52053c2b183fd09c6221a022c0130236364200cc2df0769004e0ba805f1a6232dc50f815b020e004c1e78db88027004c66d8cb7020e017c698815b02ea287c06e90db097601142448efb0e4236e40ea80190ac636cc6db8791228d011602f8d31196e056c0ba8a1f21b612ec0098cdb01ba01140ea8db9003211842b18db31b5a36dc204816703f1011665b805f1a62056c0ba8a1f251e02dc022836d0391011602f8175143e023465b81070e421c5c0c2842501da060c12987231de6187c22c8d31175a2ea46dc801908c236cc6d6846f18960974849860b0bc20d0a009ccb7020e017c698815b006a05d450f80ed011a037402280b7027e070c1b681390e421c9c77d870d0e2e) (ReplayFast.packedGroup 6 0x1ae034806700d601b4054884d0c2e00148a740a980ce01b424c80d301522132069c067000a0144026806b0da20acc069800915da218a002c06700a601ac036836d026e05d424c874f085604e424f80ed05620504368800500de3d144e387cb25250506033806b00da126409b813900d2210430b886501da43ac04841399e5a04de291813681a3210400d90e90a82034209bc04d009e04960e2884c80bb22a402e888e8237014c0278d4d19aa354c2208f06822f21043fb810b80ca262a06bc88d19dd034609b8b5081972bfc2b440c99c262bac70440c79c321ac202ec3d51185005680484191d5a08e433f86232556017421f81670106005423a80c7019212fa00ac05d087e059c8048e6b0cfe188c95584191d5a08e40418491002a401c88385ef0cea10c421983b50a3e03bc01782c714e1017680484af1cd612bc25b864120123ab433f86232556032c2398fe500ba17a42e481e50b2a49c2065c64f0c824024756862324e22084215860f08fa11c4146865680df0ab48f5800880bf042c037854100bd01be037810b01960e1c354924c8197042c03786a91e92430c1a2850d055a04cc6db406f80be042c2a0862708561a4c30884710a2a01bc96491c5055a098c0998f990b36022c264901f21923612045c14d11d101be02f810b0a82189c21586930c2211c41a2850d00de1d1433d8389070e0ab41318133075e366c6c6901f061a0b64153858280df042c02f85410a1a0d144cc806f1bea022c0678125153d022e1568d9b2526152c0b6406f80be042c313842b0d26184423885151f32022c22b81250c4e01bc02f810b0c22022c21585150d2611c47cc8457091e46842a0850d068a266415680cb070e456408b82090122211447440cb81ae407c02a892880df18ec17382af012222ca02fc11b01960ab402f806f02721d141c3901f02fe28e4522851901a2363c2928db48273046c065806f02720e1c80f8141029b0eac4844141933626941bd89c08273046c06582ad00be01bc11a814106aa04e44cd89b702c205320a0c14111e605862928980828324c447989410a320dd46d141398236032c156805f00de08d40e983550ece266c1ba8d288237017c889867b02363b5c0a040cb80be042c03780cb055a04e4048823503a60e843b7873902c20d8c6c291c1259905864e889a51736289209cc0cb02721d141c38908827324e4487868d08460582065c36f00de156c91b405f80de189c349926d259219f48e2836d20c2017c2ad80cb246d017e085906124da0db431391c5259201bc34989d1147e26945128a3504961a34211860b0ce2162c25787d900be293a065c3ab0676266c4d989a106f627041738549095e017a037c62701963e543638f4921860e1c0b687b9252608d4253854b08461a3404b8161100a01bc4d240cb853e046c0658542826707bc150888082370e24067891f04ca4ab2065c165021603b431387b9138e4a4c211868d02da3d5c2a5851902361edc75c80cb205a1e943e190690ad615a41e881cf08fe11cc2f485fb086204cc3248139027f23cc15088e8827319c409c4133821619c4313816f02c204cc0488363027d05be33d81ec8267042c076869302c2024443380ef0d7a04ca0b6c76113c904ce8af813302620514862876703c203c44924165821619c407686270d264b248e284af0b161ee4949805f08461a340b28a6502da11f20b2c10b25921ee4949868d08461a4c2c58627238a19c4257805f0cfa0f7c0b2835f117a126c8268161012205bc59886a505fd05be16f86a505fe131a0b2c6930216162c9648627238a19c4257805f24da03b40b281b908f205b614d809102c105961f086930216162c9648627238a19c4257805f0cfa03b404b86a505fe0584048813916620b0c09880cb066505864a588f311d217d4511414d8a3236d46d78d8d238204520a0c0cf07124ab43bd8924827f44dc1c38854827302443138693055e379407782ff0d5218fc267904d21922cc2092c48f08560e2406789e91c6207cc0e481cd040e11ea08dc5190a963d5c3db8eb90f4a1f0c36b9068822f0e1c8ac84df1fad04562b286ca821b14445a6410b82161b54861410b8152042c52889c31e8a0eaa085c0a90216274432e8a331349042e32388f304aa279a077c2e70b1a0ed2076c04d00a62c4475b874e81af293c51c89d11496186410a85191ec503462a58a3e816f183c8d040ab8222166a054c3871361022e40984491535021e04a808a810b3ab4804876d10dd01de150800880c30ab4004405f94e23ab480482c31efd015e067838301ae45640f883e111e901161b18fa48083119427f8fca80631b54762400f846a234a005cf4500130024698800503b5002600580091b6600146dc856506fd002e0078db70062340c9238cb7001236cc0228c4b01c6010400286e3097613446d4843b0b860212004c0311a06003c6db8005001242dc66d4009801e36dc0e78009119e105402080311a06491c65b8173118100260078db70062340c9238cb7082a01044608009008200140188d03119a11340078db7082a011462581cf175e01dc0b98125064e015c6418099073a11b414780d08013003c6db843700122b446414009808a312c0188d03001e36dc002800919b6487408b816721ee36e42718dad08c2497c37e8773014a07fa004c0451896)))) (q (q (q (ReplayFast.packedGroup 6 0x2f3c0448011128200342ee8df908c232240dd90ff04b10046087800d1a8e37e42b1907d1bed00366fc80411be60044006845f115e3222006c0110bba2f3c008800d1a1a043c0208df30026138c0da8c8901c2122437e877321de0e7c8ab84dd1bd20474044cded1b8e0b6c2bc4011802237dc0208df3080237e42b08cc501120234644845f01ce06bc6868a69017610dc81a408d8112331487f808c81cf0224662816303ae03dc046ca69045d0226008801309c637dc0208df3080237e42b08cc50e7e34340838ac7250212ec0448c5908a60232044c0110026138c6fb80411be610046fc8561198a1cfc6868107158e4a0425d80e7011249bc21b808da4ea02346fc80411be637b422d8013002206d40db816508ea379c1b7890081131cfc68680890022004c2718df7008237cc2008df90ac233140838ac7250212ec3788717011a06dc0b281831bce18141b9892a811b08a46e34041802600446fb80ff011a34340a881a5029243bc66280df02ba041c554810302561c1c02087b518b1054614280130976023468680111bee33140cf815d020e053c09589410e0e0542020cdf9036a01020a8c08d1a1a058c6fc8f1121a606d462c8041808232220a7d0d314d1023607f8520802705445958d0d002237dc6fc81b51912457c66280131be603fc06f808d0207028c534408d998a041c6fb815d011a04ac381871704a5037e85392808083023437e871924be15340c240138ac208d2008c1630206010400881491e210046020841508f61cfc686810309fa138c0b18df9029606d40db8c891bce09bc6448ded0026002406f801107f237ec094c16b1b8d004e1208dc68023322400980111b8e091412082371bf606fc0948d7a80831cfc686810309fa37b42718df91be60fd402081b50292322407083bf08ba004c37d8de907463bcc87c90b309a2331462c8861249501065e7804105ce077c6e3410382c6053c7e58b2b1a1a095462c8089021e331453481031bf206d464480db04c509be6fc845908c237846f64263928224c42a8854b0ead095607b816303c1094e0c289410a9624c2117c73f1a1908a682980791cad085e5a291e506d507f606e90ff1911078e2b2870b1be5012603492b4806f078c01b82290092037c11787410dce1cac39781fd0b6a085a117c22f01be09e4154425188161692080d25f1911017602e807f020109360ed84f680bb0f1c3078f510cea454c126841709220172126c3c70c1e0c1c87f8f510202103423a4101878e19d405b402d805a0be201fc40f020200fa125c0eb157d004e2308012848f05fc4c54239895e1424287852707d105fe0bf8a45259226f44e383aa82ff2504048817f05820082113d1911315086e1c388d4842705d4059420f8a9624520b7c82702dd023e047824d1ffd071e368806e8387005489740d5839a071c07880d4818312cc16483b4816707c405980c1038602447eb89512055070e0e18387129d070e06092b11fae23cc18688fd220a23a2060c363012224e44a7838714620d8c04888e911fa198c06085e30c1a47144a384a3126103061b1809111fa19c402f891d084a23a419c89412516252c3a68947127a0d6c2c883b3121e1e342fa8481087902ce0f880c1041e024447488fd06ee4b4c479838314621aa42a08dcf01661fec76886768183083c04892b106ee07c42a086af0182183443c40c191e618742a0868b128223f441d8939121e20fc4a3879f0aea030421185710c06206425584ad03861f5a107c6af0da640aa0f8caa103e20d8c4bc9209041e27841bc89b315521e7c40e86e10e3a24a2107c20f1d721f0c4bc81f106c60b9c5508ab7070e017c5548fd71ce629cc49490850a9a405c720420f92f207c41b18aa1156e0e1c02f8aa91fae26a453941f183e224a2104c4370a8507fe96488d483f30d8c7ae41f1812225e20f6c091127107960f28ac5159d07962a7898a832306444034075a58e137403a41d5846a262a0e5c8ad25de135a026c04d1a7610d469c41c3811e094c1288ffe8383367c56c854b159906960b18f10832b17cc35f8e7283230244367418ba526018200ac3e5002903be32e83ca800b00140774057800a015a0bfc005097905be00281f082d700141ae4165800a0cc20b0c0050b9905360028336828300145014139800a05aa09bc00512f5049600283c0823700142c74117800a09ba08ac0050cb503b6002829a81a7001490c40d1800a190a054c0050c79020e002863480d700142ff4069800a10b2033c005096100be002802e80bb0014041405390b636ba028ccd10fa234d2027c85b1b610136335868f1ba90086349867d0a92151200fc4b70ca5007610390c50b8d006e69781151a5500160268053000a11d400e801b003e008466980671082042c028805d0aa2013a028c05100bb019c4544051809a014c002847500ba224c0268053000a11d4033811700d22104033810b009a014c002847500a101a60338eae80bb232474c88151d3a3f7c45840518a46074c08d404f809a014c0028475111e013c231884d00ce014474a805d1186360418082151bfa0e2443140678a46007400d804d009e019c0c9812480cf019c291804d009e264442640678da60014029801d0036007c02687530b76223a002c06900ce0784035874f000a007400d91e9031a0342036c6d325ad) (ReplayFast.packedGroup 6 0x37e40068ce10072262c2b28d4702e2004c66287030e1a00ec3f44039801a33846fc8011001e37cc0098cc50072351c0b8803f012200ec43a403f82e200346708df90022004c66282cd0b9e00ee27184ef1bda102c29940359bf200440078df3002633140068ce1006a00e46a3817103623224070889d1bda102c01d8091059a1df42e7403b802633140068ce1001e37cc01a80111bf200e46a381b11912038444e8ded081605c44604039820a03ac2b28e790216024427183fe806b37e40078df3007200d46a34039a4ce37e4008800f1be600346708013198a04140aa8c8901c2227422f898b1bda15946a3817115823bbc62c8fc301fa497c12886fd0df613443838ef31bd204b405683fb08760b3486e803a802312ec007800d19c2004c66280110822102c6f6803924fe1fa201ccde91be6003467087130f0e018c6fc40118976169425d80391a1a351c009801103f637e40f1805a8023003c6f98d470022250201ccd47002633140cb800f1be603ac0068ce10a1a138c77a80118aca37e2007c00f0dee351a007c00f1a1a10548698c59007200346708013198a04140aa8011097604ac02c8703086e3bec01f4011882a003c686800d19c2434c62c927f002100e66868013029e3312007c0130072003a01fc415117a124c5688c5908b20402007c00f09c600fc20a853502e6371a01fc013198a003445f8ce0801f004c00780398dee1792007c00f0e1631646fc800d19c2004c662810502aa00fc01c8ded0a96154428684bb02561c0c77d925f191211ac48a4039801a338420a80130072331201fc00d19c210540098cc509de00e643a84bb0c72371a009c003007e000c02080131a1a03640788c89007237dc0068ce1021237e45a9845f249e0282020d1e10005004e0888003002643e46fb8041046a010e2b08df88083000c08890f9001a2d4c001816903b203c4644907109ba37a45468c59001a338408890f91bee056425d80431bf1004e00181db00060104009803920e202f462c84bb001a33846fb81591bd2138c0d88df9191200fc021c0db0ac2117c3ae4041807237dc271800d19c2343408480a10e2a1ec40ac80131bd20ff41f780391bee37e40018561007d00e626a8038807f0a146f94039800605a401c808124ad00e601c80028027000c00984d9082200e60b485348027000c0068ce11bee37e428383a9240a119c6f9826d1a190046552870f1de6082412e40039a8e37e400185650ac637cc2c28df68007000c26a8998800700345a98df719c2351c0ab8047131608d428380031be610242c490d31bd2316401c83fd01c60fbc00887ae800700346708df716a6055c02380eb08020fbc3d487af0e1a028400180119d9208948e78dc6801b0034008810b001a0044007400d801a351c6fc85631bee15946f984150bce00460068d471bf2004c6fb856300b6004c6fb800d1a8e057c2718df90ac6010c6f483fd07de1ebc3c48011007e01046f9403f809600fc6f68409117a113c025cdf9001a351c0098df70ac6057c27180431bd20ff41f787a91df600fc6f6801118b2038c3ae8df3009611ac07a8917173e0962025c0110201010e6fc800d1a8e004c6fb856309c600440218437009611246f9404b82be03ac02d8918808700fc6f683a9080e00346a380131bee057c6fc856309c6048c1e48675009637cc20083ef0f521eb40218725205a00346a3815f1bf2137444b824a809700fc6f6840707520f2409186751ca200346a380131bee057c6fc8563099a32240218721121614fc2f240439bf200346a380131bee158c4c58c8901ba00fc6f6850309c6004477d87bf091202fc2af8d0d04ea1abc0de8161106d00fe0068d47002637dc0af8df90ac6138c00883f707de1ea43c180a51bd2010c6f98449008637cc27180131bee0fdc008800d1a8e057c6fc856307de1ea43c183d7074602946f483dd0f5e00fc87280e301ba31648168c88807f08942db8dc7007e37ec0049099045a35aa021c4e30022004c6fb83f7001a351c0af8df90ac60fbc3d78789008303ac2454013801a351c6fc80131be6159427e80111282091c10b804108ea262c54581bd0d4101060dd85dd21fe225a009c00d1a8e010400980428083010427c84ff001a351c5e7815b1b8e331426d81130769010e0218041097613f46f6804b09f213fc2718011001a2f3c26a84d109a633142f28de913060ed405287850f061c143bc86db025e0b1411281f7059a160484e8d6a8087010427e8ded07e613446f4404182ce00346a38df9133215940908df28027038c0fe8c588023004c00882350022004c0068d471bf215942b18df31bee10540b3852d09760102008c011001a351c6fc898b0aca37cc2f288d4802700346a38df90026010c6fb85631315010e22c8df909fa37b422d84611be629646444013801a351c6fc81470026010c2b285631be604846fb40439332004e25d8013008300446628459001a351c6fc85650ac637cc6fb841521a209bc62c8c8903762cb44428d0c8027138c008800d1a8e37e40208df7008637cc22f8013191206ec1b54043802200342f28940808300446628459001a351c6fc84fd04de37b4644845b037637cc686836b0082010a008c01122dd01065e780e901c603746d08c59191240b47f1844508a20a0a009c0eb080202c2008d15f05ce)) (q (ReplayFast.packedGroup 6 0x1b4c69f4157928224e43e7894e82ab2a44515848d15090546026929a829305a48f2907110e504e635484f10ac2367209ac2ad25360022097d29f142100de6b78d8319263854133803681e71b4c00440a7814e074c4d5408786de0dd44e8408386fa3df470d8e3a80ab15cc30a873c809b04bc026805f059a024448e804d025e00fc02a8387059a024418680f3010e38ac2a887f31d3a020c09782cd03d903ce01f92c901e6153449c40f391e60dd46e64087825e0b3404889308107109471382132299015602a82cd025e02444844055859a04bc0488055128101ce1488add010d015602a804d059a04bc04880731c561fcc13987eb11e60e24186836f25b2443a039c2b9009a0b3409780910cc624c496488f306e212a43f580bf0ea9015e1768a3c809b0b34097809112820524331804d06461fc470f86b311e601cc04189350d9e1f8402b40838292013419187690fe101ce06381031c7501367cf85b1059a04bc04889410292013430a861d0c3623cc04180f303ea015e08b80571d1a24dc19c829f06ee153c03940f3949e40244904083859a04bc04889410292198c0c889310a32452a026c2cd025e02444a08149026a4bbc0268519039603cc49680b302ea15d42a08a5a809b0b340978091029204d497785b1027224240978149026a144434880b303e2062433884af009a05441da82c701050546026812f0166061c0c484e3059a052409a85110cc6192c0a883e1005e097c15b8e8f0b7e205c05f874b1e020b541068d9482a3192c1868507037a06ec3ed832f06ee4b62026c1f1025e02cc0c382cd01220c344a08149126a1ac440b87a11c52144402682cd025e024449a80b3061a377428386a9037a06bc6e28dcd072634f2026c67105f63cd42a091571cc614740264139859a04bc04881490d22402433f89350d62205c3d08e290ade14440a880b303e219c425783b50a0a0f8c09c4151859a04bc0a7c09116390526166812f0122253a0a3c13f1a5d04de28c816c825f2354166830d044e076c1a88f8a82571b4c00640d986ca060400640738f7638ea025c35701b100ce34e869f0c5e18c42e880730641004e1c08091218a081c002812f0026017c369401388ea0f941c08091218a081c002804b07723d24019801300de073440d812a806709d400e91c1085617c42fd8207218a27fc81a8853001237747468e5506d23a4423b8137106238347088c910066339a09bc56116421ecc135412f877200540488ebd08f2184c31386d300260734095d0b50da600240e791c1071a375c6ee913f0ac2071c43b92928027081c0d991c10442004a002c47507c20b9c28081470af2140c0d7800501a603b4095404b825e0ee42158dff08f21b4c2f9800d0bb6012a097c3b9025b151c2a18879095e3eca095c4790be63cca070c16d00110166070805882272cbc9078393072a361200cc2e7003100de13c8036821f151c0468544809f013c69740bd859e20e4155811305961584087407592a205d41c3836d012248241738f4f055a01bc0049293138e1ee42a7866e805b076c048802d205606cc96b402d83b625440ed80910582081c8ac80e703b6024473982c101d63f5c2fd8827017a45640b7812901a20f3410386a500ea0f14419802d0b460072094c4df0a860f0c0244123a5de21c43a3412190ba229a08ec1e708e1046e8c584c50f6d044e2b185670336345a087c2cf0de633d2085c77523150396684916718a502e658c8940806708c401980e505c602e2083ce51040904166c98cff0342311a081c54f14f504062a8820e808f18ac02340fd897602ca07ac3911a8503be0d38d5681d70a1451740e7840a17da071c111019a08f417a40e1968631ec13b8c80805b00b41d840df8bf6098412f813681bb08dc11982f281b709043c940d986d20032063c3770bf9030614388d4817f173c3c088748177174c52a40b181622a142a58a7c816315442a68aba815b3aac02d4087a2ba021a046c939015a02344a740ad815a150436a803100b502b62a0894d01623e7c0588941015a0d2c05d8931094e152c32e9023057a130205dc8d506964b244af88f2815b02c4056894111ba02fc05d88e0817f197407785930b623d447fd40bb91aa4b2432388f2816302b404688db121a24044a0854d0c1219742c98633126207fc47940ad91aa017c58e40a580be2352046c8e9011a18241bb89411272153c4d340a18f3e20643ea878f0f4e1b7c2a784a711fe276c7bb851920d210a421384f3018e15ac1fa8157021203ac0c187190ee61ba41ec85b7042102362a0894c802b0f9400a8506811333a44ad8e1280170ab400540878b5e439c2d6408185020ab2031c03f1315016e156813f001101666be8da504f2322a025c5ed06ad003e320800e808f027c043404386ee0a2a020c54f0ca900fe0bf823480771a5406040398b5220e201ac0690235004e2bb8dce802321fc4c2400f8c9212bc175400d801e37dc008800d008637ca006c011001e37dc0068ce1002633146fc8b530ac6351c07f80df10ea173c16680911cae371a008c00f001a2d4c4a0800f1bee00346708013198a04140088349001e4bbc6fb4011801e37dc0098401080a37cc6fd81290bc9003e0068ce1002633140828155001e37cc0088df9006a343401c898b0aca351c01d812b152e29a201dc00f1be6) (ReplayFast.packedGroup 6 0x435405e406580720b9c00f86d31e9e483412c405b8072007c209823b0f99014601f80510072007c03189990da61504906808b0185014601f801f00a21aa409082890a82030a028c03f00a21dec15686a921621aac41c811908863b5a028c03f0ef60ab400f86910da642c435588391dae028c2218541050602048f281c521c2066201fc03f009b407c00f403f807e007c0268d2719fa074c5a0404d807e1aa4004403f80720b9c00f8691009a43fc80f80a300a2016c03c81d303a226f456788b5007e0194152817d18ea34640068d071002071416b85791a2901e6026801f203e016c02880a301ae4bcc0be9293159e01e400686ab2186007c80f90ff0d22023203cc04d003e014480f80d702fa2b3c94992f300b6028c87f86910d521a9403c808d95b24b84309861b03462a7c0aa4079803e0e24314844b209a025202dc01f0022089c02d4051803e407c52281d300f20044028900e80f301344d282a113a243fc03c808d14a501e600f8a4503a628fc80f854f0fe900fe567898b007e01e2046c3890391013600f8039009a229c12c808b85ca259a026c08d134a013404682a113a21b4c00f808b1661023600f8b31009a1b4c01f808d01164a4a046c771003d022e964838913f501e600f833f02fa014403289c7137a093c5718b13063e0c747438a89103a045c9754051803e074c967404d844e013400f80111119013600f8011183e33bc134801f067e254a01cc01f0122089c0ed8039009a0d841b2808c809b013401c80510da63afc18680a080a3007c04881db044e38da026c2ad0072014400f809103b63b4402686d312cd013600f803900a202440ed8ebf06ca131a01cc01f0122063c03c804d007246341564039809a01e400f809100c6400c0c781db044e022c12d86291fee0e1475d8e8b052a19f433d83390d4e087c867857b013600e2045c151009a1aa403c801f0122018c02881db142246a48a88e630a82208400d404d80f2007c048804d031d01e600f809102b1014604586d3003e025c0488093031a459c045869100c601442eb86bb0d46120a028c01f012e3d2c03c809120aa023c4b881db044e096c0f5832d00a1025e186808b012e1b4a04ac691016a02bc3088094812f025c0478ebf0143007c04881db044e4a7c6924097803e02440ed82270d2217043bd920d1e9a03e448287cd0c22008c217824102960204028408f803e02440ed822706c20d940c7808d802233ba045c08b009a0362045c01f21fe02440ed82270d22355c121808b0c5603ec54f809681170794027404d809a3b1409a40838d2202aa02bc17700ad016e967900e80ab03b41514053894e1464326403d83662c6a00fc8e9003e24a4046803d00a6253a01ec03d12620a9c2c54053811a00f4498894100a60c5c19e81030105014e49c801f01161a4402982a70d5e02844a0854f1c76205c78088190f1e3a948a2801f0c163b642ba8637095612b40ba830911aa02cc4158a4f011e0152029c941003e2a840f8854f1206237c041401f807a24c446a8053009a23f433092ef128224e483086110976007c89f853100be24ac2a7914a803f014c02688fd20c212ec369805f003e14c2029c939061e250200fc67d05ce18443488363058202b40ca83cd00d6471400f404f8da601ba022c2ad01c1006e00d804f0ac6014a01ec0a5008a0db401e80b911aa057c02d82751282377419290c918ce03fc3fe80f11c1e325442c8142817302e4052c94109c61b3c05281008173031c05c9289008902e6354803d008a0db427180b9218e149408940b9809a23f42718941008a00f428c80c71122032c0e781db218a03ac7c8805f0f8e0fb43d080f5072215bc6f58def0b72150405c40f5819643141f68dab1b5e02e47e985410b71032e8c3839501e9031e02280a186da4adc063804d156223f201ec4e3007a17043bd85331cf601141b68941219614643548922807b250427185c10ef6432c299803c811b013447e40459272138c0848045011a1432022c0a10196011402688fd12821464474813f028e0ab209fc0a10196011402688fd128214644748da3027e051e7d48147121104260658109121d051e354833d1bc504264a0854b1eae3ae43e185191f2215a4113805f10b1032e36980a1808a25042a58e00808b01144a085531c7620541398939094e1e3c3d38ea51eae051c05085371fbe10744a084a70aa6016c04585131c923c6c06583d106a62372050c1471272250402285530f1e3a9425385370852109c2ec85d513b6235471d88170f4e1e8c084882f10560282084c175094e250481580b311fa144c295866d0a7a13d408484a105763ffa0a3cec30089022e494808d121d0116022893b11c6056c47982a111aa0e1c1d58906808b2504271854b02ae022c022851911da23cc15082ad02ea00240b08db50a1a12ec059890d04ae1aa46ce404582ae022c0ba804d11fa051c0228750828f0e0c8b9408b828e056c09f808a82b70e2446a41479282152c1c3838503b6089c156814682af129c4a0854b0a721ef4743815702b623b47d6890c82b725042a5869102ca017c1c4813f055a016c35e86bf02b6340430886a305fd05960ed818f044e33d20abc21b094e055a0b0c1db044e34ba0afce011aae0e54004415d8972490c1da415b928202e449c86871239056611381db061a))) (q (q (ReplayFast.packedGroup 6 0x2046a781a718c1005601c800306c6003c00f800904c23aec1568a09000a2094097400f800600e41b186911ce6003c00a81950d4a027a00ac00300720d8c739838721e2002400282c11ca2004c923806301ce099441c40138072000c1b184e505a208f4083400f800600e41b1838721e200242a182c105ce019c0c6832b022203340718106801300e4001836305ce1a443088f4f002606540078009013e39cc35e859c8013003c001803906c6007c0098ebb055a1504002825f04c2137c0048015142204448478825005e017c7718128802b000c12f803906c6150400784df065a004c1738f4b08a601ec3a280b68013003c0ba803905ce000c1b1801300c63aec00486110a8207c40b6811b2525003e004803900060d8c2a080130a1a3aec1568063000a3f5c007838701464a7c00d40138072000c1738363092d003e1568009000600e41b1854103e2001400f84c9055605b428989c6801300e4001861106c615041738f4f05821a444a283cd00d6047c00490f10ca6137c0ca81f8801300e400182c105ce0d8c035811500ea007a002c03900060d8c016801e8007004c0048003001e00140ed91c1006e19f40db803905ce1a4435485412596130c82782f48027000c002800f00121afc01e801f03b6470401b81b3036e431435486a5025a42c409e40098006003c01b90c503b600140db805f0cfa3e5425a92cb0a824b2410391c1002e27fc00486451bad003e002838d0da6007c00181db000a06e401b80172382003c6ee804700262c52007c01f0006076c00280390da606e40d98037002e43141738691216642c458d804700aa3af2002c00f000a00dc00181db00be4b24302804d004e07cc06a400f801e000c10389ff01e5003e0028037002e007c001820713fe076c007805f255a00544e391eb2526153c00c81cd21c6087402c89d10eb6010200cc0030eb600fa007c005006e000c0ed8039001e43fc07881b103c243247988169209e0bd43548018801f00dc00780510c0a011a028c00303b600140e681f30099003e00181db000a07340f9800f009b001401b8003218a1b4c33e8745096a08e4965400f800647046ee4005806e005c0018207218a076c01c869102c606bc3b5800501a60c4c0078605003205242a080471c0207a4707404780ae2c8200cc19d003d003e01b800303b61b4c9648087003e000c0ed80370da63ed42f192c9040e1d14110801d0cfa018c862816301a6005c348876b007200140d789ff05ce011c0a4800f003216ac2a081051c66191426e86731195011e00f820713fe2c8c65a889b00a24a4a01fc01f03b643fc07881b123c22c8a01ec0f7012900de01b8003218a278c10389ff03b600e401e86d3007e013402386290712477c3a280c50c9607840b486a9145d011e00181db046a081c4ff8047027221f40b640478006076c11a8017040e27fc70581371b6100fe00181db016208d201ec0370006076c11a91c10162377201bc01f0006076c11a8017040e27fc86281cf00721a4402f80f30da6070401b80cf0c563af41dc8a9f07d600f42fd8543027604c4054403d9d7a4ab4223803c806f1b4c027818b00a605b200bc003218a076c3b38a5d0dee017c36985411332005c0e083451c25005e01c82e70ece431452e844901fe43242158611040e11ec14286f70d2200548278507016e0bdc234811d0409000e01f805b006e1bac58a803f00b61b4c01b9247003e2c7c001806512e5000e02d86d3003e000c01f8037248e2c7c355818f03e6438c34884bb0a8201dc03780790a9a152c0e98c3b195602ec05f8047019e335c0de801680f3007c361848480ef016c369801f007e00dc9238b1f00cb153c11540378006016c36986ab007e00dc2a09167162a20e40328493245a020c315804f0316153c6ee40658da6007c58f854100720b9c41c865903823cd444a904d1a7e158c438403780b61b4c00f89990a8620e405184490cb200dc58f8123035900de02d86d31332000c01c8839014619642a184490d5600fc87182e70d22044491682ef0106423c0c985950be601f40a985c124e23b8c04c8047015203cc69f8ddd043a158c01b405b800600fc0c7806300be1aa4861805b1072124c2a0807680b7000c01f818f0d52430c7ca86ab00be018c0f990e3248e016c36281bd00ee08e40324077855a07bc03b888080cb02c42928ddc80b700e4325867d0a4a143486790cd05ee134441940518a9a2772001c03f031e0144001806300be019402d82ad0b821dec4978629259214cc01f801f0d4a020c2be405b80ca007c01f818f0006017c031805100b62844352811120fa020c35f801b028a124c2a091e480b7016c2a08003007e063c03c92c9026501e6026801f0006018c286901703a6350a02dc065003e00fc0c7800300be018c0288175009a01e405880810c52016c0c9811110cd0206249801f0c8a4a4c3dc816d01ca258c34380a680f3017c249801f25920b3c3229247024d019600f803f031e000c02f806300a200e41738f4f0926225c923883880b70e2404e4003807e007c02886d3112e0134001405183e600e44e680931e9641340a0403f807e0ab402880650c52016c07c809480b700fc028801f00ca018c02d877b0b8200e41738691216201e42a082eb0c96036c8d180bc80f3014400f803f00b61dec858806500c6) (ReplayFast.packedGroup 6 0x263c28b86010cca3e7434b88031d7214e43ef895702f205ec2ef842704e2121c3cb82bf0db1000e002823500c6005c1c38057001a017c02a929d0032006c005869f10063ae40018175029a0f34006800511fa24c4475891c801700140058ffa803700244944019800a4a741c3805700be00340048091079a006454c8a730cf226ca00cc49d001a00140a681750a723a944068fbb001620a200bc235001a07040028017129e2b34048929d103e004430086651f3a0d3c4018a531d72462c1cb804e802f08d400681c1000a0ddc03a401180122adc535800115cd003e004800f140900360068a3f002e2aec1828004801b22ac00b8abb000a1974006929d00222024401880f1e021e8470f86e100d62b6402b92531309005e4c2801915b20ddc002929d002e002455089b90c12006c00e8a13056a082c56a401d80322b6400b80050cd2010c408829f1d1a2a1200dc9b915b200144cf89e68033005c0048aa1095e19f41e681ec802f28fc16980171006387449c8a3f000a0d341158b0525922612008c00915420014793869b15a6181c008401780122a840028f271c5a2b4c008c00114bd003e4fc80011435002e0008fda801312ec01c4007822e4422001c53b2312109453e40019ea200240078001000e17c42fc8291047e080c14c80110c1e0154014800308aa0244329824c800f001c1488f51047e003c1018025078e19d430780b7053a105c46b40079ea20004004800f0cea2b748738291047e080c0148a2d00220f1c21b84bb000a165c00c855d0082301c7048e0507b6001c2cf83b50006132c04880c9200644ec4364007878e00647a8855d199a0a4411f82990b62002c003822318ce144400181a916990006215800f05223d4411f805d0c460002008c01b1ea20a4411f80170b8e188c215800f0003001400086950d264104008401b8012003c1488f51047e0f1c33a843709762b748738055002e171c2cb80190082382470283db22be106c06440198cf61884005401785223d4411f800f04f5004e94e8004801f018c34a80091ea2183c00785bd0026168c1d685a1079a03442384013801e002414882011ea216c41e3860f000a004c00b802b004604c483292950281005e002860f05220f1c7a885b100120804007801305821a5403480df024a11c419a86210b3e024c0c483cd0092201c26780030c7e05ac42b40138d2a0ce4006801300d2037c23886210c4a01bc0c589490089004e0869064801f0024160829104023d4411f83c70b8e24fc02e8417081a419402480df024a024c19a805500060bbc00e800d10d900261488f51047e0f1c30786750012003c1608201056a01742e3893f1132222420b906501be0494177804901260cd2007c009095e0a447a8823f078e19d400784e122de004c33f85c7081a141a009c3c7095e19d400784e122de1a547a88f6100760ed4285807f058e02dc2d08034801f1a5425782911ea208fc33a893f0cfe3e0c1da4009801206040078011802e04aa007cf51052219d41e38009001e014449f400f895e138400786930cfa0572007c6d3163a053c0c7801100f2346a004c00905223d4411f83c70cea171c44482e105de0084009812a8013002414884af0cfe0b7400980510255002634980410011001601f8031003600f400c80270082123400f800f06ee00141c18e008033011c01e803f0036006400f800f00be4b24017802d06323f32018c01b006200bc2a6803e806300c402580268063017c0074019806e018c007807d004e00f401f805f005e006c7ef80190f7a1b843668031005901f6357800500c6003c1c180370036156435780410a5d01ee7698615102a3e1402d86b480f307944cb4077a53a408a035c6b3253a197489683770d061a1488b879b00d60e6c202823109d603a48bf4071a53a153c02d8071102a3ad203ad29d00b62be2039c7bd101e2c02036c00d1e9101ae94e89f480cf05f44ef80339d0200ca032c3411e4206ac87a87631d4a20b2031c00d001101861a6824880b73a7436e8b0080b3003436340578cfa075402b851900b2011c344867d00b60e1c018800d03162924253854b02ea02246018e0105fa042a02dc0530d3a3dbc88a40598cba011e0068031008d015e33e8031008b0034022405581622b3c2ab8ac2808f011c03040038006043a029c0030181008600180208063000c018405180062aba026c0030b0d012e0018aaa808f000c7a2404180061b4201fc00315c100f6001894c8073000c2a2403780062b2a017c003151d00b600189f0804f000c577401f8006294200dc00315ad006600189c2802f000c1b340158006151a009c00306ad003e0018994801b000c36a400b8cea01ca004c0030095001600186d10015000e01c800306c60b04004800520563f5c19a854301a203f41e686bd1f4900160048543002a003c01c8003003e0d8c03a838f000600e41b1801f002a01d40078013100e003c01c8003003e0d8c0048a09000a1b4c00680ef18cd004e001803906c6007c00a807521e20cb4007800905821a442a4894503f221e400980e70bc6209406d80dd052d0056007803900da000a007c1750072000c00f83630012282400282c105ce150c75d858b055a003c2f586ad00c6005402f8493002e2844923801a802f002424980390006007c1b18a09000a05b494986450a96)) (q (ReplayFast.packedGroup 4 0x4ba40e19108801f00147ce8fcf001d000600080030016004458e40018006002c01080110a52149c58a80192212005c0008014802f00340028085002e0d3400e801f1521006600c8b2080230ad40089109000a1974011800d004e0012010c0050cba000c005800d00420ad48848011004a009e19c8941129e153c03d4025800a008e94e812a80234424002929d058200148118809100620343d08e1f0e3e44b4002865d15c6271402781d30d0645a42d9817503ba0042010c003163a12bc58a800d000a2c841ac8071225e007a00bc005200a005a00fc00d000a1fb4544806714550066002801900c2291200cc00d000a153c769881507323a5c36e8f9d00310076212854d069a05f40198e6c80370034002854f1d421a644018e1f1da64424897891c8033292c0008a24802f003410c80048017002c0018079131601b4586400b800a0034009800b12ca0a4c46a400b80060014006898b0026002c1b68075132e19f403986e1001225e425783cd070a25844ae822709cd002e002800d00b620540398759001225e4257800b12de1fb44cb867d00b21d14314899312ba0854032837512ca3c641e68960801749b488b89968007000c4bf898b11aa0014006854b094e211c425800912f21a240299191103e01cc02d89690e761f140008e410ada) (ReplayFast.packedGroup 2 0x6002c000804d00c50006001800b001a0024002800115522adc2a780130fda016c53988150d663b4c00389e08003000c00580010122253c0488005095e003c03b880910061e8470f8941000a197400687ef0b9638a4288801a801f003450b854f001e200c70f87ef1da6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28945 : (runProg 6 (evenMask 217) (s28945,get4 s28945 0) p28945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h32 h46 h56 h60 h64 h78 h86 h91 h96 h109 h110 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u28 := (R u60 (R u32 (R u27 Z1401 27) 32) 60)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s28945 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z899,Z5373,Z899,Z899⟩,⟨(R u4 Z1836 4),(R Z6702 u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2758 53),(R (R Z7795 u64 64) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4406 u56 56) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1157,Z5724,Z1157,Z1157⟩,⟨Z2032,(R Z6979 u111 111),Z2032,Z2032⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨(R u68 Z379 68),(R Z4815 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u27 Z1358 27),Z6002,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2230,(R Z7340 u111 111),Z2230,Z2230⟩,Z3390⟩,⟨⟨Z619,(R Z5028 u15 15),Z619,Z619⟩,⟨(R u27 Z1571 27),(R Z6358 u28 28),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2560,(R Z7615 u111 111),Z2560,Z2560⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3954,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u91 91),(R (R Z5414 u56 56) u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1877 53),Z6767,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u117 Z2843 117)⟩,⟨⟨Z225,(R Z4596 u112 112),Z225,Z225⟩,⟨(R u32 Z1184 32),(R (R (R Z5764 u56 56) u109 109) u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u57 Z2089 57),Z7070,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3183 u46 46)⟩,⟨⟨Z436,(R Z4858 u78 78),Z436,Z436⟩,⟨Z1472,Z6094,Z1472,Z1472⟩,⟨(R u60 Z2259 60),(R Z7412 u28 28),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3469⟩,⟨⟨Z660,(R (R (R Z5084 u56 56) u86 86) u120 120),Z660,Z660⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z6462,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨Z2645,(R Z7651 u64 64),Z2645,Z2645⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4036 u56 56) u78 78) u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5564 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1949 u46 46),Z6809,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z307 u15 15),(R (R Z4694 u56 56) u120 120),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u121 Z1268 121),(R Z5797 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2145,Z7131,Z2145,Z2145⟩,(R Z3258 u111 111)⟩,⟨⟨(R Z515 u15 15),(R (R (R (R Z4885 u56 56) u78 78) u112 112) u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1504 32),Z6210,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u110 Z2391 110),Z7447,(R u110 Z2391 110),(R u110 Z2391 110)⟩,Z3547⟩,⟨⟨Z748,(R (R (R Z5183 u56 56) u86 86) u120 120),Z748,Z748⟩,⟨Z1743,(R Z6526 u28 28),Z1743,Z1743⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7691 u28 28),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4238 u56 56) u120 120),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R Z5686 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,(R Z6871 u111 111),Z1995,Z1995⟩,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R u4 Z341 4),(R (R Z4759 u78 78) u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1322,(R (R (R Z5848 u56 56) u112 112) u120 120),Z1322,Z1322⟩,⟨Z2186,(R Z7256 u64 64),Z2186,Z2186⟩,Z3339⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4948 u15 15) u56 56) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1520,Z6294,Z1520,Z1520⟩,⟨Z2459,(R Z7512 u28 28),Z2459,Z2459⟩,Z3594⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z5273 u56 56) u120 120),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1802,(R Z6628 u64 64),Z1802,Z1802⟩,⟨(R u53 Z2736 53),Z7733,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z915 u86 86),(R Z5383 u112 112),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1851 68),(R Z6710 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2762 53),(R (R Z7831 u64 64) u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4518,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1164,(R (R (R Z5734 u56 56) u112 112) u120 120),Z1164,Z1164⟩,⟨(R Z2054 u56 56),(R Z7000 u64 64),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4822 u56 56) u78 78) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u27 Z1367 27) u59 59),Z6022,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨(R Z2238 u111 111),Z7356,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3417⟩,⟨⟨Z639,(R (R Z5037 u15 15) u112 112),Z639,Z639⟩,⟨Z1599,Z6394,Z1599,Z1599⟩,⟨Z2600,(R Z7635 u28 28),Z2600,Z2600⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3988 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R Z5535 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1891 53),Z6774,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 Z2847 117)⟩,⟨⟨Z249,(R (R Z4608 u56 56) u120 120),Z249,Z249⟩,⟨(R Z1205 u56 56),(R (R (R Z5770 u56 56) u112 112) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2097 57),(R Z7079 u111 111),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u110 Z3200 110)⟩,⟨⟨Z461,(R (R (R Z4864 u56 56) u78 78) u120 120),Z461,Z461⟩,⟨Z1479,Z6130,Z1479,Z1479⟩,⟨Z2272,Z7425,Z2272,Z2272⟩,Z3489⟩,⟨⟨Z669,(R (R (R Z5134 u56 56) u86 86) u120 120),Z669,Z669⟩,⟨(R u65 Z1689 65),(R Z6489 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,(R Z7666 u64 64),Z2659,Z2659⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4106 u15 15) u56 56) u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,(R Z5571 u112 112),Z1023,Z1023⟩,⟨(R u110 Z1961 110),Z6824,(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u121 Z2937 121)⟩,⟨⟨Z317,(R (R Z4720 u56 56) u120 120),Z317,Z317⟩,⟨(R u121 Z1280 121),(R (R Z5807 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2161 u46 46),(R Z7151 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R Z3263 u111 111)⟩,⟨⟨Z532,(R Z4893 u78 78),Z532,Z532⟩,⟨Z1508,Z6226,Z1508,Z1508⟩,⟨(R (R u110 (R Z2400 u78 78) 110) u112 112),(R Z7460 u64 64),(R (R u110 (R Z2400 u78 78) 110) u112 112),(R (R u110 (R Z2400 u78 78) 110) u112 112)⟩,Z3564⟩,⟨⟨(R Z755 u111 111),(R (R Z5204 u56 56) u120 120),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1760,Z6546,Z1760,Z1760⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7699 u28 28),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4274,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1090,(R (R Z5698 u56 56) u120 120),Z1090,Z1090⟩,⟨Z2009,(R Z6883 u64 64),Z2009,Z2009⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z351 4),(R (R (R (R Z4764 u56 56) u78 78) u86 86) u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1328,Z5862,Z1328,Z1328⟩,⟨Z2194,(R (R Z7291 u64 64) u111 111),Z2194,Z2194⟩,Z3353⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4998 u15 15) u56 56) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z6310,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7526,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3614⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5294 u56 56) u112 112) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,Z6646,Z1814,Z1814⟩,⟨(R u117 Z2740 117),(R Z7747 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z926 27),(R (R Z5390 u109 109) u112 112),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u68 Z1859 68),Z6733,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2787 117),(R Z7842 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4546,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1175,(R (R Z5749 u56 56) u120 120),Z1175,Z1175⟩,⟨Z2060,(R Z7026 u64 64),Z2060,Z2060⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z418 65),(R Z4849 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6042,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2242,(R Z7367 u111 111),Z2242,Z2242⟩,Z3425⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z5045 u15 15),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1608 32),Z6422,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2608,(R (R Z7642 u28 28) u64 64),Z2608,Z2608⟩,Z3677⟩⟩,⟨⟨⟨Z35,(R Z4008 u78 78),Z35,Z35⟩,⟨(R u4 Z989 4),(R Z5544 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),(R Z6782 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2918 57)⟩,⟨⟨(R Z277 u86 86),(R (R (R Z4636 u56 56) u109 109) u120 120),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5778,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 Z2117 121),(R Z7107 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z476,(R (R (R Z4872 u56 56) u78 78) u120 120),Z476,Z476⟩,⟨Z1496,Z6150,Z1496,Z1496⟩,⟨(R Z2292 u124 124),(R Z7433 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3505⟩,⟨⟨Z733,(R Z5151 u86 86),Z733,Z733⟩,⟨Z1706,(R Z6493 u28 28),Z1706,Z1706⟩,⟨Z2666,(R Z7675 u111 111),Z2666,Z2666⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4166 u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1036 53),(R (R Z5582 u56 56) u120 120),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1966,Z6839,Z1966,Z1966⟩,(R u121 Z2941 121)⟩,⟨⟨Z328,(R (R Z4741 u15 15) u78 78),Z328,Z328⟩,⟨(R Z1310 u28 28),(R (R Z5822 u109 109) u112 112),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u110 Z2173 110),(R Z7191 u28 28),(R u110 Z2173 110),(R u110 Z2173 110)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R Z544 u91 91),(R Z4903 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1512 32),Z6262,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2406,(R Z7478 u64 64),Z2406,Z2406⟩,Z3572⟩,⟨⟨(R u32 Z770 32),(R (R Z5231 u56 56) u120 120),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1765,Z6570,Z1765,Z1765⟩,⟨(R u53 Z2725 53),(R (R Z7711 u28 28) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4294,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1100,Z5711,Z1100,Z1100⟩,⟨Z2022,Z6919,Z2022,Z2022⟩,(R u121 Z2978 121)⟩,⟨⟨(R u68 Z365 68),(R Z4774 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1335,Z5954,Z1335,Z1335⟩,⟨(R Z2210 u59 59),Z7301,(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3372⟩,⟨⟨(R u68 Z590 68),(R Z5011 u15 15),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1555 32),Z6326,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7568,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3619⟩,⟨⟨Z859,(R (R Z5308 u56 56) u120 120),Z859,Z859⟩,⟨Z1818,(R Z6664 u111 111),Z1818,Z1818⟩,⟨(R u117 Z2744 117),(R Z7756 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z956,(R Z5402 u112 112),Z956,Z956⟩,⟨(R u68 Z1864 68),Z6742,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z212 65),Z4582,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1179,(R (R Z5757 u56 56) u120 120),Z1179,Z1179⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7057 u28 28),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z4853 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1464,Z6070,Z1464,Z1464⟩,⟨(R u60 Z2248 60),(R Z7387 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3445⟩,⟨⟨Z654,(R (R Z5065 u86 86) u109 109),Z654,Z654⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z6450 u28 28),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨Z2623,Z7646,Z2623,Z2623⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4026 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5555 u56 56) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1931,(R Z6790 u111 111),Z1931,Z1931⟩,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R Z302 u15 15),(R Z4670 u112 112),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1242 57),(R (R Z5789 u109 109) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2131 u109 109),(R Z7118 u28 28),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R Z3237 u59 59)⟩,⟨⟨Z490,(R (R (R (R Z4879 u56 56) u78 78) u109 109) u120 120),Z490,Z490⟩,⟨Z1500,Z6174,Z1500,Z1500⟩,⟨(R Z2318 u46 46),(R Z7438 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3531⟩,⟨⟨Z739,(R (R (R (R Z5168 u56 56) u86 86) u109 109) u120 120),Z739,Z739⟩,⟨Z1734,(R Z6506 u28 28),Z1734,Z1734⟩,⟨(R u60 Z2681 60),(R (R Z7686 u64 64) u111 111),(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4186 u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),(R Z5673 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,(R Z6847 u64 64),Z1977,Z1977⟩,(R u121 Z2945 121)⟩,⟨⟨Z334,(R (R Z4752 u78 78) u86 86),Z334,Z334⟩,⟨Z1316,(R (R (R Z5834 u56 56) u109 109) u120 120),Z1316,Z1316⟩,⟨Z2177,Z7228,Z2177,Z2177⟩,Z3321⟩,⟨⟨(R u4 Z555 4),(R (R Z4919 u15 15) u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1516 32),Z6274,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2413,(R Z7501 u28 28),Z2413,Z2413⟩,Z3579⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z5260 u109 109),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1788,Z6610,Z1788,Z1788⟩,⟨(R u53 Z2731 53),(R (R Z7724 u28 28) u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4311,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1135,Z5719,Z1135,Z1135⟩,⟨(R Z2027 u111 111),Z6961,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u68 Z372 68),(R Z4793 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1339,Z5982,Z1339,Z1339⟩,⟨Z2219,Z7323,Z2219,Z2219⟩,Z3382⟩,⟨⟨Z606,(R (R (R Z5017 u15 15) u56 56) u120 120),Z606,Z606⟩,⟨(R u32 Z1562 32),(R Z6346 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7587 u28 28) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3633⟩,⟨⟨Z882,(R (R Z5359 u56 56) u120 120),Z882,Z882⟩,⟨(R u4 Z1828 4),(R Z6678 u111 111),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),(R (R Z7767 u64 64) u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z911 u86 86),(R Z5375 u112 112),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1837 4),(R (R Z6705 u64 64) u111 111),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2759 53),(R Z7811 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z174 68),Z4414,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1158,(R (R Z5725 u109 109) u112 112),Z1158,Z1158⟩,⟨(R Z2051 u56 56),(R Z6981 u64 64),(R Z2051 u56 56),(R Z2051 u56 56)⟩,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z387,(R Z4816 u78 78),Z387,Z387⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z6006,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z2235,(R Z7342 u64 64),Z2235,Z2235⟩,Z3412⟩,⟨⟨(R Z620 u15 15),(R (R (R Z5029 u15 15) u109 109) u112 112),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1593,Z6362,Z1593,Z1593⟩,⟨Z2576,(R Z7626 u64 64),Z2576,Z2576⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3977 u78 78) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u91 91),Z5417,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1879 53),(R Z6768 u28 28),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2844 117)⟩,⟨⟨Z228,Z4600,Z228,Z228⟩,⟨(R u32 Z1190 32),(R Z5766 u109 109),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u57 Z2091 57),Z7072,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u110 Z3196 110)⟩,⟨⟨Z440,(R Z4859 u78 78),Z440,Z440⟩,⟨Z1473,Z6106,Z1473,Z1473⟩,⟨(R u60 Z2261 60),Z7418,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3470⟩,⟨⟨Z663,(R Z5086 u86 86),Z663,Z663⟩,⟨Z1659,Z6466,Z1659,Z1659⟩,⟨Z2647,Z7655,Z2647,Z2647⟩,Z3713⟩⟩,⟨⟨⟨Z88,(R Z4046 u78 78),Z88,Z88⟩,⟨(R u68 Z1015 68),(R Z5565 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u110 Z1952 110),(R Z6818 u28 28),(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R u121 Z2934 121)⟩,⟨⟨Z310,(R (R Z4696 u56 56) u120 120),Z310,Z310⟩,⟨(R u121 Z1270 121),(R (R (R Z5798 u56 56) u112 112) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,(R Z7134 u111 111),Z2151,Z2151⟩,Z3259⟩,⟨⟨Z520,(R (R Z4887 u78 78) u112 112),Z520,Z520⟩,⟨Z1505,Z6212,Z1505,Z1505⟩,⟨(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112),Z7448,(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112)⟩,Z3548⟩,⟨⟨Z752,(R (R (R Z5188 u56 56) u86 86) u120 120),Z752,Z752⟩,⟨Z1744,(R (R Z6529 u28 28) u64 64),Z1744,Z1744⟩,⟨(R Z2715 u120 120),(R Z7692 u28 28),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4240 u56 56) u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1070 u86 86),(R (R (R Z5689 u56 56) u112 112) u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1998,(R Z6873 u64 64),Z1998,Z1998⟩,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4760 u78 78) u86 86) u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1325,(R (R (R Z5849 u56 56) u112 112) u120 120),Z1325,Z1325⟩,⟨Z2189,(R Z7275 u111 111),Z2189,Z2189⟩,Z3341⟩,⟨⟨(R u68 Z577 68),(R Z4951 u15 15),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1533,Z6298,Z1533,Z1533⟩,⟨Z2461,(R Z7516 u28 28),Z2461,Z2461⟩,Z3595⟩,⟨⟨(R u1 Z814 1),(R Z5277 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,Z6630,Z1805,Z1805⟩,⟨(R u117 Z2737 117),Z7736,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z916 u86 86),(R (R Z5386 u56 56) u120 120),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1853 68),Z6718,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2763 53),(R Z7834 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z181 1),Z4520,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1165,(R Z5737 u112 112),Z1165,Z1165⟩,⟨(R Z2055 u56 56),(R Z7006 u111 111),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u1 Z401 1),(R Z4824 u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6026 u64 64),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2239,Z7357,Z2239,Z2239⟩,Z3420⟩,⟨⟨(R Z646 u78 78),(R (R (R (R Z5038 u15 15) u56 56) u112 112) u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6398 u64 64),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2601,(R Z7637 u28 28),Z2601,Z2601⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3993 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),(R (R Z5538 u56 56) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1900 117),(R Z6776 u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2848 117)⟩,⟨⟨Z250,(R (R (R Z4633 u56 56) u109 109) u120 120),Z250,Z250⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5772 u112 112),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u57 Z2100 57),(R Z7081 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u110 Z3204 110)⟩,⟨⟨Z462,(R Z4867 u78 78),Z462,Z462⟩,⟨Z1485,Z6138,Z1485,Z1485⟩,⟨(R (R Z2289 u112 112) u124 124),Z7428,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3491⟩,⟨⟨(R Z675 u46 46),(R (R Z5141 u86 86) u112 112),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1692 65),(R Z6490 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2660,Z7668,Z2660,Z2660⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4107 u15 15) u56 56) u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5573 u56 56) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1963,(R Z6828 u64 64),Z1963,Z1963⟩,(R u121 Z2938 121)⟩,⟨⟨Z322,(R (R Z4737 u15 15) u78 78),Z322,Z322⟩,⟨(R Z1282 u91 91),(R (R Z5812 u56 56) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u110 Z2163 110),(R Z7166 u64 64),(R u110 Z2163 110),(R u110 Z2163 110)⟩,(R (R (R Z3311 u112 112) u120 120) u124 124)⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4894 u56 56) u78 78) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1509,Z6234,Z1509,Z1509⟩,⟨Z2402,(R Z7467 u64 64),Z2402,Z2402⟩,Z3566⟩,⟨⟨(R Z756 u111 111),Z5207,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1761,Z6550,Z1761,Z1761⟩,⟨(R u53 Z2721 53),(R Z7700 u28 28),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4278,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1093,(R (R Z5704 u56 56) u120 120),Z1093,Z1093⟩,⟨Z2010,Z6888,Z2010,Z2010⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z352 4),(R (R Z4766 u78 78) u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1329,(R (R Z5864 u56 56) u120 120),Z1329,Z1329⟩,⟨Z2196,Z7295,Z2196,Z2196⟩,Z3355⟩,⟨⟨(R u68 Z586 68),(R (R Z5004 u15 15) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z6314,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7530 u64 64),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3615⟩,⟨⟨(R u65 Z849 65),(R Z5297 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,(R Z6652 u64 64),Z1815,Z1815⟩,⟨(R u117 Z2741 117),Z7749,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z928 27),(R (R (R Z5393 u56 56) u109 109) u120 120),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R u68 Z1860 68),Z6736,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2806,(R (R Z7847 u64 64) u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z206 65),Z4552,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1176,(R Z5753 u109 109),Z1176,Z1176⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z7030 u64 64),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z421 65),(R Z4850 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z6050,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2243,(R Z7369 u64 64),Z2243,Z2243⟩,Z3427⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z5047 u15 15) u56 56) u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1609 32),Z6426,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2610,Z7643,Z2610,Z2610⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4011 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),Z5545,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1913 117),Z6783,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2926 57)⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4649 u112 112),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5779 u56 56) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2119 121),Z7108,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z482,(R Z4875 u78 78),Z482,Z482⟩,⟨Z1497,(R Z6158 u111 111),Z1497,Z1497⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7434 u28 28),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3506⟩,⟨⟨Z734,(R (R (R Z5153 u56 56) u86 86) u120 120),Z734,Z734⟩,⟨Z1712,(R Z6494 u28 28),Z1712,Z1712⟩,⟨(R u60 Z2668 60),(R Z7677 u64 64),(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4173 u56 56) u86 86) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5583 u56 56) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u110 Z1968 110),Z6842,(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u121 Z2942 121)⟩,⟨⟨Z329,(R (R (R Z4744 u15 15) u78 78) u112 112),Z329,Z329⟩,⟨(R Z1311 u28 28),(R (R (R Z5824 u56 56) u109 109) u120 120),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u110 Z2174 110),Z7197,(R u110 Z2174 110),(R u110 Z2174 110)⟩,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩,⟨⟨Z546,(R (R Z4907 u15 15) u86 86),Z546,Z546⟩,⟨(R u32 Z1513 32),Z6266,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2407,(R Z7480 u111 111),Z2407,Z2407⟩,Z3574⟩,⟨⟨(R u32 Z774 32),Z5234,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1770,Z6580,Z1770,Z1770⟩,⟨(R u53 Z2726 53),(R Z7718 u28 28),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4298 u56 56) u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1101,(R (R Z5713 u56 56) u120 120),Z1101,Z1101⟩,⟨(R Z2024 u111 111),Z6923,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4780 u56 56) u78 78) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1336,Z5958,Z1336,Z1336⟩,⟨(R Z2212 u59 59),Z7302,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3373⟩,⟨⟨(R u68 Z592 68),(R (R Z5013 u15 15) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1557 32),Z6330,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7575 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3620⟩,⟨⟨Z864,(R (R Z5309 u56 56) u120 120),Z864,Z864⟩,⟨(R u4 Z1822 4),Z6666,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),(R Z7758 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z964 u91 91),(R (R Z5404 u56 56) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1865,(R Z6745 u111 111),Z1865,Z1865⟩,(R u53 Z2820 53)⟩,⟨⟨(R u65 Z214 65),Z4586,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1180,(R (R Z5761 u109 109) u112 112),Z1180,Z1180⟩,⟨(R (R Z2082 u112 112) u120 120),Z7058,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4854 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1469,Z6074,Z1469,Z1469⟩,⟨(R u60 Z2254 60),(R (R Z7396 u64 64) u111 111),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3446⟩,⟨⟨Z655,(R (R (R Z5069 u56 56) u86 86) u120 120),Z655,Z655⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z6453,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨(R Z2634 u59 59),Z7647,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4033 u56 56) u78 78) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),Z5558,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,(R Z6792 u64 64),Z1937,Z1937⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z303 u15 15),Z4676,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1244 57),(R (R (R Z5792 u56 56) u109 109) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2136,(R Z7120 u28 28),Z2136,Z2136⟩,Z3242⟩,⟨⟨(R Z491 u78 78),(R (R Z4882 u78 78) u109 109),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u32 Z1501 32),(R Z6190 u28 28),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2319 u46 46),(R Z7439 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3534⟩,⟨⟨Z742,(R (R Z5171 u86 86) u109 109),Z742,Z742⟩,⟨Z1735,(R Z6510 u28 28),Z1735,Z1735⟩,⟨(R Z2689 u56 56),(R Z7687 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4190,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),(R (R Z5676 u56 56) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1982,Z6850,Z1982,Z1982⟩,Z2946⟩,⟨⟨(R u4 Z335 4),(R (R Z4754 u78 78) u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1317,(R Z5837 u109 109),Z1317,Z1317⟩,⟨Z2178,(R Z7237 u64 64),Z2178,Z2178⟩,Z3323⟩,⟨⟨(R u4 Z557 4),(R Z4926 u15 15),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1517,(R Z6282 u111 111),Z1517,Z1517⟩,⟨Z2415,Z7502,Z2415,Z2415⟩,Z3589⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z5261 u112 112),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1789,(R Z6618 u111 111),Z1789,Z1789⟩,⟨(R u53 Z2732 53),(R (R Z7726 u28 28) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4382,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1137,Z5720,Z1137,Z1137⟩,⟨(R Z2028 u111 111),(R Z6968 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z373 68),(R Z4794 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1340,(R Z5986 u28 28),Z1340,Z1340⟩,⟨Z2223,(R Z7332 u28 28),Z2223,Z2223⟩,Z3384⟩,⟨⟨Z608,(R (R Z5021 u15 15) u109 109),Z608,Z608⟩,⟨(R u27 Z1564 27),(R Z6348 u64 64),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7596 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3635⟩,⟨⟨Z885,Z5362,Z885,Z885⟩,⟨(R u4 Z1831 4),Z6682,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2751 117),(R Z7768 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3874,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z913 u86 86),(R (R Z5378 u56 56) u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1838 4),(R (R Z6706 u64 64) u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2760 53),(R (R Z7816 u64 64) u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z175,Z4418,Z175,Z175⟩,⟨Z1161,(R (R (R Z5728 u56 56) u109 109) u120 120),Z1161,Z1161⟩,⟨Z2052,(R Z6982 u28 28),Z2052,Z2052⟩,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4817 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z6010,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨(R Z2236 u111 111),(R Z7343 u28 28),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3413⟩,⟨⟨(R Z621 u15 15),(R (R (R (R Z5032 u15 15) u56 56) u109 109) u120 120),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1594,Z6370,Z1594,Z1594⟩,⟨Z2581,(R Z7633 u28 28),Z2581,Z2581⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3978 u78 78) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R (R Z5528 u56 56) u120 120),Z970,Z970⟩,⟨(R u53 Z1885 53),Z6769,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2845 117)⟩,⟨⟨Z242,Z4604,Z242,Z242⟩,⟨(R u32 Z1193 32),(R Z5768 u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2093 57),Z7076,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u110 Z3198 110)⟩,⟨⟨Z453,(R (R Z4861 u78 78) u112 112),Z453,Z453⟩,⟨Z1475,Z6110,Z1475,Z1475⟩,⟨Z2264,(R Z7423 u28 28),Z2264,Z2264⟩,Z3471⟩,⟨⟨Z664,(R (R (R Z5111 u56 56) u86 86) u120 120),Z664,Z664⟩,⟨(R u1 Z1663 1),Z6470,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2648,(R Z7657 u111 111),Z2648,Z2648⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4102 u15 15),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z5568 u56 56) u112 112) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1954,Z6819,Z1954,Z1954⟩,(R u121 Z2935 121)⟩,⟨⟨Z315,(R (R Z4714 u56 56) u120 120),Z315,Z315⟩,⟨(R u121 Z1271 121),(R Z5800 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2157 u46 46),(R Z7136 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R Z3260 u111 111)⟩,⟨⟨Z523,(R (R Z4888 u78 78) u112 112),Z523,Z523⟩,⟨Z1506,Z6214,Z1506,Z1506⟩,⟨(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112),(R Z7450 u111 111),(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112)⟩,Z3550⟩,⟨⟨(R Z753 u111 111),(R (R (R Z5189 u56 56) u86 86) u120 120),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1746,(R (R Z6530 u28 28) u64 64),Z1746,Z1746⟩,⟨(R Z2716 u124 124),(R (R Z7694 u28 28) u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4250,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1087,(R Z5692 u112 112),Z1087,Z1087⟩,⟨Z2001,(R Z6877 u64 64),Z2001,Z2001⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4761 u78 78) u86 86) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1326,(R (R Z5858 u56 56) u120 120),Z1326,Z1326⟩,⟨Z2190,(R Z7280 u111 111),Z2190,Z2190⟩,Z3351⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4975 u15 15) u56 56) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z6302,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2463,(R (R Z7521 u28 28) u64 64),Z2463,Z2463⟩,Z3596⟩,⟨⟨(R u65 Z840 65),(R (R Z5281 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1808,Z6634,Z1808,Z1808⟩,⟨(R u117 Z2738 117),Z7739,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,Z5388,Z917,Z917⟩,⟨(R u68 Z1854 68),Z6722,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2784 117),(R Z7836 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4538 u56 56) u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1167,(R (R Z5743 u56 56) u120 120),Z1167,Z1167⟩,⟨(R Z2056 u56 56),(R Z7008 u64 64),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u1 Z402 1),(R Z4825 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z6030,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R Z2240 u111 111),(R Z7361 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3422⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5041 u15 15) u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6406 u28 28),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2602,(R Z7638 u28 28),Z2602,Z2602⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3994 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z5541,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),(R Z6778 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2916 57)⟩,⟨⟨Z251,(R (R (R Z4634 u56 56) u109 109) u120 120),Z251,Z251⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5773 u112 112),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u57 Z2102 57),(R Z7084 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3206⟩,⟨⟨Z464,(R (R Z4868 u78 78) u109 109),Z464,Z464⟩,⟨Z1487,Z6142,Z1487,Z1487⟩,⟨(R Z2290 u112 112),Z7429,(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3498⟩,⟨⟨(R Z676 u46 46),(R (R (R Z5144 u56 56) u86 86) u120 120),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1698 65),(R Z6491 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,(R Z7672 u64 64),Z2661,Z2661⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4108 u15 15) u56 56) u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1030 53),Z5575,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u110 Z1964 110),(R Z6829 u28 28),(R u110 Z1964 110),(R u110 Z1964 110)⟩,(R u121 Z2939 121)⟩,⟨⟨Z323,(R (R Z4739 u15 15) u78 78),Z323,Z323⟩,⟨Z1288,(R (R Z5813 u56 56) u120 120),Z1288,Z1288⟩,⟨Z2164,(R (R Z7171 u64 64) u111 111),Z2164,Z2164⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨Z541,(R (R (R Z4899 u56 56) u78 78) u120 120),Z541,Z541⟩,⟨Z1510,(R Z6250 u28 28),Z1510,Z1510⟩,⟨Z2403,(R Z7471 u111 111),Z2403,Z2403⟩,Z3568⟩,⟨⟨(R Z757 u111 111),(R Z5227 u109 109),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1762,Z6562,Z1762,Z1762⟩,⟨(R u53 Z2722 53),(R (R Z7702 u28 28) u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4282 u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1095,(R Z5709 u109 109),Z1095,Z1095⟩,⟨Z2013,Z6892,Z2013,Z2013⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z353 4),(R (R Z4767 u78 78) u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1330,(R (R Z5865 u56 56) u120 120),Z1330,Z1330⟩,⟨Z2198,(R Z7296 u28 28),Z2198,Z2198⟩,Z3357⟩,⟨⟨(R u68 Z587 68),(R (R Z5005 u15 15) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1553,Z6318,Z1553,Z1553⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7538 u64 64),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3616⟩,⟨⟨(R u65 Z851 65),Z5301,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1816,Z6654,Z1816,Z1816⟩,⟨(R u117 Z2742 117),(R Z7753 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z935 27),(R Z5396 u109 109),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u68 Z1862 68),(R Z6737 u28 28),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2817 53),(R Z7848 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4566,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1177,(R Z5754 u112 112),Z1177,Z1177⟩,⟨(R Z2078 u112 112),(R (R Z7035 u64 64) u111 111),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4851 u78 78) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6058 u28 28),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u60 Z2245 60),(R Z7382 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3430⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5052 u15 15) u56 56) u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1614 32),Z6428,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2611,Z7644,Z2611,Z2611⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4018 u78 78) u109 109),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5547 u56 56) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1919 u109 109),Z6787,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u57 Z2927 57)⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R (R Z4657 u56 56) u112 112) u120 120),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1235,(R (R Z5784 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z7109,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4876 u78 78) u109 109) u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1498,Z6162,Z1498,Z1498⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7435 u28 28),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3527⟩,⟨⟨Z736,(R (R Z5158 u86 86) u112 112),Z736,Z736⟩,⟨Z1718,(R Z6495 u28 28),Z1718,Z1718⟩,⟨Z2669,(R Z7679 u111 111),Z2669,Z2669⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R (R Z4174 u56 56) u86 86) u120 120),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u53 Z1041 53),Z5662,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u110 Z1970 110),Z6843,(R u110 Z1970 110),(R u110 Z1970 110)⟩,(R u121 Z2943 121)⟩,⟨⟨Z330,(R (R (R (R Z4747 u15 15) u56 56) u78 78) u120 120),Z330,Z330⟩,⟨(R Z1312 u28 28),(R (R (R Z5828 u56 56) u109 109) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u110 Z2175 110),(R Z7199 u111 111),(R u110 Z2175 110),(R u110 Z2175 110)⟩,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4913 u15 15) u86 86) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1514 32),Z6270,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2409,(R Z7482 u64 64),Z2409,Z2409⟩,Z3575⟩,⟨⟨(R Z780 u15 15),(R (R Z5254 u56 56) u120 120),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1782,Z6602,Z1782,Z1782⟩,⟨(R u53 Z2728 53),(R (R Z7720 u28 28) u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4306,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1129,(R Z5717 u109 109),Z1129,Z1129⟩,⟨(R Z2025 u111 111),(R Z6931 u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u68 Z367 68),(R Z4785 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1337,Z5970,Z1337,Z1337⟩,⟨(R Z2213 u59 59),(R Z7304 u111 111),(R Z2213 u59 59),(R Z2213 u59 59)⟩,Z3375⟩,⟨⟨Z599,(R (R Z5014 u15 15) u112 112),Z599,Z599⟩,⟨(R u32 (R u27 Z1558 27) 32),(R Z6338 u111 111),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7577 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3625⟩,⟨⟨Z877,(R Z5333 u112 112),Z877,Z877⟩,⟨(R u4 Z1825 4),(R Z6670 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),(R Z7760 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z966,(R (R Z5408 u56 56) u120 120),Z966,Z966⟩,⟨Z1871,(R Z6747 u64 64),Z1871,Z1871⟩,(R u53 Z2821 53)⟩,⟨⟨(R u65 Z218 65),(R Z4590 u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1181,(R Z5762 u109 109),Z1181,Z1181⟩,⟨Z2083,(R Z7065 u111 111),Z2083,Z2083⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4855 u56 56) u78 78) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1470,Z6078,Z1470,Z1470⟩,⟨(R u60 Z2256 60),(R Z7400 u28 28),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3451⟩,⟨⟨Z657,(R Z5074 u86 86),Z657,Z657⟩,⟨(R (R u32 Z1630 32) u64 64),Z6454,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2635 u59 59),(R Z7649 u111 111),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4034 u56 56) u78 78) u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5559 u109 109) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1945 u46 46),Z6801,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2931 121)⟩,⟨⟨Z304,(R (R Z4678 u56 56) u120 120),Z304,Z304⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5795 u109 109),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2138,(R Z7122 u28 28),Z2138,Z2138⟩,Z3244⟩,⟨⟨(R Z492 u78 78),(R (R Z4883 u78 78) u112 112),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u32 Z1502 32),Z6202,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2320 u46 46),(R (R Z7441 u28 28) u111 111),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3538⟩,⟨⟨Z743,(R (R (R (R Z5174 u56 56) u86 86) u112 112) u120 120),Z743,Z743⟩,⟨Z1736,(R Z6512 u28 28),Z1736,Z1736⟩,⟨Z2695,(R Z7688 u28 28),Z2695,Z2695⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4198,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),(R (R Z5680 u109 109) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1984,(R Z6853 u111 111),Z1984,Z1984⟩,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R u4 Z339 4),(R (R Z4757 u78 78) u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1319,(R (R (R Z5839 u56 56) u112 112) u120 120),Z1319,Z1319⟩,⟨(R u110 Z2180 110),(R Z7238 u28 28),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3331⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4933 u15 15) u56 56) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1518,Z6286,Z1518,Z1518⟩,⟨Z2418,Z7507,Z2418,Z2418⟩,Z3591⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z5264 u56 56) u120 120),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1790,Z6622,Z1790,Z1790⟩,⟨(R u53 Z2734 53),(R (R (R Z7731 u28 28) u64 64) u111 111),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4386,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1146,(R (R Z5721 u56 56) u120 120),Z1146,Z1146⟩,⟨(R Z2029 u111 111),(R Z6970 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4795 u56 56) u78 78) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u27 Z1353 27),Z5990,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2224,Z7333,Z2224,Z2224⟩,Z3385⟩,⟨⟨Z609,(R (R Z5022 u15 15) u112 112),Z609,Z609⟩,⟨(R u27 Z1566 27),Z6350,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7602 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3637⟩,⟨⟨Z887,(R (R Z5369 u56 56) u120 120),Z887,Z887⟩,⟨(R u4 Z1833 4),(R Z6686 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2752 117),(R Z7779 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z914,(R Z5382 u109 109),Z914,Z914⟩,⟨(R u68 Z1848 68),(R (R Z6708 u64 64) u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2761 53),(R Z7822 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4498 u56 56) u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1163,(R Z5731 u109 109),Z1163,Z1163⟩,⟨(R Z2053 u56 56),(R (R Z6991 u28 28) u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R u1 Z392 1),(R (R Z4818 u78 78) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z6018 u111 111),(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,⟨(R Z2237 u111 111),(R (R Z7352 u28 28) u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3415⟩,⟨⟨Z637,(R (R Z5035 u15 15) u109 109),Z637,Z637⟩,⟨Z1595,(R Z6390 u111 111),Z1595,Z1595⟩,⟨Z2582,(R Z7634 u28 28),Z2582,Z2582⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3986 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R Z5534 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1888 53),Z6773,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2846 117)⟩,⟨⟨Z248,(R (R Z4606 u56 56) u120 120),Z248,Z248⟩,⟨(R u32 Z1196 32),(R Z5769 u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2095 57),Z7077,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3199⟩,⟨⟨Z459,(R Z4863 u78 78),Z459,Z459⟩,⟨Z1476,(R Z6126 u28 28),Z1476,Z1476⟩,⟨Z2270,Z7424,Z2270,Z2270⟩,Z3472⟩,⟨⟨Z666,(R Z5113 u86 86),Z666,Z666⟩,⟨Z1680,Z6486,Z1680,Z1680⟩,⟨Z2649,(R Z7659 u64 64),Z2649,Z2649⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4105 u15 15) u56 56) u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1018,(R Z5570 u112 112),Z1018,Z1018⟩,⟨(R u110 Z1959 110),Z6820,(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u121 Z2936 121)⟩,⟨⟨Z316,(R (R Z4718 u56 56) u120 120),Z316,Z316⟩,⟨(R u121 Z1279 121),(R Z5801 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2159 u46 46),(R Z7142 u111 111),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R Z3261 u111 111)⟩,⟨⟨Z526,(R (R (R Z4890 u56 56) u78 78) u120 120),Z526,Z526⟩,⟨Z1507,(R Z6222 u111 111),Z1507,Z1507⟩,⟨(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112),(R Z7452 u64 64),(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112)⟩,Z3563⟩,⟨⟨(R Z754 u111 111),(R Z5201 u112 112),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1755,Z6538,Z1755,Z1755⟩,⟨(R (R Z2717 u120 120) u124 124),(R (R Z7696 u28 28) u64 64),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4270,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1088,(R (R Z5694 u56 56) u120 120),Z1088,Z1088⟩,⟨Z2007,(R (R Z6882 u64 64) u111 111),Z2007,Z2007⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z347 4),(R (R Z4763 u78 78) u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1327,(R (R Z5859 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2193,(R Z7282 u64 64),Z2193,Z2193⟩,Z3352⟩,⟨⟨(R u68 Z581 68),(R Z4978 u15 15),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6306 u28 28),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2472,Z7522,Z2472,Z2472⟩,Z3613⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5288 u56 56) u109 109) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1813,(R Z6642 u111 111),Z1813,Z1813⟩,⟨(R u117 Z2739 117),(R Z7740 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z922 27),Z5389,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u68 Z1857 68),Z6732,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2785 117),(R (R Z7841 u64 64) u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4540 u56 56) u120 120),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1169,(R (R Z5748 u56 56) u120 120),Z1169,Z1169⟩,⟨Z2057,(R Z7021 u64 64),Z2057,Z2057⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4845 u56 56) u78 78) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z6038,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R Z2241 u111 111),Z7364,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3424⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z5043 u15 15) u56 56) u120 120),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6418,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2607,(R (R Z7640 u28 28) u111 111),Z2607,Z2607⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3995 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R Z5543 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),Z6781,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2917 57)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R (R Z4635 u56 56) u109 109) u120 120),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z5777,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2112 121),Z7098,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3211⟩,⟨⟨Z466,(R (R Z4869 u78 78) u112 112),Z466,Z466⟩,⟨Z1495,Z6146,Z1495,Z1495⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z7431 u111 111),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3501⟩,⟨⟨Z732,(R Z5147 u86 86),Z732,Z732⟩,⟨(R u65 Z1700 65),(R Z6492 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z7673,Z2665,Z2665⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4162 u86 86) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5577 u56 56) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u110 Z1965 110),(R (R Z6838 u28 28) u64 64),(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R u121 Z2940 121)⟩,⟨⟨Z327,(R (R Z4740 u15 15) u78 78),Z327,Z327⟩,⟨Z1305,(R (R (R (R Z5819 u56 56) u109 109) u112 112) u120 120),Z1305,Z1305⟩,⟨(R u110 Z2169 110),(R Z7172 u64 64),(R u110 Z2169 110),(R u110 Z2169 110)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4900 u56 56) u78 78) u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1511 32),Z6254,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2404,(R Z7476 u111 111),Z2404,Z2404⟩,Z3570⟩,⟨⟨Z758,(R Z5228 u112 112),Z758,Z758⟩,⟨Z1763,(R Z6568 u64 64),Z1763,Z1763⟩,⟨(R u53 Z2724 53),(R (R Z7704 u28 28) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4290,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1098,(R Z5710 u112 112),Z1098,Z1098⟩,⟨Z2016,(R Z6914 u111 111),Z2016,Z2016⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z361 68),(R Z4773 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1331,(R (R Z5871 u56 56) u120 120),Z1331,Z1331⟩,⟨Z2207,Z7297,Z2207,Z2207⟩,Z3359⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5008 u15 15) u56 56) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z6322,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7560 u64 64),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3617⟩,⟨⟨(R u65 Z854 65),(R (R Z5303 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1817,(R Z6662 u111 111),Z1817,Z1817⟩,⟨(R u117 Z2743 117),Z7754,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,(R (R (R Z5399 u56 56) u112 112) u120 120),Z940,Z940⟩,⟨(R u68 Z1863 68),Z6738,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u65 Z208 65),(R (R Z4574 u56 56) u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1178,Z5755,Z1178,Z1178⟩,⟨(R (R Z2080 u112 112) u120 120),Z7053,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3158⟩,⟨⟨(R u65 Z424 65),(R (R Z4852 u78 78) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,Z6062,Z1447,Z1447⟩,⟨Z2247,(R Z7385 u111 111),Z2247,Z2247⟩,Z3441⟩,⟨⟨Z653,(R (R (R Z5053 u15 15) u56 56) u120 120),Z653,Z653⟩,⟨(R u32 Z1620 32),Z6442,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2613,Z7645,Z2613,Z2613⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4023 u78 78) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5551 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,Z6788,Z1924,Z1924⟩,(R u57 Z2928 57)⟩,⟨⟨Z281,(R (R (R Z4658 u56 56) u112 112) u120 120),Z281,Z281⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5785 u56 56) u120 120),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u121 Z2125 121),(R Z7117 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z488 u78 78),(R (R Z4878 u78 78) u109 109),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1499,(R Z6166 u64 64),Z1499,Z1499⟩,⟨(R Z2316 u46 46),(R Z7436 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3528⟩,⟨⟨Z737,(R (R (R Z5161 u56 56) u86 86) u120 120),Z737,Z737⟩,⟨Z1723,(R Z6502 u28 28),Z1723,Z1723⟩,⟨(R u60 Z2675 60),(R Z7681 u64 64),(R u60 Z2675 60),(R u60 Z2675 60)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4182 u86 86),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u53 Z1043 53),(R Z5665 u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1973,(R Z6845 u111 111),Z1973,Z1973⟩,(R u121 Z2944 121)⟩,⟨⟨Z333,(R (R Z4750 u15 15) u78 78),Z333,Z333⟩,⟨Z1315,(R (R (R Z5833 u56 56) u109 109) u120 120),Z1315,Z1315⟩,⟨Z2176,(R Z7201 u64 64),Z2176,Z2176⟩,Z3319⟩,⟨⟨(R u4 Z551 4),(R (R (R (R Z4917 u15 15) u56 56) u86 86) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1515 32),Z6272,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2412,(R (R Z7487 u64 64) u111 111),Z2412,Z2412⟩,Z3577⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5259,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1787,Z6606,Z1787,Z1787⟩,⟨(R u53 Z2729 53),(R (R Z7722 u28 28) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4309,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1134,(R Z5718 u112 112),Z1134,Z1134⟩,⟨Z2026,(R Z6943 u111 111),Z2026,Z2026⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z371 68),(R (R Z4792 u78 78) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1338,Z5974,Z1338,Z1338⟩,⟨Z2217,(R Z7306 u64 64),Z2217,Z2217⟩,Z3376⟩,⟨⟨Z605,(R Z5015 u15 15),Z605,Z605⟩,⟨(R u32 (R u27 Z1560 27) 32),Z6342,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7579 u28 28),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3632⟩,⟨⟨Z879,(R (R Z5336 u56 56) u120 120),Z879,Z879⟩,⟨(R u4 Z1827 4),(R Z6672 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),(R Z7762 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3950,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u91 91),Z5411,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1874 53),Z6764,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2822 53)⟩,⟨⟨(R u65 Z219 65),(R Z4593 u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,(R Z5763 u109 109),Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R Z7067 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z4857 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1471,(R Z6090 u111 111),Z1471,Z1471⟩,⟨(R u60 Z2258 60),(R Z7410 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3456⟩,⟨⟨Z658,(R (R Z5081 u86 86) u112 112),Z658,Z658⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z6456,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2644,Z7650,Z2644,Z2644⟩,Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4035 u56 56) u78 78) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z5562 u56 56) u109 109) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1948 u46 46),(R Z6805 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z306 u15 15),Z4686,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5796 u112 112),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2140,(R (R Z7127 u28 28) u64 64),Z2140,Z2140⟩,Z3246⟩,⟨⟨Z493,(R (R Z4884 u78 78) u112 112),Z493,Z493⟩,⟨(R u32 Z1503 32),Z6206,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2321,(R (R Z7443 u28 28) u64 64),Z2321,Z2321⟩,Z3540⟩,⟨⟨Z745,(R (R (R Z5179 u56 56) u86 86) u120 120),Z745,Z745⟩,⟨Z1738,(R Z6514 u28 28),Z1738,Z1738⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7689 u28 28),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3750⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4220,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5683 u56 56) u109 109) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1986,(R Z6855 u64 64),Z1986,Z1986⟩,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u4 Z340 4),(R (R Z4758 u78 78) u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1320,(R (R (R Z5843 u56 56) u112 112) u120 120),Z1320,Z1320⟩,⟨(R u110 Z2181 110),(R (R Z7247 u28 28) u64 64),(R u110 Z2181 110),(R u110 Z2181 110)⟩,Z3337⟩,⟨⟨(R u4 Z564 4),(R (R Z4945 u15 15) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1519,(R Z6290 u64 64),Z1519,Z1519⟩,⟨(R Z2426 u15 15),(R Z7511 u64 64),(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3593⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z5271,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1796,(R Z6626 u64 64),Z1796,Z1796⟩,⟨(R u53 Z2735 53),(R (R Z7732 u28 28) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4398,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1151,Z5723,Z1151,Z1151⟩,⟨Z2030,Z6972,Z2030,Z2030⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z378 68),(R Z4798 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u27 Z1355 27),Z5998,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2225,Z7334,Z2225,Z2225⟩,Z3386⟩,⟨⟨Z618,(R (R (R Z5025 u15 15) u56 56) u120 120),Z618,Z618⟩,⟨Z1568,Z6354,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7604 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3639⟩,⟨⟨Z888,Z5372,Z888,Z888⟩,⟨(R u4 Z1834 4),(R Z6688 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2753,(R Z7784 u111 111),Z2753,Z2753⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28945 ok28945)
