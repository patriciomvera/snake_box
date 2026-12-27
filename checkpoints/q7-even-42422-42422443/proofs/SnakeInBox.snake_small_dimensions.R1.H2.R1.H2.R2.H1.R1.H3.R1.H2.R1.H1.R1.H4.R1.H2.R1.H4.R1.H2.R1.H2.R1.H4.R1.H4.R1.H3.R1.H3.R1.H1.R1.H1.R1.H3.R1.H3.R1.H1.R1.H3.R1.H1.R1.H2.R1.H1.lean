import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s35888 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375437) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 13825065006) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624713411) (lf 102262098362426) (lf 13624713411) (lf 13624713411)) (node (lf 15906676901) (lf 1153029266276384782) (lf 15906676901) (lf 15906676901))) (node (node (lf 1646761) (lf 3252619) (lf 1646761) (lf 1646761)) (node (lf 59927477723149) (lf 117661971955796) (lf 59927477723149) (lf 59927477723149)) (node (lf 6107521035) (lf 1022399588314824718) (lf 6107521035) (lf 6107521035)) (node (lf 7584211023) (lf 7674674279463350894614) (lf 7584211023) (lf 7584211023))) (node (node (lf 936845489248256140) (lf 16912449543) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1482805) (lf 810742498443296812) (lf 1482805) (lf 1482805)) (node (lf 62127843434573) (lf 140752723509296) (lf 62127843434573) (lf 62127843434573)) (node (lf 1711436586065690684) (lf 6936768496512700645414) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 50031738707979) (lf 112159246516300) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150619963546) (lf 138546787516462) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610110881943) (lf 6051198665889813790732) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326231) (lf 990896383974686776) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1138823) (lf 3408215) (lf 1138823) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 12080332852) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747322053) (lf 954876378217087054) (lf 117111747322053) (lf 117111747322053)) (node (lf 909421) (lf 6051225691885624573972) (lf 909421) (lf 909421))) (node (node (lf 13624369291) (lf 3506559) (lf 13624369291) (lf 13624369291)) (node (lf 130304007577741) (lf 15301640282) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 1022420479438716948) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657386792661942320) (lf 999907978994302998) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1220629) (lf 86870479028254) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 94565516918828) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912791167120) (lf 1022421581634715708) (lf 114912791167120) (lf 114912791167120)) (node (lf 141304358887647) (lf 1153030367398641702) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2080595983) (lf 9060483162) (lf 2080595983) (lf 2080595983)) (node (lf 139100906021037) (lf 954862084565925940) (lf 139100906021037) (lf 139100906021037)) (node (lf 103971162662587912732344344) (lf 990906276626694156) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3162407) (lf 1153030368875036732) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1220741) (lf 3375457) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 917558) (lf 11342766245) (lf 11342766245)) (node (lf 118211393151171) (lf 1144030862041284692) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941707) (lf 999902481301864468) (lf 1941707) (lf 1941707))) (node (node (lf 1171471) (lf 1089590) (lf 1171471) (lf 1171471)) (node (lf 34637770711055) (lf 16912449648) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 1022420479841370138) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 1153018271965249562) (lf 1859795) (lf 1859795))) (node (node (lf 84022336846697872777953286) (lf 98964972404782) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730988573316399126) (lf 1144013269854748718) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48933972254741) (lf 140754334220348) (lf 48933972254741) (lf 48933972254741)) (node (lf 3482023) (lf 7305757426680649449520) (lf 3482023) (lf 3482023))) (node (node (lf 122608365592719) (lf 10603642910) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228243487) (lf 102261024309302) (lf 4228243487) (lf 4228243487)) (node (lf 138553297895628) (lf 999881590177972238) (lf 138553297895628) (lf 138553297895628)) (node (lf 3359031) (lf 999917877283455038) (lf 3359031) (lf 3359031)))) (node (node (node (lf 598041) (lf 3391851) (lf 598041) (lf 598041)) (node (lf 3959775267) (lf 117661435084876) (lf 3959775267) (lf 3959775267)) (node (lf 13490512069) (lf 1144039658134306916) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 1153006177068728342) (lf 8389501029) (lf 8389501029))) (node (node (lf 1140973581) (lf 786437) (lf 1140973581) (lf 1140973581)) (node (lf 11879678096) (lf 9298086841542593069086) (lf 11879678096) (lf 11879678096)) (node (lf 131405666967695) (lf 1130506871703568422) (lf 131405666967695) (lf 131405666967695)) (node (lf 2105561) (lf 7010555471708161441828) (lf 2105561) (lf 2105561))) (node (node (lf 204821) (lf 918833288956182580) (lf 204821) (lf 204821)) (node (lf 94905178124558541550665770) (lf 1144027563506122798) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 990910679573217476) (lf 120960238510160) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3162383) (lf 990906279042613296) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 102266124582956) (lf 11476967587) (lf 11476967587)) (node (lf 139650796044446) (lf 1135033558256894006) (lf 139650796044446) (lf 139650796044446)) (node (lf 1859683) (lf 7969786151448175050766) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 140752254009424) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548871) (lf 3490125) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 786478) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161633475) (lf 1144016568390123578) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219142) (lf 1153035863346249742) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1812045835) (lf 3375485) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238059478307602444) (lf 126458065109076) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198019) (lf 1022418280012775438) (lf 13893198019) (lf 13893198019)) (node (lf 7449927727) (lf 7674692293861860409366) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812127763) (lf 17046683655) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 1135001672419295276) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843434513) (lf 1022420481854636088) (lf 62127843434513) (lf 62127843434513)) (node (lf 141304224522429) (lf 7010591501604692099110) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10404369013426501148682) (lf 113258623926350) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4094124085) (lf 1135006070465806388) (lf 4094124085) (lf 4094124085)) (node (lf 118211661586583) (lf 6789140486433576091660) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277083) (lf 1153030368606601272) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204363) (lf 3178841) (lf 1204363) (lf 1204363)) (node (lf 92370185240710) (lf 12080513076) (lf 92370185240710) (lf 92370185240710)) (node (lf 8412670170696942895236) (lf 1026933971449806926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 909411) (lf 990882087907393556) (lf 909411) (lf 909411))) (node (node (lf 9887797105876965343236) (lf 11543085061) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304812884109) (lf 17046683738) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301381) (lf 124809334915092) (lf 121510062301381) (lf 121510062301381)) (node (lf 958547) (lf 1153035863883120662) (lf 958547) (lf 958547))) (node (node (lf 83418980840614172431630340) (lf 86870344990750) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 846777897163571364) (lf 1026915280557473836) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6107603027) (lf 891816086956720188) (lf 6107603027) (lf 6107603027)) (node (lf 1153061709118554334) (lf 999917875672842278) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 4228112399) (lf 138547391594592) (lf 4228112399) (lf 4228112399)) (node (lf 138551150198964) (lf 1035926877187604532) (lf 138551150198964) (lf 138551150198964)) (node (lf 14564384981) (lf 140752253452300) (lf 14564384981) (lf 14564384981)) (node (lf 3375405) (lf 999917877149237308) (lf 3375405) (lf 3375405)))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 11879653541) (lf 113262180548666) (lf 11879653541) (lf 11879653541)) (node (lf 7896134315035445444742) (lf 1135033558256894042) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958091) (lf 1153025968144105492) (lf 1958091) (lf 1958091))) (node (node (lf 81605370651179753903570950) (lf 12483338298) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91277957943849737030778894) (lf 7600833264370896437278) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523139599) (lf 1022435873004388378) (lf 44535523139599) (lf 44535523139599)) (node (lf 8389566565) (lf 7674701303260138422298) (lf 8389566565) (lf 8389566565))) (node (node (lf 118208171548823) (lf 112159112134702) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655849) (lf 138546787041326) (lf 3825655849) (lf 3825655849)) (node (lf 12544308434414017740820) (lf 140752723623998) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178761) (lf 999902483180912688) (lf 3178761) (lf 3178761))) (node (node (lf 999903581552459918) (lf 116558836432926) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 34638576148511) (lf 954876376337989686) (lf 34638576148511) (lf 34638576148511)) (node (lf 138553297895628) (lf 7010456380421731205134) (lf 138553297895628) (lf 138553297895628)) (node (lf 3522871) (lf 140752388079678) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1253511) (lf 3408241) (lf 1253511) (lf 1253511)) (node (lf 11611234443) (lf 126457528238156) (lf 11611234443) (lf 11611234443)) (node (lf 14027399365) (lf 138001326563388) (lf 14027399365) (lf 14027399365)) (node (lf 8389500973) (lf 7674593214670058078230) (lf 8389500973) (lf 8389500973))) (node (node (lf 139277) (lf 15301640197) (lf 139277) (lf 139277)) (node (lf 3691421747) (lf 86868935524382) (lf 3691421747) (lf 3691421747)) (node (lf 131406606491847) (lf 1022435873809694758) (lf 131406606491847) (lf 131406606491847)) (node (lf 17181638840) (lf 7010591500505180471332) (lf 17181638840) (lf 17181638840))) (node (node (lf 729113) (lf 112159112134710) (lf 729113) (lf 729113)) (node (lf 94905178124557991190806554) (lf 117654187327534) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 990910679573102740) (lf 140752723771472) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3326223) (lf 999917876343930928) (lf 3326223) (lf 3326223))) (node (node (lf 12013887651) (lf 117659287601196) (lf 12013887651) (lf 12013887651)) (node (lf 516153) (lf 918836585008037946) (lf 516153) (lf 516153)) (node (lf 811043) (lf 7010591488410552565774) (lf 811043) (lf 811043)) (node (lf 3424579) (lf 140752388292696) (lf 3424579) (lf 3424579))))) (node (node (node (node (lf 286739) (lf 3457359) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 16912449582) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 9298113888429124780108) (lf 55531042086981) (lf 55531042086981)) (node (lf 15503777959) (lf 140752253468686) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3473789) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059301) (lf 14362034262) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921925) (lf 1022431474152505358) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718439) (lf 7674701301061115166742) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 86870478667806) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 7600977387255553949740) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 101553310987325458780586000) (lf 1022424879901212728) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153060609606779068) (lf 7674692302657953431590) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 837756402512576650) (lf 1144027564110495822) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570860085) (lf 9297996781644673400884) (lf 68723570860085) (lf 68723570860085)) (node (lf 972895731106496662) (lf 6936768482219049484300) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3277089) (lf 999917876880801848) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3342681) (lf 1597587) (lf 1597587)) (node (lf 126455045701766) (lf 13690830902) (lf 126455045701766) (lf 126455045701766)) (node (lf 47834058006599) (lf 1035941171509903438) (lf 47834058006599) (lf 47834058006599)) (node (lf 811083) (lf 7010555462912068419604) (lf 811083) (lf 811083))) (node (node (lf 112709673787531) (lf 1089582) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709976289488486540) (lf 16912449632) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 846759199962005526) (lf 130306155323533) (lf 130306155323533)) (node (lf 974899) (lf 140752387751958) (lf 974899) (lf 974899))) (node (node (lf 117110136316053) (lf 94566925910060) (lf 117110136316053) (lf 117110136316053)) (node (lf 846777897163456660) (lf 1135001672419770412) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6107586579) (lf 972880880249536572) (lf 6107586579) (lf 6107586579)) (node (lf 1148555359906676926) (lf 7010591507102250238000) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 105014032031895) (lf 125353251962980) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564735) (lf 9298185932829023305780) (lf 1564735) (lf 1564735)) (node (lf 14564368537) (lf 5682272792713718054926) (lf 14564368537) (lf 14564368537)) (node (lf 3359023) (lf 7674728344649111994430) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1237127) (lf 3457381) (lf 1237127) (lf 1237127)) (node (lf 1450153) (lf 12483035194) (lf 1450153) (lf 1450153)) (node (lf 8486466157489704943750) (lf 1144039658134208608) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056395) (lf 140752253517844) (lf 2056395) (lf 2056395))) (node (node (lf 113810124972175) (lf 13825515598) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583703087) (lf 86868935163934) (lf 7583703087) (lf 7583703087)) (node (lf 12322920480632667160590) (lf 1022420480512458788) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7852564533) (lf 990906277566218266) (lf 7852564533) (lf 7852564533))) (node (node (lf 963853893275631750) (lf 8926265390) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416622761) (lf 1144016568389681198) (lf 12416622761) (lf 12416622761)) (node (lf 119311307530389) (lf 1022435875822960708) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293449) (lf 990896383437815856) (lf 3293449) (lf 3293449))) (node (node (lf 794641) (lf 125354929586206) (lf 794641) (lf 794641)) (node (lf 69823216705567) (lf 116555749425206) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202699579551) (lf 1153006176531857422) (lf 140202699579551) (lf 140202699579551)) (node (lf 3359035) (lf 140752253911108) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253509) (lf 3506545) (lf 1253509) (lf 1253509)) (node (lf 26941055131661) (lf 116562057658446) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712329) (lf 1022413881831981068) (lf 1712329) (lf 1712329)) (node (lf 15906676909) (lf 6936768487716607623190) (lf 15906676909) (lf 15906676909))) (node (node (lf 663569) (lf 15435874311) (lf 663569) (lf 663569)) (node (lf 3691405347) (lf 1144001175227334686) (lf 3691405347) (lf 3691405347)) (node (lf 8781650092566125297862) (lf 1022420481317765168) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007675) (lf 1153024869706203172) (lf 1007675) (lf 1007675))) (node (node (lf 14563877015) (lf 125353251864630) (lf 14563877015) (lf 14563877015)) (node (lf 103916399648939) (lf 7516930094) (lf 103916399648939) (lf 103916399648939)) (node (lf 48934106488855) (lf 124809469689944) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277077) (lf 140752387964976) (lf 3277077) (lf 3277077))) (node (node (lf 55528357437477) (lf 126455380754476) (lf 55528357437477) (lf 55528357437477)) (node (lf 499761) (lf 9298086856935755857978) (lf 499761) (lf 499761)) (node (lf 1859747) (lf 7674692289463813898254) (lf 1859747) (lf 1859747)) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 56628540153895) (lf 112162266251316) (lf 56628540153895) (lf 56628540153895)) (node (lf 97926681115943860034904068) (lf 1035940071998275660) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892521) (lf 7674521155976508391444) (lf 1892521) (lf 1892521))) (node (node (lf 10403045515) (lf 3383707) (lf 10403045515) (lf 10403045515)) (node (lf 97318390243469) (lf 14362214486) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531386436) (lf 1022407285298987028) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1657386792662171728) (lf 7674728322658879438870) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14161207443) (lf 927828393717252126) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 927836087681400876) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912791199944) (lf 124809335210040) (lf 114912791199944) (lf 114912791199944)) (node (lf 14093884496544902529086) (lf 7674701309857208188966) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 102264984453258) (lf 117656670437462) (lf 102264984453258) (lf 102264984453258)) (node (lf 8389107757) (lf 918833287546896436) (lf 8389107757) (lf 8389107757)) (node (lf 53332287348821) (lf 1153022669072302092) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227941) (lf 7674701321951836094524) (lf 3227941) (lf 3227941)))) (node (node (node (lf 172037) (lf 3473755) (lf 172037) (lf 172037)) (node (lf 3825541159) (lf 737334) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821732469624815622) (lf 1135023662652145748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133264657432618) (lf 7010591491709087449108) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918813498284261508) (lf 12080685108) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637904994343) (lf 139653278580836) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960629901) (lf 124809469149206) (lf 130306960629901) (lf 130306960629901)) (node (lf 111830139851395718072385586) (lf 7010555466210603302938) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 954862087049461892) (lf 94567060471852) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 30239992635415) (lf 98962086723630) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134467) (lf 122058407960636) (lf 14430134467) (lf 14430134467)) (node (lf 3195139) (lf 999900284157624368) (lf 3195139) (lf 3195139))) (node (node (lf 122608365592731) (lf 1144052852743716988) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341883) (lf 1135006070466281524) (lf 8523341883) (lf 8523341883)) (node (lf 1558312547386998810) (lf 7010438366023221690382) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3522863) (lf 990906279982137406) (lf 3522863) (lf 3522863)))) (node (node (node (lf 204817) (lf 3424615) (lf 204817) (lf 204817)) (node (lf 3959791659) (lf 138550948364346) (lf 3959791659) (lf 3959791659)) (node (lf 5973286983) (lf 139646433362016) (lf 5973286983) (lf 5973286983)) (node (lf 7584194661) (lf 7010456384819777716246) (lf 7584194661) (lf 7584194661))) (node (node (lf 927820697673220230) (lf 14362001415) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7583703057) (lf 837756399626174494) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967751) (lf 140752723410980) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523800631) (lf 140752387784730) (lf 8523800631) (lf 8523800631))) (node (node (lf 1677910037) (lf 8926396462) (lf 1677910037) (lf 1677910037)) (node (lf 34638710399003) (lf 963883575726948398) (lf 34638710399003) (lf 34638710399003)) (node (lf 121510599237829) (lf 1022435875957178438) (lf 121510599237829) (lf 121510599237829)) (node (lf 3244301) (lf 1153029268558086192) (lf 3244301) (lf 3244301))) (node (node (lf 2885984291) (lf 139648580960286) (lf 2885984291) (lf 2885984291)) (node (lf 69823216607263) (lf 7516930102) (lf 69823216607263) (lf 69823216607263)) (node (lf 139652943757470) (lf 1153012773601722382) (lf 139652943757470) (lf 139652943757470)) (node (lf 3506491) (lf 140752253927494) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384593) (lf 3424627) (lf 1384593) (lf 1384593)) (node (lf 26941055082509) (lf 125358150811726) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996995) (lf 1022424876948422668) (lf 5167996995) (lf 5167996995)) (node (lf 1135037413527748780) (lf 990888685111476246) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14026940559) (lf 917511) (lf 14026940559) (lf 14026940559)) (node (lf 12148170899) (lf 1026915279751725100) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092566125265038) (lf 1022431476434206768) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2072701) (lf 1153035864822644772) (lf 2072701) (lf 2072701))) (node (node (lf 972878684850667668) (lf 954865384510095418) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015911276699) (lf 138546787385390) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610110882003) (lf 17181925596) (lf 122610110882003) (lf 122610110882003)) (node (lf 3211543) (lf 999902483717783608) (lf 3211543) (lf 3211543))) (node (node (lf 88255274378863047984037892) (lf 12080021550) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 963872582355566650) (lf 4765294659) (lf 4765294659)) (node (lf 13134604257418382426180) (lf 990896381156114446) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3211591))))) (node (node (node (node (node (lf 90119) (lf 3391821) (lf 90119) (lf 90119)) (node (lf 125905692565667) (lf 14227767342) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161584323) (lf 1135009369001033786) (lf 14161584323) (lf 14161584323)) (node (lf 15369543845) (lf 1153030365788028942) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793767374980) (lf 3449251) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90671650296583557193433100) (lf 14227816532) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893214411) (lf 1022401787338113038) (lf 13893214411) (lf 13893214411)) (node (lf 7584210991) (lf 990893083158052886) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 16912539772) (lf 1204243) (lf 1204243)) (node (lf 33538661834773) (lf 9297969755648862617644) (lf 33538661834773) (lf 33538661834773)) (node (lf 53331750412361) (lf 140749300523056) (lf 53331750412361) (lf 53331750412361)) (node (lf 14020088513050675347516) (lf 7674638259462424887334) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10404224882845061103626) (lf 1026932874152804428) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9224218816401005428890) (lf 139646433361966) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 119311441649815) (lf 7231790286609372577804) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162395) (lf 999903583229427768) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 12080382004) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377247941) (lf 963883577471844430) (lf 125908377247941) (lf 125908377247941)) (node (lf 893027) (lf 1153006176934510612) (lf 893027) (lf 893027))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 15435874394) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849541) (lf 1022424877485293588) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657386792527724592) (lf 1153030366324899862) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 46732801122323) (lf 86870344859678) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916265447573) (lf 94565516967980) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912656949392) (lf 882808887701962812) (lf 114912656949392) (lf 114912656949392)) (node (lf 141304358887615) (lf 990906278371524646) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 4228112411) (lf 8926396506) (lf 4228112411) (lf 4228112411)) (node (lf 139100905971885) (lf 963869283820683316) (lf 139100905971885) (lf 139100905971885)) (node (lf 12691760790363645214744) (lf 1153035863212032012) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3227943) (lf 990906279847919676) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1351813) (lf 3408225) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 16912449590) (lf 11879653543) (lf 11879653543)) (node (lf 127007486173379) (lf 125351037239386) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941675) (lf 1153024868632461332) (lf 1941675) (lf 1941675))) (node (node (lf 43432789811215) (lf 442375) (lf 43432789811215) (lf 43432789811215)) (node (lf 91277957943850287122169894) (lf 17046683760) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 1130506870898262042) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 6936804518712649908250) (lf 1859763) (lf 1859763))) (node (node (lf 84023517438318590189256710) (lf 98965106622510) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 113254932594734) (lf 1515577) (lf 1515577)) (node (lf 12544308436063486623812) (lf 1022424880303865918) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3514795) (lf 7674692308155511570480) (lf 3514795) (lf 3514795))) (node (node (lf 855771350710796430) (lf 102265185058846) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341871) (lf 102262098051126) (lf 8523341871) (lf 8523341871)) (node (lf 14832795852) (lf 1153003977508569102) (lf 14832795852) (lf 14832795852)) (node (lf 3408183) (lf 1153040264614051902) (lf 3408183) (lf 3408183)))) (node (node (node (lf 598057) (lf 3457387) (lf 598057) (lf 598057)) (node (lf 3959775243) (lf 13690945612) (lf 3959775243) (lf 3959775243)) (node (lf 14027399367) (lf 1135033558256975974) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 6493992586751244533782) (lf 7315693645) (lf 7315693645))) (node (node (lf 139279) (lf 1089632) (lf 139279) (lf 139279)) (node (lf 11879645328) (lf 954849989938020382) (lf 11879645328) (lf 11879645328)) (node (lf 122609439695047) (lf 1022421580158320678) (lf 122609439695047) (lf 122609439695047)) (node (lf 2105529) (lf 7674638258362913259556) (lf 2105529) (lf 2105529))) (node (node (lf 3825410069) (lf 954862085975212084) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665754) (lf 116555749425198) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 990910679573217428) (lf 124809335406672) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3211535) (lf 999913478297354288) (lf 3211535) (lf 3211535))) (node (node (lf 12013838499) (lf 112161729380396) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044446) (lf 138546787516470) (lf 139650796044446) (lf 139650796044446)) (node (lf 827491) (lf 990888684574605326) (lf 827491) (lf 827491)) (node (lf 3473729) (lf 140752388227152) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155659) (lf 3359055) (lf 155659) (lf 155659)) (node (lf 6641602578041397330052) (lf 15301640238) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8338874188302428700867) (lf 9372080998813587701818) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219110) (lf 999917874062229518) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5033271307) (lf 3391869) (lf 5033271307) (lf 5033271307)) (node (lf 97318390292645) (lf 14227996756) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893197963) (lf 846754801915494414) (lf 13893197963) (lf 13893197963)) (node (lf 8523735119) (lf 7969840199041750106134) (lf 8523735119) (lf 8523735119))) (node (node (lf 5570256915) (lf 17046757502) (lf 5570256915) (lf 5570256915)) (node (lf 33538661720085) (lf 837764095133827116) (lf 33538661720085) (lf 33538661720085)) (node (lf 62128917192781) (lf 1130506872911527992) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127525053) (lf 7674674288259443916838) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10404369013426299748362) (lf 113258758144078) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 4094124077) (lf 7600896326860307644468) (lf 4094124077) (lf 4094124077)) (node (lf 122609976533143) (lf 1153011673955860492) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178785) (lf 990906279579484216) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335435) (lf 3211609) (lf 1335435) (lf 1335435)) (node (lf 1035920284480454790) (lf 138550545711156) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412670172895966150788) (lf 1035941170838765646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1007727) (lf 1153012774004375572) (lf 1007727) (lf 1007727))) (node (node (lf 81000834017446539126980612) (lf 11543814188) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 15301640288) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 140752723279892) (lf 114912724033677) (lf 114912724033677)) (node (lf 958515) (lf 999917874599100438) (lf 958515) (lf 958515))) (node (node (lf 10182981059645083369476) (lf 1134993976442454046) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 846777897163571348) (lf 1035922479812231212) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6107619411) (lf 1022425979681292348) (lf 6107619411) (lf 6107619411)) (node (lf 1153061709118554302) (lf 1153040263003439142) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 17044242358287) (lf 138547525812320) (lf 17044242358287) (lf 17044242358287)) (node (lf 138551150198956) (lf 98963563479092) (lf 138551150198956) (lf 138551150198956)) (node (lf 14564384969) (lf 140752387670028) (lf 14564384969) (lf 14564384969)) (node (lf 3440941) (lf 1153040264479834172) (lf 3440941) (lf 3440941)))) (node (node (node (lf 319495) (lf 3375461) (lf 319495) (lf 319495)) (node (lf 12416524453) (lf 116560715481146) (lf 12416524453) (lf 12416524453)) (node (lf 8486430125394151096454) (lf 138546787516506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958059) (lf 990906277163565076) (lf 1958059) (lf 1958059))) (node (node (lf 81605370723245044522893318) (lf 12482723847) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1450033) (lf 7895981169550786134046) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 1022413883442593828) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566549) (lf 999903581216161818) (lf 8389566549) (lf 8389566549))) (node (node (lf 118208171532435) (lf 113258623778862) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655833) (lf 954865381221548078) (lf 3825655833) (lf 3825655833)) (node (lf 12544308436063486509076) (lf 140754334236734) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3211529) (lf 1153024870511509552) (lf 3211529) (lf 3211529))) (node (node (lf 999903581552427150) (lf 117658348077086) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823216705591) (lf 113256140750902) (lf 69823216705591) (lf 69823216705591)) (node (lf 138553297895628) (lf 7674539167076483022862) (lf 138553297895628) (lf 138553297895628)) (node (lf 3178809) (lf 990900782826569796) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1384583) (lf 3441009) (lf 1384583) (lf 1384583)) (node (lf 12550758563) (lf 13691125836) (lf 12550758563) (lf 12550758563)) (node (lf 14564270277) (lf 1022398488668962828) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 990883187553255446) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473613) (lf 15301910628) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 1134993975838195742) (lf 3959857203) (lf 3959857203)) (node (lf 122609439662223) (lf 140752723427366) (lf 122609439662223) (lf 122609439662223)) (node (lf 1024123) (lf 7010609514903689986084) (lf 1024123) (lf 1024123))) (node (node (lf 5973155865) (lf 116557158711350) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559987) (lf 1135024762163740718) (lf 105016045559987) (lf 105016045559987)) (node (lf 1761367) (lf 140751448006736) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 1153040263674527792) (lf 3178773) (lf 3178773))) (node (node (lf 8338730055520019054755) (lf 11543461932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 516145) (lf 918836586081779770) (lf 516145) (lf 516145)) (node (lf 1876195) (lf 7674674275065304383502) (lf 1876195) (lf 1876195)) (node (lf 3178821) (lf 17181688028) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548883) (lf 3490127) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 17046683694) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926090784102505085681668) (lf 1135019264605634636) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071983720075411622) (lf 140752387686414) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10403029131) (lf 3506557) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 14362083414) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 1022435872199081998) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 990896381692985366) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 86870344515614) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 7896125292435443646508) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 101553901283135817486237712) (lf 1022425979412856888) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1139548160517701820) (lf 7969840207837843128358) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 86871821664394) (lf 116557293027412) (lf 86871821664394) (lf 86871821664394)) (node (lf 68723570860077) (lf 9371783757939645825076) (lf 68723570860077) (lf 68723570860077)) (node (lf 999917878962077846) (lf 7674638245168773726220) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3391779) (lf 122060556140600) (lf 3391779) (lf 3391779)))) (node (node (node (lf 1597603) (lf 3359067) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 13825065014) (lf 1384489) (lf 1384489)) (node (lf 56630687948871) (lf 1135020364117442638) (lf 56630687948871) (lf 56630687948871)) (node (lf 811051) (lf 7674638249566820237332) (lf 811051) (lf 811051))) (node (node (lf 112711552835723) (lf 376839) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 17046683744) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 1022420479572934678) (lf 130306960629957) (lf 130306960629957)) (node (lf 811091) (lf 1153012774407028762) (lf 811091) (lf 811091))) (node (node (lf 810731505810817156) (lf 837764097616855084) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930791) (lf 1144008871808729132) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430150867) (lf 1022435875286089788) (lf 14430150867) (lf 14430150867)) (node (lf 17249067261) (lf 7674674293757002055728) (lf 17249067261) (lf 17249067261))) (node (node (lf 122606218076311) (lf 1135032459349426276) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228341815) (lf 9371972909123995729972) (lf 4228341815) (lf 4228341815)) (node (lf 977398781112287384) (lf 6124994650483552600078) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3408175) (lf 999907981678657598) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1368199) (lf 3506533) (lf 1368199) (lf 1368199)) (node (lf 1515689) (lf 125356808634426) (lf 1515689) (lf 1515689)) (node (lf 1646665) (lf 1135033558256894048) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 140752387735572) (lf 1663147) (lf 1663147))) (node (node (lf 113810124955787) (lf 13825531982) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288703017) (lf 1134993975837835294) (lf 3288703017) (lf 3288703017)) (node (lf 122609573945547) (lf 1022424878559035428) (lf 122609573945547) (lf 122609573945547)) (node (lf 7852433461) (lf 1153035864151556122) (lf 7852433461) (lf 7852433461))) (node (node (lf 963857191877664902) (lf 9060483118) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12416622745) (lf 927853678659469358) (lf 12416622745) (lf 12416622745)) (node (lf 121510330785989) (lf 124809469526084) (lf 121510330785989) (lf 121510330785989)) (node (lf 3326217) (lf 999903582692556848) (lf 3326217) (lf 3326217))) (node (node (lf 1297089471254298640) (lf 126454441230366) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 34638307647519) (lf 1135023662652096566) (lf 34638307647519) (lf 34638307647519)) (node (lf 140202699514015) (lf 7674584203072756809742) (lf 140202699514015) (lf 140202699514015)) (node (lf 3391803) (lf 1153035867104346182) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384581) (lf 3539313) (lf 1384581) (lf 1384581)) (node (lf 24741897609229) (lf 117661569302606) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777865) (lf 846753702403866636) (lf 1777865) (lf 1777865)) (node (lf 16980484301) (lf 7010555464011580047382) (lf 16980484301) (lf 16980484301))) (node (node (lf 5436219409) (lf 15436144742) (lf 5436219409) (lf 5436219409)) (node (lf 3691405331) (lf 954857684640055340) (lf 3691405331) (lf 3691405331)) (node (lf 8191291231262545068174) (lf 1130506872374657072) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2072827) (lf 7674701308757696561188) (lf 2072827) (lf 2072827))) (node (node (lf 12416393365) (lf 8926396470) (lf 12416393365) (lf 12416393365)) (node (lf 103916399648923) (lf 138546787336238) (lf 103916399648923) (lf 103916399648923)) (node (lf 12618104419557713788998) (lf 140752723837016) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3293461) (lf 7010609525898806263864) (lf 3293461) (lf 3293461))) (node (node (lf 55528894308389) (lf 11543642156) (lf 55528894308389) (lf 55528894308389)) (node (lf 466993) (lf 954865383100809274) (lf 466993) (lf 466993)) (node (lf 1876069) (lf 7969840194643703595022) (lf 1876069) (lf 1876069)) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 1204357) (lf 1204357)) (node (lf 30239724199971) (lf 113261777895476) (lf 30239724199971) (lf 30239724199971)) (node (lf 117111747289283) (lf 9298194953222417596492) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876169) (lf 7969669061156398088212) (lf 1876169) (lf 1876169))) (node (node (lf 11476787339) (lf 3408255) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577765) (lf 138552827412566) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827885064449117683724) (lf 1022413882368851988) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1657386792662171696) (lf 999906879482658838) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12013756563) (lf 954849991481524254) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995749) (lf 927836088755142700) (lf 103915996995749) (lf 103915996995749)) (node (lf 941365585509941392) (lf 140752723574840) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1720444884832141374) (lf 990896382766727206) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 837756402512576650) (lf 117656804655190) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570810925) (lf 927840485727911988) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332287348809) (lf 999902480764993548) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260709) (lf 999903583497863228) (lf 3260709) (lf 3260709)))) (node (node (node (lf 303109) (lf 3490139) (lf 303109) (lf 303109)) (node (lf 3288670245) (lf 786486) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821735768226848774) (lf 1035944470044786772) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958125) (lf 7674674278363839266836) (lf 1958125) (lf 1958125))) (node (node (lf 7527046280383705464964) (lf 12080021511) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 15435956326) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 1022407285701640218) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056419) (lf 7969786158045244817434) (lf 2056419) (lf 2056419))) (node (node (lf 954862087250813060) (lf 1026915281966759980) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638307581975) (lf 1026919677798285358) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134419) (lf 140750105632828) (lf 14430134419) (lf 14430134419)) (node (lf 3260675) (lf 1153022671488221232) (lf 3260675) (lf 3260675))) (node (node (lf 105014031999119) (lf 94568603549726) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309039) (lf 1144013269855240244) (lf 4228309039) (lf 4228309039)) (node (lf 12765696388194831515674) (lf 7305586271203111387150) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3424565) (lf 999913479236878398) (lf 3424565) (lf 3424565)))) (node (node (node (lf 335889) (lf 3457383) (lf 335889) (lf 335889)) (node (lf 3154468899) (lf 139650460008506) (lf 3154468899) (lf 3154468899)) (node (lf 5436416069) (lf 1144052852273938528) (lf 5436416069) (lf 5436416069)) (node (lf 8389533805) (lf 7674539171474529533974) (lf 8389533805) (lf 8389533805))) (node (node (lf 927828394321764486) (lf 14362402902) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97318323159184) (lf 918821192918990878) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912858267791) (lf 1022418281623388198) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986798679) (lf 7674593222366639472676) (lf 7986798679) (lf 7986798679))) (node (node (lf 204823) (lf 138547391594542) (lf 204823) (lf 204823)) (node (lf 33539064487963) (lf 113256140750894) (lf 33539064487963) (lf 33539064487963)) (node (lf 121510599237781) (lf 124809335324742) (lf 121510599237781) (lf 121510599237781)) (node (lf 3260685) (lf 7674737344151785357360) (lf 3260685) (lf 3260685))) (node (node (lf 3422855203) (lf 11543101484) (lf 3422855203) (lf 3422855203)) (node (lf 140200551866527) (lf 138546787336246) (lf 140200551866527) (lf 140200551866527)) (node (lf 139652943691934) (lf 6936768483318561112078) (lf 139652943691934) (lf 139652943691934)) (node (lf 3522875) (lf 140752388145222) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646737) (lf 3473779) (lf 1646737) (lf 1646737)) (node (lf 33538393350157) (lf 13825343566) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107537483) (lf 1022431474018287628) (lf 6107537483) (lf 6107537483)) (node (lf 1957999) (lf 999895884366217238) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 1106032) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 1135001672419229740) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092016033906830) (lf 1022435874480783408) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1711436586065756268) (lf 140752253648932) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1269787) (lf 102263641866298) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 1135032458745249838) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441748167) (lf 6493893502061884063756) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227927) (lf 1153024871048380472) (lf 3227927) (lf 3227927))) (node (node (lf 88255274414891845003001860) (lf 442414) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5033730115) (lf 9298122885732774887482) (lf 5033730115) (lf 5033730115)) (node (lf 13134604257418382426148) (lf 999903580410855438) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3227975))))) (node (node (node (node (node (lf 155655) (lf 3440973) (lf 155655) (lf 155655)) (node (lf 125906229436579) (lf 14362001454) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624729795) (lf 1026922977138868282) (lf 13624729795) (lf 13624729795)) (node (lf 1062975421309026468) (lf 990906276760911886) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 14227865684) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 1022408384407977998) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 999900282412793878) (lf 8523735143) (lf 8523735143))) (node (node (lf 1543675923) (lf 17046683653) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286629) (lf 9371756731943835041836) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843434569) (lf 140754334122032) (lf 62127843434569) (lf 62127843434569)) (node (lf 141304224653533) (lf 990888686185218086) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10404368998033136959498) (lf 112159112429644) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9224227823600260169882) (lf 954862082686631988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122609976631495) (lf 1153002877862707212) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195163) (lf 1153025970560024632) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335431) (lf 3473751) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 125356405981236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 113256140849230) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 893003) (lf 7010501419716539875348) (lf 893003) (lf 893003))) (node (node (lf 1155085) (lf 10604290078) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 917594) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 1022431474555158548) (lf 112713566560397) (lf 112713566560397)) (node (lf 974965) (lf 990906277297782806) (lf 974965) (lf 974965))) (node (node (lf 10182836929063844724740) (lf 86870479077406) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 1135001672419639340) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 1022424880169648188) (lf 1728595) (lf 1728595)) (node (lf 141304358756543) (lf 999913477626265638) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 2080563215) (lf 126452897726560) (lf 2080563215) (lf 2080563215)) (node (lf 103916332548268) (lf 98963563429940) (lf 103916332548268) (lf 103916332548268)) (node (lf 12691792317210438467608) (lf 1153040261258608652) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3260711) (lf 999913479102660668) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1613957) (lf 3473761) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 17046683702) (lf 12416524455) (lf 12416524455)) (node (lf 127008023044291) (lf 7516979290) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958115) (lf 990896381558767636) (lf 1958115) (lf 1958115))) (node (node (lf 43433863667727) (lf 1105974) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943850287122169870) (lf 139654889193596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898083468) (lf 1022424877887946778) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 1153022670011826202) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546404981246148614) (lf 8925921326) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655861) (lf 116553870131246) (lf 3825655861) (lf 3825655861)) (node (lf 12544182333624451366932) (lf 1022431477373730878) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3547567) (lf 7969840213335401267248) (lf 3547567) (lf 3547567))) (node (node (lf 999886538786652302) (lf 112160789856286) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341855) (lf 1144016568389681206) (lf 8523341855) (lf 8523341855)) (node (lf 16913244372) (lf 6493947546356924235790) (lf 16913244372) (lf 16913244372)) (node (lf 3424567) (lf 122060556189758) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760605869320014184452) (lf 3285391) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 13690994764) (lf 11611234467) (lf 11611234467)) (node (lf 14564270279) (lf 9372081023002843512934) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 6494001593950499291158) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473615) (lf 786439) (lf 3288473615) (lf 3288473615)) (node (lf 97318323159184) (lf 9298113863140357341214) (lf 97318323159184) (lf 97318323159184)) (node (lf 113813078204559) (lf 1022424878693253158) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248755897) (lf 990888686051000356) (lf 17248755897) (lf 17248755897))) (node (node (lf 5972893717) (lf 98964972896308) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550600218) (lf 1135023662652096558) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 972894631594852500) (lf 124809469624400) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3244303) (lf 1153035865627951152) (lf 3244303) (lf 3244303))) (node (node (lf 11476983971) (lf 113261241024556) (lf 11476983971) (lf 11476983971)) (node (lf 17047216286) (lf 139646433361974) (lf 17047216286) (lf 17047216286)) (node (lf 843875) (lf 999895883829346318) (lf 843875) (lf 843875)) (node (lf 3522881) (lf 122060556402776) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286731) (lf 3408207) (lf 286731) (lf 286731)) (node (lf 8412490009117514285188) (lf 15435874350) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 927853679867445324) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 1153040261392826382) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812062219) (lf 3416479) (lf 1812062219) (lf 1812062219)) (node (lf 103915728511147) (lf 138552693194836) (lf 103915728511147) (lf 103915728511147)) (node (lf 927853687049044106) (lf 1022420479036063758) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523735087) (lf 999902481436082198) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 774706006252159006) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299797) (lf 837764096207568940) (lf 64325524299797) (lf 64325524299797)) (node (lf 62128917192777) (lf 855785090914435128) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153060609606910172) (lf 990893084231794726) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 102815008776339) (lf 113258624057422) (lf 102815008776339) (lf 102815008776339)) (node (lf 8389107771) (lf 837768493180338228) (lf 8389107771) (lf 8389107771)) (node (lf 999917878962176198) (lf 6789149493632830849036) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3211553) (lf 999913478834225208) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597579) (lf 3227993) (lf 1597579) (lf 1597579)) (node (lf 1035920284480454790) (lf 139650057355316) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412670172896167501956) (lf 113257214640206) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 909387) (lf 6789194534027151147028) (lf 909387) (lf 909387))) (node (node (lf 9887797121270329483268) (lf 11543830572) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707709976289488486564) (lf 15435874400) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960662733) (lf 1022401787874983958) (lf 130306960662733) (lf 130306960662733)) (node (lf 974947) (lf 122060555862038) (lf 974947) (lf 974947))) (node (node (lf 117108257235091) (lf 94566925844524) (lf 117108257235091) (lf 117108257235091)) (node (lf 828761849185206420) (lf 9298194935630231552044) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5839151171) (lf 936852083230507068) (lf 5839151171) (lf 5839151171)) (node (lf 1153061709118423230) (lf 140752253665318) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 34636696870935) (lf 139646433230853) (lf 34636696870935) (lf 34636696870935)) (node (lf 1135011022429913260) (lf 1135006070466150452) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14564384921) (lf 999880490666328078) (lf 14564384921) (lf 14564384921)) (node (lf 3457325) (lf 140752253845564) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3391845) (lf 581639) (lf 581639)) (node (lf 1384613) (lf 117660227125306) (lf 1384613) (lf 1384613)) (node (lf 8486466154191170060422) (lf 139646433362010) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859787) (lf 999917874464882708) (lf 1859787) (lf 1859787))) (node (node (lf 87420906365067) (lf 12483354682) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288719405) (lf 8486276979910565527582) (lf 3288719405) (lf 3288719405)) (node (lf 12322920481182758551622) (lf 1022418281489170468) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389566517) (lf 1153025968546758682) (lf 8389566517) (lf 8389566517))) (node (node (lf 711652314142883974) (lf 116557158711342) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3825639465) (lf 1026922976333217838) (lf 3825639465) (lf 3825639465)) (node (lf 121510599237843) (lf 1022425980218163268) (lf 121510599237843) (lf 121510599237843)) (node (lf 3227913) (lf 7674701315354766327856) (lf 3227913) (lf 3227913))) (node (node (lf 794655) (lf 10603937822) (lf 794655) (lf 794655)) (node (lf 34638576082975) (lf 113257214492726) (lf 34638576082975) (lf 34638576082975)) (node (lf 140202699579599) (lf 990876589946519566) (lf 140202699579599) (lf 140202699579599)) (node (lf 3277113) (lf 1153030369411907652) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646727) (lf 3457393) (lf 1646727) (lf 1646727)) (node (lf 12550758539) (lf 138552156323916) (lf 12550758539) (lf 12550758539)) (node (lf 1646789) (lf 1022401787203895308) (lf 1646789) (lf 1646789)) (node (lf 16980484325) (lf 1153012774138593302) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957261) (lf 15301640199) (lf 5435957261) (lf 5435957261)) (node (lf 3557187619) (lf 1134993975838244894) (lf 3557187619) (lf 3557187619)) (node (lf 131405532684431) (lf 1022418282294476848) (lf 131405532684431) (lf 131405532684431)) (node (lf 1040507) (lf 7674692301558441803812) (lf 1040507) (lf 1040507))) (node (node (lf 10268893333) (lf 117656670355510) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559979) (lf 6443188270) (lf 105016045559979) (lf 105016045559979)) (node (lf 48934106587207) (lf 124809335472216) (lf 48934106587207) (lf 48934106587207)) (node (lf 3195157) (lf 122060556075056) (lf 3195157) (lf 3195157))) (node (node (lf 1351717) (lf 11543511084) (lf 1351717) (lf 1351717)) (node (lf 4094107697) (lf 927843784262795322) (lf 4094107697) (lf 4094107697)) (node (lf 1892579) (lf 999900281875922958) (lf 1892579) (lf 1892579)) (lf 3195205)))) (node (node (node (node (lf 548899) (lf 3539279) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 12080037940) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 1026932871938179148) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 6493929535256949604372) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059277) (lf 125358687682646) (lf 103915460059277) (lf 103915460059277)) (node (lf 42336231399437) (lf 140752723230734) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718415) (lf 999903580947726358) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403111059) (lf 837756401035460638) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447603) (lf 8486421102795223040044) (lf 103916265447603) (lf 103916265447603)) (node (lf 101553901350691461164236816) (lf 1022431476971077688) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2089087) (lf 999902482509824038) (lf 2089087) (lf 2089087))) (node (node (lf 102265185853586) (lf 1026937272199315540) (lf 102265185853586) (lf 102265185853586)) (node (lf 4094074925) (lf 7600977391653600460852) (lf 4094074925) (lf 4094074925)) (node (lf 999917328870719638) (lf 1153018271025725452) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3178789) (lf 140752253812792) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 14227767350) (lf 2751782949) (lf 2751782949)) (node (lf 98530627489893313900199942) (lf 1144027563506401358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007659) (lf 990888684977258516) (lf 1007659) (lf 1007659))) (node (node (lf 112711552868493) (lf 1105966) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 15301738596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 1022424877619511318) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 6789194537325686030362) (lf 811059) (lf 811059))) (node (node (lf 954846693886673028) (lf 918828890909671468) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638441930775) (lf 918833285130780718) (lf 34638441930775) (lf 34638441930775)) (node (lf 14295916739) (lf 1130522266342981692) (lf 14295916739) (lf 14295916739)) (node (lf 17249059068) (lf 7969822198936891752496) (lf 17249059068) (lf 17249059068))) (node (node (lf 105014032031887) (lf 138547391594608) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341807) (lf 1035926877858742324) (lf 4228341807) (lf 4228341807)) (node (lf 1558312547387064394) (lf 6493929531958414721038) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3440943) (lf 1153030369009254462) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1630343) (lf 3359079) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 126456320278586) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 1144040757645852768) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023323630321834) (lf 6493947550754970746902) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 711647915559436422) (lf 14228168788) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7583703085) (lf 86868935229470) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300559) (lf 1022431475628900388) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523800679) (lf 122060555894810) (lf 8523800679) (lf 8523800679))) (node (node (lf 963857191810515078) (lf 125353251864622) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101716906541208) (lf 112156629106734) (lf 101716906541208) (lf 101716906541208)) (node (lf 121510330785941) (lf 140752723673156) (lf 121510330785941) (lf 121510330785941)) (node (lf 3178765) (lf 1153025970023153712) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 10604118046) (lf 1335331) (lf 1335331)) (node (lf 69823216672815) (lf 1035945568885194806) (lf 69823216672815) (lf 69823216672815)) (node (lf 139652943757518) (lf 6789149494732342476814) (lf 139652943757518) (lf 139652943757518)) (node (lf 3440955) (lf 1153040265150922822) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646725) (lf 3359091) (lf 1646725) (lf 1646725)) (node (lf 33538124898317) (lf 13825163342) (lf 33538124898317) (lf 33538124898317)) (node (lf 1663051) (lf 1022420478901846028) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 7674638250666331865110) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731956877) (lf 917509) (lf 9731956877) (lf 9731956877)) (node (lf 12550840499) (lf 94564040163372) (lf 12550840499) (lf 12550840499)) (node (lf 8781587041621250719886) (lf 1022421580829409328) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2089211) (lf 990896382632509476) (lf 2089211) (lf 2089211))) (node (node (lf 14563877013) (lf 138547391594550) (lf 14563877013) (lf 14563877013)) (node (lf 103916399583387) (lf 126450683084846) (lf 103916399583387) (lf 103916399583387)) (node (lf 12618104419557713788950) (lf 15235530972) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3326229) (lf 7674692312553558081592) (lf 3326229) (lf 3326229))) (node (node (lf 55528894341157) (lf 138550008840236) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441185969646010416) (lf 9298113878533520130106) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 59930162274341) (lf 999902480899211278) (lf 59930162274341) (lf 59930162274341)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (node (lf 56628003266595) (lf 116560312827956) (lf 56628003266595) (lf 56628003266595)) (node (lf 125907840311491) (lf 1144026463994773580) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876137) (lf 999881590580625428) (lf 1876137) (lf 1876137))) (node (node (lf 13624270987) (lf 3441023) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511117) (lf 139652339056726) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124497688531386380) (lf 1022418280415428628) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312605488510795824) (lf 7674737329858134196246) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161240211) (lf 963857190602063902) (lf 14161240211) (lf 14161240211)) (node (lf 103915996995733) (lf 8486457131592242069548) (lf 103915996995733) (lf 103915996995733)) (node (lf 941365585509941392) (lf 140754334187576) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1720444884832075838) (lf 999903582021468198) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1302559) (lf 117656670568534) (lf 1302559) (lf 1302559)) (node (lf 103916399665325) (lf 927840486801653812) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332287348761) (lf 1153024868095590412) (lf 53332287348761) (lf 53332287348761)) (node (lf 3309861) (lf 1153025970828460092) (lf 3309861) (lf 3309861)))) (node (node (node (lf 565253) (lf 3539291) (lf 565253) (lf 565253)) (node (lf 3825541157) (lf 15301640246) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821735768159698950) (lf 9298194957620464107604) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941731) (lf 1153022669609173012) (lf 1941731) (lf 1941731))) (node (node (lf 918828891447050372) (lf 12080701492) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637904994319) (lf 138553901154406) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117504253868195217548) (lf 1022413882771505178) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056403) (lf 990888685379911706) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 94566926385196) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 1035926877187244078) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 963886882651390098) (lf 140752723607612) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3416479) (lf 7010609521500759752752) (lf 3416479) (lf 3416479))) (node (node (lf 122606218043535) (lf 10603577374) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309023) (lf 9372080995515052818484) (lf 4228309023) (lf 4228309023)) (node (lf 12765696388194831515674) (lf 7674521152677973508110) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3473717) (lf 1153035866567475262) (lf 3473717) (lf 3473717)))) (node (node (node (lf 598033) (lf 3539303) (lf 598033) (lf 598033)) (node (lf 3959808043) (lf 113263388508236) (lf 3959808043) (lf 3959808043)) (node (lf 5973286981) (lf 9298194966416557129828) (lf 5973286981) (lf 5973286981)) (node (lf 7584194637) (lf 990876590483390486) (lf 7584194637) (lf 7584194637))) (node (node (lf 927828394254614662) (lf 1089626) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11879678120) (lf 927828391100006430) (lf 11879678120) (lf 11879678120)) (node (lf 131406606508239) (lf 846767996055027750) (lf 131406606508239) (lf 131406606508239)) (node (lf 7986798647) (lf 6789194542823244169252) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825410071) (lf 139646903238702) (lf 3825410071) (lf 3825410071)) (node (lf 33539064422427) (lf 1035941170838618158) (lf 33539064422427) (lf 33539064422427)) (node (lf 119311307415701) (lf 124809469542470) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293453) (lf 990900781484392496) (lf 3293453) (lf 3293453))) (node (node (lf 87650737709102135901454371) (lf 98967589650476) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12819316894) (lf 7516979254) (lf 12819316894) (lf 12819316894)) (node (lf 6510288977) (lf 7010555459613533536270) (lf 6510288977) (lf 6510288977)) (node (lf 3350935) (lf 990910679236673616) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384601) (lf 3506547) (lf 1384601) (lf 1384601)) (node (lf 33538124849165) (lf 138552290541646) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107553867) (lf 1022435872064864268) (lf 6107553867) (lf 6107553867)) (node (lf 7584211047) (lf 1153018271696814102) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940557) (lf 16912449541) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 1144008871808188460) (lf 12550824083) (lf 12550824083)) (node (lf 1712209) (lf 124809335144496) (lf 1712209) (lf 1712209)) (node (lf 14020088513050675347516) (lf 140752387866660) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 50031738740763) (lf 102263507779642) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150620029098) (lf 126451354222638) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 119311441748119) (lf 7674485122781442850828) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277079) (lf 7674701319752812838968) (lf 3277079) (lf 3277079))) (node (node (lf 88255274414894044026257412) (lf 12482723886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97322144410151951708749891) (lf 102262098313274) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076771388835266596) (lf 1153025967741452302) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260743))))) (node (node (node (node (node (lf 286727) (lf 3457357) (lf 286727) (lf 286727)) (node (lf 99517413531813) (lf 737326) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161600707) (lf 1135009369001164858) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 999913476015652878) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 125358553464916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 1022413881966198798) (lf 13758980235) (lf 13758980235)) (node (lf 7449927759) (lf 1153022669743390742) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812111379) (lf 17046741118) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286613) (lf 954857684640120876) (lf 33538930286613) (lf 33538930286613)) (node (lf 62128917192783) (lf 846777891659677752) (lf 62128917192783) (lf 62128917192783)) (node (lf 141304224653501) (lf 1153018272770555942) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10404369013426501148690) (lf 1135019265209892940) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1548349) (lf 963869282075590708) (lf 1548349) (lf 1548349)) (node (lf 122609976631447) (lf 1153003977374351372) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244315) (lf 1153029269094957112) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (node (lf 127004935774371) (lf 126455917625396) (lf 127004935774371) (lf 127004935774371)) (node (lf 8412634141899923931268) (lf 113257214591054) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 892971) (lf 7231862348601457147924) (lf 892971) (lf 892971))) (node (node (lf 9887652990688889487364) (lf 10604306462) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130303739076749) (lf 16912449626) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849485) (lf 1022435872601735188) (lf 121509793849485) (lf 121509793849485)) (node (lf 958563) (lf 999913476552523798) (lf 958563) (lf 958563))) (node (node (lf 10182981044251920580612) (lf 1035914784774340638) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103915996881045) (lf 1144008871808598060) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 1130511271226540092) (lf 5839167571) (lf 5839167571)) (node (lf 140203773386943) (lf 1153035864956862502) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228112407) (lf 9060614240) (lf 4228112407) (lf 4228112407)) (node (lf 1135011022429913260) (lf 1026919677798645812) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12691792317210304249880) (lf 122060555780108) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3309863) (lf 1153035866433257532) (lf 3309863) (lf 3309863)))) (node (node (node (lf 122887) (lf 3490145) (lf 122887) (lf 122887)) (node (lf 1384615) (lf 112162668904506) (lf 1384615) (lf 1384615)) (node (lf 127008023109831) (lf 126451354222682) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056431) (lf 999903580813508628) (lf 2056431) (lf 2056431))) (node (node (lf 81604190059559036492267526) (lf 12482723845) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122137102) (lf 774706000413687838) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 1022431474957811738) (lf 1695823) (lf 1695823)) (node (lf 137454121795762) (lf 1153024869035114522) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 118207768879251) (lf 102263507337262) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813353) (lf 7516635182) (lf 31339772813353) (lf 31339772813353)) (node (lf 12544308436063486623764) (lf 972881979761164350) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3383707) (lf 990895283926171696) (lf 3383707) (lf 3383707))) (node (node (lf 999903581552459926) (lf 113260301500446) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 34638576148527) (lf 1135019264605519926) (lf 34638576148527) (lf 34638576148527)) (node (lf 16913244364) (lf 6789095451536813932558) (lf 16913244364) (lf 16913244364)) (node (lf 3473719) (lf 140752253861950) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1187975) (lf 3375473) (lf 1187975) (lf 1187975)) (node (lf 12550774955) (lf 125358016593996) (lf 12550774955) (lf 12550774955)) (node (lf 1646791) (lf 1144052852273938544) (lf 1646791) (lf 1646791)) (node (lf 8389501005) (lf 7305658333195195957270) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957263) (lf 1106016) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 963857188119035934) (lf 1466419) (lf 1466419)) (node (lf 122609439694991) (lf 1022431475763118118) (lf 122609439694991) (lf 122609439694991)) (node (lf 1777849) (lf 1153018272636338212) (lf 1777849) (lf 1777849))) (node (node (lf 466969) (lf 102263507337270) (lf 466969) (lf 466969)) (node (lf 94905178115550791936065562) (lf 117653784674350) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 990909030104334484) (lf 140751447810128) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3260687) (lf 990910677089189936) (lf 3260687) (lf 3260687))) (node (node (lf 12013854883) (lf 116559775957036) (lf 12013854883) (lf 12013854883)) (node (lf 516157) (lf 7600977394952135344186) (lf 516157) (lf 516157)) (node (lf 811075) (lf 1153018271159943182) (lf 811075) (lf 811075)) (node (lf 3547567) (lf 140752254074968) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3440975) (lf 548875) (lf 548875)) (node (lf 8412526037914533249156) (lf 917550) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042054213) (lf 8412643151291691417676) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911015) (lf 122060555796494) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885902347) (lf 3441021) (lf 2885902347) (lf 2885902347)) (node (lf 97318390292621) (lf 139652204838996) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 1022424877082640398) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 1153024868766679062) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 86870344450078) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 9297996777246626889772) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192721) (lf 1022421581366280248) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153060609606910140) (lf 1153022670817132582) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 102815008776331) (lf 1135020364721520718) (lf 102815008776331) (lf 102815008776331)) (node (lf 33539064504365) (lf 837768494254080052) (lf 33539064504365) (lf 33539064504365)) (node (lf 999917878962176150) (lf 6789194529629104635916) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3244321) (lf 1153035866164822072) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 3277145) (lf 1335443) (lf 1335443)) (node (lf 126455112851590) (lf 12482723894) (lf 126455112851590) (lf 126455112851590)) (node (lf 1630279) (lf 1135020364117311566) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 6936768486617095995412) (lf 909355) (lf 909355))) (node (node (lf 95117487743115) (lf 376837) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707655931444491223180) (lf 917600) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301325) (lf 1130494776001740822) (lf 121510062301325) (lf 121510062301325)) (node (lf 974931) (lf 140752253534230) (lf 974931) (lf 974931))) (node (node (lf 117110136283283) (lf 94567060062252) (lf 117110136283283) (lf 117110136283283)) (node (lf 846776247694688404) (lf 9371981911925203976236) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6107586627) (lf 1022431477239513148) (lf 6107586627) (lf 6107586627)) (node (lf 9445881521099197104318) (lf 6936804530807277813808) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 87421577519247) (lf 139646433230855) (lf 87421577519247) (lf 87421577519247)) (node (lf 138551150149804) (lf 1026919678603984948) (lf 138551150149804) (lf 138551150149804)) (node (lf 14564368585) (lf 1153002877996924942) (lf 14564368585) (lf 14564368585)) (node (lf 3522861) (lf 140752388063292) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1171591) (lf 3424613) (lf 1171591) (lf 1171591)) (node (lf 12416589993) (lf 12482986042) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489772093574) (lf 1135032458745249888) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859755) (lf 122060555845652) (lf 1859755) (lf 1859755))) (node (node (lf 113809185431691) (lf 13691314252) (lf 113809185431691) (lf 113809185431691)) (node (lf 62125695688749) (lf 927828389891784734) (lf 62125695688749) (lf 62125695688749)) (node (lf 12322920481182758551566) (lf 846766896543399972) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7852564565) (lf 1153030366593335322) (lf 7852564565) (lf 7852564565))) (node (node (lf 7895918115861830975622) (lf 117656670355502) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11511025036863824265240) (lf 102262098051118) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311307530437) (lf 1022431477776384068) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260681) (lf 7969849220534656024624) (lf 3260681) (lf 3260681))) (node (node (lf 794649) (lf 10603986974) (lf 794649) (lf 794649)) (node (lf 69823216705583) (lf 1135020364117164086) (lf 69823216705583) (lf 69823216705583)) (node (lf 122609976598687) (lf 999883789201260558) (lf 122609976598687) (lf 122609976598687)) (node (lf 3309881) (lf 990906280384790596) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1187973) (lf 3482023) (lf 1187973) (lf 1187973)) (node (lf 1417261) (lf 139651667968076) (lf 1417261) (lf 1417261)) (node (lf 14564335817) (lf 1022407284762116108) (lf 14564335817) (lf 14564335817)) (node (lf 15906676941) (lf 6789194535126662774806) (lf 15906676941) (lf 15906676941))) (node (node (lf 401425) (lf 15435874309) (lf 401425) (lf 401425)) (node (lf 3959873587) (lf 1134993975838375966) (lf 3959873587) (lf 3959873587)) (node (lf 131406606491791) (lf 846773493613166640) (lf 131406606491791) (lf 131406606491791)) (node (lf 1007707) (lf 990895283120865316) (lf 1007707) (lf 1007707))) (node (node (lf 12416393367) (lf 8926265398) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559963) (lf 126450683035694) (lf 105016045559963) (lf 105016045559963)) (node (lf 65426915254343) (lf 122060287008856) (lf 65426915254343) (lf 65426915254343)) (node (lf 3227925) (lf 140752253747248) (lf 3227925) (lf 3227925))) (node (node (lf 29140078370853) (lf 125355869110316) (lf 29140078370853) (lf 29140078370853)) (node (lf 499769) (lf 927843785336537146) (lf 499769) (lf 499769)) (node (lf 1859779) (lf 1153022669206519822) (lf 1859779) (lf 1859779)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 102266661453876) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 9298185946023162839116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892553) (lf 6789077440436839301140) (lf 1892553) (lf 1892553))) (node (node (lf 13624254603) (lf 3359103) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511141) (lf 126458199326806) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 140754333843470) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654017630414) (lf 1153025968278323222) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 12013723795) (lf 918821194328277022) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 918828889500385324) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912858316945) (lf 1022435875017654328) (lf 114912858316945) (lf 114912858316945)) (node (lf 1720444884832141422) (lf 1153024869840420902) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 102265185853578) (lf 116557158940756) (lf 102265185853578) (lf 102265185853578)) (node (lf 8389107765) (lf 918833286473154612) (lf 8389107765) (lf 8389107765)) (node (lf 1777753) (lf 7674674273965792755724) (lf 1777753) (lf 1777753)) (node (lf 3195173) (lf 140752388030520) (lf 3195173) (lf 3195173)))) (node (node (node (lf 106501) (lf 3440987) (lf 106501) (lf 106501)) (node (lf 3288670247) (lf 14362001462) (lf 3288670247) (lf 3288670247)) (node (lf 98531217785703672605851654) (lf 116555749474388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 614443) (lf 1153018271562596372) (lf 614443) (lf 614443))) (node (node (lf 774698310208405636) (lf 12080021509) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189349391) (lf 138553766936676) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886822541) (lf 1022431474689376278) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 6936768489915630878746) (lf 679987) (lf 679987))) (node (node (lf 7822230218758660702340) (lf 954857687928700972) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772698647) (lf 927840484519739438) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916691) (lf 120958896332860) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 990893084902883376) (lf 3162371) (lf 3162371))) (node (node (lf 122606218076303) (lf 139646903238768) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341791) (lf 9298194940028278063156) (lf 4228341791) (lf 4228341791)) (node (lf 1558312547387064346) (lf 6789077437138304417806) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3457327) (lf 7969930293024530235454) (lf 3457327) (lf 3457327)))) (node (node (node (lf 335879) (lf 3408231) (lf 335879) (lf 335879)) (node (lf 3154485291) (lf 12483166266) (lf 3154485291) (lf 3154485291)) (node (lf 5436416071) (lf 138546787516512) (lf 5436416071) (lf 5436416071)) (node (lf 1941613) (lf 6789095455934860443670) (lf 1941613) (lf 1941613))) (node (node (lf 7600770206283894702214) (lf 14362001413) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7583703081) (lf 1134993975837900830) (lf 7583703081) (lf 7583703081)) (node (lf 122609573945543) (lf 1022435873675477028) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523800663) (lf 140752253567002) (lf 8523800663) (lf 8523800663))) (node (node (lf 1253401) (lf 126452897726510) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 1135019264605519918) (lf 1531963) (lf 1531963)) (node (lf 117112149942421) (lf 1022431477910601798) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 990899681972748336) (lf 3195149) (lf 3195149))) (node (node (lf 2617548835) (lf 138549069316126) (lf 2617548835) (lf 2617548835)) (node (lf 69823216672799) (lf 117655261069366) (lf 69823216672799) (lf 69823216672799)) (node (lf 122609909481630) (lf 990883187016384526) (lf 122609909481630) (lf 122609909481630)) (node (lf 3473723) (lf 122060556255302) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253521) (lf 3391859) (lf 1253521) (lf 1253521)) (node (lf 33538393350181) (lf 13825212494) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302231115) (lf 1130506869958737932) (lf 5302231115) (lf 5302231115)) (node (lf 15906480301) (lf 7969786155846221561878) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456911) (lf 1089648) (lf 11879456911) (lf 11879456911)) (node (lf 12148170915) (lf 94564442816556) (lf 12148170915) (lf 12148170915)) (node (lf 8781650092566125297806) (lf 1022424879364341808) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056379) (lf 990906278237306916) (lf 2056379) (lf 2056379))) (node (node (lf 14564139161) (lf 138547525812278) (lf 14564139161) (lf 14564139161)) (node (lf 105015911276715) (lf 7516979246) (lf 105015911276715) (lf 105015911276715)) (node (lf 12618104419007622332438) (lf 17181728988) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162391) (lf 7969840217733447778360) (lf 3162391) (lf 3162391))) (node (node (lf 88253503491431971867082756) (lf 139649520484396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 8412679170193105797178) (lf 1597507) (lf 1597507)) (node (lf 64328208785445) (lf 1153024868229808142) (lf 64328208785445) (lf 64328208785445)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 117659824472116) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182403) (lf 954876377143345230) (lf 125908377182403) (lf 125908377182403)) (node (lf 126459139653800) (lf 1153003977911222292) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 11476885643) (lf 3473791) (lf 11476885643) (lf 11476885643)) (node (lf 130304812916909) (lf 786522) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510062301387) (lf 846758100450377748) (lf 121510062301387) (lf 121510062301387)) (node (lf 13577312605488510795824) (lf 990900779739562006) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7748434236364146507923) (lf 86870344810526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 963864885774172204) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912791199888) (lf 855787289937690684) (lf 114912791199888) (lf 114912791199888)) (node (lf 14093884496544902529086) (lf 1153025969352065062) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2080595991) (lf 8926265434) (lf 2080595991) (lf 2080595991)) (node (lf 139100906021045) (lf 954862083492184116) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332287332425) (lf 1153030365653811212) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326245) (lf 1153029269363392572) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1155205) (lf 3318163) (lf 1155205) (lf 1155205)) (node (lf 3825606697) (lf 15435874358) (lf 3825606697) (lf 3825606697)) (node (lf 118211393167559) (lf 1135023662652325972) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056429) (lf 7010609506107596963860) (lf 2056429) (lf 2056429))) (node (node (lf 918828891648401540) (lf 442373) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637770743823) (lf 139653412798566) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707800064226900869260) (lf 846761398985261082) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056371) (lf 999895884634652698) (lf 2056371) (lf 2056371))) (node (node (lf 47832447049751) (lf 1135001673023848492) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 1135006070465789998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 140750105829436) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 7231970450385677025328) (lf 3449251) (lf 3449251))) (node (node (lf 122608365592727) (lf 98966650126366) (lf 122608365592727) (lf 122608365592727)) (node (lf 8523341879) (lf 927843783054671926) (lf 8523341879) (lf 8523341879)) (node (lf 139103053717709) (lf 990874390923231246) (lf 139103053717709) (lf 139103053717709)) (node (lf 3522869) (lf 990910678028714046) (lf 3522869) (lf 3522869)))) (node (node (node (lf 335897) (lf 3359083) (lf 335897) (lf 335897)) (node (lf 3154468875) (lf 116561923440716) (lf 3154468875) (lf 3154468875)) (node (lf 5973352521) (lf 9371981942711529554020) (lf 5973352521) (lf 5973352521)) (node (lf 7584194605) (lf 999883789738131478) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187857) (lf 1106010) (lf 1187857) (lf 1187857)) (node (lf 97318323159184) (lf 927828392173748254) (lf 97318323159184) (lf 97318323159184)) (node (lf 122609573945487) (lf 1022420480646676518) (lf 122609573945487) (lf 122609573945487)) (node (lf 7986667575) (lf 6936768495413189017636) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893719) (lf 98964972421172) (lf 5972893719) (lf 5972893719)) (node (lf 32439015923739) (lf 113257214492718) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510330671253) (lf 1022435876628267088) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326221) (lf 1153030368069730352) (lf 3326221) (lf 3326221))) (node (node (lf 11208532131) (lf 11543167020) (lf 11208532131) (lf 11208532131)) (node (lf 17047216314) (lf 138546787385398) (lf 17047216314) (lf 17047216314)) (node (lf 193520556769360) (lf 7674638246268285353998) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375425) (lf 122060556337232) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1646745) (lf 3539315) (lf 1646745) (lf 1646745)) (node (lf 59926403915789) (lf 139651802185806) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107521091) (lf 140752723214348) (lf 6107521091) (lf 6107521091)) (node (lf 8523751535) (lf 7010591492808599076886) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027202705) (lf 16912523388) (lf 14027202705) (lf 14027202705)) (node (lf 837768498751226002) (lf 810742497369554988) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53331750412365) (lf 140749300326448) (lf 53331750412365) (lf 53331750412365)) (node (lf 1711436586065756220) (lf 6789194543922755797030) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 50031738707987) (lf 1135009369605242938) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150620029082) (lf 1135033558256893998) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610110881991) (lf 1152999579327774732) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293463) (lf 7969849224932702535736) (lf 3293463) (lf 3293463))) (node (node (lf 88255274414894044227608580) (lf 13690830894) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13356277955) (lf 1135009369000984634) (lf 13356277955) (lf 13356277955)) (node (lf 15906676933) (lf 999906878945787918) (lf 15906676933) (lf 15906676933)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p35888 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16928abc8290eef22143bb515590b620e243bc88d10ee1ae28a1c1d322861dea2d3c5a7024e20ac3b6c8870ed9169e22e85a6a2a745043a54d1d9a3a0fcc6825151820a050a828c6f520a11d5e0b8814c831306243ab514f85d60bbc5c4514d867e22743e2c8830f89452e3688879910621e435c482d910220b28a4c78b228f22143b05145905a450e440878e902f205c8a0c8870ead44fe3ab88870ef144f63cb874aa277216c3de51398b4e1d3e032874f105d206640c874ca26f117c0b485dd0b4e14544168819910220623ccc8810f3144d607c80829feb3fd41fa513382ee020a0cbc5a90b8906560cb8029032944c67fd86cb0c4a1bea2dec3650fb616f2897c66907321c02896c2fd05f6431a895c6ef05de05f480b85b70fb71f6c3f3883ca2531bd4348872aa24f1bc41e590eca2131b7c884512584b209840fb471d8dde0ee438e48239106208a891c8491025448607f8082a23f1f9c3ed509b8f8e216e437885a8c7318e484d87d6a12f1bc41e59096a23b0b34162511b8de20bbc1e48360912f225c3e887198dda1c643588360a233409444451118de20ecc84b50398de20edc0be911106c618dc81c51178a5616d288ac6f102fa16e2889c0ff0a4602041725111876e3fe2852c65f2149443e4468842a21b2224405c89910151ede2f287b6a2171b543428716a21304fc1a051078866182285ec8472179441624184ba8f0722143c151038e9e01923e7c83f0f9d440629585748e8f1d1c3d450ff8cfe1c5a431c8630c7143f637586d70e351cf639e888aa1f7140434f50998dde225c44d87470e7a222441a90990c4a1c02855c6ef08f6199c85550f9884612ea87bc6ef108e42f441987170e8e1a9444486faa1eb226441950bd8dde16e42db862d217943ce376871ca1e31a2c38e501d8dee4072877c88b111a1f82876c6d90e35211e375889711361d1c39e8889106a43b23a1c743108d43b62dc85b70c4a1aa437d50eb822a0552874c67f21cf1b6438b50e58b3215d286ac66921aa1c5a871c5350a6e00d2170c6f707b61cc216ec2e100f20b72870c68d0dda1b641ea8718a1bf122c2448034a1bb1ee486dc6ed0daa1a1438c460d8bca183286cc5ed0d26111c30950d7890642ba86ac7b90e0108ae2f685f10455434e24e909110021acc42fc74710be18e2430c6390586218444687b290771d0c41d50d18cce433e37690cb0df6433644487471066225c80c50cb88fa1a2c37686a50d521c5c28f85b4a193223441a50c7890e121401a451f8a3e20d2862c0310325102636380a10812047401a50c3874219d415650c185aa1a6a85fd0a1113942f63578716a17717bc2f88034a1731b5c38b480790de201a85bc4fd09ed42d634d90b39116223443450b19fe6219a857c67720d142b623d86ed2157226c39e8835112e1d1c44486fb0d5216d2854c67f214f1bb438c50a585aa1a7a842c66f0ca91f4e2f5867120d11ee684488968e8b1d143dc473f8dda1c7c44e873f0f8a226c39e87d304ba0bbc842836121470fb419e47b58f6a42864418858a13f09741614ffd9ffa18e23dbc4330c191d062f2867b0c921c6444b889d113e1d1c39f874110ce21643db860d05860b1c2178627018213cc27e869ea13b03ec17150858e3e4214161509b90de218a84cc6ef0b6a1aa437f509785de0d8284ac6270c6e1a7c15b84cea127097417783688e2f1bb438b50918b6a1274847c83311322002846c25d05a20b0a845c83321132264444508790de1eda842c7b710de227a841c0650f9a1d3e432874ea1030ffc225460f80a6183c115507f808609040ef820ea0fb014c1218228816f00fc14e80b6a0f71db40c4c8870f19061e0c4800b030d41e608981110d8d41de17a837ca0eb15e43635073823a153c29e5071808205cc041506f83be0832836c055080a120c224506b8cde187a834c6f704ce1952833c17708e64182832c69320c7120c32a505b80a6416a830c053048a020a82fc10f0265417608781730265416e11680330899416623184d70a41415e02a84670105415630a820ea0a700fc82350518dee0f82827c5ed209b1bd4363504b854640fa824c32106a9411e08783250265411681f80b9208719dc156504186de064281fc03f016d1e5e4438796a07b090402981df04591fde44287f68e071d1c4448702a0771bac3e887d90e8e1d0c444883b0b6e16e435486250e0540e635b85baa06f1bcc336870ea06b1bb436c83d70e3d40ce2388082a06340c438188890e8e1f4443a83610c661ae2818c6230c4e1ae41b0902f90f2220c3ea502d821a04e2815c0770b6540a621790278a4e16642b9502591321f42811c6ed05de1b641b4900b0e31405680a85de8a3f1cf444d45198a3201ec28f5021888200d280fc2f5065d40761c086430e25406e3bd88810ec94066376868b08fa1c5c35785b48fcb1d143f2501782fa0da280acff31081404e380862706c14046104900f8bd6108c302500d8d9a19a41cd86fca0070d8c3559002a017226c804c88d0fa5401e1758360a00b13fc2ef500386ca189c37e50018dda20cc41a87470e7a222444d86fb0c421c5a7ffc17d04ba16dc35b83689ffb22344304ffb8dde14a42da4ff98dde05f41b24ff7859a1a341e183f50e323fd63ef8ff39132225a7f8c74311413fbe23b843309993fb603b807d05c9) (ReplayFast.packedGroup 6 0x42b60dc8192a12b00dc8b545bd8de216f2849c68f212942463779090a0e71bac86a473f879e1cfa82ac24b20a93ffe1e68ffea0271bac8094ff984b23fe204ec04f013941262f591a8a08f0f2489550458dd644c2811c03f2089400e37590029fef1bb47fb501781e244da803c6db220d3fbe32d90ac91331bc480b488d8796408a443c6871fdd204e24f8812910b1bb48d548838de2401a440c04922a121fe2f2916090fb1bb48bd487b8076449243ac6ef222d21be375912e90db05bc1aa4865878e424a431c6ed21d921562bc9072909b05cc8234849849641221b2c6f106c917e62f185f8824b00e409246098bca18220fec03b03f907e601d81f883f700ec0fd41f7807607da20ac03d0829104e01e8412882f00f420b40ab806e02aa053c037014d02a601b80a8815b00dc0564145809205120a1c049028505060248140825300e409440c7808e031a064c0470191032e02380ca8447012c111422580960892110c04b0441106601e841883ff00ec0ff412b807204aa093c039024d10de02684368873013421c4435809a10d221ec04d087910ee026843a8e371bb438d460b8bca182a0eec88d03b9200e4468802907f2234426475191321d4240dc89910a91f0644c87c0802f219400b47f190ca1fc23d2c8650f491e6e432879a8eb721943ad476790ca1d9a3fec86510351fee43287fc8fdf22043f747a391021e8a3bdc8810ef51dbe440876e8fcf22043fd47c98fce1f223dfc7e70f7d1ebe3f387ae904f2124413480990922022418c86f10c5207e437886c87fb220c1fe47bb91061eea3fac883103d1f763ee87f4903b1f7441847ff8fba20723f6c7dd0ffd1e9e41f87a68f3b20fc3ce4739910e1ce23f4c8870fd91e1644387848e6f221439b47a1910a1e8235cc87f0d711e4e43e86b88ea721ec35c475190ea1ae21fec7e907f907763c981dc80cb1d4c032474b8ea201923a4c74b00c91cee3a48064802f1cec00b47398e72005a41ac3d102fa0d8c35b86ed06ca18dc358862f214e226c44688350b7543c637690f086c31bc41b043698de20da21b1c6f106c50d9e37883668df71bac37d47018dd61c022dcc6ef0b7116d637785b48b6f1bbc2db45bb8dde16ea2fdc5e30bf517f62f185fca35f013c8d7475780a21d5a307c2430c1d02de07d80b6a103015484050c384ce430a875c05121d5470634590b8a0ef1bdc83b506f848241ba82ec04120b9417e020905ea0a705cc829422980a608a2116c053045908c60298230889b0154226445180aa1142225c0550895112602a8448889f0154227472d8dea1cb2395c6f50e551cbe37a872e8e531bd439447318dea1cc2117c053045d0836021820c870b1bdc1c247118de61c4205ec03f017902e601f80b883d717c40f5440b8bde102a09cc041027104d602081348267010409940d9809e036206ec04f01b9184e2f68612a05b0104816414f80a2053a0a8c05102a10556028815482a701440a940db809e036a06ac04f01a9035e02780d6817700fc05d40bf807e02fa09bc041026d0536028814c8277010409d420b8086082a109c0430425083e021820e8423010c1084427808a109a212c045084910ae022842a88530114214442d808a10b21bec6f706f90dfe37b837e87031bdc1c043838dee0e0a806c6eb201918162f586048e271bcc389470f8de61c3a386c6f30e19464e02191928457014c1154ff9872605f481d8ff8a37f09ec13b8d8a8e6f1cdc00b409d81aa026c04e865496632cc416882d515f52cc65c082cd166146f622685ef080e1b1a8ddc6c7023e46ca8dcc64f04da09ac36391b78a7214ec01a51b59f4e17747d551b38c9e46ca2d3c165007a169a8d9c64d014642ea8d8cf011e5e0cdc7384ff19ef60fcc7a5481389a6146a38fc6ed0d16133c38f8ff1102546be04e80d6a35b19940fa8284a33b467402a8592a3571a2436a871ea35317c4327820f055d31762f185e518b9469e23b84ff099d46961f98f96a34737f415d8f1ea34316a4374519f8b52164a8cec5930b1e101c225519b8a6615928ccc5ad0b21465e2a986c6a32b16b42c9519380d6009410751918042008c0c9518f93ae073455847038dd61c0a8c6c5e50d121b748c6510f84ba42261e790889117443c445518d843e182a844c68d0fa31bac84447478e8e1f428c5c7b50585462636486610dfb1bac37e50dd878a43723dec7bd0f5b21bc3d651879de2390c1848f7aa30b11f47fd51838082010c80f50318dbe40c28c0c783030545fe12e91108dff1bac37f500784ba401a8bec28d0ca945ee29585b6a1131bf444bd089112d204643788108e071c0c3e85179912a1f941fa50dd8dd6437437e45a78a82169a8bbc57b0d8d21460fa8850909f07d4427517585fe1b1a8b9d09b22dd214633285e30da20e5417483450bf60c3c428886f0f7945c612c838b2221213e36885e30cca0b3412b83950bf60a143d5c84f11061eaa8b3c2cd22cd45be1748345067945b684387d6a05f40bc35c47b191321ec28a9d15300c945ae0329153015945a681287dea2cf095c16148339066226442085dea11f423c24c485990b2220c40751658b5216328b1c86f10a11d8602388850ec203228b0c6850c111d36440874d00c9206640c8064a27b019489e81f6a2bf213c441888ea2bb05bc041515b8afe160c0e55159a28a)) (q (ReplayFast.packedGroup 6 0xb5416c82d105961ca4325863b26c64d962388520a6c701dc07e936526c6021c6cc8d9d13b62124157536581f2384a9b1c0fd091e031c3b19141015a36aa99ad137266a4d6c7b84761811a1d829b0c55b26bf41e409a53158cb64c5299acf7103a2073416e826f266a4d7612882e2a66b03ec07b8fe31b56384c283850b010e4cd4064535b81fe148404082e2a6b3196c9abc6cd072e1bf29aac6750e25128625084b10ca94d4e11e803b00920574881535182ca04142b88144a69f153c363534d89b603629a5c11b01260dcc0cc53498c0610a29a3c11b0d8d4d160828126a687078c1075341863e04ca3b9c24104511d762ae813480bb018402e806303ee1e743b9875d024a002c053533f8b06054299ec56b0b654cee0878134a67303e428e5337820e049a99ad32501554cce26b858b08914cc604980b8a65f027c0c9532d844a1e843ca532b8f3a1dca994c3ff224a18542145327810e03240549325a2821d8a991c12525ca050a990c55b02694c7e04880f501ad1c667f990250e314c7637886ad10621f5c44f87188d5b1ab435a931ba14e4c668058360a04346dc97e858d0296408298bc249041d4c5685a86faa627437c971531184960832987c1a502b64c0c08487650ef6050a657c60308592e460258049195d2c0e5c8838b16052c3e1ca8389161d2c2e585839918054c368718564a6170a5481f53098c42429a983d02f11051ac63588360a60b04240a05303811a0322980c039007a00ec713505181ee414404e52ff9ece17747b052fda36e163a43fc6d521b642fc43f52fb84ba0b12892c46122494be60eb81f6a5ef0a6410652f587120e544f052f385ea4bc61f2837ea5df19a438052ed8dee0bd41c1864f0d8d4bae0ba813aa5d3099c1c052e7824a4b963b68778a5c71a4c32a52e1881600d296fc09303254b7604c8192a5b71a3485352d9873e0bd4387864307054b261de92c8a5af0e04325872aa54b198c95252d5814e4b4e3ad8770a5a30bac1c48362a59f01dc17152c7a2064b1a966d1570b4547c68f8870ea59714f40168192a59304fc36f92bea58f20bc2d152c58cea0e843874817902e02aa961c115029d4b060d08dfca57f0d14174833ea4fb0f0412b927ca00705f41db900297d72fbc27f8beaa0070e3480152bd87ba1caa62bc1cd18ad4aee33a870ea57307b4206860486d320f441d911f11420da295bc1f50da217ea1b4c3d121e61c6c31786b106d14ad61ec92b0a5670e4444152b18d1a43ca957c68d01820b12956c6cb0dfd22661e6825d11314aae31386fca55305f41b3430f83ea0c3a58bc667162d2ca6330866916514a9e29485b6a54b10442fe52a384120cba950c2f5237241da94fc3730d8d4a760e68aaea53711ec88a52998df61ee438d5297856612d43025295a3720e0a91dc4830d2648ea949c6310b694a460488034a51f05b40a6528d843e0b0a58bc669162d4a2e85f918ca5130bd41bf5287908e1c6a901c075240544ae347912aa50b09b41c0528387920bbc0be83690c6e4452940c2090c0949fe36686fea4fb031434782c4a4f71d4444452798d6620c293bc74d0ec949d610f8f1ea1cb149c87252738ca60ac2938c47d018a1a3c267526f85de0d8a936d03b06c549ae0b8815297bb18ec3954ad595aa07345ee44098e4610248345269859a0fd2933c5330ac5499603b8522a4c70bd4195526186de065292fceab034a382a92ec2a50ca9496e10492598ce2181292bc66f0851495631286faa4a70e7c3895251871609641b2524f84ce0df2926c2f50d8d206640c8512a49720ec450871aa493226c39e86faa48f198436486faa48b026c06e524384ce41da920c26b247f09b4871523d812a40fa917c529245d48ee22384f0a473100c21252378d221ca291ac66907321bf2800d0010b6a189431686fb0f721c5a919c6d310f148be3659045200216d444d922ea4633fcc2da922f8c5a1c5a916c02b05fd48ae41d85b6a4531ee437e522783c6082a912c3ff089147368ec84ff239a224a911c5330ac148860cf8e96a43f109c2b0521d848e08a290dc8930df548660b98354a42f079c1145215a0f20c640995213a19216d2908c6cb23b1483e20987dd00c9483644d90c92309482e336870ca40716ac040807f00f614cc82b846d2405482643b889a8f2720ec3c9520781320352902c4730dd1480e2b28591021a0532900c39f07b947fe08a91fd82de05328fdc2530c3d47e63258380a3ef093c1aa474b8e961e9c11051f58ae6208c41b51f382e604ca0c8c2ff005606428f8c63d0d8d47be04c80dca3db41e409951a5a34a3dc28b0c66322c147ae2a190d4a3d3082419451e79d2e15c47e151e58cd21bf2822d0c90e7a41128f1c7390ec547862d686e8a1f319bc87c51df8ce61c328eec09901ad476e2e1870ca3b3199c37d488789fe221a8ebc6672396475684586faa3a7204441c51d18ce61c3a8e7c6730b7e1c328e6c7430bbd472e29591c988f616d28e3c5bf085147160d38dc2a387094430f51ab88fa16d22a1c5430fea20da8d4c115029945ee23d85b8a2d7164c2c6853b0299458620885f8a2a309741b451378d2a1ca2407c80f2263208c2b9512f81ee036a895c257106113ce32484f2a24b0ffc22651179ffa215a883c83b0b6943b639b873aa1ab11ec7fd47418dda1d02869c6ef21a5) (q (ReplayFast.packedGroup 6 0x33fc36382e705ea21dc4fc8869072a3d2c1b593b90cf61caa9fac1230e66284a9f4c12314264fa42e893f0a7d3048c5098a0727d24fce1ed93f1937a073450453e9a1821cc439693e90d2a1ccc5008a09142211f4283865b0df6224444988110e8613342ef842f0b2e16329f7c02f04514fb636f89faa7d705bc0a953e98cf61cc29f3c81b11114f9644893e3903e1a629f0c07702994f7e223858c8247048c50453bf8ce20ac29d8c4770999250e27e869882474ec433f871711361cf44a18a11113e207c40393b9024627fc285865d0d3e0b2c16a89db0cea099c15880a5277e1272091c67f0e2e227c40f889b21921cf44a18a112772227437690c1116222d437b867327ba280c50385290b6a16dc318817b10f20b9c0918599252a28129eec5bf0e2541962f69064a1db447c45190a68a8f19f49db41238dda048c44d90c9113a1fd450490c1116622bc0e78a070a5216d42a385b70c62120423f8107024a21e43b589fb05e21cda091c8a10e86226c864889d0fea227c40f867f0dda282486088b3115e281c29485df0b6a151c0e781d10a1a1894318848108fe048c34d887905ae0bb487653db85ba0b547a553d9a14e18bc1b053d785aa0a121afc63306be21da3a9c8310ea548e691c842507fe16329ead1631071214e2fc84991012214a9e9c24d04254f46236842ca79f47cc37450c1a18228229e6c46d084d4f2e33f83b9263943068608a110d961b243668a03141627e450793cd279627fa9e6c65b202218544ed8a0d10de0b5433e90b4a797430450886c90d9a27e45038a0f0cb6282c35491c908f6142c41c883b100e224c24c886f081a496c4ed53c9881a12629e3d1ab250320ec4498700a183430450992810c7619cc33a89ff13b6283c28587330e520b7416a8f650a32174c9e2c1cd13794a068608a130e664a049d7d335141d4a068608a130e661c3438789fb275e280435481cd137a17445038a0508fa16d441c883d1022447c9e289f9073e0e8c94089fca78b430450987330da61b445018a0b239e18544ff888714194ebe8608a130e661aa434a91370ba6173439589bd140a0ec4503813f278a1f5441b93af2506280c4fe86d3073e27e29e2c6ab0d4a1aa43e28823067e15d41a185970dd145a68b483f4a573201c3d6849925720a129e1c80910e14f0616a83f4a50345c44ed50c1a1821a943548a07239220ec4509280a77f11ec50353bd8cfe19749ddc50b0d314e9e12c8360a183430444d86a5250343fc50750c193fe43248608a032776281a860d0c913fe1a9435486cb0d9e1b4c5088a0b13f219cc50390c10b6a4a04312862d13b6283c9d38716a5b309644ed50c193fe1b3c50586cb142219cc36989f92012432435586a90b6a16dc31b86250c5a05ec9df84b5218240dc96c8387277943064ff86cb142219cc36989f90d9e282c35287090e2e283c44f881f278243044ed53c184120ad4165869aa77f1aac3898387073e4ef64fe83b906c14eee39e90090d524ef450893af0ce61c4c1c391cf0de61aac35288b1116a4eec50789fd077219fc38d8361113e189c12c881f13b60e8c4fc86d1141617ac21186e10c0a1a642b48203054613f483c90c709814ef64a18a0ea7771a943548a0f0cfe1c5c44f889b103e43249d791c913fe19cc38993b98742276c9dbc65f21814ece1df89faa75f16d42df847b13fd48fe3629387247e0e0a808c67720214eb620d840aa74f0b549d2d3b5113d4b861938568a1ef0bd480f832902e604d25a6c6030ac92d2e41f8868967b3fcc85349439286476432d87010d9a4e949d789f8967719fc7f7871695f3157c19849439286196c9cf8af916952ce63d78872966f19bc25d84c301fa187430d8082966b0ad4158820104d200d257cc9430cb61c0437d86c90d9a27fc59a8af908464e9a57ccb4d07262be259ac9f9166a108c5054b358cee4a0450549438cb619fc9d693b30e020e1c37d86a50d921b3459d8b351286250430a84230cde187459e86051672433c87b8717166e05ec44f8483270e216c40f820b0c121a6413387d3085e13f41c1938b0d8a0bf405992e0a76b207c34d53b38cb64ebc38053b18db227ea9d7c38705ea0e644fd89db0db20efc133838302f64a1c50353ad8cb64e7c50153ab8d9a0e4437e53a9a1621c5a9d3c9f914164e9c3379280a74f27f41c989daa74b0e344fe53a38846159a5a5cb4b27430e3438052a18dee4a829cfc6cb0df54e7642e87c90681485e30c92170c251d5e9ca8756a5fb146429180f909f5051e0178029028e4bf29cdc30903ed4b8e226844920da4b8a9ccc16f272f05449cac119022e1b1a9c9c09101ea03529c8c4350ed31fb43b4538f8a824e360828128a71718ec32484bea713184c30f44c5898a190425e44b98972129c32a538785f609ac1c15063885210943379062a70b1ddc0a0819d01a94e0e01b80ed0e754e063a4876d024d4dfe321865309814df6017802b03314dee238852283e707cc20b44f98fda1e02279c4f309f14de63488730978b0f0c1da83bb17894dde2ee8fe8a6eb020403d82e28ebf104c3ee875ea6e703fc291537181fa14829b7c4a10a454b3e03e92cea6db05040088220a6d703dc9ae536988ce113a9b1c63b0c92130299ad363266a0b4489b8fe30a0e28029b3c08100f214829b1d33507e60fc40e691370a32) (ReplayFast.packedGroup 6 0x534634a8730a99f0e241da8882a99b0ee412c8718a997173489b54c98db20efc1a28ff5214d531e1d19354a98b100c21544e589ca13b432a54c383664b0aa60c57102850a26083830902490a0e1418627051145160e991450b4152fe0b88581029d01ee227845100f600b406c532182ea4c82a5ec4eb089140ae03d902aa97700ac06a54b98a6616a42b254b7a5ca049a83dc1d320f6049aa57c46109d64892819c0ff206552b601e845d2205529604680c6993b270c1e789bc8bc319d42f08713295a00a464e94af294a04bc2e154b5855a0acc07d80b8a95f193c2f585f1294602e403c80fb041e0ab2a52c6750bc21c3c36194a5295a327401485eb0bda02e4a53c07b00f2187aa52d4a52945327633a85e10e1e1c4ca57864f193a0ab4a53945c993b1b8c64e548198f6177463e4c9d8d860caca5184af193a288c3709480a95f19d42f087130b7e1c3c32686c30bd617b4371942902760ca4103861f08e211b425f8299291152b633a85e10e2652bc2df94ad285204d2a56c6750bc21c3ca5794ad294e193ca4785eb2946464c05990baa95b193ca4782ad056602cc85d806b295952be33a85e10e2617ac2f794af08da471aa59c099217552be33a85e10e1e1c4ca5785c2a963038c9874cc999921774663542ba8ea50aaa51c64f294552be36085eb0bda1b8c3708565295e093430f807b05c65222a57c6c3065250a409953f38a524fcaa56c06705c55206a4083ef295734542ee8d16993b0a643718c9999323334684830b193952a60718c90a94f1b0ca52c6e30655528e1599487056152862ad8ca0a93f125c07680aca93b0c1c0b18124a9370564a4cc1050281525e2379372a92b207c41c549386164be2a48c16902c2329aa47c043007e0acaa41c64f0d8617ac2f882b1055a50b4a41548d81d2522e04480a6a913522468483f119d952261f783f319e1521e2f585f1262d521623591c7a38e109aa41c32b041d32860b6810d02693266a418ca1060a3262a41c30706123342a40cd2f0bba34caa3fc4af017151f601e803b19a544f60eb913ca8f703a40788c7aa8f300e401e8ca2a8ef03dc17154758042019c05c543d864a50f2642c04b008e3212a29c09101b135c623294529acb35942ee8d70a8e7329c2ee8ca4a2af050c8ab85a0a8e3417c034942ca84705b4a1141898312074aa1ec5eb0be250f2a37c15b028551b61ef81c2a8d71fc43be546987e633daa33c0b9005204caa32c6c10bda17bc2c8858f09ae112aa31c0d109ed51860e689d4a8bf0fcc67c4d639ac617746b6545d8bd617c4a08545b849a0abaa2ccd550a8235caa2bc4df263d515629585b6a86317ac2f78559085117862f094310e1250d42388473289950d62f585ed23f650d2a29c5ed0bde15fc2265451a0120d828b9c6dd0776463410f9172917b22e445e8082a89f22c445a8082a89b35cc2ee8d68a89712a42348426a89306e40ca542d808250b2a18c6750e1a178437094311ada11c42ee8d62a88f05cc09d54318bd617b437191c31a314e9603287dd0831352623480fd0956148a1b1c89b20120d8a5e0c5eb0bda01b4035861e8bc30e842f08bc10e121b8c2f585ed1a320b2c5568aab14a22abc36a8685077219649d290a69a3334641f98cfc97832f04a188d48a88705dc041824f2885511610f8a3a9a930ee46a4544384960abaa20c3a107bd50fe07e851aa87b092c107543b895e50e607e8522a86b50d430f5437a40a50cca1ac2511a37346c1f98d00a86717ac2f6861e997335746b8857119712f061d094311a920efc5e05431874240be38a83de8bc30e8452883a3070e19142f085eb0bda2ab45558a2315661b44399872b0e520ec454f902f25a21f6441d85b90b6e11ec2948a65239e2a12817c3b105d61bc40be89cf0ba228ec5048a930dba220c295902ea85f094c1aa542d821e50ae04990baa85317ac2f6942780fe01f430f54258ab64baa82dc83d223e0d8a701c0ff0a4132560248c951b851d3e3a785a0992b01340258e031bb2184464a4c9783ce0bfa64ac04b1bb201347018c97192a5094116802f03ce507c82d8150a67f05c499f54258096091c6ec5423821a04caa10c3ff085120be3f8882ea83f1624363541d9bce0fcc6f7541b8f1a1db4092505b80fe01f482d5419848a08b2a0bc10d02da0542a0ac1df0415504e07d903ea8230934107540f85f609ac1be540da43a184aa05c24d0c092d4e285850716a5502633b82b2a80f03ec07f84bea80b14ac2dd48538822214aa01c6d9214d50062b284b50ac54ffe3b38788a78b14cc36341238246283a9dcc52b27f9401e2f290068247281c50493b90a4a048c50990c1278a2804340850727fe284439992c513b6197c16a869f10d243248d553ff8cb64ff637d93fba11646aa9e2ca090246284c9e293f98d2a174c17053f7903e4eda9f9c83323554fb639e9358a7d348d485993b6a7734ee4508865b27d2281450393ed27e618c429586ef21821bec44490f50b6e05ec97689f913f60ba436f8750a7e74ee4508865b140e4fa4502852b21821bec84585b4a7db0e1c0918a132772284432d8a0727d2281429586ef21821bdc37e888f111243d42da85b70c6205ec9f6887905ce1b1c32793f307094fd616a8d00a773281c9f48a050a561bbc0918a1321821bdc9fa93ed258a276c16e82d51a02)))) (q (q (ReplayFast.packedGroup 6 0x62e6c880e9031509ce3ba881d2a65062e6c8938f020638bc09387710eb61dac3c1877726a2030c76f803900be00a4011801b005e00c46778cf119e64e04229934d091e4c34a6e845d08b23cfc7a08425084e438c2ff93950d8e39c408d8eb72a6e022478080a703ae09fc139801708f2126495c88050fae0ff4296852f0286051488d818aa61b38bc6c8938f269a123c9a8810300be4e0422981270ed61ddc0188f45261a3cfc21285591e8d4c366788cf308aa3d049ca930d1ce14d3608181270ee21d6c6788cf326994e3e9a88e2f0072017c0188cf119e614fca9f8f4502ca150479f8f4708da109424784a91e8603b422f874922824d360548089269907ce75b811d023607ca15ac0f11e850aae155864305694d46017804d00963d04a9b8f008187030c20cd5271ce107ce6788cf30d8d030e0188cf119e6030c7a081f31e7e106422e845b1e8a3d0ca7a8f48a69b3adc9a3c11d268d4b8e23385208833030c7a08e2f02b2012401c805f08324b8c06f873b0eee4c36373930ca5c70564024803900be006c82b934d0efa4b8c881534d82ee4c36233813d020600c47a4857f089a52f43088ddb2362548c0a052e388ce03c40718f431bb620ae26d8520883333cc67880c31e8207cc79f8e2f005e3d14986935104164e3c30085f30a82119c0ac80490072017c014803119e233cca9284190fd220ac3a4934d052602e4971856b0b454d366c880ed01c23d0c9a68ddaaa4b00a424780b91b22125c9bd8f42a71f15040ac804900be040c06f9380a6a34c342f98e2f19e633c40f98f3f0a820564024803900be00a41808209271e1dc43f891030832037c24780bb01d23642986ccf319e2030c7a081f31e7e38bc0ac80490072017c017820f06020be49c7877122060cac00d80df20ae00bc1a9820e969b00a4011801b005e4c320f9c0290046006c01780312692180c871820f05f21b1a061ce2f02b2012401c805f020600a4011801b005e00c49a881f31e8a030c79f846d2692180ca72853f21c6083c18081290ac650043b884a91b22440c0768f42818715c40ac80490072017c0818029005e0fe42a08b4d271e0c0410785f3082e1fac3f487f70eee030c3a44b4d8ae2012402f810300521dac3b887f70eee440c061c4352982037c26380c3033a54920f9d35103e600bc5a6813d005e185411686e723614d4622c84551e8a4d4479f41f39c5e07ccaa0cf452a7f1b9c3708ff0aa7b12bc7a3553b89f210e29a8c02f0c062d3610782f90dce0caa0f9c159020600bc01893510ef21db40f98f3f2692180c29f820f060204a20f9d3510ef21db40ac8b4d271e17cc180820e80bf33c4679907900be3cbc11c8f01046600bc0f9822ca8d7406c0a04b4d8a820fe49a8946b082d07ce02f8f2f047a3b7c017823303e6185410741f380be0be4195405f8046006c017802903e6438c1198cf119e641e4717805f1e8254dc78082351dbe53ec3738b4d041d017ea938e710dce3d142b886e71e8a008c00d802f005207cc871853f00c6017c6788cf30b461b1c415811b0eda53a475b55338ae2168a0f9d5271ce200c4a998f4103e60c0417c953d1c5e0cbc9a48f3f2a7654aaa9ec1f305f2044e6788cf302261b1aa9dc57100c6017c9c785412a6b1dd4a98c81d0b450866014903e83e754cc7a095271ce2018c119802f006233c467986e71e8a15c40f985f30c2a08b478082351dbe4d2479f83f920f238bc2a084170fd61fdc3bb843904324d422d0c82f0b4107cea938e71046600bc0188cf119e6083c76f82351e0208b430390791c5e54c41fc80630ae210e43fc876d0fd207caa69c43929a6105aa95d52b1e8954cea938e7100c6017c119801b005e00c46788cf308ce1b9ca9b90791e8a3c0471782351dbe4d2479f85412a66185482a94ed06024e3c3b58775228e2074a9a85a2aa673d14a938e7100c6017c02d80290046006c017803119e233cc225844d098e15ac8db858f0b461b1c27588290236376c8a39532aa731b8c7a555378c2208b2a0dd41b03a554d6a938e7100b600c46788cf30ad611247a484c7297a1b1c6ed811d2a67537c75b41f380c6017c9c7854103e554c679f952f88da10a2a96c467089954ae3728f4aaa5312d405c552799e233cc9ca552581ae376aa91c1a5034239c408a8eb6aa430ffc2308424aa3f08c4780551d8956146aa8dc46b0b65546607684970151545e04480a8aa2b1734a68551388ae10d28a1c15b033e450c0a154b784a6020a3e7c7cf0efd52660ac94b72931544632084faaa1f021c07080c8aa1b1194224550b822a0542a84c09101ea02e2a83c24d20ad1cbe34a872eaa0b024c8115321821e4c82a81c2f520e9540600d8023010553fe0f182fea9fb00640108082a9f70c5c36354d78366535aa7cc07700f20c541aa54f78802109aa7ac46f09ae15fc22454f3801602a2a78c4b50ab21092a77c04d07f2483aa76c317041d53ae09b83190d8d53a60b09336812f0c8c82e4095812a025c32a54d78b02535aa73c46f02e216042d954e58c06109a9a4c46d2691538e16080c6a82b0904a0a54e189960322a6fc1ab26054e0601c9380a9bb00e40b2845f2701536e0da9206a9b30a7c16e475d821e1d72a6bc1712585205e07a903e8a27116c0738497010e205c28944d589aa138432a54d588de148aa69c7e90ff1) (ReplayFast.packedGroup 6 0x502c10555b190b618327b3cf671c6a15047ab55af878a43ca909d0b90a56484c44d50f7aafe43daad6c093017956ae9db95a990be219a988c38b13cd43de17a90f7021e407c988832aa1ef0bd487b820d00fa092c09a832aab4f02840c955a584ba0bbc10f95a3867a0b0cad0d0870f8d567e0b7814eab3b1a24168918a81a30344279559b821a053aaccd3eb02a605b419555978db23fcc81290a70c5e4442acac6610d9217eaa81c6832a05564e01a80552af1564601984072af1563e10081eaab1b55fc9c3518b843e462c8c6558b8cfe0e5416a94c8ab130e5416682572359561e1c6825d231244648885585871a1bf4444902507721b64888862f2451559e444862f2acd16f60be90f30e3618bc31686af0b79560e2338448ab0319dca049317056155fe015802f032555be015826529691ebe8d687af112948a691490a6a5674eac88c92b2a74f0bac1c793a6a6df03f49b753138bda4c4a810c5cf20414a5637b9294a1a711ec86952498cb6492294bc65b2add41ee33792968b4311742d0480582c241ea0b2c165100953be22a94ee8187057406154eb82e653aaabec5ed0d8d520e31e9482a3731bdc8dc51bd80aa46f2848c47b21211cfe346873ea0ab010c82a4fff8de23ffa84bc6d9212d55ae1c4956a905f116441755038cb653d2a35c1ab28d553361c594cca5731bdca8151438212450a947c1092571051e03881468c6b0434947435f8c6a0d7aabdc4690a351ab631486aca3d714a48f550498c7a4122abac2ef2ae955e6348940ca80719fca01428982c60a22089c0e7022553060af94c0a92708d4a49542b807e50aaabbc161024d4c9e0709326a73708f49cd532988da4ca20eec5e903b9557e07d955eaa9f119caa7554d849a553283bc39f20ed33ce2438cf2969b04bc5a654ed849653b23aec1750eb9539623694e4a5f308d497c54a38c7a528a803c687200d4cce2319332a5ef092497b4b178cb62c5a594c65b165122060ac8880a8a7090c11648658de2219242ac40310a92136020884c93fb048c4fe48178122205a64ac047192950862309420a86303d4a2953dd88d650c2912c67327b943b62309224a1031184840506f808641ba84bc3cb21da425aabac25907960d82ab9c38905a255aa6f6c1a51bd955c61cb82d122f24d62924d249280554d617c9534aadf48a4a01556d8412496c25a9408aad70ed48b494ceaad3447c44a86feaacf40941b0556587461c3aab1c51f214d55863108627263544ce1279132aabf092414c82e4aabb0924105482f82be0fe42b88417105e168aaadd3870451556643b87c30679555e0b9935eaaab03f405f555388c6135c22755518b9e164aaa7c6110895477607c84df036e4772657c46d195d5536301820eaa9700f43f7874d0012104aaa4c0fb1bb5551e07b9206aa8b192c32984faaa8701dc290554181fa12bc998553f83425292a9ec63b0c960ab2a9cc027084d54de07c80d88ec31d843b5503384a240ca04fc0a1013e1952a9ac2f7006954ce2bf85d68ee7077c3b9552b89be4ce2a93c66708f612622d0c5a10825493637b924caa4b0bdc17c90deaa4711dc24c5513a1661a7aa7ac2d10d3553c6231844aa8d7537c084946aa9c31a0c16254dd8bca19f442f54998cda1c4a83bd07728ff190c3895457914643ca937c89b201249ba3e5c7cb09754e3e894861ea6a3080c0f55257a4ae130225ec4bd098219bca105345a1760ffc36382fb00693d062f785eb085138be2b88fa09bb7024c81f4d91879628ea679c0b3111b09a405147cf84ba22323e5c677207e131220cc1f51dbd0ad6082949883e705649a2405f883233c4679805f02b241e471740c3869e1f3c0a0405f83e63cbc061813d00f2017c081802919e233cc123824d23623b7c83c93471c5e3adc184834f0f961ddc9c281410356376a0f9c1f32a550906043935083e707cc6c88f490ae23d0401880c3010215ac22484d71e86117ca5e8ddb098e0ad4024813d00be040c0d593030eca1dec3a6814100763b7c12582412361403e337900ea6a30384054530f85261952780c3f92a2536460f9930f1bb636447a18f01018601e401480d89e7f128405c4f0189be3d226c8c04902b6040c0cf946f0efa1de48a080c30102017c01880f1228617747a28f47269a3cfca7885591b223c04212534d807a116c881530f81c64c3c2638103033e51bc3be87670ef245040ad8049018601e4040805f0062450c7a4934d1e8211242bf8f450bba52b47a18f3f1e8e12a428d534d811a01e404081131e86146c24780a92a7a36420c4c18901514c36232808282270234a7040c38186044408952b9811200dc078815b033e012439d87490eee1e0c8a08141028606140c1948d015214ac88dd1710fb64722780c48f2a2d39c60de94568a5b118c26d8448856b14b423182b4900b54d409345ff891e170a296c44909ae52f47a180e71bb511e6881879103a50ff6247851884ff03f4a3f418b811203b48a99518818738bc0b0818b1c5e00c4061853f2a7e3d142a08f3f1e8e11b425a8424818755041fe8f3f03164d44717805f0206030ca6e8d491e85030e061859704fe062a1fece2f0186040c09385970ee2062c9a8805f295a09fea9c80df1c5e3b7c0148023003600bc79783310612287405c90e32801062e7178cf119e6062c0ac93951ce1)) (q (ReplayFast.packedGroup 6 0x20c02784f288131bdc20447418daa1d029a2c05526895b360b09380ac9b593407b81caad0b0bbcb42917e8c73097431c917ead97097443052d984ba4b62b64c4fd09815b1e1329408ad8b0f7439656c3a19221d2b60c66d2c2d5afe3a38360ad7b13fca9156bb9086177ab5cc6810a0e1a62991c10526455ade12e8360896f197425b56b5871a2b12b59d15f0df55ac61c48a1cad5f0e2451056ad84ca08a2b55c38914555aa61ff8426ad4f1acc8e456a58a0e1a7ab51c50b0cba1a7ab50c67f0d314ec627f93b0a2af057c8ab569f809601241a0554d83be55322fec40d0bf95a7632484c2ad371bc4346825d10615a662e793deaadf0804ab74af984122be492d567d85de1bc4294967c981f141c2858c0e972b142c5ca569787be0722ac2c46b0acd1ab63569584aacb10342b348358cea55922dec835201616f2b4ac4470b29561634590a685370bbc1e5958485170a2c14d86548f9f1a343e747518bd20bc43a8566ba36e431cb358034a77f099c9df442b8b8610aab49d5612451188e2948622ad23082492d84b505554c268128882967b045c0aa47038e060d82311d3090c4618a459e86faad1b18ecb4652dd836e4b72b47c65b0df55a369b184c308d2148293dc5e324f6491ab45c441081530b633f868b18595a26028804f03855a1e12c9096ad0b087c3ea87c506794a4e447888910f243d494955b1a72a0552412d5b110495a0e0b78150ad0311c428d567f8cfe4922b3ed1272c9e22743148878acf7091c11753098dd621dc43c889b111e4c22b3cc68d2cef21f428f90b8a5430e7c95056758cfe42e2b27c6ef0e2e2274b27889aa35b196416792b70f571eac8d6531b879e1a3412e931aace70b3c34d567190f220dc2da485f8d1e11dc42f560388fa580ab37c72b0e5a1a542eb5131a2622272b36c64b05614c2698486faacd71114addc41d08151a16342860ca1130e4c12c866921114956864873d24aa56eab34d1d52309599e32c8830acc7024c0cd4b97acc62e5ab32c38d1561598e5d5850117355986a6687a8acbf29942088aaa9eff3cd47bf565d86361b1ab2dc46909e14a3612b82cd251959662e58facab3705b4acd5657888e1a4ca06565587864b6ab29ce73034a3772b28d65113d949f6166927c90c31794344821f10c1592e29f85c2980705f41b485b6964720ec86a4af795ee2c8c1668b76964b592c5c6839718052c2e5928b0aac7b58f4558565187322ac2b27c8792c77432494946338dda18caac2d5612b094f6637890092c753fde925887c967b2cf444446b9872a3fda356c51f235518ce31986b910f2447c44e93d88c6718cc356564d8396071c04c80d8ac970e341c48bacac933eac7cf85411c85591e3348399245159162338592ac873e541f98f6e964b0e341c58b24abaf027caeb56418ba21cb2b1fc389144558f61cb8a22ac1f583c1c2437586ea1952ab4c25d2ad24442b1dc6b510ed58e62e882e0ac6f0edc1b256358fb64a9ab19c0d509e958c61cc9268ac5f120c25f562d88d210b257bc2d505a22bda973c10502b24b9ab15c5d329a11f7e04f95ea8f831f043ef5629888a503283bc3a1249d10ae1cf9499298e0e7c83b82f50e260f6c321842aac4f578c26156258a0e3d32b11c2d121895886235842cac3f207c422561d8cda1812b0cc2d12c31586e27f883321a95866341869eac2f01140218604ac2b077c15747bf8f7e2252934c3bb24d13b0e1f98ec2ac270e5c5165031871a1bac1d982ef2061584681286b4ac1f099c1d746b58c661ad41b0560d870a0e0417a83aeac170eec4fe56098cde12fab03c6dd0c110b1e0258047058d581688c9234ac071a3c4185083a1060d3a3d2c05300aa184a110c2210f4a1df2b00c785030557fe1dd8bd8a7832c841668b70a1df48d487793c0a29345240e94189811203a40c455fd820e0492973d2e70281506e083816128354f061cc93c08f6b17943da55fba0f204e28bac031006645d2afcc5012a454f0e9e18498ab931b3c32e95c922c157de367916322c157d62088f56abe717943438830abe31f6c1b255ef80661074ad955e98d0257a2af6c093033157ae9a38198abd3140434c4b4b96961a62af3c68327ed1ed636d88788c170b0c3da860aabcb04f42ca516984ba0b448b48360ab1f0bdc132958eabc7190432982b2abc3010c01f82aaabbf13dc23a88308927124c34f55dbabb61812aeec38b13e9576e2368424982f197432c8c16abb3120c26055d7a68e066a05dc0fb017557565f182d116913a361f78e859d1a06946fa4ded9bda3a12ae9c1732675574613382f5073a0e0a921c39d248543ee294847d0b7512de34090fa894b129425b8654ab9f14a423d85baab9b025405c55cb9ee60fc479854b5a96a024c15955c996961a6aae3c0fb017d43de31d8649097510ae87b83828803100421555c588d610a2a3fd47f07054316341869a970700b48624b33945a0e544fb47ff80ca1ffc2884ad397062b4c599413782ea04da222c055088a00d220cc3950831570e07e8dda9037206c43355c184a20b925c1c2d5059a2e0a79ac3e91e6956fe0508093098156f69a381929e6b0fac79a55bb8a5216ea57ec051009e072a56bc0ff05c92b4e1688afc877b2b5c1dd83bd15a52b5e56b83c1169156e632f8286ab6f00b429e55b58dde14a443b55b38c0a) (q (ReplayFast.packedGroup 6 0xe0c1c385eb157e2ae45168689073a0e7c4fb8ac522ce32ec3d957a38bda17c411882e52f46336c671836f07de337abd1c5ed2ef3087c55f55a5a85a019c6ed544b99660cdc66f53f594aa087c5a84d738dba1a241e395a49ad301fc040835499d7063c1f24851948a17ac4fb8a2d10a22ae266cc7351aed326e2f585ef289531ae0b9977898b717b42f8941898ab31e463e854118d531463728560964f0c8ca2349af831a063c85d49ad993633ea424c1b907050b96bd1979904a631643718849164e0b949fa484984a650a41aa83012f4617b462a8c590cfa17ac8fd847108a631444d789ad0dc61b9c2f8822d04de178462d8d7319d635a4bcb80f302d20fc489e8d3d10923362bd1c6e30dce51342f585ed08e247eabd0c9f70716296abc8c0fb28b353f481f4cbd8bd617c4bc84c6f99aa31bc24b8cd299771cf48c44cad98ea349424b8d2e995751646554c83995a06946414c6d997632f413c8c6c85b701cc03782da999708f411f8cca991b10342b24c8999120fbc646579f8bda17bc2c1844ca2f345e48c4579d849a541cbcdc47327115aceb5985f8aedb5db44344c9b9936150467b4c7f99b2340413c8c7e8457091c11557998bd617b4a5357398bda17bcb9c57978d924c52bcac10d23655e4e2f585f1052e5e46124820ca8035004a84578f8dd211cc8e154b3822a52cabc6c5eb0bda091cbc5c6e92f1311cc30f4d0f9a1e0fcc67a4eef860e0c24777578788de14828d6c25723595e162e28feaa26b11bc89a57838cb6433abc0cfe70bba3f82b07d60f06fd5dfe1688f6eaefb0b3416a8958aef703640e1577986460d52a88c63b2a213f5e7ef8e0f09963f5a7edcfe31fb6132c70957778d2a120c27d577580ce01b429156bbaee25aeabb9d10b14a95dc6864873d23921aa48ec576f91365db639e9246aed71a443d255078086541abb4c465267e160c0188448a23b095c88e57678db20efc8b755e580a201542ca51e3a3c60322342c6d5043e43841ea889f113a216c3e295e50d090a0614080a6a61b0fc41f58f9c844b0cdc112485d80aa4c323e4c68f05de0ecc36f821f0f6e215c42e90090e8a1f248bf90a3a146427aad0c48308365a2a164d1092b420b22bb2c4ff1fc1530e0b794c2a74f0ee49d3555985d21b4c9cec3452ab118369ce860cae9f1a24ba747d18d1a1f42bb1d0f50d6646aa6fdc1a11bf55d86231844caebf1aac37e47b78db61edabaec5270dae18cab42c6dd2d091d4e3678752a46714a4919575b8bda111c34996950d8e184c9ca8c96aeb30fb416156678bc6599ababc3b51ea956ae32f95aaad7f197cb5f93d6ac231bc437e889111125844b95436584ba0d92baac0fd26f54c661dc87d18fa25d543559318aeab429c35287d0aea70f2ca0157518cb61bf2358c83b114220f488f83b90d61101630984052b055d3e1e3917f043e45b4161574d849a0832ba5c2fb04d60e12ba4c095016d3a3674687252e8f3a3c0d28df690c3095c16688608f6f1a1c3db55d38a561b5c800557188fa16e2951c3bb2ae147a61ce95d105ea4a8c8f490112ba55a4e0498034a497492c2dc55678d6e1abc354838d07725584b4995670df95d16b5a8a5aae87010c020832ca8c7145ca31432f8652555c1974ac785aa2b1aba0c50b0cba586288cd1192d6d410e133839d20855cfe6f781a51d0d001e00381f6a65b075c99692f8ae7b012c89e56278cee589ab9dc6b70b755ce6233844a8ccb178c33257378ca612eaab1c3d52cfd2d161df83c3168948c687a92308a3f461428f95628ccb19948955735878a0efc4e0573387b20f544e053f7a7ee227ab98cfc50352383ab97c3bf10c54ac61e192b0879b1ee48794365879a0d92b96c3cf21e51ac6879871b0c5e1ac2b95c25d2c054ad644f92b48a9314a42088548abcb0d0421795e4904b20942bb508f8cb2104423d90d50a16423ab3ec6d92cf95ca636b922eae4f19fc87957258b323daab91c659071a4624b90c891103e588ab8fc44328195c7636c829a9fff43d48128ffeae37196c9cf5719888216528c0d1810ed5558e345871690fb558c43e4b618d021a0c5b057179122207ca8157158bc656a2b89d0d527aa4a92b88c73329955c3e232844cae1b0b4425b570b8e7a4762b84c40d0ac1475633386af0d4a47548e4521b908621048648ff323921abc38d50bda5a607ca423c847217a4a1c879883b0d4a188490d427b84f636a2b83c099033552de23894b6ae0b384c0d28eb0ae07174cb80c733226d5bfe2e991369117141c32d85df11161beab7ec2e90da621dab7dc2d104ae56e2b7cd3632def15649c556f5870e4892b79c5330b52163ab78c3452ae15bbe35486faaddb1ccc99a56eb8b72147c43144d1902213429b6c3c514b544f611a913c8f471dec3d1936cadd3021c06356e7853a5522b72d39502995b8e7b58e370a823d62b70c3a126a93e161f58f84adbf00a403b8132adbb1bbc8e5852b0f255b6e00b87890305565629591aaa2bf56548af9246a5c3403c21192e0adb3207c3eb56d7871627dab6ac10527014aae1c692aaac0b58148b856d388f620c2818c52b20614aae804873d255644422dec3d10b7957be33795eeabbb0e34aee414780d2051ab68c5eb24994a9636792a48d0b1b5434251618d9e458260bc65b182d4ade33292b6a9db078ca7656cfa0ae) (ReplayFast.packedGroup 6 0x355c54a908109d6162c2e78c91196e06944e848fd828a354c64d85eb0bde11b421384b528f6123c8e3952f0bda240447e8ab11aca177468a8c7b047e452422c859b1aae2a6c84084eb0b16173c6488cb7034a275a948c0f729b5455e0ce91fca29305146a98c9b0a7e157ca4894730e924504054800b270144f63a491412a2d420e0ce93ea9aab041c9c04c0b80a2302a6a9c14508da50cc12982511a313546a2f8d149a9f06840894d21833e3482638c0ef01d231c23a7c5710e9d34ae0b481671a2d344e69583ef1a2535360d091492a7d350e07894a89a4b1914326943101aa07042784d218212455a688c25320e13426193945c99ef05649914ce582b25b52669c3930df9331639285da9977326c02286450c9a1b0436185eb0bda01548409125284246cc27b855f0b16047a65ac6c90cc25aca659c051022a3542651c5eb191f17b48e14c878e121712640d325014d207626593268f03050c3c0881d0b4931e6027929098bf4d9c30f4c51895e172a0a2c1451aaa354c3928d430dc60fa46884c0b821a42ea1acc359067628ba0a2cd550e6a17840a282dd19ed05160a28ca30d820fc41f98d251a221c246288b2696a3156c59347cd895e55523a5c0fd095e02fc2f085c6889b013c5a8434f8bda17bcbb04145828a32046888121047e08f467b8cb319a505166058d4f190234440b1834f196a04142268c790e9604943b881450f36321a3a5cc811a2217ac2f8830106120c1c6698d2505460842226c34f196a04146058d4f190234440b180ed028a04941809082828b04140248d4f190234440b180390bda17bc3b587710eee440c22984571a9a11342b58145066e317a1a7cc0b1a9e32046888163024200e40288cbb19ca1f343b880f11a12323c02387490f2e34846698309051204946628103002207dc6a88c7904f233dc3a5834e9aa317c42f7803f2d2534866058d4f01e200e465d8c811a22058c6848c8f008e1d248a08ce50ee201442f585f10bde010ca2e8301024a040c0058107006a33140498c79014e09bcba64d0999ca1dc40288c811a22058c6848cd3008652cc6628107024a0c04a2e4d0999ca1dc46848cf71816353c0788cbb00a23204688816300720c241448125198a001400894b30e9200fc3cb8c7904f207da684c051190234440b181211966334c1848289024a33140818d09296533966058d4f0f363484643c0f3190e33dc5dd8ce49a4300e46058d4f1976320468881632206012c6728c811a2217ac690907f19a60c2445d4d2182421b0c2f6903d065932ee229845f08ae32ec6a84c0b990204843618d21065a32cc6054d2199023444a348d21198a041c6408d1102c644f409287710f3604846598cd30bda17c4a2982dd19ca09bc97c53f5811203ac053513d99023444841c30928ba334a690cd2101c6323c8ee8d529a4332046888163007217b42f883ef07e6349467b97932dce514c6698c7919ca0c240eb82dd04de0174b9e4d1b810e029a684c071035e053267ac0c909fe074a632c10718c9338e1858124990f353c2f585f101e6039c0768cf7191e31e405b92f7190e3494669826f292532f61df8b4699031b8c6aa474b99462eec67286c30bda0d0c3a58cb3043e334c1968309144d1d2e0b38c8119c632f411c804b0bd617c43a592f7290e31e4180803721051d2e0258cd328fa075c3a54ce3997a338c02082390096193432785eb0be20cdc1998cb51a8601440868635217606740dd81b10146323c66292f702ce33d4a52947d24ed33d607180e9191e31e40dd809101be0352671c3431966328c669830902c651e40258c81197a44f41378850997b17ac2f68453238532eebcf8d4c99671b0cbc9832b290d32060778c8119ed322614e82dc990f0244a094c8187de038c0748d25191e31e405bc091016d31960b0812498bf339462d8bbb181751a46884b4181c603bc6434547833e068464042e585ca151c39a42e598160b922a3cb4105cb0b942a38c5f07d233b262fc3eb0a8f151c5224b938cfa4c522a3c5471726302e1728bbd8bd617b4bc74bbb8bda17c4a2945478a8e1cd25c9c2e50a8e1cd468d4b51808217c42f78099021e00d2582c36f0751151e2a38b4105ca346c3848b04968317844284b33adb245c2582c2e51a312146bcc95c08a8f317c6328b331a422d044288c0b0bc20b943618547197a0ca22a3cb93160a45c43eb8bbb103e151a428cc5f166634845a085e105ca2d444284b4185ca34245de834505ca2d045a8c6c30c9e0e0c6848b510bda5d0c194832b135e40f465d4bbd9816338c65982e51a122d442f585ed0be20f840ce81b103763304a448c89011a514c0718cdf018e1d943cc8cf517662ef45c994870d923344b0292f899eb1b0c2f585f12e860ca419592f72f29338e1728d090bda17c419b823119bd302e17283451a112d46028805328952cce5a88c0b0bc22cca605d61315892d4648586c318be193c5a8838318161be4ba24c0b8d86193c62f8b5107060b941948ce31816178465eccbd29112d465a88ce3adae1784b5a4b5185ca1b0cba1864f16a20df44d783e4997718d4a254c658bda2afa62fc5ed0be208c465d83df19c6087c62f8c650bc22cbc16682dd19e9317e2f685f1046232ec1ef8ce30bd6087c62f958727e932ee2f697790bda17c411882e519b60d14361864f2f46))))) (q (q (q (ReplayFast.packedGroup 6 0x438245cc8d512c20b44037807305c62534346804312c657848618387126222e24b1c8ab129a5b0445c88eb109e23524b0c06f00e60b8c4a696c111aa010c4d8896112fa34548618965109e24f24b0c8d50d1a25844b294cf223e228c38e89a292c3253446a868d11ba24f44b9895f87165a1a4aac65907861a34a7a90b121b5253614d88fe928345640e94937861238da498d4c912cd235646a89310536256c4ac867f11ba24b44a0839f126d250614d895b11aa237449689590cfe24c40208043203e24de4a29687128d2376037807307462372498c06f0082010c0398387203e251c1c5892d11bb0b8caf048d592b2250414d895b2d822554037804300e60b8c46a892d03ea0e5416a8ee71dbe1c2477248d580de01cc171829b12b619fc01f80430cea430caf082af128e0e1c12a909712891ebe33b865b007e010c02282ab2bc60b2c25f84fd2a265a3a14dc9310f5e23744b0829b11aa251c4a283cb2cfd235646a89318f5e23744b08935126e257c4a6893092c31b2c36487ab1329257e14d8937059e196c33f90b524692536ab1829a926f0a6c46e89350f5e19fc4a68945125a1b2c36c83bf2c8d24d6037803f008601cc33b826705c60aba46ec95f078623743d7829b126a33f417a91832e860e1c1a189610d9625ac9ee893692c30a6c33f929721de24c249ac9350d9a0a6cb3f88c092bf0a6c4a487af129a48444448ff321d2251246ec7af053623544a4894d128e48444448ff311b923563d7829b11aa25e44b386cb2ac523561e787af11aa0a6c33f86cb2492230249ac7af0536257c4b186cb2cfd1f461e787d091bb5d4c4a247af926a1ebc4448ff30536237487f49358f5e22247f9829b2cea43844b68041008a52e23d7c7af0536196c33f80432d1e491c3668999113e207c49a900f11d524d602289491306258492d96731269266614d8997ad1e1a9487f47af932e0a6c33f89992cea010402294b90f5d2666285865b27c6227a4cbc29b0cfe010402294b91332452c4cf494f8a163f823d7c94f21c225b214dc9590d1a0a6c4cb87af00820114a5c92b71339237602080450dae52e44a747af91ba1ebc14d8041008601144cb898512ca24f480786771362198488790890dae52e44ce510f92b20f544b950898d9a256434692b3245225f41c38267291d1f4612e87d091bb1ebc0378073130a24f4171829b132e010c80789b10d92195c4ac803f0556410c1c3910f12f91ebe14d804100861ebc4cb8959130a403c4d886c9211225f480f82f5070e5d0c16683c328951ebe14d8043132e25644c2896504ae403c1cb900d059a1ebc4d8429b853625ca311c21f2ecd0a6e14d88dd077e1b64365807100de01cc03a862305d222f214dc29b11921b6436580410086407c1c386ff11123fccb2a895885371b2c14d47b9a1fe1ee4b47496992de142c4b4545f93621eac4c25453913e207cb50544b868645e29eec3bf05aa3fd4874429b8db20e3414d539b9fea43ca9c2c93d21d224c299ec67f0d354cae038806f00e601d445e53258d624722991c67f276d4b4e021804524b14ade8a589a299cb012467251d98d9247628a5c47b2425452635790fe9a2f345c26151258bc6452a32bc6570cc2196cb0b89b0a0b714ac9e348a59a8a22926acc65b0e01355e36285669aa70e34b554d45839a238a6a1d05b0b6d24369db890c9a5f1b2c32d96689a2f120c2904d15873e460a4b8c9712d8225d267ec39d230533ee04380e119025ba267cc44b0b291eae3379616871f4adc1c787aa99d30fe403294ef0fda14fc99e843499c703e46714ce788c25aa2415c0f908c620aa671c46309b61472144d39b26560a22663c0e7269932ee37986f7075132de2a886c6994b48bc5274c9b851e48f263cc6d9145d31c6b1189fc90a7198c4294795807e17c42f78c7884571b04115859086b3137c9b3422b88c6519202cc22b00b22d04a3d40b7aa76220202cc22b01e2037c64d8d43016e013c0488bbb1a5e339c02c879506b231c41f38d448f2b17c42f592f719aa50b4652949304de55221acc0f1193632dc1158d431776339c027803f012242ec05b8d2f01be1b0432786c3198e0e0c08f879506b235123cac251012200fc36085ed0bde035469281c12a5a415c0ba858e80b303c464d85f1045617ac97b8cd51a862eec673804f007e024485d8103016e016406f864f0d861e543cd877119c632dc9c28cbb066e351468a86e329b6035406c96ff07060f7a671cd2f007e302c6718ca49977016406f833b2709329e26d85ed0bde53c264dcb41045531c60dd80d4968311c465148ed87f210d2110c221028108ae07780f1168231c467c809104fe33f20a2c8ed028a08ac9ee8d190dca35da647c0e929d231ee96995169203094404148fd88ae440a476c145045617ac2358c8e8457051423685ed0bd6470c0a2846d0bd617b48fd822b028a354c64d85eb0bde11b421384b528f654bc247855f238e17b44768d5f194e31f468b8ce919f600e411f804b11fa35948a484571ab2420489284eb0b9e324c65d81950576048a47ecaab196a2ac2476c1451aa6326c2f588fd196a2aac476890091fb17bc2f581451aa611b48e38c9b156223f4480c5dd19f123b60a28d53193617ac2f7846d084e12d4a3d848f2a5e17b44768aab11d235942ee8d1518f608fc8a484590b36) (ReplayFast.packedGroup 6 0x2d824b4c0e12dd1259e04f90ac92cb1bac93d49638c925a324b0c6ef2525257633e918a92b719f4a7a49599e82418a4abc6ef2c05254e32f93d692a30eecace494d877e565a4a5c03d29dd1cfe36c873e80371974afc400f820a0492001c4972a961d640548003001e006a4a4c6112379251e14c954891fb03c447e493f892e230249ccfc90352384a493c3e91ef5249639e900905d64eac313836092430e84a4c491b8032108c29b90e3218e02cc26149198ce641921ecc04f00aa246427985d9114e07341ec4911834236fa442c19f1d5d0da60be836922290f664888919121624944c089a7003226840118021004a254c1ec89a50d2658a21ecc3d90cba19fc23d86ed0bca221444f8fef2d3620c44d5897b04ae5b8449c49119276246402a804f090613d4349867b121623ec488889f221643cc49383d912ad244640f893f12422444493891b0a52442c44d90c90b6a25163129622927f0734473493b8a6624ea49ec5330b52158a208c4111f9d24ee02a80510b52164248cc04f00a2176c49e8919124a26844c5847d127643c444d90c9128a370449f819f21f6264a4a2c05500a2069475084cb1d4d24fe4d0892500aa013c0288dc1033e16ec295919f133524ee02780510352069c6e049199276073448c493d8bb6264449dc055009e3f5a49acacd159210cc5654931a1aa4f548b04887a396474c443492d82ea4d82495c11527c2481a152c291054a248a494c1d70511248e27784e70ca9053e0df814e923f16049354871a24621c248ec4c30982245e234891581f21482489c019296d243e0ba8cb726bd241e01b913c9203067c0a148ff81c6353247bc3970732277221ac7670ff60324007843491c7136c06b48dd89d64c7a468c53322c92326304885990b21332460c0e92a2d22c623b86810999229615e82bb1e35217e6f18dd7057237e2427c02d006206623d7c39d06511eae1f98f848caf1174209454b8cee09a405982ae8a8b02640cc451d80321b14af2968b006912de0b796e485b706c48ff429b82be050a03ac50b0a022fb2039c39f203d01c62a586a90a8901be3128700808b0aac15881e1041d010e87a90252071010600c8900807f0064819401f803201448ae401b807a125c22d920e803322c400d8019008a007c02082d1007e25cc92d9587136101061da801b071a097432b80410e01007e00f88c8808300644448895204a1f941b083f505ce0d0cba1401f8536007c483403faefa24c449e401f80320104021901f073a007c01f977d125900fe00f80190082010c80f839d05a20b3449e401f914a01bc03a93f900320f6c29080410086407c039839d05b601c4a2788c111a2238c47b801d8776589200dc01b11fd006600c932b003a00fc4c2801f127a213ca2f403f803a0064995801b0fc2261c00f893f109e1eac4d9401f80de01cc171801b126a007a00ec019007e4cac00d895b12b2252c4a486cd0d024fa4496893507521eba00cc03f0032252c4c686830036263c333932b26b20b44448881f0d3e142c4c440198032256428086810036256c333932b27ca199c9ab401991ee01bc03a803f091e147400c80d9003a010c039850111ba374c1148edb05c60aec77142bf8cba0af415f84b710be219a46ec8dd00de010403982e305a238ca46ed32b00de01cc18488dd05c60b4479948dd80de01cc17182d10dc63d92455c653097d00fe01f829b136e006c4dc895d26561f86b8b9358807f1f8401f890f039a25423f0c7e105a222aa01fc8ab0fc2006c01f82d112b500fe2e988ab0fc20b2c34a932b007e010c366865b05c21cc41d888dd05a2251c4a88931072e4d64955888910d2409488882550c5e0abc33b93bb129124366f482bb1e1122ae4ac88ab076258ac1e089289157006c4da89590fc24cacbbe893d25a626c433092b312fa4fe46a289288fc34cac00d807100de01cc17187e112b626d4455835512ea0d141dd8f3107b655cc4bf48ab8fc2006c49581cd13511f8699583970fc2196c9ac88950fca22ac1fa834511ba244c0e6896e91bb1a542e982e1128a4acc4b348ab8fc20ec4a8a962b115625441e0892291574cac9ac8889204a43d4448881f039a243c48e891f0d06533c8e58915122e24d448647e1a6560e5c3668959115655ac3f0897d07824fe449448aba6560d144b947e187ea45e43f0970b28bd007e1d495e0803701bc03982e311565df400f801b007e010c45ccf4b1b2a09f477348ab803600fc02182ab1155007e39988b8803722e4399801b073e22e400e801f00ea24ec348923722522374a06493bad8201cc03a861e92670eccb424931aefa0b4449648eb8e1a19d41d248dd87ba5bfc2e8844891ab0974ba7401b8036229445c87332d8201cc03a83db271d0c3e368830e803722e439996c100e601d400d83dd271d006e45c873300e601c41aa86e9003a006c17f96c100ea5bfc30f88b90e661bcc00e801f00ea17b43489237281a41d422448b98536241a38cc21f0f6d0a6e4a696c111d6235445c825d07861a34037807305c60a6caf083870e32219c84b803f0086253433a82af0ca6258432c961909fa25a401f80450ce612fa14dc8b911aa25844a696c10d1a0a6c46e8867126224ec4af897092631964b1148dd917223543468ff3299a4e1245cc8d512c2253434688b91a2a2374499896727ee)) (q (ReplayFast.packedGroup 6 0x52a64fe949d85a21a0c98a42c9843e10cc164549394a252460e689c2a8ff0bd4a3f960b145d4436283868108fa1334886968ea91f21acb5c547f87660ed44fd547d946628ec5208a37147228fc283880e910f281c50489ff140228144438a0ca8f71b5c51b5479876e0ecc4e05469863241728fac52b23ea5652a32c39304b219a4baf8360a8c70b54579545fae5e1b6443b889aa7c719749f1544f935642ba945c5eb0ce21952819c7ad210e40cc143c287264e0b12884c2590726425a7fed28b21c11f1e08792de89a31bbc285847b0d3e21a486496a71ff90b26062868f22120b243e3863709a13b8e0278ee2880711aca7686c7269e100a0fec00f0ee21d6c3cd81ff03fa016c00680a6a89711a49b95443852650ce0f0820a8f03042422f8780a7eb191c32884f4a7d3193432284f4a7c312d499853dd81fa11a4a8e514582d24512887c60329da1b1c299910ea7af077c307805308da180c837828b135653da9eac1152b3d4f3e3b982471e7d4eee0ad81690ae94eae6e281a51ca94e3e36f8a449deb166480a96749c8b3bd47c083091c894e1636786d314494b4e01592d2a6ef079c1164dcd833e06946e653618c7a1c329abc07f026644b25eac6d90daa1b5c5ea53518db2277a58cc50b16314d1607b8082a65b0cdca35522da68e48b2995c9cf263329440be8a9ea627180c9e952d380520bfa954c17d2c6a4aa295bca7f0d02461423e88392cce57cc959cab92543185455f529780a6091c04152959f3e58b47d3529399ce596c2165281a84a4f3a93dc6cf2cf949de9a386c7245b48b40cc526f8e2249968e885c296bb1a0c340867d16b94956a5c8ce711a12ece36786d3176549269bb8fe296ef2ddc2808b5aa483142c27f8a7aa47f2abc532850114ed2fae17b974c97d30f544fe4b198a022c625f3c50714352c5603a8beb180101d603a8be90a0e2f9a4d2c22f0c2e26920f1c5eb2416078c2e14b138db20cf20f1d20b0cda1bcc374854d0ab21b1cad981e30c092c465888b15200e2c4a91ac5592c4148ce018803305fd48ae72f81a51b9d48a6040807d0b6547a617a839f28fd3dce31286a90b693bae36683912e3938fe7758f73061238fa423ce5125d63f9a1e8c3d102fa211a106c2f70419474e175838906c147163638561081a05128dec73323a146ee9379752a37335a49b38521236f01dc1aa51b385fa06341bf518b95662b0c2858a6ea307197428586a2a2d3503467386e70ac9124e33f825905aa0ee41c594cd21764c744338492a2cb0efc36c838d05de25364a6956122c322249d0498d88f626328aec6d305d65d728acc39904b24c628a9d1292f1544f603f9264a26b0934129832ca267199c94091caa25b56142b143218642082a890c26526a1443e2368403880610a287dc1bf0c6943be04481829e7f0ca417b82288b4b03f414980951e7d057e0af84590ae216923c0c15f0f0124961c88924a0c31a0428390608c5318b43149670a1c7294c1c98ab68ebf546424b875ea1bf04240d58184964717ac36347a3a45642fa110cb23217d031e11b87a30eca031c005800d044143560ba855d2a35431e1ef81c6a14f1b6485f883b0dda14a42da862d0c62429cb7e889aa18b15fc2ea50bf91422d1eb9390f310c61a345a350bb84b219fc16a96612b7142b667394c52c421632844d5f121f5418e1da9062a0cf58043b15063871a584282bc38d20ad406e80d950ea0c3177cb0f8698a0af196cb908700a0930b3c86250338dde5b4a714c133005e082a713c66f0dee1954857826d2bde00d26c0c037007600f401c8e291b0212d471350218c4a16d280fc24b06a9404e1c683b9214e226c804873d0dfe1aac8094fef876a45a23d4d4cd0f52254a7ebc3bf0d59126e01b803d08ee1974280849a9f9f401c85f91c09f0b41e409b4f4185964c5219cc3390aed3c263388267073a574410491e929690006005800101ce49dc06441ad821206b40c14ee5857a25c2605c33725cd03ae075823722a64fd2118c22f04620204019844a901f1b6c219868708fa14ac40784cc803300646054ee3803244d24d7c019135d217600c885c9dbf0064b674edb803259aa750c0192541111600c84449baf0064ac94dd3803254926a6c0192a69351600c91329a2b00649a24cfd8032510a59ac0191669334e00c9240998f006491f4b3780322cda65bc01926252d8600c9020959b006494a4acb803246da204c01908112b2600c91b89373006482449b7803246ea4dac019236526ce00c912c9363006486f49ab8032431a4d4c01921c5269e00c90ba934b006483049a38032419a4d0c01920ad00d600c803481070064041499f8dee06523a7c15f0e9d21f6346887c933b367413c8ef093371b04ab2814490ef178c36882e910ed266636086bd2b610f36313862f079a1bea4cac6910459264e00c846f224126460d491c4931f05740a0498d877e5baa47ec04d11f9262e3779232931305d49af498780765cf243ec6d710f92616377972a93071b2cb3449658d9225924adc65912b522c628088b09303011c663497f88e250ca1c7c259071d25f63348cd2880b1924202497b846a4cb24bcc48328c51526367854892eb1b2c92a400f82b2003a4b9c1072939238e07c88e291db115447647af85ea1eba4b8c0e32a7d25be29c968a92db14e4ad0496b8cfe) (q (ReplayFast.packedGroup 6 0x5bfc95e499d8a46135c26980671339365e71d8d971bd6486c74052a59c7a3a1c6cc921b1bdd4a1616583f11fe12dde769819f1d512d561f98f8e96a72d4c5bb8b549cb7069472d5283836e5c1a6ddc0471b753206640950e880f43b422484070acd1d3e024874ea437021c58a4e1d834a387270dc15b02d2386a497c2d505a224ba7fcc6f5272d0f261e48ff89aab162c0aa4b3793562cda004c16129d235543b880090fe2104a672c0490072339439d853f0eee16cc2b58880a37f220497281f28317116c0c5518b8c7a193425f5163863a243a3b4c76911d913fe076873b0e9a451c3ac950f09fe02a285ec31f0d8d42262af813481770a6405d4f0f9e1e08dc79d4ee983be41f274ec30706163ba24ccd41f13313a66ae3903f0cde025272cc4ad227913e60d9858c887715c4a6084f90875386694280349b9314a43d14dc18d261bdc3d28cb69b734bd450b838b13b930ae72c81a51b912fb60d181a1033e36e2063c2bb018d2f2e0d0819f1b812d665288a8514122a7c53b825d21112cd64e7933513a91d7e4df81cd1445169e5e585a7068a2e6a2d3cc2b17da2d6c4998bca8027169c2a0800b00261d7a58ad0bd014d282e74e8e811c323a64026845502c7058c9c0499d88163532474cde709963d7a3e4c19d13d223a44f889df13c21f244ed4747910e1d1ca3e48b9847a08fc773400388b6000a414c8b9237e26723a3d23f162a490412e8a6b14d20b44ba7473f98460b445ac46ad9eaa3f0c1b4d2cf0b6508764048747298e20d45208829151616fc5528a6b08f6087453d8a0f0e662b0c346873f2426085410f8a9921b22aea10ec747298e20a454585bf101220d45358aaf154a2904a3f821d0e662b0a10ec4ff08f623d447c86c505ce1b6450590bf24360da4345871f131a1ab444e9123200a484c071808d02fe14bc3e293b10b2e11640b485a3043a2a62414c747106a29043998ac30db220a453d851f154920a6a3f88090e8e20d45578a410e662b0c505889d10461b6417b82e7141e0974346931b296e087c55d96570d2650348148a98843b10bc41485910fee451c39b813d0872529410e83408e8f2cd43a388090de229044f989d5154a45c412c838b0fae447c451912715865bfc53d8a0f08fa0b34332974f156a2fae30a8aba966b1d1c40482e7148227cc8b8825907161f6441d8b3515164aa45524b35a39e29ac94d8aa491d326ecb7f89e48e8f2024a3f8733148227cc4748ac28bfb2024a3f8b350bfa1d1c533ca4113e623a68b8911f1146282a3d4c31b17d51d1e2fe8b3503da20243d485fd05ee5d344748b3511364024864889f0bfa0c6c0f688092932299c2df87470e2a1afc36186c529f60c6c404947f05ea279c4f585290b6a18dc88883ef05ba0f7cae54a678cfe299c4f189ed2067142c9f14a6783da1d1a474c5fd166a07b440497530f5319fc4ef825907161ea22fecb3528fe17f441fc89b168d17f62fe8a41041228f432c81ed107e23a435285fa91d320fc10485fd147a290459a947f2152227c40f90328bfb51fc0f68b350412531c18f82e70db223a455a85e31416226c2fe8a6b0b7e2a2c8c58aa494171b6496d8a0e8bfb198c864883f254a2a2c55291cb23922a6435485fd297123a659a947f10120824a639753113e458c40f9033155623a4533865d0a16586450548e991d20b9c36c9753113a1f14b4f889b2012432444f881f210e19fc2df8a87154214a428f92830f4616d40c0817f0c6e189423f8a0b05a2586484694e10436143c8f1518b8d9e56d2819c1ed0cb217ecb1190c0966b2cd4522903323071ccc41a5033966a29040f6880928fe0b9c4ef825907165afa59ac31b03da202459a90330e662fae81b8beaa0672b0c3a389f6966b2cd441a8733231629bc5618209157219642f18809155211ec5098c718de209746384b35906a1ccc56194c70cea16fc5478aa905f2242c17b89ab04122ae432c831b10121bc436186bf142609744a892b7157e1a4c832940d05160a4c2218b3498e31a0cad496188e8f09641c591710e8e254a419c6292c9d202617a94a914b22944404873314b6295c17a947f145e52cc44d90c9113e207ca548a5926464ef44f08a47074648945278a4b0a5216d43128c7090130bd452894a914b2293c4049491239e291c8c186e92342165c8198a4d1492472c27f8832a3070bd452794a914b252448e78a4708f620d44f0866b14a20c6452b82d50dce142c3628565081a4f0c8c1549190120bd452794a914b2292ca4886e9062a49baa48ca510b2e40cc524918521ea21042ef850714ad40cea488a5090130bd452794a914b220d44f08a51145e51fc52d9493296642fc0ce889f10762024a6294db149608842949185148e16d48e886370c4a18b4318838713fa0b3481954db85ea52a452c883513c21b148e78a470cd6472c52685cf234216a452483190aca1034b5e54c585ea51fc1ef8fc8a96b106c01a54a985ea51fc51794a914b652cc44f881f296952de44e87c5113e421cbac833ca96b295ca8189fca9671b6496d89fca9530bd452894a9149227f452b865b0a0e586443488030e7a21bcb8d924713c2292c529925b20221034a918a46a9235bfca4854a985ea295c17a94a913c221bc44895e713f952a634a82f5119a374c35f94a90d921b2c5298a4b24b64a2c20f82691a99) (ReplayFast.packedGroup 6 0x123637084270b2e1d1a213c2dd0a3206744438c0b059e1f220f1c0cd0b6216bc37386e12dfe078a203cb5307f7229442f8f051ea1078e37091290e56191494b85190dea165cb0181bd1829033601386e10dea019c1fd81c1037a03343959129023e18ec32586e7294e02bc0f1870d0a9a1564b2e860487f701e401386e12dfe14642d786f52f3258141ed872705ba0eac08080bd005a00ac04a950d045219b49c440afac1a0eaa013c6e12dfe16c42d78027009e50c40e081bd0e5618ec32580af01060104a2d40af8dc25bfc894872b0c9618eca1885190b2e01e407b82af132a1b9c60a4027815e16c42d792970dce09bc37096ff0a3214fc37a8407037e1c9c013806b0466094430c824d0c3a0fec89a88350b8e355c9e6802d017235f458a43fb8dc22d7492e8db31c2e0f6c1d8826f0a3214fc1c386f50b2e0ea421385e10cea1c34980854d0d8e399c17392d3091a02e432a8d7d04aa099401a810307f6282ca3e8d97066e12461f98f0687f72d4c03a8b95181e5adc37886590fae17e4b33845b09220fec9074027a52e09bc28c853f10ba020ca7e9389004e2f04a3a848d1e060a4492c85591629101e2d886e1080d582e2e38f8b94ba3f82203c6f50e56070c3229396815f5e6437080792dfe16bc37a9605037e0f6c39380af074619d4386854d0ab21b1c73392d32a1a123490b829124b2187a057c6e700f216bc2e383a9080e02bca539389242e3e2a057c5c72f32037c033826f0a3214fc92d934f083e02bc6a656058b621bd4b01d397038502be0578b1594ba2c52b00ced5033e3ab2a49d4930a9a15648c586c6abf30c6c91355f3897e171aaf8c48321f15796262937f090611ac4ac83ff09e1578e241867309813e2e3b9832c9e473a947c58f231c0a57860ae95609157190c45553c381b2071292bc4c5005a121c92b5309a6124f0aae0c48701453a7e0248e9eab6b0ebc09182d12b3e3d2225dc63d0c9a12eaad4c63d0c9a130aad0c20d0655567e47b89f5072a28aa8fcd1f90e6152d64d594b51ca956762a69276ab2f1b0c91654939336524a70cd40f236638625f3cbe7144508361068330ab270dbc1d555858a325612782c2c11e09561652e82dd1cc953b637a934729da1f7a08fc6c30d82047aab2cd4d0655558e03680690b650a9e19583310d860a9aab0c337018d36ee0248dba9cbb373472e4b8d806608b2154c2950552195404a82a3090a26245c683a8932b077c4ca4ebf9cf6067c75f4e819d0213128bec29f22f9552e1cb8a58aa9318ec32586452cba0aba4dcc3a9137242baa9fc90f063a4c3aa9dc251225954e650a8a2513f2285cac38a2aaa6b275c4df96f1138154969a082b2914b229442f551daa4654729f4cd7127d1548e4e2850b139d54764e689cf138a5aec4eb550b85a226f2407cd53101e0e5c50b47cb816602d43e554f794ba3992a77c2ab29de4d02213c6f507b6109aa7ac63d0c9e0aca8b1d16323d953c62f5855d26821812734c033045130a614782a10ca9305652e8e6928f9303e6078c29181e140460a54ef8c7a193c158534182ea41e49a0890ea9db0f6c0c954db8126043c0cc52738c8249caa62c63b2cd952de1ed81ca94bb48fc920850714b94976232844e85230a4492e5493a69e13127fcc1711ff14c3e0ba91eca6130fcc1f58f7c9da319dc2604da1820253f25c6cd4d06592e2e1f983e91ea52c567028e4b1b423b44752884b811a2c522a7cb8b0a0e2e32153c2a7261d109e2a78e67084d17e636885f92612212a72ac0351352102a15bce551efa0f9c7ba427184e20adc67d52bd82e2542a5ffc3091f152feea5b92bc97e3196c9f286cd2ea1203e52a8bfb17e2203c5ff5487a90e092414b92270d8d3c2e14b82dc9b0700e401e80371b0539561f483ef1f3136ee0268dba972f2e5c0d1819f1ce52e5e75c81a71ca92e565cb850717293a469b38ad69b2703bc6c94e8188de345a734ce691efa3a4419b8f189cd33c2c74083331cd13c2e19a833b1e153c3619a833b1e1945d69c985d328613cce733844a9cdf190cb9b411f823e269a733c5ef22e936ce0248db29ccb524c7ba83f11e652b1e1688ac69cc701247334ddf81de377a70ac19f034e3b2a494ce551cde385473189291cc952de1f983eb1c71385e0b08e16a9670dac36354a985a233eaa49c3ef07e63d0a733c04d0096399a6d9c04b008e36ca6f4cde9034e36daa48cde71d8206ac73e547f9bce069473e4e97833e39f26fec5dd1ed126464c88dfd034a3a5a27cc4f90b214d1631d864729f6181296ac0f125a938ce7a58f651e763d6471b8d951d8225cc076849718f5302e6058e329a37368c68d8e08a25b013c9a24f0381be35f402780829b633b046ca893f1eb130ae029808297db2fb461581a9034e36c22b3c567225a54e40414e75ac561cd2605cf331cea302c781541f9bce4c9c6ca4d9381d203c46c94d7d81d203c40718d7ca7873ccc1f48f4c9d4739847548dc31a9e3a8a9c0c1a51bc94bd670481a51d51387670e8dac9c2f059c0ad8e16a5cb013c07a8082a5ab038c7044ddf81c603c46ef4d7b81d2038c6bd52bd9c5a0fa471852b79c6e39f46ca8b15010e379a954d6c51bd6175a351c81f0d431a8c31086a095eb0b541688af4a43711b41ff8ce70c2a112a71dc08925a91116222840a9a2f345c2914deb8d2a)))) (q (q (ReplayFast.packedGroup 6 0x41a46f543778d2a1b848e7848324d6212c93586e1239e1bd495489292b1a0ddc1c186078c86193c9a786c70a9a3a021bbc6950d860bf41bb90d70c0e57043a3892f2969212e1d483af0cee41a4679811f9782047a3d0c0790c32412481f44439342187c05884431bad1236013800d0bae120c34a86e1091a212c3d0939309ea01546f58cc725d924a64df89d70fc31f844de484b891a009c00685d70dc21bd4a4986c50f424bb46f5480f8cee3b442ac84be8f431b9c006854f004e49ac24685b10b5e0ec42eb86e1239e1e84a9d8deb0762473c1ab89fd2a1a54d23d0cdeb06ae27f445295348c0f1a5486b82dc891b153c013800d0bae1a5437091cf0dea181ca4987a10dc249ac373848c89231f2c5638f6e891b1bd4a4985b10b5e473c19691350922557c97288a5091a2b1c2a68f6e8f43120c34a83a9075e19dc834917527d1181e1b58dea8a9f00340f144a5a1ee1caa106c67705610786b7b896280bb18ecb4e400d8dc216c42d785d3004e473c37a805d0a420034106855d0ab6154425d8e6f098a48843639341261e45d45ca902319e60782106c00d00ba16c42d785d3004e129439383db26ba1b9c2d785210b621b842a7860706620cac126820d01065164211892f1c65181e37386e12a39153e2d885af252e1b9c37091cf0a9e40441989507049a4e222a7c5af0dce14843708e651fe2354caa5854e894b1b84b44872b25ae010404186e7049a0cc4a9e951c81571f246dc93da801b16bc2e9805d0a4216c401386f5001a15742ad84bb22c500362d785d300ba148437085b1033a009c8e786f501561c9c0df81c107b60eac1d486e7252e12449ae800c89230a8c14a832d0d8612e42528d56801b563c3739011060233cc2d7853f091e1b8437a8d9329261b0c17c800d24ba187c03594b4815716c42d791cf0dea5a2439580410106192c322824d015e152c06c960280bb16c437a9799272e1b9c02e86e1004e396c06f806700f216c42e9853f03860f6c055899301f60b7413784910aba156c2624491a54a0fbc7218df71d1e3b1c4258d9c81575e6437386e1239e1bd4055890f261e124405a81e0892353bc0f0d491101102ae37380790dc2078405a80ab0c2a0a46ad0951c815702c405a80670dc24974a53900f2a3a0cac10280aa83c31b9c06f80790dc214fc2cb810109fa088c30a81e12b4209bc94292b683c33fc46dc867705620aac0f094108447473ca538ff1101e404419595dd101102ae17c94b480bb16c437a9799272e1bd437080272f3254fc3738e5b01be019c03c85b10b5e174c0ce91cf0a7e123c0e1872707b60eac1d48677016a0c04808861f00ba264c14694930caa41b490b405d801a5ab43b982ae801b181c1378e170dea10141488929001a0b5c055805d1b1902ae11c8490801b25ec6c6805d05a200349c68e3c801b1dac3b887a10eb61e6c11192f9001a02ac6c4405d9dba38b46c781d700ba261a6c6ceff1baa52a46c6497b89220cdc061897b020a0424710492992520fcc9524e5b80f216c477181c101ea5be439540c79eca3c9c7c78ea9018e38226e5c33706763cc2063c0e502ba031a6decdbd0342396a6decdcb033e36f249ac3452ad509de52e8fa71eca3f4c77c827712692e5607d909d00d601025a8c07516a62e5416883891e95009e01385c316a1221637a8ed70eae22120d5ce091da606ac7544e8da25e5cfc1f78e8ca7574a147f883ef1e752676361899b065204ca013c0270dc226749d58b50933b51d42d78b510a9a156437380270dc21bd42eb85c70d2a40dc38786750c7a1904321926b0d8e5404a1c952b29aa135c0518079133a4e24aad951d9b723fc2a80d5012a1b4a144885501aa4639925a8d4750dc2009c388859724d62d42a3ac0270dc25bfc28c947527563e2aa7bc51929ed5246aee8ff0a8eb1b84b7f86e70a32009ca7b4f239e463d829d5c5c726034aec16e5221a3da0c64487494f938a253c4e75049805a5c3a782c829137539867828ecd034e3982782c1a32441399e894904f0c260dac9f78c9696a32214a8e4027804e1b8473381750ab62d44781d2050b65399e01386e10dea05d46bb916296330a74ae348a5914a37440d28e60804f009c2e180271cce40aca6a8b189def0b44a704ed78bda17acbc44e67804e399a74bc04b1b0636547ac8f3b1d8208e40c54e678dc25bfc2e18e5d8a323e2a5ffcef717fe392a6e6c24d244d22960d0819f1b851d1e9d581a1033e36d2013c5af0dc250d43a388a509be009c370966f0dea2c642a686c706d60f7258cd26b0dc23f844429522914b229416e85af0e8e2c649f497990a452c6601386e12cde1bd458c854d0d8e365e1b592a896331b84013926b114a2c6416a8f6e9633221c4dd4b1196a601d4b5b87d710b6207c8248b19162112361d783ab2da2493417a85ed0919302e5aa8f64962b0fcc71e49119d2e3b02442c8851dad2296013926b0dc2009c0f189111149282ea48899587e65cfa488d2c507b9229601381e30e4e165c45281e30b8e266c48883dd0dc2048c2e3977e92230a7c82848a58b8e5474443ce5d1b9a244242fd18f0fc21d7a3a3c0270bad123689a861e83c71b84b3740cda2da427a012c0832a02187c01282ff1645009e37096ff0b6216bc1c38027019a1b9c94b81e3037e0f6c1d28301091a5dac2fcc6190105) (ReplayFast.packedGroup 6 0x4f4c16e91dd29ae1d1a300c1e3054e003437087a12cde175c26986f50e4e4774a6b81950c3a2b5c2f5836f06f6195430087468f97108ca5347a18dce0a9c0f1846f09fa003437086f50b2e174c0dc85190a424d6c9b391290e56454c03397992aa61924211900f268e01742a686c72b76489c25e965d04451d1e782812305a251fa356c82913de27844fa972313b514f6363854d00b90a9e0f182a706ef03fc9ae42a78dc200340f1846f0dce0ddc2eb869509ae134c15382ab049a06543e987732f350a9e0f186e1001a11bc37382a706ef1bd42e981b90a3214849ad936722521cac8a991cf00ce5e64a629553201e40441019347296a063c1d442a7a4c259ba0f1c37703c6003437a8473054e16cca1484a5a68e4b7a153c37703c6003437a82a701264b7c81f9799268d0a9e00681e306ee1b84b379261094a024c37a92df0a9a0a9c2eb9347016a35c469293e8894b003437a899b268e078c96f837783c61b9c00686e10dea174c0dc91290e564974322934706ee558c914902b213a454c6ed86450c92024c252953d0c06080c01a840b0d8a493c0cc44a5a6960a8c363885524b10dde370800d03c606e439586450dea0ddcad684a5001a078c2e981b90dc244a41bb86f50e5656b4322934724ba192404986c50a7a156481f81990816019c25e453d8e56192489490f9294e376a252d34f0d8e153487b43778b621b8400681b90e5619142e991290dce078c23986f5172a0ddc9a786c70a9a129429e832b249e2d44984453da6620a8c92c94a686ef4d2c3d5837707d23d52248c64b0c760abcaa494fe891b564429e41e3891a1b84b37800d0dea11cc0f185b328524d1c0ca837925961b1a0f1c1e3091a003437a8491292616961bc81948923078c24686e7001a1b8437a819506f20dbc19584910e2215341534491832a217c09141e383c6123600686e103721cac37384730b2e1234248938b0ab248a481582e30d5912f60c782fb0069124624685c3091a003437a86e103721cac32293470c7644a4239854d0ab21b1c24884bd23860b7492c925b29fd12f6370800d037216c42e99129036e1b9c23994d70b2e040494b8c1489230dcc38785c6891b1b8400681b90ba61cac221d3631f15101e6be8101252e101c79142c987a60b22214c5e1268d09de4c88276854f06542e3837923e10a5636693b885231314339920b098212142144053abba27841cc8a58804f275c4e689c91a5e271a006c0270dc20034815829108de5e1c2d996ff0d2a120c0bb817500a612c425786f51aee4dbc91e8f951ca2169414a82a71dde1d7a08fc1e50451014e006829108de16cc967800d052211bc2d9902b2f0e137ca7386e102ee009c2638053091e46f42e28887250a507a029c6f52ac611bc2d98175023e1b8481597872dfe59bc914848f00a6110c44396ff2cde48042e24443adfe131c221405389061a5437a80530ce619541b68dea888726f4168941e855319dc14a865485231b84006922920563b5c14880270dea0aa422191bd0ce61c342eb84a70d2a0254985865488870aa48ba800d205648a41718291004e1b842eb85c50d2a120c27a888526521242154c00d245240ac76b8291004e1bd415486730bae1a54241809d097e4ca427a42a9801a0a44154802686ef4a1479d42a9a056175c2e28695090611cc25e92572c650a46373800d0dc248a481582e31dae1bd44c4802706ee45d4246872707b60aa481f80950ce619bc1d5829085531b849148ed70dea19dc15491bd0e1a0a5425c42a98dc248a476b86f52ac617141548442891b070c0b88f0286ef1234013800d0ba60ddc914902b05c63b5cab186f50b8a26243a381bf03821b9c8de83db074a1c2c37087a1115612fcae084851a9a0cb43b984051c2e0f6c60587c905aa153a3d0c6e1240a46f41ed83a521da1e8430a95790066471a3d0c6e1240a165c30f8603065a2d741ed947d0f92202459993b68e8f1b84914902b05c6165c395938b08d616cc0bb86ad8f561ab4303c3e91e75062e7c3818b1d89153e74b8f06894714f4591448d804e19dc00685d306ee1b84914902b05c63b5c0ce95630dea165c2e28989237a0e8c2468727037e070423986e7094622ac25f82af20da1dcc2028dbb1b06385ca3e8c0b17ce0d146cc8f871d8a3c3c0c544a3a37a0e8c37086e70cee3b5c24786f50b2e128c876865504ca5034a3e8c0b17ce0d146cc8def103a3e22246c6770e56192c9c582af08d633f4301915286ef1b84815922905c6258c262872b08d60f6c2d9817706ee477c1d58443a50a3dba1bbc4c526fe19dc76882af090a4d2208fc6c30d8226da029c9b9075d0036013800d0bae120c34a86e10dea047c2ad837709ae137c28b8443096212340978d7729e215742d7854f00d6014cbcd454fa6de025491e82651ca9123637a855b0b6212348f645478a8e320a246c6e11aed110e2ad855d0b6216bc74095a90c8619bc8f69079121e570417b8e55252e01acbcd43778ab615742d885af09061a5437a84c509761f2caf8881723da41e448784f505ee1e84221411f804e00342eb86e1091a135c26f837724d61d1c28b84830d2a1bd408f82f51bd5047e2d885af0c0e570494b9135023e184c835865486ef003401385d7091a137c26b854f0a2e1b841bb87478a2e120c34a86f5095e12c44cd8095207e)) (q (ReplayFast.packedGroup 6 0x96370800d004a1ca43228ff883233f6c99a8adc804b003437087290c8a44dc012943103221bd425288a51669031e0d580c68447080c30241918dc2003401291372862071439486450e5a0f6c37a80932bd5031e20380c6815723ac1d440718636229a012c07102ee00343708729004a44dc0c8951b044501c6370800d226e0094038872901560cc491b8473049a187c301822304125612038c0710dc2003413b91370e520094396864501563fe481580db2402564c452841a80e31b84006827705ba44dc394802501560644111846b081a0e1c91b8597245240acbc385b31b2605dc30f860300e20cb208cc5291a8501c639683db033a0c041d89137246e51f440487c922e24cd43ea8a8516b21fd408c807084ef1b8400691370e5200940558191044611ac325863b246e0da413b42a78cb619745364277855e081c104861e82334cd4a0d40dd8cb6544cba840ab8dc2003489b80ab03220094394822308d60da2055c00d0dc20464b628119001a1b84394864b0c7603741589237015504660c8800d0dc21ca4325863b01ba0ac48de95b481bb1b8400691370e5200940c88223023240ac396913701ba036401695c50c06152c1d240dd8dea0dac1ed80dd005a00a425195c48447192431d82a7097d046600686e1004a046413b82231149109e0778d7a854f40acbc34277801a1b8401281190446106a08cc6f502e205440188119022e0a9a111c7290c8a1cb437a836f04ee213c11195c4883700340e286e116690c6e9c08e7a84474d1c59195b72bd5078e0b0815b1c3d0786914902b05c5062e2a783f305ae062c6cc41918dc2003489b8519004a48a481582e30dce19e203ad16d25f5009600686e10e521914324864b0c7648dc89b925d0dea165c2d885af00ea473c0c886c503c6078401282f905ea0c6c0cc94fd0836156425f940709fa0ac4111934529f61ab2111c2f50445106e370800d226e1ca491b842700e90c6e0f086c50c92192c31d841b0ab212fc20597871dc60c6a20dc6490c9618ec2618963123a106c18dc0672b823532012c6e1001a1ca403a86f503221914396802504ef0de413b40258dc200342d880750dea1ca40c886c503c60c6c89b81e10b5e1924325863b246e109c30f8559201e009491394070561078603c81e0884f192431d84c30f96258a18dc7290c8a44dc39686f507b64e5c0918b3505a23afc8fb8e8c83c71bd400686e10e5201d40c885af226e48dc0f1831b201e187ca5381e1a6ce078213bc6f52459078e00686e10e5a1bd4394807503220dac8e783a8832319149a7853c80eb003437087290c8a1cb40c8807503c6153492683dc80eb00343708729226e18ec03a870f0a32582a03ac277001a1b8439683db03221ca432286f502f644dc31d83b1246e39742a685590d8e597430282e70a323f8c03a8b53181e0b4432c87a0832300343708277084e1ca432286f5268e1cb40f1854d0d8e0de40c8442784ee0034370872d07b61ca432286f52b3a078a13bc6e1001a44dc2d887290c8a18ec39683b1246e1bd413b854d0ab21b1c17387470602493417b85c7272e487438788350f524aa41c383150c0a109c607865916211d1e3a386f5001a1b84394864504ee1534363863b0e5a171c6cb870e8e8f0034370872d07b61bd4394864504ee153436392d30b624e5c89b863b0b8e1c3c0e293c329f203dc28c867994ba302a13bc00d0dc2078e89b8e5c801b1b8400681e302ea043c99082770cf24cec099875d0aa2024c2d7874726e25bfc0c94747897643dc926872b0372598a33cc277001a078c99081750cf243542d9846f098919e637a86e1001a078c13b93210aba1544ad4805d0d8e1cac1bc94488b4b49340ca4277801a078c08781750dea09dc0498133285656b491093410f5e066213bc1e3001a05d499d800d03c6043c37086f50aa209dc22686c70b4a1a543958379250516960068277036e47ba13bc7470dea1b8400681e31096169433c82770e4e043c40e85ed12cd212e990870d0e2218f4a9f481d83c6003413b85a50b5e187c12687270dce1d1c990810f02ea1bd433c881d133a259a40ec00d04ee1d1cac945a5801a09dc0dc81e30aa21bd42d28b228f432d745a9869b2db24542203cea91e4e0cdc7c742778dce1d1c2d781e30aa21574006932102ea535c37086f522521cac31d86450d2a1b1ca9f851924ba1e848e1881d04ee14640ce84068f431874302831f244d1d1e0f181750dc21b9c3a387270f42212c31e864f2f322ef4bc6979d055d212e370800d03c61d1c0dc85510dea1694363481d863e09349a147a18e4e00340f1810f0dea17ac33889668e8f1b9c2d786f522521cac31d864b29e2454c8e1945a8c0350cc32a437b94ba0dea258ce7d034e3d521bdcfb903523812153cb232b89078e00686e10dea078c23782a728724dc425796ff0d2a1cac25881770b66266c1bd44b1801a0a9c37081e308de4dc4b7f86950e5650e42588d49095e1bd4300860506f617b44cd92290c3d180623793710d2a1cacb7f80fd287212c4aaf824d0c010deea1c84b126de0decaeb4601a4c2024c81f9191290653b2153c6e103c60a9c81597870d2a5bfca6a9229001a0b8c0ca872b23ba0dbc8de85c52afe08a40918e111ede0aec79642a78f4200340ca82a70c021b8400681e30f4259bc373836f24c6) (q (ReplayFast.packedGroup 6 0x22ac393809d08e6033c0c588ab2876123c063418b8dce1b840c58283981e46920c5c8ab013a4d9c37084c700f216a4239943b091e1b9c2e286f3162235ec6c440c78dce16b477186e114161b843738d1d08e6187c6b884c7234a15fc83a85db0d225e6c0f3957881432f2c915409d8b5a11cc04e82830b5a16a445580a1019e11cc04e861f115616a437080c7035622942bc857f009e1714379870b20ea302c2ed92450d22399c32a82f705f226aa063c0cf08e6027430f88ab0b5226bc37386e1018e15e42e286f30ad60db486c8cfd1b19031e91d836c813b027439388aa8143171437996e4813b1b8404e80c72726229405040c781262652050c8ab013a16a44d786e7049a1b849c985c50ad60aa45998ac729961eac1d083e2813b1b8404e8b4b013a22ac2d489af019e363c37386e10b522ddc0d5857f0315027645585a9135e1b9c1268d81048e186411980cf091e1b84239809d018e303c4ca892f005a02849c584bf09ee1c2c2258d24818f385c0634d8f813226524d7c9af0b89027637386e106da22ac06780791b1e364c2d484ef0b8a1bcc385809d097d364e2d485c5125e1c2c25f4d8f890646ba605c693242d031e6d988a51b26031c6c485050a0e11e20c5c24d1b02091c03c818b2a5e00b406a418b9cc6385c0c5409d89660272141c9950126302a08cc17d0231033e4558727019e187423985ad0cde22ac25a860505465164058899503da4b9405286150dc222941414b33914a0db2141c38713a626ec563867d0505033e45580cf0e4f16a459985c4819f187437085ad0e4e3b8c0678b4bae0a15e449b88a4819f1c9c27e80cf0b52165c4e489cf138e4fcc4e64727915611cc30a80cf0cde187437386e10b5a16a4605836d114a06ac4889245009e15e42bf896f1cc217145a586f30e4e413432a89b3039a0fcc98c8ec49817265404c8da0932b267cade436d939e271c2838c0a819f187437386e10b5a11cc0678ee30a2e020c453899528fd033e37094cb0cde187437385a91156033c2e286f31312363c4528e610356248c1b683e09b1f120c33784bf0c0615ac6c640cf8b5a11cc607899f1dbe4d1c08080cf03253636a8582a89b1322946b84d7b89c212b42e286f3013935c62fd941e9aaf170c4554d2faa1e379a692d19f0b8910d644084350ef934560b081671c5933f6b2e907e92031e2c3c68777228253cc0a140ed99f6042448087792282230424794d50a3203e426380ec99f70424480877922820b54a464c0f8af224da4b1cc0f1102142c4b14cf98212240267ad15b09e5065e384819699070b4446a4c7b9dfa0c247294c15a39e0a4426240eda962379a001c0ed000512f60c684bc981f03a48a144938cba124a480c15b12012ffe32d96b897cf058470d496f890a56ea190c24b064106be0d7892a891312244b74bbd8d064ed2204c37908112e2e0718cf496bb173cbad48c98d0e2322483c0e9120d21861dd886096b31bdc68a4b53910e065449b836f0af25cc25a8d6530352069c6da4b4b8bb633e249bc7a103291f2627987c909ee01546e9419b8e6a4d1c0cd836f06e641d439847cb8dc2477a154cee70f9624dc79d40a3815606540518d4c812b02541544b398dea2c42599c6f3162316b4b724add876e4db2455c6e7115526e61f98e86936f013474f49af8de626224cec6470ca213ea4cdc36b2d2d25ee2e8872892cf173c27985830389258e89f88c092532ffc494492fab8a508429c85949253392c67b8ea491ff23fc363491d8db2285247fc36b07bd23ae0e18581039114f6729853d1f2d22166d48e511c22221475748ab8dc2590a442d01b1101217e7b288e9283d2156a0e83f319f63662425cf551cfa0cd479d481d8f56181e3038f548f9739f467b8e368463184411841998de60e840cc47c989e645dc214c64d0c8a13da0ccc42903311ea62e784f28f431bdc94f475d8dee0dcc4d786c68e8f0dbc1ef46ada83a0b441f988ff1d8919e604690de86670cd41998e6a8c7f57649b1863f2bc917eea0e83f3264e36622a5ca032cfa27ea29ec3091df912960768c7a85530aa481f44a39c264c9c6d54291a41611ac148962089232d2c2fd441b97163ce41f58f82880f42a4858933c86d33e941f78f8c8507197c1418b390d350bfe19885fd065507a6a7f82ff03d20ab213bd3a90d3d009632c865f13dd0036370800d226e00920f0c0f9240d06ae76c819f1d61064619393aa804b0094370800d0dea1ca43228277032226240ba85af17290646370800d004a1ca432286f5125a1b840068025035609dcacd923724ba07849ba8729225e157402e8e030322297497a4277804a003437082770356566c91b925d06d21ca437a8645286216bc83c937103224b7c4524277801a1b843948645004a1bd4496827686d300940ba84730b6509de012800d0dc21ca432286f5131200343708729004a157402e86e7001a1b843948645004a05d437a916329ed06ae00686e1004a06ac9ba8175172a0b7439486450c9618ec37a953f2a4906ae01286e1001a1ca432286f5125a0094370800d282e1cb41ed81ab2862536c0e241ab801a1b843948025282e05d40d5827706d21d7402e43698a3206aa13bc1c526ce3b8a0d5c00d0dc21ca431d870d0e5a0f6c322802502ea1bd49b184730dce16cc83c85510d8e53dc18e8491074d) (ReplayFast.packedGroup 6 0x33c36580ed17fa309c956868b079a225a067c0cf189904061dc83c3169d03b6822883e819f14a461a80a3a7f64ab204ecc67187e301c62585290d6216d431b862d212e2f8a020cbfd07962f62013c0270bd602742f685ab2385009e2d48041004e5c4404e802701460b7414f86e10e19028e0138709013a010437982d70ad616ac2d691632a76028c2c0857f0b9e303c2e1848f172a0b7413780ce814702742d685ab004e54ec385804105ae13cc78584470882028c21286052385028e01387090b5616b404e82d72a76010427982dd0742160c5ca84c7091e028c0ca80a10945028e04e80270b5a0b5c2d5953b00820b741d083df095901062d4809d03362c64013804101da1bcc08085d10afe16042bc82d70b5616b4399953b20ea24dc38682910c7619043218a5d0e56102c6de836b114e028a0cdc09d004e03b408086f305ae19cc1f197490e663052080c5a9013a009c02080ed0b861bcc2e88579126e1c242bf858105ae15ac2d585ad05ba54eca9f829d04de123c06740ed8b5203b402080270de60b5c04e819b053e0a7414b81010e1a1b944c485810ad6176c0ce8a5d125104063708c1481db16a404e819b004e0e8414e80410bb6170c38586f305ae16ac2d6953b01da23ac3ef884f2716521430a869681db066ca208026808316a402082d701da04020cdc2dd0139040652e8fde81db1f2c01340418b8602740138709008220d416e4041813a16ac0138709008248dc64482d70e524e2c84085ad2a760b741d083871fb6066a020c6e70082009c379809d0b5a16ac384953b01da458c7858f9718f61d7a076c1cb11d62bf42be875d24ed0106013809d0b5a16aca9d86f3008202742d685ab004e1c24a9d86f305ae15ac9308b111db23f8c7588e1329624b542839142808301042be88fe80831d1c0e240278b52009c04e80ed2a2a1cd402081e30af213bc27381010b8a0a220f1c02701da545439a97848083009c07695150e6a027416b856b008215e42c0857f020226449fa85c5053a26242254041804e03b4a8a8735013a010416b84f30af6040414e84c10b8a18fa076c041004e0b5c04e84f70e6a1c8c07687350e4a0dec279857b03c513de020802729960f92221c441006903b6a6c90508083009c16b809d0b9e03b40208cf481db0274076804181ee013c02040ed804e173c16b8967160a0dbc076837b8e6a1c8c37a87c8804f16a401341e3997652cc1d4419ba66a169a080c3af249a0eaa013c09d0a1a17140808581004e44bc5a9410186f61cd42e2809d0a1a0e1c2cb819b0202078c897973083c744bc93081e283370dec39a85c5013a143416b83e303361cc489781e3004d0f8e644936286f7171404e850d05ae0f8c2c085db1912110c3959363225e0dea221c5c5225e4984443802687c7171404e82d707c61ca4644844282030b2c08086810d062b3a080ca5d02010f8e39a8fea833716ac39a86f505ae0274b7392570335078e3928b39014104060cb8ae5032e2b8457593f315d9033e4528d7d03c60404067875503a613dc1f1450d8dc214342e582d71f15143616b809d0a1a03dc9ba943101b2171492b450d8dc2027416b85c5091e06746448fe11b523844bc29327099615fc7ec44f79a3602b422b85071b0a361c21a8d7e8983172c7088fc70352253a020c5ab0b5a0102256c5cf19e90dee2e5837b129d112e7088fd91fc2132c44243778c9218ec260938b0ab217121b6c65b216a356216bc37701390af607f803f00d60b8a144cd7922f90a0e75681a51c1d065e32d95131ab102764558197013a11cca1a41d5a3460ae415e8dd8816f115c05b410183c6451c3bb8ea3028622040848e22818f174491b409d915616a4063857d02020a0c4558101013a031c2be85a90b8a1bcc36385c306da22ac239943b0296160ca50857d00a21b9c37084b5094e102c16b81bb102e0244137803503aa1eac7608e371e760a2477342d78b0616042798f711fb60b4450041018dce1b8404e80c7020206c43d580c70dc216047b84101813a031c37386e1020206ec3d581010dce1b8404e80c70376181a0c5c0f929a9040616b809d018e160c45594a10b0215f4028819d0dce1b842d685a908e623ac225851902024a5c041861d27a2062c68a854f1ec5112ea65899d13361b1a16bc09d089623ac0638583115616042be86e70dc216a4239814b033a13dc25684a90b8a1bcc36382d70c0a1434a65923718bd143637988fe89ef123c7ed85fb1ee1112e37386e1013a031c0dd85810f563dc216bc6f3049a0b5c96295f887c73b3ca8b8d9e85af5974a7f42838f42024c2e286f32bd5031e37380c7013a1b8414181b910390aa68a3896885071b9c37091a4818f16a445585c3115616a44d7809d0dce1b842d6856b0b8a1bcc06384af050641d41b6819d0dce1b8416b82a886db093415195f885af1b9c70b819d0dc211cc07789b906da2d5416b8b150d5a1434672436d83821eaa141c1c7038a205c1d0943101db532c1ef40c7891e15ac06382831cfa36540768ec0850726e41f98d9901da3b12063c56b234a15fc06340cf8f161e343bb9141019e09044808dc2819f36144408d86818f067406380cf0382217c0c5c2d505a22152067c7ab17f6033c73e409d813a16a46ab40cf9b2a258c76040c79b463aa47b28cfb1da5027637386e10506)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40445a94be39562288c3668ab317c62a4a619cdab1b4e1c246cd46b9868a1ae2613c4232b65262e44e889b2c76262a429c6cf10a5232621988c8815702ac3884c21842a1eda60ad1890dfa19a44f74c0fa94e187c4d0847109e51cbe2e98e750e5d302e0e184df038d301e36987ca928b25145044c01a76e27b25fdc5bf153e452c5324be3aba62a7a43cc6df05de21e25eac3a125d12f2e0bd967686c70ee41b190f29773422c4374b9589fa16fcaf14b7790da07125aac9271f39066604981991bb52d4e8c48aaa909b21349d54b4f8ab63eb25a5cf170ee63bc259cc26b05f607aa58ccf8316323a52599c6c515d92c6619b8f1c81cb0394af04b1193623952533ca671ef20fcc7a44b0583424c9a256c159266e12b4afe4af18d8232340a24aef828a10348c54aed99a60e12154c2b503e60eec154876a95d71b0c36091c495d30ffca724ae580fe550a56bc25115ad2b8e1f883e71ea12b862f5934695bf17746d14ad98716522a13dcfad04f63dba567cf7f1e6a0fcc7a74ac791c600b42964a6787e20fbc79c4a0b9e9237d415d8f14937326e40d18dfa93733b2c0d48dce92f725ec70a8e5e935f03fc9bd40bb81760a64015955c93374c347a583e71ea926564ca8eb707de3ad24cac3f11d85263e7d783f11ee125ee0d1819f1d29259e33c93ff29bd258e19a898e929f3f240d38eb08ce3021c64042238ce2088a3dfc3130f7e1bf2250c0fd2aaa48f4250492f94ae2b041c989f285232974148492983d21b1a3efd4790fbe27f247fc6d70db228da455c65b0cbe27d244bd4532e4d221e5ea871690bf2c341cd8b8e90ab3efc2ee8fb8909f2abc5118847ab1628ea419c9e7146a2874ac58a8a8fbf0f0c1e089d88f970bac1c493d88f93529c9bd47ab8cd245623a3c3b921fa226c804873d28c9112e1a9844a8e4f099401a46ad9fbe17747f2432f84020cba31fd2cf23ed181e04693030212419a2fdd5d10372490a20dc83b217d0f8e1c68a5086ef381c7b18f8d1e4a558475342d7816652d2148d24114d5072e29488328337395c0d28dc6823304640d381a51bf1046674981a91b7d040622b845b1f95010608c810100821b849b04119808216ac08087092869040608c85a90082009c2e28cd928c217446ba40eda23e515a04ec04f00aa13ca020c119013a010407683a105b903b63938041013a16a42d580270b2e03b49fc963905ba380c14e837715162a9453d961b14d503b6020809d0b5a16a401385970e6a066c14b839d0b8a47dc4238f951df60c245144041808203b4013809d02022ce42d685ab2a7606544ea83dd17d9066e16e809c820316ac3999711059616a41c3859705ba25ecb2080c71e160a7c1d1867b0762470c302840d0d5a066c0808bf283370e1c31f819b16e22f6446a8c4683370f8c3698a2881db009c076946082032d8c5e888d5187503b637080410ba216a4bc240418522010407683a3039503b60768291004e0b5a076c02714ad01062d480270e6a01043038387004e1cd402085fb0d960a440cd971d15a901062d480270082310461f8bf3186e0e1c0374041804e0e1c0208c4d18962ff4365971d17b101062d48027070e01042e7802708361d1c148810101d91d1e6338c0707723f2220dc02707622b040768290808301046338c0718661ac48c2409d813a04660138aae813b027408c841b0e66153c393c02728c1106e08c809d0b52009c20d86070ba20f6c5b18bd1077617147e2450da1921cf427b441b82320274013850d0dca51842e883db0835143608c809d004e532c2a781cd15de2ba456f9185211614322a7c3db2c81046608c809d0a9e009c2d48bf30e660e1c30385d1018e2d8c8d28bd118760d0c4994119813a153c37a9711004e1c9c3a3907505ce066c08c81cd15d104661c38119076e0ed4568411982322b7c56891850fb65ada3a3c7332d891c9e39985d10dce4692356cb5f179a2e748b98c308c7f2ff45f78a55169e2f0c3778529230a179410f86dd107255648438b8f251a0e8c5864607839a2b8a2fdc1cd15dd153e2d4802715160274013854f0dc2532a2a7c38715824ab444490f5204a153c2d3d18514f5153e5fe8b7122fe2f622a1d4cf0fb64612286c387255913de3808f730dfd13be36c8fd689831bb436a9209221512b636991ea80df559c1dc8b470d62226c2da873d00dd128e1da96b688970d4404143e38a52150c8c2437ba196433437f409d8b52009c04e873506f60e7c1f18ac286f7027439a87090dca009c14881cb0de6087483a8f6d07e63e4a04ec291013a16a4013837b073e0f8e5458aa514520f360678a4086f7009c0e5883514ae0b5e1dc8a6683c748c442041cb8b52009c545802714ae0ee45528a29214e290204ec027013a028ea308aae813b0e1c01385a90522027461f8c3717a24264b97409d870e009c2d48291013a17140f181cb25723faa04ec09d01462a2a04ec5c5013a01042e78fea8523009c561428987724e9c8058b4683c74ab444490f51fe6078c2e7828901da0fac7b841e383c60a26b978bd883c71b2c2949001230a1b645e641cb98ce30fc6258bb917c6033e1df90a68147028c55280cf03360ee4076419b9802073456c40cf98b2073457840a398ae2bba020c041188230845f98c3708fa559c35885b48083033c0cd8041077214a40518bee8337) (ReplayFast.packedGroup 6 0x330465c8c7519a233c466f845d04f2012c07540bd864202f422685ed0be205cca0c8c85021e025ca1e933b0a7e17ec6be8d1329ea0514206864d0c7a12fc2f585f10bde299455588e713da31bc656803503e209f40428c7d02d2332a2fdd42d0bf6359447340bd8dc602f4a268cd50c9e1b0c1c1863d0e1e0c84a1e94f5028a1034326863d097e29945858cac99ab31441904c9395d612ee25d8b0f9ac6324a05ec6e301791f3666b85dd19a902f6190944d287a193c36185eb0bda02f45588aab155a1b24557867d18a20e0c7a0864f0c7a0ab46df432186421b8c6bb46458bae0f6c2ea43218c7a36f419086e30e1d0c862f08af1161e1f342f8870906422d043224d5f828a103425d8af119252bbe0a2840d0c9a18f42e285c30bc22bbca038dda9a271b8ca264ced95e2321a649c1450bd6597c5424c91992217746494b0f8dc62c3a655c1bf27d52c3ea268af1028a10346558a8496072c3c5814ccd8706014a665cae7028a00f43a491392282357ca8c8c7c997305a46994c7f99da332c11d8ccc95cf051422d845d1abd004e22d80128c8b05142068cab18fe279a214c94b1a25006636086450032566c048858d08525ce2322cd650c8a193436085ed0bde163ca9684f119724c7c0508ae69b8f09346e34dcf8d8617ac2f885e12e9a50a46e3c32920bd17ee08794712b4a4b7c2fd94da86b30d644bf4dc3895e5d526dfcb0b1a7902f631e85e1017a0c8c3874c5184a631aa094c54102511f3662885e10f9936f657885c499db332c6764db7a86251b26d2c02300d204d2273c4e701a636926dacfbd0bba3f0a6d9c1b924c136ae2a0894a989b171c2e28677189936962758e549b4706a40d18dd08fa7531415592730fa6083a0cdc19b0342067c6db4da188c6367a6cdd1cf1b35367e257943e823f091c08f4d9ba416487a6cbc07900fa519a013c0270019364e4d48d749b1f19dc28b95d90abe58ba109d433210a084a6c6c4470b21362670c818f0069361e30a908089f3063427c94b89b0314cc8e794b9243646626bfc70f1af701043744d7981e24d32424c84906f935d621185649ae32b940994d1d9d1e37dc7bd80e51e2d0b1634682c483ab07547aa8f070582379a56fcadf1b49319e7188f3106123b822c2c45908ba3f3209cc58518cd02f605e91cf0271086607d821898f7347463d4d578b22339c2b04219897257320f2c1e52c2904e609d813900ee0862199cf0d06663a0a0a3d4232de6051a692c3f31e79347629981469a3741a41ef4d15ade6171267ec5330b212fee5fd8fa886eb1bdc1ba4cfb806a2b2cb8c4443813a110c2794cf582920d5265dccbb1e8933962d685ab010533661df86d9229a439a2fcc6170bf12d667ba8e891e862d646f84cbd99ce164265dcf771d1637cc0728f12925341e449443059d3a38941828e38993714a42774c8d827650a4afd4c578bc2315a3c0c5dd0f0132061328aca96b3039478844f98b5214cc27c818f16b131eea1194250b1d051e09d813925d6051a633c4671e65317eb79942318b352e484088d098af099c33a94c524e61952626c55f097d12e607d8c9b0971311e03c91b6808b19dc0224601a7a609343378600987f05dc2d9491b8dba1a2448d4c37a1421894a474c218a0e3bd25fdc5dd1f4903b61e780ed2d6d0b3e167819692c314ac4b04943928657c25f1c265040641ea05ec0bd2dbe02fa5a9c02b00522f2c09c4aed878632f23e0c0c129c10fd61a282d10776087c1fa87c122dd246e10f83bb05d20d14ad148e187761a2494648658cd244aa3dbc3eb032d13062f284c08f6b0ee48ae4747a7961a7c05284752d911ac6b6c9618807f4b3c01f469d84ba0ed477b440188024a4a284c5270a110d8e358973b06c5142637882eb0da64c1a282c7d7094513263ed886486970ee440f908704ba0b44b0c969b0992538219cc677123507ae3a381eb0ba61a5419c82e114a10ce62e99701155e30dc50441eb95261d1c34e8a7703d62f8c1ed8bfa83d72abc53b834b155a2ac432d8a9f08fa14ac37783db11ce2d4c4c18a8514760ce436686c914462aac17a96d115da334c0bd818f0b7626a441c820510b630840f5433988661b6c37e8891111e216c41187b506721eda1a5ca7715622abc1ed819d14762d4c1a586c90c2a2aaa1a5c8e511c218545558a0907760b4434080dd22f21414284834b069211e234eca7715261a745f1caad153e1d4e5f190068d3b29dc557868114a21bc45498a3b14121b7c177825d186e30fc54f852b08fa1a7454286151556178c32c87528d3b29dc23e8aaf05a2097434086f1239e299491f865d0c2a1a74b8a8aaa987f1ccc3a34c37a0ae2ac261ace290ad1309e435962298030b441fa4bfb8e6644a25f1d1552b292f2e3378c2696a758f4921965090ef0d14951484f890211fcb6d474797962acc54986d7155e19fc3a38a09153e1c5c5a9889f2bce27b23a3c747155e2acc33f8bcb1526288c54f884f0dae1c5c44d852b0dda28ec1748877155624845fd898b1509213e42789ec979729445498ab3155e0ee454f852b0dae42a444d90c9113e207c4a2c9450b691d1e3a38be315662a4c557867f153e59d444f881f18022d4e5e595d08e8f2ac45498ab314a22d4c3a389ec96a729445f18ab115262acc54f966507721ac487e97292396226c5428a650e7a)) (q (ReplayFast.packedGroup 6 0x20060038e26854b001c15247cd800e248a145c00705151ede003904c8f5f001c487479b800e24b23cbc00713111e5600396e48ebb001c86b409f800e027a3abc0072aad1d3e003924c89ab001c26a474b800e47b23a4c007268d139600384e48d8f001ca7d46c3800e53aa360c00726bd1aee00393c48ce3001c9ca4655800e1d5a327c00720a1102600384088c9b001c8cb463d800e41e2315c007215d18a600390688bf7001c32a45f7800e1b1a2fac65b2d4117c61e58a428bdf27dc8068a2c88730fe421c4501931640d2021c38d0085006e23b801b0a02200440584ce8bdb0f0c9d945eb8cb6199c53545e187962fa22a3c2090dc60cc2075c6b701d513fe0d48e7e89ef401c5b744d1a81e362225dd2791121010e0219160896f31ec8cd4491821e4b72226d72f148110ee0038173242a1b1a214c0070dee49348f6440fa152500ca3d43ed937e0e5c4eb43bda16657a21c7cadd19390e1633f868b14f50a8615095c686b35ac4525434f9d0a0c6c1f68dec8643001c25b40ed8d1a03b2172cb3d2b310ab605a8d8e81c30384338406f871a01ba02cc68300b109f62d5964484f30e2c85d4245a156475487f422b807a33a20ffc04709fd07c612289a483b71bbca2f41d98cba13420c3c16912810516085964e800b503c6e04001800a0002085c62b0c5103ae36d8824817b119c4a440af88b21d3a051c459087501661da908c803327b41c58a50802b03fc2378d448023275c1c689c2800f001c37094370dce001e0a2840d0d7602f40038011003201644bf801519250166361807d1b8d00560088007017a00646e78014803300440038145081a193435d863d00322bac99d8da500fa50b44bf84bf161d006605e80191682001c008864f12fe1ba46e1863d1a120abc03584fd0e120e1c36083ab2b261d740918d0f01461a0c3db83bc803302f437487090022001c00ac145081a193431e85fb2be5004600380bd028a103432786c30c7a004400a832b28ba00646b1897f08e22d0403c95051a2d006605e80150d860caca2e8c990c9e18f400c84fd1682370c1568af1028a10342f585ed144a289c50e8a2913ba1b3c4d68c55004a19f413c84908033001c05e801515e22bbca4440158022001c05e8d2b0dd2051420685eb0c7a17b46768d6312fe11c403c82330f92345c2478cb300b208ac1a78d5b1ada36ac6544011817a1b0c008832b28ba32645114011800e02f43748ced070e051420686c30c7a17b46af84fd12fe11c403c91351a2e570c5568aaf1446178433e8bf11561001e05e80111682001c68c4011800e1aec5758145081a12ea003c64f0d8618f40088383000e25fc5a08dc3048e093415880eb017a1b0c4bf824d065236e2003c011000e00541288bc100322144a5185e1028a1034326863d097e172c09794771369006600c80bd002a328c23397992852004400386c30d7617ac2f892f706523234099853f00b200a45dd80b9091e1f34057823d046a336a057cd2b0852051200cc01510a202f4008864f0d860e0c00a80190bd61784a7a81ed1556457c558401985961b0c2f585ed0be24bdc5558aad14a22abc19486590cfa288c34d838f2eda27b42f08ab0802b004405e94888023001c05e86e91a56051432785eb0c7a17b46848709002225fc5a08dc300d608cc3e48059055e123c1d7827d0a7e04bc4a589b506b2329c6ae4011817a1ba438480070c9a00444288c891899004605e86e90e12001c6848d2b028a1034326863d00b231fc00883af002a12fc2e5853f025e0064a4080031aa1006647288e7199602144d34015817a1ba400380111a1231fc02c8d2b102e00546b28c9115ce051401e80470e9a1d9488187890e12193c66481a1011a4c0c1d580af06ae0ec4392818703060b9485f847d0216441a00ac0bd0dd2001c38480111a1231fc02c8d2b028a17ac5588aab22be17dc4f68ab10cd223942f68aad15ce0e1c0a2803d0c9e11e40ce90dd015e006439282e48023001c05e8d0918fe01645738d2b0c9e18f413782af014a076c0f8830104fa14fc097879519222b9c0a2803d008e1d343b287490f2e440c3c4879119921f340d0808d03fe07dca5293030bea004400a81d90d1e06149078b8b21a507c65738059000e02f46848c7f0c9e18f415781db1aca34ac0f886e884fb02f464386e883e32b9c6648c870a7e1c241c38145007a193c36185ed039a0ea41ab838507621c9417281f1030e1e1c3a6804d10fe23c20f8c1450bda2d1c85f85c7113620ec247873d129613dc43f8abc83b709bc05e86e90e12001c68483871a56051401e85eb15622aac47286610d92457c88187490f221e5c0f883010f5e07dc52881db03b21c0c1db81d283e302f469588e52846051401e8479033a4e4c2a34007817a34ac0a2840d0c9e1b0c2f5863d0bda2bc40f8832b28ba3264003897f1682370c11987c9055a123c4ee8a25143a22ec636840f120e3152003c0bd2912214405e82cb0d860caca2e8c9915e234ac13785e104fa2b9c0a2803d00b251cc66487cd020e04943b8876d0f36001c11e94aa800f001c3a4427d8bd617b45d38ba9173e2eac5d686cf172507c605e8ced0dd102f619081f1012e02f43718b411a020fc469e41f18dc635dc3718321017a316ca1e8b410e963144075863d0e1e53d432786c3199903ae0a2803d1a66) (q (ReplayFast.packedGroup 6 0x4c4c0228cae8ca72684329947e937b26847b88911137a12c24edc037272636524dbc45f08ae116c7b58f5f1eb213ac2bf90ec9343268437489b722ad245e26f8916937b36cc9d549b79a0a19c24d0c19d12b3247c7b840d781be03c406b84df1ec924960ad81611cfa18d471b48b3a726379a329c19d27251906a1d8f6e8b5b094c4d045139f1e36647c385131bdd16ae7c883071c9915ee11c92c68af31b149ad84d912dd14267508acd06230ec4188427b8db24a620aec39511ee28aa080c57d0af614e429d85790d7a16ac2d6953b008216a42b584c709e2190432984830e1e25642e08fe11ede3f647e88eaf136e040407988ed007a1fe43f6914104f608cc032815902ba39447ca8351026d09ee2d680410b564b9413d949f1b5107ce04681050f161e348a387770f061db4a5288810306003c0f986df0a1122be56c90ee83ff021c02380e9006e07fc23c486580824c02305c689043e182a25cc2ef04ba411c354817d1ffe454444487d90df620ec31291148543090c5cf4219843212e415047bd8c7a4a023d5c7570dd11c0e37588648c7314cc3db45bb8e6616ec4e78a510a96032c3949237155e18ec51d8aad05a21c3c1c388d480eb0ed403a84a28b771ccc4e7854f8a9e07aa187c3952b121ef4187454b8ba207aa267c4cf10224ad2282c57900190b961728e8e85b353241a282d919b2450c8dd4501871a097483186a70d56255c282410b821614021a5c5cf0c721c0c1a5835f955e2aac1dc97271136402486487ab0df20d7c35486ab0d9e152c2da435f8cb2178c61688af14ee0ee4b93889f0de211f441883b92e4e226c8648a850a5216ec3a1835e915f1be437986590bc60ee4b93889b2012227c29f86bb05ce152cb4d817e8f570ee4b93889b0e7a1eac558838d2ea11eae3648ab0869718e462283b92e4e227c2e787031886178c612865906962db238fc5250bed1c0e54f87030e3e2abc6168a7707725c9c44f889b21921eac8c28a848f571bcc29985a90d7622cc2b1831d29311c7e6168aaf156229dc3d582450cb6260c4f68a6520222a12381caaf0e06288c38f8c2d1b225c9c44f889b124a22bc54249258de616a4459935524460604211921a916716fc532923f27c522be2948c070e871b6451d471f87725c9c44d892515611c0e616870317362bfc23e83b90716096432f931c8e070ee4b93889b20124e9c4f646398ba22aca2d1c6f10c71152e31b847b08fa0d8460f8c0d2dea30ba1b1c5df108a210c40f90c920425862188c17b1b91098e39992c484c3281c0bfc9fd0196284c860854b02fe28040658a1313fa01bc50886f30772048c5079727113a226c3e2900904c2281429985a904c627e49688b8b16ba173c506858f0daa04f495f89fa84c7032c5098a0913fa0ee4b93889b2012227c40f806f142227ec8b889db074648949de89fe84c3032c50989fd07725c9c44f881f113619fc85f883b00de2844860852b0dae472c3e589ff13f216fca6389db0cbe0b5413c869f014a2e520bfc0cb142627f40378a11077242fc41d84c7230a280c38185db033a098c0bf9224830314cc2d4893d0bee164418e942282ff27f40658a13141211f4345838706c606040bf83b921e2226c80490bf107646140378a11218222cc45785b50d5e1adc297836104c24b6439b873907461d8c4fc876b21e222743dd81d1039e53a44b883110e3e0d34281873a84c7098c0658a13141227f41dc90bf1076461434591230e8627fc9d891a7200a55c40e881cf08b252943b2882d0b451c0e4fe80cb14260ee450490bf10764614501847d0d16448c0378a1102461c0c3578ae713fe4a6c8d3924b137a03040bd969695cf0ee42df83df1f891c0e4fe80cb14260ee485f883b2355098e4fe80cb14260ee485f883b2b29032e50793f10196098cb7f8a011412141c50389fb140a1b7c4fe82ef15ce1c0c8e78a030b324fca381ca011412141c86089ff0a32359cb6e426381961ccc57340cba7e2032cb158a0114121744507872d13f627f4860873314224aac095c86917fd032e9f880cb0ba24ebc50440cb940e4fc41d885d1033a27f44fd82ef1412430445988af141e1ccc50892ab071a196c3e197510e0649b4444863704c2098c0bf90f51ff616d450185250d5e14bc46896f3002e1ce421787b7027a06ec3b88763221a4afc09580cb13f237d418e8dac975b196c9dc4bab86322ea62aa85f6974f1b142aa832a973f1dcc79f4b938dae42e42959130971705f44de472784d21c9a0d5d26b03552dce2f68a5b076629125b7c43323e92d965e98bf507661bbc6088bd316ca2fd461e847b0cba0b44b6542cf8d060b3a5a0cacb0e9d2bd657a93c0961f197433589f296175424a3b82b095e30b44a314aef82f64bc2575c9e31432562c5184ae7942228144fe90c113f640c45034add96e60b4462548c98db62322109c477100e4f22003c007042526d60038d1a8c03001c3004375800e0dd2494c007125112e600384b88433001c10c49ad800e4e624d3c0072179269600395b0865f001c1974999800e30a2250c007094102560038094926f001c49b47a1800e1e822d2c0070b492626003917c92ff001c9cb4949800e53b24a0c007261d24b600389989247001ca27490f800e5972478c0071d31100e003840291cb001c9eb4851800e443a412c0071f09) (ReplayFast.packedGroup 6 0x1dfc3bc879d22824be44578f071b2a08bc0f8848d01fa15542a892fe805f0c8c7a583251dce0c641808e7d021205ec000819d017e1dfc3bc879d22824be44578f071b2a36dc114822f0ba200bc827848d0aaa1c4452140c384c21a3c05c8301061639f40848461076207cc0ce834307de4eac19388b90186097419b80cd222104de130830b1cfa0424046819d0306097405c815b08c20ec40f980e3008e1e2c3c891470eee032467c80bf0d1e0bbc0ff86df0d1e3cecad18325043600ec77340b983ce098405c868f08c20c2c73e8109076207cc04680e30002067490c8f3b026e19e40c1825d07de129c3d982c3066e08e406194cf0fb220ec8c28a34894f09748649009230a4444a678b84826f056c000819d0f0e1e243c2877b0f1a33e410581d31e0e08a43b9802f1dce04dc9a9859b1ed5079e1858e7d03e600040ce8d0524323cec25387870ef6082c783822903ce1ba42a885f6894f07cc230830b1cfa129c13080b902120ec4046819d0cf2060c12e800124323cec34783ef0962427c3d990c92012565488894cf170d12c600092191e760cdc25894cf142912c63ec883b2b2a28da0ffc0bf05de082c1f7909f22da5ada05cc461061639f4084815b076207cc130808d01c6011c0ce94b1260651ac4b3852b0eca1d8c8a386df0ef61e143c5818303a607fc49a82ef1e76082c1f783491e0e08d405c44a782f6030418581c51cfa0424230808d033a15ac2e88cf90ef21e140c1835707bd0c2e185846183e605ec06081c9038609847aa82c11e0e0004a0b85d104525d2c5b941f384c202340ce8e37020e07cc73e84610ed61e0c7b88183037e5d5a230ce3702c257f418081f31cfa0c2c000886d10390c2e0df8f7083e738dc0838161007205ec130808d01c6011c060819d19fe04f40e183b106161e2c3c68791228e1ddc3c1876d019233e405f81830d1e1b7c0f982ef043609744b995a2861738dc083816104c20234071819d03a6092c3b287870192060c0c2830b0ef21db4a7485432bf90c2e130825d0d1e05ec060813d03860ec40838161007202340718047033a33e405f86df05de24d463287710436427cad187b307de514210dc56b098e085c10d9103002e114c21883f704eb11247af424b9c6e05840ce876f0ef653a4afe8cf9017e14fc2cc8301068a15ac7b58f3b02ef05dc6b485b2846b15ac3cc803b10f61d341b0859b0faa3dac41190d50ae611547ac422b833a3daca608f5f0bba3d94308955284170cdc05f41ff82e600041aa40bf82b64c1205cc7731dcd02563738f3a800308d412580011d8206e47b84001817e02e40008009895e3dba000c0951bce038c05f80b9000207fc7b2848f046617747b88f6f1ed612d42bf8f592452116c29f855b001238da0ffc1eb0ad6038c8a18274812b08d405f80b900020d0c03c8d05102e19dc0ff943109da02549d541ff894e3dba0c4c4af096a3d946bc8f58817f08d41a180bf103a058e0e08f70817f379c64a8d950172123c0008235046601e40ce8167160a062448384c70a064b8c7b240b9800208d403c8081033a058c64a8de70172146c26b8f708173038c0b3823300fa01e40408f65041607fc05c80bf0052131c98187650e9a00e401e8f6f1c6e42247ac41ff83fe365205fc0bf017200b4224856b045609d673e858b1ee108ae071810928de1df41f793531e960a8c773420b88b6117c7ac8f6b2a4215647b741638002338c7b295091b2a08cc7b881bd1cfa26dc947400184ea3b041058f5f046a0d0c1198079010206740008d9502c6379c1858f6508ae4a3c1158e7c8617020403c820b0a45058e0b381630a463d920b1c45703fd00067b7823502ce082c7af823301020674a1d95090b8e3d946f3816308ae23a4000416384163d7c0268235046601e404080bf287654242e188351eca377c29f8d9708ae058c71b42759ee206e411a824b86862072115c1bb1039082e7b7820b1b2a123c7af804d046a0d0c119807d02ce03a41158f6509523d6422a894b120e14fc760933b2dc648a402093aa84573d7c026819d08ae241c9c18ec1228e08aca87815f82be379a115c15f11d1082e2478f5f046a12bc25a8f651eb2059c078820b009a116c01e82330e761fdc4a5807d01023c043ff822b2e4908d61298f3a8417131ca1888e883fb3b040afc1b71ee1049626f8914815b15f4361408b89ae43b2005c169008a365407481d30f1e20b40af8f5f0f16451c23083ff001615ac87694bd098e34ba005c169008a365407481d30f1e20b40af8f5f0f1a45043c5877712020a6c247800b15d220a40534045937a2684a3f8e7d1ee224448ee8f65136e067404c80d7096224946818cff039a194c6ca8db325ba2e0c7a58103021e38dc09280452aee1dc4045848f092e3d64a7280ac824b2684488947f1cfa3dc47b792dd021e38dc08184b11b663d2c0ce957f032a194c6ca89bd13b647747b289b70132035c024892522065b343b8853f001e0c041ca830b212a3b9c247824b04164b142e440ad9e9608cc6ca8ee710520c2c11a81fd1e0e17cc73493cc808b3d2c71b81051b2a340c67f853f008a04943b8808b091e125c3018f591dce20a4236842d0be607f2045c75b0ffa02b42888515015209d4340808b2b55180e2478497195e3d62022c2331e9638dc1858ee7060214fc37396e30c06)))) (q (q (ReplayFast.packedGroup 6 0x39f49d5804124d5002e0048f6b08e6025c79d804900263dbc0048f6b000224940228d050f3638dc01c89cf272650ec6f38f65001602fc973946b0efa0d342819102801700e40098f6f001614fc0008925068a0d24afe803b0ee1004e005853f00123dac0008d95012a05d431a8e7d0192004c2d94095817236540bd80091ed6000449280451c6e041c0668e7d01ae0494229846f1eca36c494787590ef602540a0412580123dac005853f002630fa06bcf3b008a38dc6ca8097019a39f400580b90186545c247817b1b623d94064853f00123dac009913d0b65030e3ac80c30ef602fa066c0091ed600044ac40c9801211cc7b540b99b2a3dbc005853f00123dac02280011a0a11ac05c8e7d02e216cc02093ab02be171481b8402817304240048f6b08d610347b78097001614fc0008925008a004c9148c3f21aa3cec71b80b90282082c78380c32a2e123c91a84250c2a2e32061c7590ede0d1463240b9821202243bc91410eda1e14a8b84ad0309004e08480091ed6000449280450ad601040a180131e95025e0048f6b01e203a47b28d9508de1902005c001001603a407180b880173dbc0048f6b00160114000855b1391004e06b877880173dc471b8107008a2014a74876b228e1ddc3c187710eb600e4000800b1eca025c0098089011a02e64598d94802700247b58001124a01140098de70bae13ac7af88fd012a02fc48f8e7c812b0d2404a409780123dac022856b0b0246fc73e401380123dac02280011a9e03247af84c72a65002e7b780091ed6011467f84fd08de177c09288451086379c8649009011a03244b88183030a131c8d583b5130a367c35b96b705023652004cf6f008a00044e780091d8206647b880cd008a17747b2809701710026022800100123dbcaa08162801300240058f6e801300249d5400b8016030c7b2400b9b2a066471b80091ee21774009899b1eb20b6c0058e7c81873dc40cc8e370b2e011406181ad1cfa06248df41ad800247fa061c0010ad64f5406141998012011400081991d8206b4426815e835b043c00092de83333dbc0008045139e05ec7b880cd001217747b2819901724eac29f9446833300040228f71019a00249d58173064a057c13f80b9005214fc09a415f85563c1206bd1410f0a035a066c0e9019a365206bc0e9115d033600080cc80133dc4000815f001203360718de70122035a004c0cd001202e2066c15f0a7e03342cb804500025b8c6a481639eca17744e740cd8b2e03320afcf710b2e01140008d9501d2002476089cf0bba3d947b780b90a7e025c066cb270dd102e60008045139e3dbc2ee8f651ee2165c68289c90172272c8d08533064210ec2b285910952135c90d40b9800201144e785dd1eca3b047b8856b017238dc31a80c39cfa15c47af84d70bad02e67b88045000253a43b591470bae131c26f93031bcd025e2cb853f2dc616642cf84a92a42245c2348f5f1bce10941fb802f098e1462017d391260500260bd80450002273c49b85dd0a4a27342db88390d462752000c02f1bce07f40178de7012e3d9407c80091b2a00048a088c1091e3dc426f9680812f0024000914101863dac04b8e7d005e379c0ce80cd1d8236c43c0856b0ae23dc4a578f5e8013030c7b580091eca177405c4009805e379c0af80c31ed6025c73e85711ebe002467140b98172057e0178de72a12030c7b580971cfa06740668ec10f0200247b240cd805e057a000c0c31ed6025c73e802f1bce06743bc800101ea03340b1829b110233e40818e371d824cc482e90530a8a410c40b4163812e39f400080c31ed600bc6f385711ee23d7c2759430800303346ca80e90ef21e3404b8e7d02b600bc6f38001033a074c7b881b703823b047aa899b017e02241d98c6b035a092c3c340cd903a00bc0b18de681873dc40178de703823d541f48094812f00bc6f381bd1ee100be01780970dce4eaa017c0970082025c0178ec101864af473e40c3805e3b0404b8f6f264238dc0ce8f7103723d5406180cd1b2a4d2c0f985c5205606620f9c0971ede34140f8c54d0bed0336993848f2c960aa2061c02f1d8206e40668f54812f00bc7608f710372266c0178ec11ede030c7b295411b2a3dc40dc8f55036639f40ce881d012e38dc15481898a7e5b8c09bc4a90b85033600084c70baa032c89482c1045e3c1a061cf6b01c606742ee845f030e02e62b581ea8077011c47e818913023d7ca908f58805f02e41858e7d0212056c0bd80c1038a07cc130808d01c6011c000819d1a0a00bc3c387890f0a1dec3b3878d19f202fc06481d30ad6030c79d8173064a0c64773803b04363c1c117822b0c2e55f42a885b28187131c2b5800106860cdc9d58f07064e08a4773803326a6114c2188274805f02e4180817b01820c2c0e28e7d0212056c23083b103e602340718047033a19e40c18357026e074c01794b1260651ac2b586df0a561d94177877b0f320f7c0618f3b27560fbc1a48327046a3b9a061cd050c7a0c04000832506320c8c77385f71e960e2c97c8f07045e08ac2a8848c805f06741858e7d02b6038c09b81d304c20424046818304ba0d5c05c830102f603040e28461076207cc68284c70d1e030c79d832506320c8c7738f4b07160d6c1c6802f07be174431e85f7019a33e436f95a3130e166c0f3c6e71ed503360008173033a) (ReplayFast.packedGroup 6 0xfe7b6803f0d590a069fc8a5084f30b4413a8935178d09d632e850b0d62533a125cb570a162e02062c68b018a133a11ac839113e45242da422f82fa40ec81c883b1126400a115c67f0cbe0b5412c94cd071609e4433874683e737fc0d28e9a83cf18d44a0858e8303118c9b8410b821616fc009818103ce27044ea89c3138a0ecca91865d03e62764b97821b913e07fe40f81fdac3209820f9c9cf13aa548c4e289cd0b9a14644e3868103e620d44dd82d504b207620f9c709198a3e64764835d07e207620d6c9c32ae626fa0c0c1810e66042c2df801303ce273c4ea89d9138a142c32e81ac83cf073400c41ad871e225a0c0c10b0b7e14cc3798181206e16a48d087bd064232f4a5c41818026042c38585bf0a661bcc2d48d7f0f7a159419085912436173426b84eb07c22fb44e78b731b69058e9608ecc8217058c08586750b52499c00986f3074a0c7435d410b8b52499c0b1810b0bb6004c37986bb0c7a0c740c0409b81361f320c0c93b074a0604274844109c61c9c2fd41638b52526491285332446499c67386350b21042e0b18725239e482c2d4810a83330b34004410ba4ce43ec08541899bba068475c41638e6606b2009c0130c72058c0c4836b033206b65ee870c83331ccc0094189a03a1c943884163802618e417d85330e9e058c2df85330de61ccc8d092030e1e1ef481b863b22d247ea0b1c53300261d3c2e686f30e1246843de83211b0250ba009c6f30bb6004c08e82fd05f6058c38483710e1614cc2d4893b234226c419085fb09d216420b1c11d05f60bf42ed85330de616a449d83e52cae0e0413680350912110420f8591284e1e5208ec6f30d75004e37986bb23d21bcc0099225293224f431a8941021714cc6ab4013802609b42ed848b005a0bf48f485330de604749ab84e90afe17ec3838d9a80270bec17e85db002625b449d803480270bec17e96e123d2176c2998013021600d42448441127a18d42ae8590823b1bcc0c0410b80d6019c03484290acd004e17d82fd0cda56cc20f8013006900660858097152607ac0b18a51076e00645118a3b25921f0c804932b25a100660b1811d106a00644f6810b012e29441db81eb152628ec09f82ef0dbe45c43ea911f0f8a208c451833f06860b940c48ab321d22aba0c4c6f30dd2165c0138575043a1c7a0b1c11d258a27b409182cd024b0b74004410b82c606240858a9f0a66273c08e86f323420d0c21d94b910a22abc0928387257606b2092cab3078a19fc9cd85bd05960b5452890c313d9042e0b18a85023a2a7c937810b265658d4092410b82c6273c08e926f150a2a7c0c48ab3073e288c51d86d30a521b64174810a8313058c4e7811d299629dc0c48a85153e49bc294847d0b6a20e441e9087223e0494962812324fa27b2092c9cf265629441db812483130474a6591cf0c720b9c0b18a9f14ee273c08e8aaf247e14643408189024606549958ed2831304741e080c524e2203440a90090e8a226488e8a51258a27b20b1ca09155e0474168800105ba19d496288351afe29445118141868655ca08ec733156604740f5826102c62a1455783c30282173cb938a77241a2a7a0a0c163155e04740f58a850e662acc130868d0de62a7c294814114ca19cc0c485f70a7614e40cc8a5104ba079c5568a3b14a2239c84b84ef003229dc393906483cf0f0c86d889f210e511402c419987860b440f588e7159228ec2778a7720ca120c55685fb043e1d020c4c1890d8a0b9c0f58261156618540cc41898d8a2a7c55781eb04c22acc5558955155a079c528818906bd079e0f582fb1476595c2778a76835b27b400c83950e9e288a0a0c163155e04740f5826105a22a140a0848f0b8652649aa8aab215a0b74afa41638282489453281ad14ee1bcc08e81eb0e662acc0b186bb05ce098452883cf153e43c4076889f113643248d586b3130a197410e963e835b1bcc08e81eb0e662acc0b186bb05ce098429985cf031206665568685147506265ae90d905ee48720b1c11d03d614cc1308733156628ec36c83d521c222743e281630b9e5bcc3a7813d257e288a0b1ca77155e1ccc55982611476438444f881f02824894b868a6482bf20e444f9018828305043998ab2828305041cf8a2314760e844f6958b155d0506528814113da096408e819d070e2abc2dd8ab30cfe425c51d414194a204743848387298e1ccc0f5834b14460bac54f8ab30772051c49e8a850a521b4c3a18632824b4b449288a23074627b208ec125153e273c3998aaf156605041c387090b7a29448f4811c8283273c55983c52e4e226c864889f103e2a7c0a09225150a14a44a2414195662a7c0a0932b25e628ec511958b13da05461f28bd48283273c1e28a6508f65c9c44d90c90b71049654f89cf02f61ccc5578ab3078a5c9c44d90c9024a05048bd8a64828348949538a84824b06541cf811d8742288c42389ec81af0e7cac68675248657448c88408819b16a400640c9a2321bf205cc3e5248502b692d846d0dc248e204bc1eb139d0256238807710262b9472c84dd0bf5011608680ad02a1004e033806d0a460f62005c2e30013004c7b780cd0012212c9d5800b012a3b02004cf3b019a39f40048f6b00163b049908e37008a4b9c1838f4b103a02566d98f708077047449b400b8016004e00481e6801700247b580010016)) (q (ReplayFast.packedGroup 6 0x13e36b8ff680474d6436682e912c1008643396a28017002c4818021009e4aec47d804f118a0154005890300d2019c035806d0e66242c874867f113a1f1401188bd00e2464c30a88f30c4622d2038c06700d60f7c17190c280470084038800b120601a401182ff026a489449d88cf11be452c46d4071809e002c481806900d60d54028c6e31069013e462804f12161b644568055076223ec16a865f080d013e00589030e660cfc47d40218042013c466838700aa002c481806900ce01ac03688c500a222b41d188bd068a0f7cbb588f312660982028c8c50042013c46691710fae447c84388a300a25dac47988e104c10146462890b21d223ea027c0550016240c034806700d601b41ed83a1073e242c46288ad117a562c47d402180aa008c0109041114e01c4033806d00d201ac45e804f00a223141aa8345033501c645380550016240c1cf83e10016240c028804f0e66229202ac071114e019c02a806b00da2bf4b44817b11be0d34485976b0ba2174c47988fb0a420b8c47388db11a601d41a5434d869a234c34595711076228438b86d911890d362e782612cf2236a038c04f00a20d345f6400b80e223ec37c82610e6a002a1a6c19d232101c647d976b11e61be419f826105a201c4466838d19062312038c06700d60b8c0278051069a0f6c3928070869b019c473976b11e60154027805100da2d44453872f296e1744469852111b60d2e28384331eb50cfe45a800b80ce01ac168800a865319a43e8826086472ffc43888b08617196cbb8905b10d20fc417bc6812d490a063998279001a009c43293aa84f31ccc37441018d261e9423990d9048e0404b4a8171010618542d482790a2e3b8c9e892fd133a122424586710caa17dc16d803505f62d7213cc4f101a219443ca410188e6436412386930f4a09e404186e10c2a1b9c020857d0a661b1435e84c70ad6040407f85171dc603f4a889545056235fc83785c12e0a0ca4412888484f315f48ca4101820213ca132c2dd15a60022125c2cd13e5089e55d826113e62c3c43040ad8776098202fd703005d00fe37c802f805e2b049fc802f14ae00bc1c6803f00be561c8bf87d710b62ad430a918d1575017e0178a40807f283c017c5d30d2a00fc017826105a2017a04ec483061501d6168826080bf0e3432d86f10d0609741da805f0dfa1a9c3558075094603043eb881f1062586423a90b680bf097434186f111222224843881f204a5384b0c86b5018213f4aef402f805e1cbc1d8826114860b9430a8abc805f174c34a809d005e00fc9fc86f503d628445218ab704ba0b4449a85e30cb22544a9c8abd0c2e2ef43eb917122fe27d41c38aa7069629b424189790cee099422590652e3e0a02017c0ad2a2a0ec42e98695007e1bd404e802f090625e40f28227085e110412582790cee0bdc2fd82690e4e2d8416d80270b5257148a7805f07122cfc5db8b8905522ec202fc6770bf609541b087d710b6017caea82d116fe19f4b03405f80be0a2c4cc85c52c4d09e62e98695005e25e40f29515076200fc9fc82dd166209e41c583ab1e9109e657d8b2d05ca2c22125c2270882174c34a802f090602749fc86f50056092c1328b3104f2162416d83a716063d2216dcd4d0bed09e637a8695005e120c1328b3104f1099633b82650bf509e634a86f5005e120c12582790ba6345213cc5d31ed9092e16e828b13122664b6342278ba61a54394802f2a2a5ddc0dd86e10b250796b2b90d9088e185c1138c2b02924652017c5d3013a1a5439480ad2a2a0ec42b5803f27f2131c0ce82790802170412582db2cae43643708593037606c40a495110f5217e44d7975501be07945988ebd1eae3d746f1845507f200ba16dc5c10802305c62e82db06b60cfc1a6832316fe2d5c5bd867d2b910d3627e850b069a304a191c25d0d0631c434f847510ce13ec3d887c08497174c34a82790b8202b42009515076200fc9fc8447087e0b6c19f832326e60d6c125834d04ba31244ae8bda86b72f7c5bc8c530552313a1a6cc5d182e092c12e834b178e257460d424b84962d5c2088b7a867f2b741688b7904962d5c5bd847b10a50c8e9fc85d30d2a09e422382db015a10042e0803f033a1bd419194270d810c8e2b58f671c6a009c2c18f471cf20e2467b42db96ca30e213cc5d3015a033429988d119ce171c2b040adaa2a0ec42e98695007e1bd419f834d05de185404e8323015a1aec46896f3085e110409e86710e4e4a2c6e982790cfa1b7416d8b3f257e426c304409d809e015404e97772ee902b637a86950ba61ca419f8615069a00fc19180ad06b609e66298b7f04f22eda1adca1105a2320c1f78d72869b0d3430a8be0869b00fc5a485d30d2a2f6c19f86f50bca25dc5ef8323178e19741a54323890625e4191928a867f0cfc01f434b8a1611ec638433f966218545088abd2bba235452143238c3a09a41328ce516c10c2e33b85fa85ef19dc2fd826919010a0613482810e4d0b9636e82d1231a182c8508627184d00fe9fc803f14b10aa68c6881b12b500fe9fc803f05510b6e36e821f0c190aa650b826110ee28ba01fc6f5007e0aa4160c8090d750aa632d93f905510a0631e9564807f0a0432d85d3226e4fe437a800d007e0aa6525939f1122207ca818260807f098446688090d060b442fb803f0aaa1b8c1b683870655) (q (ReplayFast.packedGroup 6 0x8ac57680d7141e023c5148a4121c222743e2862317d5023e507868d244a1bb451488f5154a29ac47c8a41156a2d1c4c681db08f6178c331889f0a5e14c4047883086ff1b6435c422b84c20f0c06b817f06ae035c912801904562d1c44e87c5113e207c9c386f32e822864575862305a219d41338a6907060bf41db8a5d0d4108ae51c88c3146222fc12d417f873e0f3c3a740d795160dfc13180d715062a140bf8a8f143a2a1c130867f146a439c44e87c50c461854544417f8de62a3c50e8a350cfe076c87385250a56227c44e8a81103e1f1411585f714e20becb2b8a890c4605fa06bc37f1506035c92195d1076205ec54787a30a4a1d3a1bfc3ed151e0dfc419457d8cfe11ec819823486ff2a0c2be8a8f05ea0dfc0bd8b450de61e8c2928b2286ff0e7c17a837f0706095457883b12e4e227c843867f0afe2bcc1618b070c2a087c58e457fae4e227c40f93228afb2a1c2be83ed8e660fb22beca8f0cb215f44338ff3168a5c9a2bec67f15e21a6a2bac48320d617ea2b3ca17149a0b04525455180be15160e680108a471744291453985aa0492291c195021514562838a488a23293c52491851495026e04d8cf28a13288452796af11050ede28484ad076d1426349971e891709a424585fa8a0b1abc2da4503a30a097ea4a82f684b71974285961910d24324168868308f607648e485b9039a096c12f852f0a625b6a278c65d0a16225a277c84f0b69139e2d58fa8899f39942ee8ace811f023c12e825b2db5124e39992ba87db2bc409243618e661c42143caf50249035e921883507b6035a0d6d5bf032504062238100817307b44a940238d1a5cb2008c0b913ae008c4ec801111123fccb9789c08173098405c89bf004627640d689c301db0bac1c480ec835b008c4ec82610d1a02e44df81ad02f6054414341ad804627641309733035a27246e489cc835b008c4ec82610d1a5ccc879889f103e02e44df81ad050f26ec1ca82cd299227020d6c9cf00462764130868d074248944ea89c505a25a8a05cc9cf035a26ec1d1802313b21bb44ea867f0172270c64e826104ba0b444e086d921d20bbc44f9087103e0b0cb51821f138a274c9128615139227344e886cf039508ae32c96b88173008c0d680b9137506b64e7826f004627640d689c513aa19fc16a96a310ce3fcc87489c0835b26ec0d6802313b20874404867f12be27020d6c9bb0ce608ac2df81ad13a908ae4dd822b050e27244e1802313b22734b3e89c0850f008c4ec839f244a27244e69735004627645778dc88457275435286a90046276433f89cd2462219c9db41ad8046276492989c30456124c4e24011835a004443789ba802300444e2866706c24e844e140118df221bc92389bb13a206b48088f091392004495641ad8df226fc1f6927e80470a1c01181ad13ae0e641f6801113763c2492189d10e46098433089d505a2273c2738891103e586417b9523099e271a273c1ad050e0fb44eb8399137600441b0cf09248e2742143c28713a90b3e1778360850f13bc01184e70e4a273c14389bb035a275c16e82cf0dca010453342cf85aa098416e8dfd059d139e27394d10b9a13be4e589cd035a275c14389bb0cd21c0444490f510ea18b4448881f276e2752273c9c7139e0a1c4dd81ad13ae2754271c2d50d02141c0cb409f813e2522143c1ad13ae0a1c2718f0913a24624448881f04c2540c4ea44e3835a275c4df87e113a9134643b8260850f0a1c13042db891e142c24c85c72e110a1e4e181ad09a2275a011c1ad13ae0b6c34a802309060a1c31589c304c2134682b89d4850f26ec59a82db035a275c4e685cd139621bc44490f510ea18b431b8891210e1eb433486950046133c24784c7138209841dd82cd050d133e4eb801107321d744dd4023966a0b6c0d689d70b9a272c4e689c5004644cc8eb89bf00220e6436489bb1e12274216dc2db0bae2cd225ec2d100110b6e25e82db035a275c37a8533234216a421d94b91aea103426744bd85b606b437a89c5097a272c2e38533234210ec49e44bd938e12f44e644cf996a274225ec1ad13ae199c8e58839103e57a44ea42db939e275416d800d139627240d685990b8a3f9a16dd4cb138e06b44eb89d50cb627243659669139906b64ea89cf0e664cd416d85050dd209841a182d100120b74131918303590b6e39986f50bee0b9c16d863b0e1e09841c3802705a209e4004834305ba3fbc13189c285b71ccc395826107ba0b4496281248017002c16d44b180161422256c00b0e4d129e0058b408947002c268401580160052246c00b09cd12260058d9288eb002c672446d801633ea235c00b162111860058b3285af002c16b444b8016112a21fc00b097910c60058922884b002c59b441f8016200219cc00b0671104600589928813002c489440780163442201c00b1db510060058ea087c3002c6a643d9801635121eac00b19a50f3e0058cc6876f002c65b43a780162d821c7c00b15990dc60058aca86bf002c564435d801626ca1adc00b13610d5600589aa869b002c4d4434b801641c201ac00b0069020e0058082867f37f47b142779f8217747dd41e38dea1aec2e240238d9a475c56d89c10dbe008a0cdc3b507662d0a09ac7af065501c61d0838280db19fc13b406b9cda3c842b88f2a80d3078c2ef4067a02a1c5a02ac6e514cd) (ReplayFast.packedGroup 6 0x4fc5288365223e22542bf8d59155d0aa61f1857e84e304fc995423594762abc559867f027e29442bf86d92025032609f8a5104c2288c175857f0d9a00645928aaf0cb60ed4064413f8afe006409f8aaf2ca2098457b868306d908ae29985a9127a488c3a784292846108c210807d1b1a187a09fca3b155e15fc09f83b104c25bc434182d114463c24bcb8aaa8427026418d413f8afe490c5118a3b09a22aba092d3e723c9031691285bf004e4b8204fc85503721ab204bc00102a1019e37a9243013e574200ec01b003a1704092859f158a0ef4547401d8036167c23b86810b1e08d400e85970b52031404b80670d4a4732062c6eb08ee1a0432e8ab3239a177c35388451062204440f83f0803b08d400d81250b3e163c0628ab308ee1974191842f003a2a742998cfd027e1d3c10988912e8a1c02109c5330cba201c16d413f8cba123c516942326b204fc1098890803b10cc55f822b1122476400e422b8d024f8a062c2350b3e163c138822a812f031404b4271a382227c40f85f4845709c454982a91fe608aa138c2350a6609c2164c891113e265a138c59f024a434423b865d153e0b6c11588071fe622444cb4235824a006c24785190b3e11dc2c78ac50afe1bb41648d61061609c411a8aa6861711dc062c0c504c10b2624785c6827f171c2b4401b8cba167caf4813f06160494247849b05920c2c092859f0b1e123c28c801a89372a6c43490c923962a9a09fc1250b1e04fc2d542c98b8e16f209fc1250b1e123c28c813f0b8e3f8209fc7250b1e167c092830b091e146400d86eb0cba171c2eb8d611f7206742a5827111220f9c380401b819a1a0424785330ba200442e385630ac218d42068ea5034a006a075c2c9027e10cc075430b824a16ec18543bd8cba0ef4908430b824a167c2c7848f06162a3428c857f0936165cb0d8aa6893715fc2a28fdd0b322a6c2e886ac8617167c2c7848f0a32126c542854515060c2c7ef85d11501126e340865d27ca484215fc53113cd09c623b86810cba201c408881f106212748d3827105ed0496130859f024a5c344338ff309460afc2f185e525650afe092859f2e1a219c7f984a31212197423b858f10d2200c24d86f90afe31c412d8aa8824b049437c859f0d02163c32e848f0e661c3c1c385190afe009c13c8d6b1ace0d0cb5c886710e6202c3f28261234e0afc60043f1a1260982092c6750b1e123c2e487050e1614647d383f10249086e10d89f68b9319d42c7848f0a3217243838fa307e20b747b045db93d614c455445c9891e14642c78fe086c31ccc1b080272f01167e2cf8a7d0b8229fc39985c905a2002416e918304c629dc50d8275149117262e080cb14fd17062c7865d0437086c25145bd819a234490d92228b77123c2e4459f8b3e1be42c785ab891e14642e38fde8b3f163c53a824514fe167c53985d10a8a29da2cfd1cb23ae20e441d86cd0d92201c4498a1b14f2549c206925b10de27922c7c48f14b907969ac88890e7a3fcc068c86901a2098416886a081a3034433f95af00210346874867f217228dc068965504c1034687484fd0daa28fc0688a330a0e28ea068c5cf088e03440f240a5870e1c24af180a52df609822c4c5450afd12c617a84b08b070bd435d457f80322ac2298c65f05aa4cf44338ff309474ac413041d983b22ae20a0c14115310b6632d968f27fa224435989848283050416c8a4d15360e3429884a3146d050616c8a9d0e662a6413082d10282049216cca990cfe293416c830f07da2a6c4f49109146d0b6633f8a4d143e0dfc17583b907120b6451b454f8d2a1d720a0d183143e0034131827902822932298c65b22c1128e54e902522fe032a207d1b309450fb61f69243076214c444f840e8a63207c1f68f09152a14be32c962304c10fb6526830f1536459451b430f949a19fc54982a9061e226c51b9087103e4024130917100b20b444f4821f2d46531c54b8a610b7e18545408a9124f62a521bfca1f146e0aa444f837f15361784130881f0cfe0b44a6496a3070e29849128a81214e2a421bfc2a927da226a187c89f055343a451b422b8a16197433f88670d3107665548ac3151e28b40ec8735045617cc5d985c51f5a0ea4091949d158908ae1cb8ac483b30c3c1158a8f03b21bcc561865914b6048c5598a4504ce0b441548abf1232140c53f430f945a27dc1ca8ac313ee28b41158a5b235a048a115ca2d1586089e1758a4507120d147f7826083b329bc4988a8e82ff14dc17e85f68003035c0478001244a0d5c091817f07b62b0c5548909120a29bc12d801882ff0004091922517aa4a241c082550c861c3c00c873315a62b0c55489f714de0dfc4b581d880030e840008aa515861bbc1ed805f14f611f45208733239e44a41138a6a80030e7c1d0800107b62b4c51689f7148a048c1748345061e095c55c891b254100060bf839f02460e8403a82dd06fe000411591b9076f033413c422b84ae08aa1bfc25700be08ae5168a4505d20d1448d830f2565007630a8ab8800300043848019003a009c97f401d948a007453f417f873e0e844ee89f700be277c1a2812305ba01d41dd8f311ad2311c39980cd0a4236d42a7408f81ae023c11583a102fe048c1c3807506fe19fc9fb92b086ff19fc4ee94c913bd08ae0bf83a113e628a4520837f141d023e06b817f033a))))) (q (q (q (ReplayFast.packedGroup 6 0xde00b855b0b7e19bc211940b201e123c01b84710a2e12bc1a5808302ae04c40b68bcb282a018437b8b91075a4df46dc8d351a1633846938cc318ee08e422e890680c3403c238866f0846502c28b8083026237345d4405b9e52382c7558f6901ca3e42022c4830dea1a543004037802e155433784232816403cb1780371c520c7c3db8423002e403c337940b2c5e00dc71485bf008a03ec39a83250321011eba38d1c808b186ca2c403780ee04c45a9903e802f19bc211940b0906130c88280fd207e11c4a2c802b0b6256cc0988568801f005c02d80471962018464f810506ca34c4022829b0ef2005c2f2800f098e028c69484d71a71003e2f385e9008e32c40308c9f020a00dc0248739001e348c00b846927ba31cc0438d37191612a499c4061802e003c6918061026e34da022c56b002e003c6918047008a32c201bc00f1a4600e464f8323006d01162b88d39011634a201bc00f1a46005c01b8c730956179447784690c2a10b200bc00f1a4631a41548d31002e00e464f855d0f2d005e69c8045002e06dc03282a91a6234b469b8d3b2642327c0318d1f0dca0c2a031c04719621c9466285d909d615ac0318d2880cb34ec0238cb11a72069c68f819d008a34b42f385e50e4a33142ec84c709d615ac6948457087a1fb40fc4045802e34b40238cb1191606940328c9f020a01140438c731a6e0aa46988d2d001e348c0238cb10ab212d49f095211a52018c2b5902a80cb0aa40bb8d30802f34b40238cb1197e04240cf8017191602340224017997e005c042808918e603d400780b71a45005e0238cb1033e04240078d23009217a42f386b30e721cdc00b87790eaa1e2405f806518e603d404880b7aa5234da032c8c1291a060c88d818480c7179c2f280b6808b039c0078d23008e32c402480450bd2179c39c80630ef2131c26581431a5215ac87640638bd2179c8f14061801e0c8c691400f801e0d9469885e30bce1174030405b808e016c6584061882e14fc20a848f0b8634da02dc19f034a32fc64591dd1a71003e01e804719621fcc3f587dd0f4e451c3ba805b08a6018c22e845b08aa34c46968d2900c233bc0078c9f00ca03e407e8c8b18e606944b4950f0576131c1188cdc801f1ddc0238cb1009217a42f38105001e1cdc0ce81a5010a238c6454065808e32c42f485e502ea101c94b8d07044a3372007c0471962526c00783450485018602d84551a52116c69684530fd6451c02380ff1a6e4d6ca1d882b20b2131c6398c8b1d0a543a02dc7eb0eee1fcc3ce87dd007a011c65880d91a6207e402d8c9f02ea019406f80ef01e201840878cef1a5a337465f80150416341a032c03d0fba03646988047196201240228065017609fc67740bb808e32c402480450fba00f4032823301b234c402d8c9f02ea104469680bb191611cc89640bb81b234c402d8c9f02ea1fbc3ac87eb0fee00f405d8d2901e603ec639893f197e05de9908d368177179c2f281fa80b700f43ee80d91a621fac3bb87f7008e32c402480450bd2179c2f281050e6e016c032817704fe322c677808718e603ec05d8d07002a0f6469684651a5207ee2658436817708f411c8ccf1dd2337202dc7dd0eea1fcc3ce80471962016c07780e901e233bc6398d2d002a003c68383011a6e07ec25780bb199d05de0238cb103f222042b5949b0eea0124022806504fe33bc1508d1f252232fc63294e906020d1c29f81771a0d0a8607b80471962526c08289630676341c4d18cdc84ff08fc121c6e71a0d07e60238cb1009201140cf81a5034e32fc6458d1f252233bc0778065046e08ec66e8773199d03663ee8775008e32c406c8c9f020a1504abb410f8bd2178c02d80ef01d233bc6398ddb128e09bc0fc8cce81b300f43f580d9197e1fa43c6824318e6024c69b827f021e03c4696410f8126043c022827f1a5a17740e9819d25bd090e69c80471962011401e80e90fd6036465f87ef0eb21fa43c691470922322c0d2950f098e074c2ee8d2d07fa090206cc777008e32c402485e90bce33e408485710e6e34e46948085011a02246458c7309d603d406c40f38fba011c6588049008a119442e823300ca039c0798c8b2a7633ba023c2db1a4600f42f485e7048606741508c9f1a7206f40df81b31916347c65f804701c6023408396db0e721d8c1da94a48543090c0ce82db1a4631a42f385e50bc60434a0b856b1a7216040de81bf0366161c2c58d311916347c65f8d2908ba038c04684390ff21f9c3f48765082e3b94a71853f19de337481686c305410c2e1f48d06848718d464f82db1a4617941858d3108ba15041218d390fd61f743fb877529d255dc65f810321d635542b584391a510c2e634865485b70c2c16d8cef18d20fcc1908d0686170b6c1858cee86cb1b8469d430b9a7206fc1f58d1e85b70b6c69b84a92895007e127801e85b70c2c16d43238abe34da185cc6902e225fc2c08d3885b734c4154cd2d0bba006200fc46901fe007a0fdc5e90bc60c240fd42438bce178c2a0841680c303c40778d2d19de090c208404582b632c40b08c9f021a059c68381691a6201840ab8c690bce17942f19417008a4cfc2b5853f0aba34a4a698d2284e300c4a5e4235a3520a0a09fc2dd1ea100662bf8019155e196c09f8a51046a0984138802f14ee140454f4271827e0aa4008827104c2) (ReplayFast.packedGroup 6 0x451c032404588de00540188ec700063a3c0cf8fad28763674044801f1c86018c2b58c3f20563dec06180a9091e535200ac0150ad60114023808501163672042c48f00063a3c00f8e43020a05640a1877d0ff61de48a080e9048202a46fb80851f5a12a47cf9537098e136c4768fa0808f00542b580031d1e007c7218045237e14fc0239658811755047d6406588de50e428c818b1b3a131c0324047802a15ac0018e8f003e390c08281590e224744aa085190316367426380451bee406c0a1404580065d1c8ee8fae802b3ebc8ee846f00065d1c00881b91f3a005429f8c3f124d00567ce80031d1e007c72182b5066a3dec00a899a803f011c00f8b4f1f55007e023801f1f3e157c7d6401f8b2e3ebc00f808b008e14fc0018e8f02b611740228f4b01f6028c0578f7b02e616b42048fa1236a15c41fc8d210b423b1c2479330803f03c40718fa71bee137c00f40af811603ec6a0823d04723bc478b829903be183c478906e808b03bc051823f008a3dea051c5970116011c29f8faf00063a3c0ad8049295a1df405191b51f5a5504763943b0212067c23194c11f41028e0018e8f02b60124a568791007a02bc0e98fa1033a2374ba34045847608dc7788f17064a01148f9408b808e3ebc0018e8f02b601246ce80e91f5a156c2af8fab1f3e117400c91b501163b1c084819f0112028c0588009016e3e84a6087790efa4504a5682d3014d02de004955309ae02dc11b86111e2d02de0018e8f02b601241fe89068163011c7d6855b003246d47d58faf00063a3c05885711f42135c9ad40b1814636740458ec70112000c747819f021233e43bc878503060d5c0a040a381163b1c0018e8f008e3eb42ad8fab0abe3e7c22e853f02b615ac9668cf88117011c7d6855b003246d42af8f9f1f5636747d78003092237dcba3808b002206e47ce83eb26b63d2a045c0031d1e135c71784c709ae543c3b48fa0808f011c6a087aa80c733e43bc91410bfe230202bcfad24ca1712023cd410f2d000e0018fae806303a40458d9c803f03a40718d9d286237da001c01f000600c48da804719563e740b780bc808f02c400881cd000500c600f8d41135a05c400f8d410ce2053c5aa4003803e02ec05b8fa10006530c7639083008e00c46fb805702c2028a02bc1d30f16451c06c4047803e000ca618ec7210632ac7ce80bb1f5605a40e9878b228e011c6fb808d1dca538c7a58f17049e4fbcb414047837a0042001c0b71f42007c05d8f7b02ce03247d5804701ce13ac0de94af158e4c7cacd8f9f2c923e9c6ce806300ae000a073c0b71f4203247d58047003e02ec64a941700c503267bd8167016e3e8400f80bb29ae3b1c06481d30f16451c0188df701b34c0c2639768806311940de94bd006252fa064d4d71d8e119400f819d034252fc1388df6816f02dc064819d123d032606c8f7b016e535c76380c91c86041c0b081710176506c0e98805230e1e2c29f914729ce3e9c239824d0226020c1f98df701ee3d2a06cc6e7016d032600f9416816f007ca0b8fab08b2013400f80bb1c86018ca618ec72106506c18080c880c7390c7d580b72c92018c06c40e584de14e2031cf7b047a018a06ccfab1c8600e40b48479033a2cf419580c8816f00e47bd83f31e9605a489c8f7b047208f478b8ee91de1018e0318ef0803f007c2c086e8803f02dc72185811f56162c7d084590ad602ec06c819d036606fc7638f9d030e041c1f591b51e96007cb24816481b3350419040b79a8202dc190810d0b0e350405d856b0b023eac2c58fa108b202dc361853f02da06740df91451f3a46d405ec3eb057a3d2a05dc0f101d2038c7d38d9d1ce237da05bc16d021a0534058c1bf16a9028ea0b8e42808f117c02393331f4d024681b85ca8117350407880ef01c63e9c7a58df72a12205c33b828f09aa50c203fc3552c11018e7bd8d41047208fc78b8f4b11ca00c40314065aa1e37da031d54d2692239417c812f0655011e22c845d1f420ffc7cf404583be091c6a08045008e17dc82a9376808f077c1238045041e17cc6a086711d1e18f4014840d0d8a0dc437380bd1f5659244178fa0808b350431e8e430ce23a3c0ac81030052077c2068301062e1b1c1b886e7017a3eacb248fa10b0a09cc0944037894a4cda003c0370846001c35e856508e61afc32386f7002e16fc337940b09061b9ca5c85b100c2020cb1780f509ea54b4af783ab0655001e01b80170b7e19bc8078483008e01fc03b8007040a112c2d88d7509122e9c02286950bf609b41d54045800e011c03f80770896005c2d886e90b7e1cd2003c04700ee00dc00b85bf0cde108ca05900f090650cc5e59415008a001c015867b207e0b7ca5c85b12c5e35d404a84d50a4a0984031817b075e4e1c6dc8a0a808f00dc00b85bf0cde108ca05900f00c258bc40b8047288657bc5e58dcd008a00aca0994b92a5a13cc2ec81eb203e07c40ce84232972403ca0a8dcd12fe0ebc4248db9197617745ac406380c622240328887113643242db8aa713d6403451040658bde2b12031d0f51fe616dc4438aa8808f108c337940b00c2403c10280470c36108c337940b00c258bc01b808301621b9c244406188e2145c04140478c36108c337962f102e403c1028037002e16fca0580832f2202c4244834d29721b8481e897f121e1d3c02980470011)) (q (ReplayFast.packedGroup 6 0x290a054c5bf008a17c2053c5bf2bb901161ab85bf008a014c1e582ef0db22532022c3570b7e277c0228328812f1b5c295923111121c0431086252425004e0538a2d1442004c50d80a90026286c51080a7145a28a404b97831455025e5148013003a286491283871436016450b80a7145a2884345871d11362854804917f04c1016604b8059145602bc2df8102815f004c50d8a21014e28b4054ca1d230a20ec45084a280b3029c5168a210026016450d40978026286400e8a28804728840098a1b014e28b40118a2b00b35e0c5144023814e28b41e18013143628840af90f1210e226c86491852ae205ec0008097002249f44ee40139442029c51688b7117600640098a1f0dae14ac91888410046016450e85990202177c22b81cd03a2073c130868d07865954b3c9213217e2274240847f104e1f14872810903065b6c3c3877b0e9a02bc10b834905e22c4a02cc261014e28b45108013143e14ac07b86d7246222243469213217211ec44f8a1910b616fc5159247144a1854513918d1429008e0538a2d1442008c0378a2a8047029c5168a21015228640098a1f0a5603dc2df8a1d04c2008c44f90870d1a484c318889d142a038c9c28615144e28a410f80588203166436b90271726208431696c2815328840538a2d0026287c29591c9107622848938a14802728840538a2d0152173c00881010026285c0ca83d1021628aa009c0a7145a004c51581050d521abc3dc8a28820b040407b80130b8e25b451586f70152173c00880a7145a288435d80b105ce0bec50a80350db20f5c943896502f6289404d80078c2a001a009c1010152173c07b8a21014e28b42df8013143205ec4c68a14820302a42e78011014e28b451080f7143a17142948c03142e0f146e4817b02a227742988a28815300642a2810101ee041451390d90152047c29985c5015a170a082c0a7145a442c44e87c5142a1b6409e810505de0f2c1a0821f04c104160538a2d1442442c44d90c9113a1f1450a813d033a22dc45d86d904c2178410f83410d6e0bcc17884ef0f4504060538a2d0202289c50a8ffd04c1040622381012aa103de0538a2d123a28a40538a2d01ee285c0818a2b14420b2440f82451432196c33f922f020a1ee2081ca29014e28b429896e113b903de51480a7145a03dc51584a30a62226c4ee90090cea1c4c1c3810281ef029c5168a21145219fc32d824514320b2440f80f70d9604163648a1d1286289207bc0a701ee28b2081c26122fe285207bc91d0f71029e510802f81ee1ccc01780f70e6628ac00c8a29014e287c50d95951072207c5ff402f805e1d7a07fcd53000503de3af80f72dfe286a07bc019142a09840538a1f1452141c34080ff144e03dc23e8a2081ff0984514912907b6285c1689057001228ac31f828081ef10cc42c8718814f00640538a29266a17443af40a7814e286c5108a290ebe17443998a2b01ee196c0a386911306316450e40f78ba20b8450b826120ae28a2053d711005e004451080a7143228ac514865d116e22ec021826104b60062053d4cb0e662884a8a83b1145600bc00880a7142e098425c8a14814f1734241802f014e289c515854f11ee0ebc07382dd04c22854ac6821f2a3d03d62ec897a81e729b400e8ac081e3560c30940efa98e03a616e800901cf098403a824a813719dc04d40e38de221e206cc3bb05c9032648794868187017c4e040bf84de057205ec6f718ad02ee35e892c816f12149d640b18dee05fa057c19f017d02b63798918815304049ef40a7a1b2091c22381010d2613ec114916b00ee52ea051c6dd07e90246294898a8117509c60740898dde072a043c355083d02161ad851c80cb1bdc4bf40638232004202bc5af0b62020a022ca2f14860e4c4ef4039822e325a00ac333002900c61828e3e803f05340a9853b022e1eda005c3e100161aec1978370802b3c6c1998e93066e3e02001c031002a00648da80651f42118c02280391bee006400a8fab00063a3c00f8e43020a012469f80572e8e018cabb82b50ad6166c7d6876b0ee243b422496cd1b42451c3ad87f11f3e0fdc1a48d9d2a1e104c20b8087092a25a405386650fc649a2032c039002a3eac0018e8f0ae2015c031c01f1c86000c7479747237d015e27e80151f56007c721853f2c9215047d684a901224a52022c039000600547d58e8f008a3e842b884c71bee007c72180572e8e10d202bc0151f5611647d0804589ae3eba01ccfaf0032005401c8fa1236a00547d580031d1e15c48ee80f909be3b1c00a801f1c86000c747819f1f5a46fcb2484a92af500e600c8015003e390c0018e8f09d600e48da91dd01f2118c28d8fad1d8e12a40cf9649237d00de24b8036807313ac00a8fab00063a3c00f8e43020a05642b58599295e3e7c09387710fe246d407c84630a5a146c1fb848f0cad00567d78057008a00547d380031d1e007c721810502b200e4031819d2e8e551c8f7800909d6049c7d0877111fa08dc11d8b4a80c7015c02280031d1e007c72182b5002206e40314057808a00547d3859700063a3c00f8e431d8e067ca7491bf056a1dac36f91470f06015c6fb80110382018e0568f9c80af067c0788d4f0cf247d49814047839a0062022c53f00ad005600a8ec708de3eb4a1d8d9d00063a3c00f8e43020a05640cf80450a7e049c647876b091e) (q (ReplayFast.packedGroup 6 0x220b9c3cb2aea402c4314171870e4aec6dc416fa99e09820b6c2eb1a8505a629889e882cf0e540094165808a2aa20b1c01d02b9058615f8a8a82bf2a945208c9b14f50576537853113c5056e023801082b30e8c17f41519fea1c6a0a7c6db16dd050e01a83710889033602980cc826f198455a4135ab960f9c1f58f2e825306a40d18dc4823f3d4c0d48de4823337a40d284fe822f55fc218411381420714008410f862a17da086c5c7001e1712082c6e50269005e00b89e682071b7c3c99454820307d4b8940ff85220062021c04300c243e207bce85139d038e29f800081bb0ee44f040cd8756000a062c3a901fd030e13085ed0776291205fcda302c502f617a835f109102ee6c283091b1502be05e80790e6a263a03cc26705564efca6280bd041a1cc4057838307b61bdc03c8321017d01e69df94c5017a099c10682ab0ee61cc41ed80af070601e437b85f70c2602ec05fc5c70e9200440c98099050501e6a62826705564efc05e820d0e6202bc1c183db00f2498c10086350b8e1bdc3a48b83026a00d404c87c9017d01e6a62826705564efc05e820d0e6202bc03c40bf8d5a0d3c4e7407984ce0e0c2e3873107b65634107801100f201f49038234815f0f6c1bc82fd05ea4d0c03e814d0022171cb004075958a29643e78a42807f178c36882e9273900964dc81c90021005e4f9801713ee009405f89ef007e1034057807513e902be65a89ee807f279400c803f001e02bc4fa86c911162eb42cb922313d102fe01289e50032005c4fb803f001e108c8078043090e030c91280bf00ee2b9482584c4818727d44558bff20c221a42cb90c9244656544f440bf884619bca05900f244a03140138c348087108c33790f9098611c49b84025802e27dc37a800f09061a54012866f0846010caf84025802e00fc00780af004a27d2057c01713ee01d639991ce804b00944f789f7248e32d44488889081a207c87a80cd244627a443a862d00ea1a6a00bc9f3007e005c4fa88ab015e001c86789e4815f27bc00b89f50d9227cc9a887b8802f003c3399225070e005c4f780bf0d4a02ba05fc01713de178c4f992250ce61bcc01f800f0032128c44e80c324a602a44f0830f0a5602fa061c9f3004a1c540078013074a030c4f4822b13ca141c10d40c393de00fc29581db13bd02fe07189de815f1aac368801324a6278498d8260802f005c30a89f0802f108c8e7800f002e1b844f292231f9e27a2054c6bb063a24f2021c4a1098500fe07489eb154a003c01f8a750086176a053c6d91471010e34080cd0e660064553804305aa141c06e86cd0d92004c5508423201e08142b48b4d0262109201fc9eb154a197c0038aa1008a2aa43998aa700861b2460a8891103e00fc00c4045954a14c44f54043870e0e649128aa6801f16fc0078aa713d619a40228aa9003221bc448881f154a00fe4f582d505ee073453a805f0021003e0538045148a029c022800f06ae010c40486f7007e27dc35d8a9d0dbe14ac334890512121bbc00c886f0732222482d90f514fe515443a8007090211fc55c86c912ca1d4417981cd2db5029e021800f06ae20243a780b107aa0b7407380e9014e0e1c1be83cf174e0f6c39291fd0326084c00840a78b7e003c01f8357008620243a7852504c200640f180a704ae19a4073855525de4f1c44887ad050a07b4196834325de22543f281cd24d2030c51940a793e627a432d905b0aa22792021c03f0026010c4ef84d113e5010e01f80130086403444a87e5068a58c41304043808600fc009900d1122207c334801914820b5417b8a33039a030a021c5bf075e00fc47b8735000500fe007803f0b7e0114562918f075e27d405f801300324fe41ed840f14fa503caf78ac104222adc16a8507083207d47488eec807f16fc4fa8045158a003c1ab80191012078c5608a9b05aa22ac01f93f914fa097caca403f8b7e463a007c5bf007e0114562800f14fa017c8c7400f8b7e014c2df803f13ea003c32f8ac0801f2964521847d04c21a3c2d183ab001d00fe053803f0b7e02a4057804313ca27cc32d80f70d52014c9e340f785b20982021c393008600442e883ab05ba039c7a440af814e00fc37780452f4227dc53f866904b211f4561868125de12ec9e340a9807e16fc0a0852b01522244444881f21ea46ac43a862d13ca4edc53d40a980a64bbc6ac89f2814f00fc02285bf13c2296c52480a702822ee4aca40a788fa1bd44f0853f0ad614cc3db856710120e6c80683ad1122003c3818260808709641c9817d207640e41b3883b0d56224c4be403f808a001c594803f13ee278402f8043002100fe0538a2f0b7e011400380a90d92029c1c9897d111243d48129039002200fc52240a99572294c871805f04b200440be903b2c6d029e0038045014e2ae4529805f07920042053c045003216fc0299189111240948b8855114b5011602280a7015202bc08089e10cd2433c524800701ee294a080c0af0152029c080810313ca001c59480f713dd040ebc189f2820302bc0538669219e0404003853114f5040605380a9015e19a407b86d902022a541cc8096820314cc3a780130d9a1ee455a40f78d92178413d40af81521b6405389eb015e0e6483940af8cfe2a92054c9df0a622902053c5bf13ea14c456040458b7e01144fa80a701522d1c44d90092aea) (ReplayFast.packedGroup 6 0x157c09794170292175428c80ff06d1052605383df01ea071c24681c281eb029c01580f50021050e0538a4f14b6076c5174135814e1b5c9c7409d814e027205dc0bb14dd044609a83ef07d2349205dc0ed148d00de3708036813b2b0c0768a56806f029c0158835258a05c40098141006e40ac91482e3032212f41304037814e00ac0a185d5098e04440ce883500264b1405594252576006433a826f0de614fc2df85590dce073c0e8814902960a7414694970f9a098404e80bb01c238246d78dd1006e380204ec09d0a25052e0ce8009103a0fcc58a81c11d8a37bc3b094e88293131c137829705460a94004941d07e603846cc4143906a004c96280ab284a4aec3738139a34a0a5c29e41118056029c00885d90355029e130802b0222003413c83430032460c0098733014e473c131814109261bccab982d1149e292c004852b0b320a341b180390a29044639980a7239e460c009826300322a9452b8a8b039a0044b7f8a7b0a860982053d183002600ac1318141014e2a945358a57239620f488f816e814f460c13187330156170c0098019076e0d0c130809daae6291c52788cb118e096a042d6e101c6170a01cc695013900ae0d1808507be00e40a1815f03460524862808500562dcc00c80a7188e416442a87091b69029e01c814302be068c0a490c5010a00ac5b980a72466004c00c86750de635fc38484672a9e04e430a86192686052c0cf84ad022239120cfc1430cea0abc130943107f5052e70188548073050c0af81a3029202140158b73014e004c36286750de6052c01c81390c2a18649a1803112524b3c3a540398296029c01c808500564b4c37995970286056c623977a8297068c04283de829300e405386c50b22010437092ba8073068c042802b02b62dcc0af814300260064053867502960524a1181bf0b0206f401c94ff033e069c130942f18ce0fcc48641a7a3ee35fc384935b10a9067ea7f81e923ee00c20afc1a3010a00ac0ad8013014e1b140a381a902be029c0d180850056069c0ad415f885e00ac0ad81a30286021400980a70cea052ca7f81af02be361c302415f96e600640ec838521e6227c44d88112192402428891d3033e18dc266850702be2a2a0d7c02b028e050c49e85bf24aa185462c41438056056c2e781470346021400980a70d8a050c0d4c58d0b2a01040a592bb29fe2dcc1ef86e50061050e01581a302b6173c04280a70286069e3799597218d050e220815b0b9e068c04280a7005619d4379814b095a565c1ef84e50391021613180a72dc24b141d08085034e0de40a185bf0a3203fc37182b68287056c05381a7087e5b8417d82fd0742099c01586750b8610c40a182b12b0210742bc807e828700ac13383a1014e0bf417d96e102b6069c0c785c306ba050c06b843f06f205ec96280190d8a550425a80b5081610bc0d4861d20f611d44a386e3099d06a60ec84a3113643249538a3915460efc43f41a7810a029cb7082fb05fa0e84133815b005619d407185c306ba10c434b81a70287100c0a184b52b01069e0598cf305660ac41249476810b029cb7082fb05fa0e84133815b005619d42e7814706b618a40d3838101c6170c04284ed09b233cc22140858d8a16540dd84f319e612a404241a785f60bf40c7843f09f211b404284410b8606bc25484f282171bcc0f3810b1919029e05381a3805619d439984932e2235fc020825302b617440638cf504fa4672068c6f30bed029e37986bb0056056c00980a701a22a0c369802b00261bcc2fb852515521bb42518a39113a226c1df83450db20ba43e287cb224a0cf45278aa1042a01c489081a281a300ac00986f301a207642fb8ac3044e296c1d0807112422f8c0d1c18f06e1034601580130de603445b990bf034220ec1ac8a8b149619fc51a90970bee18dc29285b4834314a485f90a7168e20ec44d85b5201218dc8e98a2e81a30e8492780d7062201c2053c5c30056004c00c86750de61c4c1c383a10bee149405380d11586296c537827504c103460688a4714be0ee48538a30814f170c33a871307420e1c5548a4f15060bac1dc86d3014e18ca068d1c9264a20ec8648a5711420342038c26700e1034e55287a3158500ae015815a81170e8c2fe82aa80570e8c379800b005600b6ae8818f094d00ae0168018801700cc015800a805b20d41d194c70cea1bcc0d085cf0dc61b849e790d92b1e0e9c01680d3091609a404582092ada2be4aed408b811602040d241a1834220d439983a3298e15ac33a826f0de6068c28c85c32ade14cc2d48b7307be3edc371921d1e32069c4d382fe834f3df411c816b0a7e0c041988ef30abe075c0fb8fb10f3e1174a9841a5a386187c103953c8347068441a873307be531c2df81a3106a0e8c37182fe83470e8c37986c10eae2b9415b41a1906a1ccca6380ff0b7e06842838a49033e531c2df883507461bccb488547259e1b020d0d4c7106a1ccc07f85bf034630240d08bee8347531c41a873301fe16fc5528ac314f62a2c1dc841b230906865f98bfd0a3e1b645e1419f94ea29fc5388a3324f629e20b4ca9902d22a720cdc05f158506465618a570f6a2a2a0c5ca5b126a29120c3c19b04c20eec5df418585de087c34490a282ff26448f78e60804319f4a6e802082fb1ccc07241778e6609bc07441758e6609bc1b082d52226)))) (q (q (ReplayFast.packedGroup 6 0x14c453586730e260e1c36b871b02b6226c804807d00e20dbc04740718c6e14c40388a5680fb008c02290bf1076472c2988a6b009e19cc389838702b61b5c38d889b201250140bd800114ae0964038d111148101b600b89e2809b0014454853111e9012602680490aed013e0228019004642fc41d852b0b6a120431b804f02b6067436b871b113e421c8e58827000a01b488080690ae604240388357030609840738789058a1d9c6a74071a05e008a036c0190b32015638a800502c2003c028c15d14d5011601180050089008e00c8023155201443999335154901460118aa900a2001416e40518e4a00144f5819904c1008e011803707be15ac00c800513ee0984166817b00a20b740ad819d158614ac1ab8001148a14fc2cc83630a1e141c02a81bf038201c4372806d0e120e7c79b834500b101b69c3806c80e337843038e7680db001416e8261059a1bcc91486e50f2e08a417f8167236101567b48f6d0dca1c245334051800a0992011c52b000a16dc41e911f004600dc4fb925114b500de002873301d1008e011802b87b6056a011c52b04c2034c1ab852b003216dc41c881f210e1eb42b580050d06039c16e82c70046035c0158025120a27dc12d80e9214a057427e80a5244900ae00c80050c8a3db4007816307b61512011c00505ba039c29580190b6e20e484387ad0ad614fc2cc802b06de008c3228f6d1ed2170c33980550e1d00ae00282dd01ce3af475d800d13ee039438486e51329008e26380190b320d5c1b783790046009602f815a80471a0c00280e7058e0b7400c86f3120a27dc12d81cd01ca447412b8011264e56e40dc8167020a3da2002c02b014e00940bd805107420064130807100fa01b491280d70b32149c0698135000a0f940dc81b5006e2aa4a2a8363106e13f42838823004629fa01bc87d2cea3bd4610889d09fa29d44118023a05213ca002c0a700fa0144012817b0056006403883a100da489406b852701a609841338675248641dc01182e702361b4c01b887d1842130453a8005154500de02883a10056029c01b801900e201f4036922501ae098492180230da641dc173802502f6149c2cc8aa9148a1bbc1a281031a1a1b946a3407d814e030a038ca9d15320fb41bf406d84c20064053807115522a9453186d705a2142c32e806c80e3098400c805106ae00940bd80a70a56013c0698909120a096c5374051805600940bd80a7028209845e2805100e214ac3d1945509922912038caa90f9e28e2028ca5b10fa293a01bc02502f6029c0158835258a05c4009814104c200dcb3c8bc50a5605b452d4037955203b45274025814e00ac0288025076200dc2ec807d00e202140a086d70e36226c864900904c20c0405d91cb0a1101c6053802507be014403e80a7005600dc2ea8261256222743e285d904ce01c400080ad05ce23fc36980891546188c51c407d814e00ac01b85d5004a014418086750de6022c389807d013616fc24181d907be26d45f1807105fa13a4362896f006901f6053802b006e17642ea80510336021403e408b814e00ac2ec85d50742066c03ec0e304c100de028830101164b14055802b028200dc00c924902e24aec03e826f1fd204e47298ed902b607442cc94e90ee21d6ca458c33095e5424a1d808116ed022e01283b1003200ac0288037011601c4173809d0dda23fc38d80910002056a048c89b01222a4451c85990a4e35bcb7e409d81160e8403e8019014e00ac0288037153a056c00085990dc6139a045c025076201f400c802b00a200dc0a0808b071202742cc8fa90e123f9204ec051006e01f401283b101160bac1c4801903a200ac0a080a704de02745548a8f0a5603d43568ed50ad235247278da71c7653a207ac0a7151e2b0c554801904de1c242df8d431c822fec53794e909fa197471d9090813b0ec404580ed04c1022e01581410032029c5278a5b14ae14ac2788a47028606845298a4b084616fc2b4402580fa029c028803717aa022c012809d0032029c07a8b7304ed03d60158141014e20ac07a8fc51f82391c7d987090ade15b47cd8389061a0c0c527814514b503d60538b72813b2dcc7e4408b97aa0144045813d04c200ac0a080a7178a027407186d70e3603b444e87c5257e28ba071c2d1014e062a045c0a7005617542ec8bd500a219d437980e3038501f6053802b00a20c0433a86f32846022c03e92e901ea071c0e185d501c703043e6826104aa2f1404e82d129c21ecc8439009113e533c9588a5a80fb056c028830128460524089808b00fa029c07183de80fb1bcc3ab813b14ce01f4a3b4149811619d4389805106021bcc0a485bf19190526053802b0bb202141ef40ff8c7a53fc2fb408b80a20c04a1180a7005619d404585d90baa03fc26e84d3136a302a07fc3a100a20c0437980ff0f7a02aa07fc0a70742006401b870902922dcc42a408b8742056c0288301284605240e340518026022c02881591942052c07a80ff038d052eae88149814e0f7a07fc08b014e00ac2ec805102b232840e1936b07460442045d5d10746531c053802b0cea1bcc2df956f01fe0d444d6808b0a6e14d42a98149095a1754585811281171bcca6380ff175600ac4d6835306a25744053808b022651b42ec408b8de617dc01b940101164dd489640ff874619d4a6385bf2ade574401580a702b2) (ReplayFast.packedGroup 6 0x295c32d80d71492433c52740d7811e036c52a86d5149e035c59d8a4681b7036c30a8a5281af035c0478a5701b6294c2118615000e295492d86d500261b343dc40db811e1b2463c87b881af023c5258c791949034e211822306721582068d461139d031e0088a7b15762a640638260819f04a40c4400b8dee0e7400540cd873a004a063c21f0d1203aa062cbfb01ed0006000810c80eb000403a40c38002567a05ec001018902ee00080f28173000415340ad80025942055c001125d02a6000960e814f000439a40a580022dfa051c00116d502760008aa681370004521409180022a6a047c00114b1022e0008abc8113000453e4085800229b203ec001158101ce00085c480d30004562405580022f3a029c00118c501460008ab6809f007ca8a807701b5012600085c6808b000402940418b4a04ca010c47d201a224444497630e05003eb478891103e204432d850727fa424c3598956800b0334000c00f000200144f9400f801e1ccc007802100324cd4011c5d102b500860008023000a27a2007c001004600144f48001000a27ac00c800f00420014000806d0afa27ca010c00f0002001401080dd168e278429490bf107616d431b862d113a1f1444f908713be1b64b3e90970d9e27bc30a89f1030a0982010c001000a277c0678013073e12c2007c001000a27da000c0450082008c00286f300022a0454180d714962a3c399971124de29c41d28d7b021e28d429291710fb646aa000c177001e01140208023000a2a740108a5b000201140118a9d0042296c522853301a20bec554800514de11ec3358ac302c60124b2b8abe8093011455486ef10c20982010c04500462a742998aa90dde003c00c80050de60d5c12c83a5244a29bc56181cd08f619ac16a8163002200845ae8abe801f011401180050de6012454e804f001e02a4912404f809201143798023153a013c10e86ba809f01240228a6f0cd62aa423d8023153a14cc3778019000a0b540b1804f04b207340108011157e16a4b4c404f80920114379802305822a72024c019004601240a088d711b22a441ab839f244a0984530825b1531012600c85330c721d3c10e85232dd90116027804500aa004a022c71500a201cc022804f003214c438a8041000a01a40248001801e4894299893d0f420004085406980d22902039c715004600140b4404f808a00640208023009e0504548839f244a298451b8069931a05ec0008544809f14c410e811d008b010400280d714964c440b98a348083010400c80450e6601440ad804f00d214c452b838b02e62902034c19d091e2b0c52d865f05aa09641c5850316e6291416787d70f5a421cadc93270d3a0982020c04100460114002873302d2014400c815b009e19cc3798069073e0bd49298401017a12c456982dd06be0e3c56181b10cbe164c19f8503093e29fc26c85fa80d3011439980510a7e004c0b3807315860764522861504c2028c55f404180460114002873302d2014429f86f300821e5c37282ff002601a4039c531079901a60118045000a1ccc0b486f30a7e1e5c02086e505fe059c0098ac3148a0b541a282dd1e5d0156298828914ad013e0278055000a1ccc1434055809e01460028164809f015400c8051009e01a40398ac305aa2afc335847b0dde008412b826080e7014429f87330b8603ba034c0510a7e01a4215805100d20bd41cf80550032013c03e8615071e05ecae788370fea2ae4b89854903da0484039407d80462a72034c02300aa00640288069009e185455c908f18122f948b895f70fad01a629f847b0a521ccc8ed91290cda16d4498883d147a447c03480c707b901a68b88bf6809f008c034807d009e088203ec529239220ec450908f21d228f2027c3b100e210041dc8931009d01c61df8bd680d314a48e4883b114215f48858bea80a301542948051239220ec45080130202033c51e910b0c2a28fa028c05102ee2b0a028c53f00a205f40ec405180a219b400282d50e661c3c00480271fda47dc13c405180320154335847b0a52004c02888392391015600c80490a7e29ac2e1817480a31eb440380050a164f8c24c862f0cfa103430a8b2f2c3a0e5405c404f800a27bc2988c04809b041c8c081268047011439980c3004500de43884cc80470014011803702c9008e0228733003200140118049161e472c41c883b103e42fc561850b03f901260028050804700640118005091e0124026859900aa04fc00280e6809b012436b90bf104e008c0029101027a013400b8161244a0e1c07385310e36227c843800502a20d0c13082dd0d1a459c6e58a40809b1b5c38d889f210e42fc41d8023000a372443a817b02b618dc0e1826101ce4aba024c0450046001456189f705aa012416e8f511e9e1c243728110809300144fb8ac305aa006401185970b322a3c0078f5115ae2152022c00501d1008e00c8045004642fc41d91cb104e1b5c002871b113e421c027804913e6278c036867f0ce64a9c61090e510ea1c4c0e781d10c6e0e1c13080e729c20b0c99681508093008c022852b003242fc41d91cb0dae1c6c027804d02b6067444d9009104e01242988a6b0ce61c4c1c393bb00fa1664953902721ca461443a806903a2042431b847f090201c422b835724a62064b6d826100b229040f7821705da077203ec04f0046011485f883b2396)) (q (ReplayFast.packedGroup 6 0x2e742f28687200e11f488b404b8cd2048480781ed0d9a0bac3df404780fa2c045958b1b163e1b3417583132276401a021c85f07220e4c580403d807a4044000403da01e081412684230cde00f49d185690a6e0d5487c84c301fa015a01ed00f040a0934097813106aa010a007c00f0dee160c00786f70a66108ca5c86bb0e96051c058843b05f647840438721014d003e01e85330846403ca5c80ff0dea01f4009800f14823bac561403d8a66108c807803d134e52e201ed01101561854807903d0ad6403c12684230a7e16a4a5c861b02620c9419380831a16349c69a8ce101be00f40b5845d009615ea019c6bb00e500c639686e10e62192ca8a80310032011c356935b0a32083401981810b19011e37a93790062545439880730a661aec46885a918b242042b084b728d22be423381a480671b1429d924f2bd900c68fc8004804737b41838e1c801300c419880128007000c011872b0d2a19ec0198009259e0b749ad804726ba4dac07d8a9904de014c0ce81eb1b6a2b7c05e80e10a0e0f9c0cb809080a700440bf92c3017d011e0018023001a2a62019c00300461cac34a873f0006008c54c800300460b440518b690cb62d9c060812a800702bc0018019014a008c39691292cf600cc029821f1e563c7c2ce85990ae20f4c1e38e6d0022505c0d981bd1c563acc0238dd880a7000c01984330e561a5402a842f015e014c052867b00d62f2416886cb262900ce05791292cf6014c0018019014a1cac34a80d900663c847ea821f0b3201ac5e44033814a008c39586950065014e05791292cf6000c00c80a500461cac34a803300d6014c2198fd51e42166410f8bd0806744a403d8451089e00cc0409375045a0752057d12900461cac34a925d001a165c00180a52cf6014c2198fb5029e57fa029cbcd077649d2001d1290046031c00680190e561a54324863b0dea1b9c40e847300a6002c0018c3126b60944967909d05ba470c2d9880f015e5d9460c40c7818e0324035c6e900320294011872b0d2a192c31d91290dea59ec4d680d501ae002415c806a81af1ba4129935b26ea427416e863f2f02470c92d82090aa6043c15940c980320294395869522520324004935b05ba36d41da8a550dd2490c31f40c985a230ec1f585991f85031e011872b0d2a44a49b440a58e561a5489480a516ea2d6c8038857219256545b640a581ae031c89480d90192029206cc507119230dc80340d78246008c063800d0e561a5489486f526d21ba40c389ad01ab479c7da40c98cb62ffc43588692142030427b40c78e561a548948b7d16be1d4c5b8402380461cb2014c02901a902be2ac854d01921812049c00b000501b6005850d00de226cbb9405d8016143441f4041a9a21cc404987c700da4d8c020805c80db1f1c03681948083534457280930dea1d242ab804081271cc4a6886f50e924de40499367015e1084211861e815f53449bc87310dea1d2404986490c7602bc261808d18b200340638ad4815f55049b885af0ad1024e04992df2715024e31d81ad0ab20236008804d833a2e0cabf81950092267c02694d126f21cc4396863b0c9619243a48193012601b462c8451011a12fc2a984230e9e1e84ac08000811b31640ce91ef091e14fc254935b15ca360c213811f25862f9c92f8dbb03e6117437193650232529c11f85f3274901b62af855527162b94214404d814e067449c892b129d011e046804c805b0a0cb0093932a8e02ba005c005072e0164023801104c2035c1ed80d91e12002c5548a3915425dbc870400b800a0e5c02c8047002203640058f09070e035c1ed838d101201b41c1817b005a2a7455c94552116491a016c005072e0164023801101b2002c06b8387071a2024036838302f60ec447f92868017002c01640d9870e00141cb8059008e00441cc80d707b60e34404806d070605ec1d882610dee27ac4ef89f70db24b6cb3c889b13d225d435d89e680db011c008800507320e5c02c80d707b60984133826b04da27ac4fb84a70d1a27a48a5972900d9035e921800105ba2b8a065c64d27150306864873d2dde46aa05ece0d0bba382203ac65b0cb20142002c005014e0064022800f013a02f4130807d00be022404d850708fa01d4028861501b2022a05ec0450b11006e30a801a80eb178c32c8c70800b0064022800f00ea01f40029335017a03040a0800d0dd2026c1a1835105de0ecc36f85890ba602ec04482610cee1a0412e82d105ca568c004808b042a4dd49ae86910c2a1014078938907fe501a060c0450ba2162205ec0bd001d01d600780bd008a026c0228069001e0ee403a86d70e36227c40f807d0182022c30a852f00a1030606c826080eb011404d804500d2003c2c4814100fa128c44f908701961ba413083df00ea1a740bd80c111d5032e0228069001e0ee42c4819d05de050403e867f06020d0c66c8cf707be352c72483190d761d5a047c65b026d0116022800f20ae0982022ca41001e0114007808f0022017c53d8aa504c20e348bf85012ad21f6441d8f72811f003c1c6822f15490116561806f154900964f584e314e9006e464808a801f006400780d7004a296a007ca49011e295c32d8507001e292cb8d81ff1121003e06b8a5b14ae006c523808f0cb62924527800f0d521b3436493c70026294c8088044801f003c06540d7811e) (q (ReplayFast.packedGroup 6 0xb4444f881f001619dc006808b20ca1854044807505ee0062006c005000201a4251889d0f8a026c00180e904c2255431180511e12004a005c005000201a4251889f103e098416886830172021434f850b003100260f280cd0125000e00280a70003098400c800b05ba0004004800304ce4dd49678007002200343928723004200541c18027053e1ab4327800f0091005617d836b05fa007c218804900590036ae8953b0019003e00895d10dee00343928723022618ac32a815306ba00cc356400d81522fb417e814c8013002c16e80012ba2000c9ba92cf0596017c1ed80192e9602a400a82fd08621c84a9d81c88003002c16e826700060b2c003800900be0f6c00c818d2486004c00787210ba200044248f0b002a10c459c800d042a01cc00b900f013a024400d805101361bbc29586df007d003600582cb05ba002402f801907b6490c00780070ba200349ad809f002e006e1dd809a802b001c00b80ba8003002400781b300061c8402f800700160b7400e83db2486063417d863f20fa000421880151461003e005800900be4d6c00c83db259e0b74003964d001e0dcc0188064801f1cc413386f706fa009c14e86ad0092032c03940098016000c96782dd000e551c00487250e460dbc1bc91a9003600840078283139d00869ba82dd26b61d749b9400f8d5a003c006401b84ce1bdc10c80490cee045ca04957f00ce2b8498b400f8dee1aec03982830021002600580032a8e0b7400492cf053e003c8d4801b00820124031401b80e6018a007c72106ea00ecad3400980164b3c00186f705ba490c3a5954704ce0df48d4863f05fa003c39095a7051600441e08008801f0b7400394d100624d6c00680c50022008c009400b800e0b440054001831a012421880008017000c37b800b001e006c3928b51172e1d2496e401b801e002c0ce80030dee3afc18d939323de0784a68836f06f23d2403c80c3015a041419f400f8016067400186f70036003c391865500320cfc7b68021093e0122010c0490c560002007c19d001e047a00dc0030e4a1c84005819d0dee18d448f800f019e43ac8d481152a2a0064ad38ae5265e4bfc2fd804900e612cca5c400f809e054c0aa80770051002e007815b000e017c1ed80190036490c3a785250cb600047a8800b004a0eec9e38a328037006402f8007002f004c32d93591122207c17b88771465003e00883db0006001c00786e5004e0442007c01907b6017c00386830dee026c1dd8f4f01120274283847d1e9a3d4c57285d10122006c4bf80751ce658642b88036800700ac0014007a53a001c0ad800f0096017c00b85330ba258e43a7869118bd005e022807c801f2a94010807d001e31045e880470a1a226c8708b62801f001c0ad800f158614cc3a785a90a662a9403e800b00da01bc1bd969917dd003e003815b1586004c2d480170a66003c03e4017954a01f431086250cce198401c803d001649fc2868889113643d42828716801f1b34552807d219e1bec4448ff322162aecb4c8a7a800f034403e800500860f6c552805f0016012c0038701111243d4007817b08c21d3c552807d005e2a6414a8a7a800f010c1ed805f00fa00d49218017000e17aa01ac07d006a2ca2025c0211515010e5618aa500fa010c005809680872a9403e807100b900f60108c41183a001c630403980422e845cc8007175d00d60038b16804301f4005802102b601f436586ff111243d402f85a71549008603e86cb0dfe22247f9844d1585005e03e808f00b22a6453d86cd154a4ee403e400f8b72515423e8c22800f19bc8078423001e010c00380170406008401a85370a6a0d342a68355095a02cc25f847126b6148407c820d000a22340c7836f0bae023201ac007001e010c00b900f040600f412684230cde159430a805726d202d405b8039101e501c07c800501621f4c01a87a1111900e600b900f040601541aa4021a01e080c19c93a2802f003c01e80070c2a012c29f807d002e29ec552802104c1001e2418043007a003c807824d084619bc30a861b000e080c03085b11aea15a424486bd0a6e09a40598575007201fc0298099012a001481e818f009a269402d404d8b621b8c31f83e5009a075456840618106018405a962e80b716c40bc4043807a003c807824d084619bc29f80430c36508c30a800704060ab402b84070106055c096806b2c5e0a6414982d700f60014101866f091e1bdc04384e509d240f40508ddf00b6405c1bb407b82f6536c3e38087033619ec54c9677154901ae0218007201e0934156805701a6186c041812d080e080c30a803d2846108c03580050dee099c043854f012a136481e8a4108d6063c67587df163101ae0218007201e0934156805701a612bc30d8083025a080c241842300a61d74002405389b21384446846a8087003c30a9369007a010c029805581620012029d00f0406108c16b8d7100fd011e005807c808700f429f807d0086011c00b839b00b1011e30a800f008e2c845958b1b0ea62c7a023c03d0c2a003c023804b97462e945da87531739011e021900f007a37340f6812100fa1b3433486f70bee4034292888f0f760c4c1748bcd278e2f62021c615007a003c03e8043008e29545c78bf9161a2fbc80386cd0249011e30a8121007a003c80781ed00fa1bac023866904b2012c5d18ba5176a) (ReplayFast.packedGroup 1 0x1c001800500020984074800b00122914049887701990026005800500060024074400b800a000400180e904ce098437b80690946)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35888 : (runProg 6 (evenMask 217) (s35888,get4 s35888 0) p35888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h47 h64 h78 h87 h91 h96 h109 h112 h116 h120 h122 h123 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35888 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,(R (R (R Z4773 u14 14) u78 78) u87 87),Z895,Z895⟩,⟨(R u65 Z1692 65),(R (R Z5568 u112 112) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2599 116),(R Z7015 u64 64),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u68 Z173 68),Z3854,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1096,(R (R Z4859 u14 14) u78 78),Z1096,Z1096⟩,⟨(R u53 Z1891 53),Z6034,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2809 53),Z7242,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4043 u14 14) u78 78),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1288,(R Z5084 u120 120),Z1288,Z1288⟩,⟨Z2033,(R Z6490 u64 64),Z2033,Z2033⟩,⟨(R (R Z3182 u46 46) u64 64),Z7568,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z619,(R Z4488 u112 112),Z619,Z619⟩,⟨Z1497,(R (R Z5308 u87 87) u120 120),Z1497,Z1497⟩,⟨Z2222,Z6734,Z2222,Z2222⟩,⟨Z3430,(R Z7701 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3718,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z938,(R (R (R Z4791 u14 14) u78 78) u109 109),Z938,Z938⟩,⟨Z1749,(R Z5713 u120 120),Z1749,Z1749⟩,⟨(R u53 Z2721 53),Z7054,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3885,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1118,(R (R (R Z4877 u14 14) u78 78) u109 109),Z1118,Z1118⟩,⟨Z1954,Z6130,Z1954,Z1954⟩,⟨(R (R Z2884 u52 52) u64 64),(R Z7275 u47 47),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z440,(R Z4092 u109 109),Z440,Z440⟩,⟨Z1325,(R (R Z5168 u109 109) u120 120),Z1325,Z1325⟩,⟨(R (R Z2081 u112 112) u120 120),Z6534,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3245,(R Z7617 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u16 Z707 16),(R (R Z4624 u109 109) u112 112),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1535,(R Z5378 u120 120),Z1535,Z1535⟩,⟨Z2264,(R Z6870 u46 46),Z2264,Z2264⟩,⟨Z3498,(R Z7753 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3758,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1802,(R Z5785 u120 120),Z1802,Z1802⟩,⟨(R u117 Z2740 117),(R Z7134 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z281,(R (R (R Z3990 u14 14) u78 78) u91 91),Z281,Z281⟩,⟨Z1146,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1146,Z1146⟩,⟨Z1974,Z6254,Z1974,Z1974⟩,⟨(R u121 Z2942 121),(R Z7342 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z514,(R Z4190 u87 87),Z514,Z514⟩,⟨Z1367,(R Z5207 u87 87),Z1367,Z1367⟩,⟨Z2151,(R Z6568 u64 64),Z2151,Z2151⟩,⟨Z3335,Z7645,Z3335,Z3335⟩⟩,⟨⟨Z751,(R (R (R Z4736 u14 14) u78 78) u91 91),Z751,Z751⟩,⟨(R u32 Z1561 32),(R (R Z5424 u91 91) u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z6914 u47 47),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,⟨Z3572,(R Z7788 u47 47),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3803,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1041 53),(R (R Z4840 u14 14) u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1848 68),(R Z5859 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),(R Z7187 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4021 u14 14) u78 78) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),Z5010,(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨Z2013,Z6412,Z2013,Z2013⟩,⟨(R u124 (R u116 Z3095 116) 124),Z7503,(R u124 (R u116 Z3095 116) 124),(R u124 (R u116 Z3095 116) 124)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z4266,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1469,(R Z5267 u87 87),Z1469,Z1469⟩,⟨(R Z2183 u122 122),(R Z6657 u46 46),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3382,(R Z7674 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4754 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5501 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2507,Z6977,Z2507,Z2507⟩,⟨Z3615,(R (R Z7839 u46 46) u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3677,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z908,(R (R (R (R Z4777 u14 14) u78 78) u87 87) u112 112),Z908,Z908⟩,⟨(R u65 Z1703 65),(R Z5583 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u52 52),(R Z7026 u64 64),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u1 Z180 1),Z3873,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1102,(R (R Z4863 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u117 Z1909 117),Z6058,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2819 53),Z7251,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4047 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,(R Z5100 u91 91),Z1302,Z1302⟩,⟨Z2040,Z6494,Z2040,Z2040⟩,⟨Z3200,Z7579,Z3200,Z3200⟩⟩,⟨⟨(R Z623 u14 14),(R Z4526 u112 112),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u32 Z1501 32),(R Z5325 u91 91),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2230,Z6795,Z2230,Z2230⟩,⟨Z3446,(R Z7717 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3725,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R (R Z4795 u14 14) u78 78) u120 120),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1762,(R Z5732 u112 112),Z1762,Z1762⟩,⟨(R u53 Z2726 53),(R Z7091 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z3977 u14 14) u78 78),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1122,(R (R (R Z4882 u14 14) u78 78) u109 109),Z1122,Z1122⟩,⟨Z1961,(R Z6154 u46 46),Z1961,Z1961⟩,⟨(R u57 Z2917 57),(R Z7282 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z464,(R Z4106 u120 120),Z464,Z464⟩,⟨(R Z1336 u122 122),(R Z5179 u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u57 Z2089 57),Z6541,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3258 u123 123),(R Z7624 u47 47),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u16 Z713 16),(R Z4666 u112 112),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5398 u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u124 Z2271 124),(R (R Z6880 u46 46) u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3527,(R Z7760 u47 47),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3763,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4815 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1813,(R Z5830 u109 109),Z1813,Z1813⟩,⟨(R u117 Z2744 117),(R Z7144 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z303,(R (R Z3994 u14 14) u78 78),Z303,Z303⟩,⟨Z1155,Z4910,Z1155,Z1155⟩,⟨Z1981,Z6274,Z1981,Z1981⟩,⟨(R u57 Z2951 57),Z7364,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z526,(R Z4206 u87 87),Z526,Z526⟩,⟨(R u32 Z1399 32),(R (R Z5220 u87 87) u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2161 u46 46),(R Z6598 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3351,(R Z7649 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R Z755 u80 80),(R (R Z4741 u14 14) u78 78),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1565,(R Z5454 u91 91),Z1565,Z1565⟩,⟨(R (R Z2399 u78 78) u109 109),Z6923,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3579,(R (R Z7795 u47 47) u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3827,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1059 117),(R (R Z4844 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1857 68),Z5914,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2762 53),Z7221,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z4025 u14 14) u78 78),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u57 Z1239 57),(R (R Z5032 u109 109) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2020,Z6430,Z2020,Z2020⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),Z7513,(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4322 u91 91),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1473,(R (R Z5278 u87 87) u112 112),Z1473,Z1473⟩,⟨(R Z2188 u122 122),(R Z6670 u64 64),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3390,(R Z7679 u47 47),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4759 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z5525 u112 112),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6983,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3625,(R (R Z7847 u47 47) u64 64),Z3625,Z3625⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3684,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z915,(R (R (R Z4782 u14 14) u78 78) u87 87),Z915,Z915⟩,⟨Z1729,Z5670,Z1729,Z1729⟩,⟨(R u116 Z2649 116),(R (R Z7033 u46 46) u64 64),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u65 Z202 65),Z3877,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1107,(R (R (R Z4868 u14 14) u78 78) u109 109),Z1107,Z1107⟩,⟨Z1925,Z6078,Z1925,Z1925⟩,⟨(R u117 Z2843 117),Z7259,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4056 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1311,Z5127,Z1311,Z1311⟩,⟨Z2052,Z6502,Z2052,Z2052⟩,⟨(R Z3207 u122 122),Z7591,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R Z646 u78 78),Z4552,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1507,Z5338,Z1507,Z1507⟩,⟨(R Z2239 u123 123),Z6819,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3472,(R Z7724 u47 47),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3732,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R (R Z4801 u14 14) u78 78) u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1770,(R Z5743 u120 120),Z1770,Z1770⟩,⟨(R u53 Z2731 53),Z7109,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z258,(R (R (R Z3982 u14 14) u78 78) u87 87),Z258,Z258⟩,⟨Z1126,(R (R (R Z4887 u14 14) u78 78) u112 112),Z1126,Z1126⟩,⟨Z1966,Z6193,Z1966,Z1966⟩,⟨(R u57 Z2922 57),(R (R Z7291 u47 47) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z482,(R Z4130 u91 91),Z482,Z482⟩,⟨(R Z1340 u122 122),(R Z5188 u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u57 Z2102 57),Z6549,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3263 u123 123),Z7634,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z743,(R Z4678 u120 120),Z743,Z743⟩,⟨Z1553,Z5406,Z1553,Z1553⟩,⟨(R u124 Z2284 124),Z6901,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3536,Z7770,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3780,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R (R (R Z4819 u14 14) u78 78) u112 112),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1817,(R Z5842 u112 112),Z1817,Z1817⟩,⟨(R u117 Z2749 117),(R (R Z7169 u46 46) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z316,(R (R Z4006 u14 14) u78 78),Z316,Z316⟩,⟨(R u32 Z1191 32),(R (R Z4933 u87 87) u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2003 u47 47),Z6362,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2955 57),(R Z7384 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4226 u87 87) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u124 Z1435 124),(R Z5234 u87 87),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2166,Z6610,Z2166,Z2166⟩,⟨Z3357,(R Z7656 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R Z4745 u14 14) u78 78),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨Z1569,(R (R Z5469 u91 91) u120 120),Z1569,Z1569⟩,⟨Z2446,(R Z6931 u64 64),Z2446,Z2446⟩,⟨Z3589,(R (R Z7814 u46 46) u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3831,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1079,(R (R Z4849 u14 14) u78 78),Z1079,Z1079⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5982,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u117 Z2786 117),Z7228,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R Z4031 u14 14) u78 78),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u57 Z1250 57),(R Z5053 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2024,Z6454,Z2024,Z2024⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7530 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4346 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1478,(R (R (R Z5288 u87 87) u109 109) u120 120),Z1478,Z1478⟩,⟨Z2198,(R Z6678 u47 47),Z2198,Z2198⟩,⟨Z3417,(R (R Z7686 u47 47) u64 64),Z3417,Z3417⟩⟩,⟨⟨Z877,(R (R Z4763 u14 14) u78 78),Z877,Z877⟩,⟨(R u32 (R u16 Z1620 16) 32),Z5540,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6995,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R Z4787 u14 14) u78 78),Z926,Z926⟩,⟨Z1738,(R Z5698 u120 120),Z1738,Z1738⟩,⟨(R u124 (R u116 Z2701 116) 124),Z7047,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3881,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1114,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1114,Z1114⟩,⟨(R Z1945 u46 46),Z6114,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2880 u52 52) u64 64),Z7266,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4080,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1317,(R Z5141 u112 112),Z1317,Z1317⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6518 u46 46),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R Z3233 u64 64),Z7599,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4594 u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1515 32),(R Z5359 u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2243,(R Z6838 u64 64),Z2243,Z2243⟩,⟨Z3491,Z7735,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3738,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1789,(R Z5766 u109 109),Z1789,Z1789⟩,⟨(R u53 Z2736 53),Z7119,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z3986 u14 14) u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1134,(R (R Z4893 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1970,(R Z6222 u47 47),Z1970,Z1970⟩,⟨(R u57 Z2929 57),Z7334,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4164 u112 112),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1355,(R (R Z5200 u87 87) u109 109),Z1355,Z1355⟩,⟨(R u121 Z2123 121),(R Z6557 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3319,(R Z7640 u47 47),Z3319,Z3319⟩⟩,⟨⟨Z747,Z4730,Z747,Z747⟩,⟨(R u32 Z1557 32),(R Z5413 u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6908,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3543,(R Z7783 u46 46),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3787,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R (R Z4824 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1827 4),(R (R Z5849 u112 112) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2754 53),Z7179,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z330 u87 87),(R (R Z4015 u14 14) u78 78),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u32 Z1202 32),(R Z4975 u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2009,(R Z6398 u64 64),Z2009,Z2009⟩,⟨(R u57 Z3012 57),(R (R Z7396 u47 47) u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4238 u87 87) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1450,(R Z5259 u87 87),Z1450,Z1450⟩,⟨Z2173,Z6634,Z2173,Z2173⟩,⟨Z3375,(R Z7666 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4750 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1573,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1573,Z1573⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z6970 u64 64),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3595,(R (R Z7829 u46 46) u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3837,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1088,(R (R Z4853 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u53 Z1877 53),Z5998,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2805 u120 120),(R Z7234 u46 46),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4035 u14 14) u78 78) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),(R Z5067 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2028,Z6470,Z2028,Z2028⟩,⟨Z3158,(R Z7556 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z595 u80 80),Z4382,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1485,(R (R Z5296 u87 87) u112 112),Z1485,Z1485⟩,⟨Z2216,(R (R Z6700 u46 46) u64 64),Z2216,Z2216⟩,⟨Z3424,(R Z7694 u47 47),Z3424,Z3424⟩⟩,⟨⟨Z887,(R (R (R Z4768 u14 14) u78 78) u87 87),Z887,Z887⟩,⟨(R u1 Z1663 1),(R Z5555 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2581 u52 52),(R Z7005 u46 46),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3672,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z897,(R (R (R Z4774 u14 14) u78 78) u87 87),Z897,Z897⟩,⟨(R u65 Z1694 65),(R Z5570 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2602 116),(R Z7021 u64 64),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u68 Z174 68),Z3861,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1097,(R (R (R Z4860 u14 14) u78 78) u109 109),Z1097,Z1097⟩,⟨(R u117 Z1900 117),Z6038,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2810 53),(R Z7244 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z387,(R (R Z4044 u14 14) u78 78),Z387,Z387⟩,⟨Z1294,Z5086,Z1294,Z1294⟩,⟨Z2035,(R Z6491 u64 64),Z2035,Z2035⟩,⟨(R Z3183 u46 46),Z7572,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z620 u14 14),Z4490,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1498,(R (R Z5309 u87 87) u120 120),Z1498,Z1498⟩,⟨Z2224,Z6740,Z2224,Z2224⟩,⟨Z3441,(R Z7702 u47 47),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,(R (R (R Z4792 u14 14) u78 78) u112 112),Z940,Z940⟩,⟨Z1755,(R Z5721 u120 120),Z1755,Z1755⟩,⟨(R u53 Z2722 53),(R Z7067 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z225,Z3886,Z225,Z225⟩,⟨Z1119,(R (R (R Z4878 u14 14) u78 78) u109 109),Z1119,Z1119⟩,⟨Z1955,Z6138,Z1955,Z1955⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z7277 u64 64),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨Z450,(R Z4094 u112 112),Z450,Z450⟩,⟨Z1326,(R (R Z5174 u112 112) u120 120),Z1326,Z1326⟩,⟨(R (R Z2082 u112 112) u120 120),Z6537,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3246,(R Z7619 u46 46),Z3246,Z3246⟩⟩,⟨⟨(R u16 Z708 16),(R (R Z4634 u109 109) u120 120),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1544,(R Z5386 u120 120),Z1544,Z1544⟩,⟨(R Z2266 u60 60),(R Z6873 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3501,(R Z7755 u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3759,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1803,(R (R Z5817 u109 109) u112 112),Z1803,Z1803⟩,⟨(R u117 Z2741 117),(R Z7136 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z290,(R (R (R Z3991 u14 14) u78 78) u91 91),Z290,Z290⟩,⟨Z1151,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1151,Z1151⟩,⟨Z1975,Z6256,Z1975,Z1975⟩,⟨(R u121 Z2943 121),Z7343,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z515,(R Z4192 u87 87),Z515,Z515⟩,⟨Z1394,(R (R Z5211 u87 87) u91 91),Z1394,Z1394⟩,⟨(R Z2157 u46 46),Z6570,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3337,Z7646,Z3337,Z3337⟩⟩,⟨⟨(R Z752 u80 80),(R (R Z4737 u14 14) u78 78),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u32 Z1562 32),(R (R Z5427 u91 91) u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R Z6916 u64 64),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3574,(R Z7790 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3806,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z4841 u14 14) u78 78) u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1851 68),(R Z5864 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2759 53),Z7203,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R (R Z4022 u14 14) u78 78) u112 112),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5017 u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2014,Z6414,Z2014,Z2014⟩,⟨(R u124 (R u116 Z3096 116) 124),Z7506,(R u124 (R u116 Z3096 116) 124),(R u124 (R u116 Z3096 116) 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4274,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1470,(R (R Z5273 u87 87) u120 120),Z1470,Z1470⟩,⟨(R Z2185 u122 122),(R Z6658 u46 46),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3384,(R Z7675 u47 47),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4756 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R Z5504 u91 91) u120 120),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6978 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3617,(R (R Z7841 u47 47) u64 64),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3680,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z911,(R (R (R Z4778 u14 14) u78 78) u87 87),Z911,Z911⟩,⟨Z1706,Z5586,Z1706,Z1706⟩,⟨(R Z2635 u52 52),(R Z7028 u47 47),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u1 Z182 1),Z3874,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1103,(R (R (R Z4864 u14 14) u78 78) u120 120),Z1103,Z1103⟩,⟨(R u117 Z1913 117),Z6061,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2820 53),Z7252,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4048 u14 14) u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1305,(R Z5108 u112 112),Z1305,Z1305⟩,⟨Z2044,Z6496,Z2044,Z2044⟩,⟨Z3204,Z7582,Z3204,Z3204⟩⟩,⟨⟨(R Z624 u14 14),(R Z4528 u112 112),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u32 Z1502 32),Z5329,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2233,(R Z6805 u64 64),Z2233,Z2233⟩,⟨Z3469,(R Z7719 u46 46),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3726,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u87 87),(R (R Z4797 u14 14) u78 78),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1763,(R Z5733 u112 112),Z1763,Z1763⟩,⟨(R u53 Z2727 53),(R Z7106 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z251,(R (R Z3978 u14 14) u78 78),Z251,Z251⟩,⟨Z1123,(R (R (R Z4883 u14 14) u78 78) u112 112),Z1123,Z1123⟩,⟨Z1963,(R Z6166 u64 64),Z1963,Z1963⟩,⟨(R u57 Z2918 57),(R Z7284 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z465 u14 14),Z4114,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R Z1337 u122 122),(R Z5183 u120 120),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u57 Z2095 57),Z6542,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3259 u123 123),(R Z7626 u64 64),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z716,(R Z4668 u112 112),Z716,Z716⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5399 u112 112) u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u124 Z2276 124),(R (R Z6882 u47 47) u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3530,(R Z7762 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3775,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4816 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1814,(R (R Z5833 u109 109) u120 120),Z1814,Z1814⟩,⟨(R u117 Z2745 117),(R Z7159 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z307,(R (R Z3995 u14 14) u78 78),Z307,Z307⟩,⟨Z1182,Z4912,Z1182,Z1182⟩,⟨Z1984,Z6354,Z1984,Z1984⟩,⟨(R u57 Z2952 57),(R Z7367 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z532,(R Z4210 u87 87),Z532,Z532⟩,⟨(R u32 Z1400 32),(R Z5225 u87 87),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2162 u46 46),(R Z6600 u64 64),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3352,(R Z7651 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z756 u80 80),(R (R Z4742 u14 14) u78 78),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1566,(R (R Z5457 u91 91) u112 112),Z1566,Z1566⟩,⟨(R (R Z2400 u78 78) u112 112),Z6926,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3581,(R Z7799 u46 46),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3828,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4845 u14 14) u78 78) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1859 68),Z5958,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2763 53),(R Z7223 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4026 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),(R Z5034 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2021,(R Z6446 u64 64),Z2021,Z2021⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7522,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4330 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1474,(R Z5283 u87 87),Z1474,Z1474⟩,⟨Z2189,(R Z6671 u64 64),Z2189,Z2189⟩,⟨Z3412,(R Z7681 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z859,(R (R (R Z4760 u14 14) u78 78) u109 109),Z859,Z859⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z5528 u120 120),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6986,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3632,(R (R (R Z7850 u46 46) u47 47) u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3686,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z916,(R (R (R Z4783 u14 14) u78 78) u87 87),Z916,Z916⟩,⟨Z1734,(R Z5685 u109 109),Z1734,Z1734⟩,⟨(R Z2665 u123 123),(R (R Z7035 u47 47) u64 64),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z206 65),Z3878,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1108,(R (R (R Z4869 u14 14) u78 78) u112 112),Z1108,Z1108⟩,⟨Z1928,Z6082,Z1928,Z1928⟩,⟨(R u117 Z2844 117),(R Z7261 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4062 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1313,Z5129,Z1313,Z1313⟩,⟨Z2053,Z6506,Z2053,Z2053⟩,⟨(R Z3209 u122 122),Z7592,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4564 u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1509,Z5339,Z1509,Z1509⟩,⟨(R Z2240 u123 123),Z6823,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3479,(R (R Z7727 u46 46) u47 47),Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z970,(R (R (R Z4802 u14 14) u78 78) u91 91),Z970,Z970⟩,⟨Z1782,(R Z5748 u120 120),Z1782,Z1782⟩,⟨(R u53 Z2732 53),Z7112,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z264,(R (R (R Z3983 u14 14) u78 78) u87 87),Z264,Z264⟩,⟨Z1127,(R (R (R Z4888 u14 14) u78 78) u112 112),Z1127,Z1127⟩,⟨Z1967,Z6194,Z1967,Z1967⟩,⟨(R u57 Z2926 57),(R Z7331 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4134,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1346,(R Z5189 u120 120),Z1346,Z1346⟩,⟨(R u121 Z2112 121),Z6550,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u124 Z3291 124),Z7637,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z744,Z4686,Z744,Z744⟩,⟨(R u32 Z1554 32),Z5407,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2290 u112 112),Z6904,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3538,(R Z7779 u47 47),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3782,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R Z4820 u14 14) u78 78),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1818,(R Z5845 u112 112),Z1818,Z1818⟩,⟨(R u117 Z2751 117),(R (R Z7171 u47 47) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z322,(R (R Z4008 u14 14) u78 78),Z322,Z322⟩,⟨(R u32 Z1193 32),(R Z4935 u87 87),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2005,Z6370,Z2005,Z2005⟩,⟨(R u57 Z2956 57),(R Z7387 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4228 u87 87) u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u124 Z1436 124),(R Z5247 u87 87),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2167,(R Z6618 u47 47),Z2167,Z2167⟩,⟨Z3359,(R Z7657 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R u16 (R Z780 u14 14) 16),(R (R Z4746 u14 14) u78 78),(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,⟨Z1570,(R Z5471 u91 91),Z1570,Z1570⟩,⟨Z2447,Z6953,Z2447,Z2447⟩,⟨Z3591,(R Z7822 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3832,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1082,(R (R Z4850 u14 14) u78 78),Z1082,Z1082⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5989,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u117 Z2787 117),Z7229,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4032 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1251 57),(R Z5063 u87 87),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2025,Z6456,Z2025,Z2025⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7533,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4354 u91 91) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1479,(R (R Z5290 u87 87) u109 109),Z1479,Z1479⟩,⟨(R Z2210 u47 47),(R Z6686 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3418,Z7688,Z3418,Z3418⟩⟩,⟨⟨Z879,(R (R (R Z4764 u14 14) u78 78) u120 120),Z879,Z879⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z5547 u120 120),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2560,Z6996,Z2560,Z2560⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,(R (R Z4788 u14 14) u78 78),Z928,Z928⟩,⟨Z1743,Z5700,Z1743,Z1743⟩,⟨(R u124 (R u116 Z2706 116) 124),Z7048,(R u124 (R u116 Z2706 116) 124),(R u124 (R u116 Z2706 116) 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3882,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1115,(R (R Z4874 u14 14) u78 78),Z1115,Z1115⟩,⟨Z1947,Z6122,Z1947,Z1947⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z7269 u47 47),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4084,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1319,(R Z5144 u120 120),Z1319,Z1319⟩,⟨(R Z2078 u112 112),(R Z6530 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7601 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4596 u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1518,(R Z5366 u112 112),Z1518,Z1518⟩,⟨Z2247,(R Z6845 u47 47),Z2247,Z2247⟩,⟨Z3493,(R Z7738 u47 47),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3739,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1790,(R Z5779 u120 120),Z1790,Z1790⟩,⟨(R u117 Z2737 117),Z7122,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z277,(R (R Z3987 u14 14) u78 78),Z277,Z277⟩,⟨Z1135,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1135,Z1135⟩,⟨Z1971,Z6238,Z1971,Z1971⟩,⟨(R u121 Z2939 121),Z7338,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4166,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1358,(R Z5202 u87 87),Z1358,Z1358⟩,⟨(R u121 Z2125 121),(R Z6565 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3323,(R Z7642 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z748,(R (R Z4733 u14 14) u78 78),Z748,Z748⟩,⟨(R u32 Z1558 32),(R Z5414 u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2320 u46 46),Z6910,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3566,(R Z7784 u47 47),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3789,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1036 53),(R (R Z4825 u14 14) u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1831 4),(R Z5852 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2755 53),Z7182,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z332 u87 87),(R (R Z4016 u14 14) u78 78),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z4998 u120 120),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2010,Z6406,Z2010,Z2010⟩,⟨(R u57 Z3013 57),Z7495,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4246 u87 87),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1453,(R (R Z5261 u87 87) u112 112),Z1453,Z1453⟩,⟨Z2175,(R Z6638 u46 46),Z2175,Z2175⟩,⟨Z3376,Z7667,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4751 u14 14) u78 78) u87 87),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1595,(R (R Z5486 u91 91) u109 109),Z1595,Z1595⟩,⟨(R (R Z2451 u109 109) u112 112),Z6972,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3596,(R (R Z7831 u47 47) u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3839,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1090,(R (R (R Z4855 u14 14) u78 78) u120 120),Z1090,Z1090⟩,⟨(R u53 Z1879 53),Z6006,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2806,(R Z7235 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4036 u14 14) u78 78) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R Z5071 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2029,Z6474,Z2029,Z2029⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7563 u46 46) u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z599,(R Z4396 u112 112),Z599,Z599⟩,⟨Z1487,(R Z5301 u87 87),Z1487,Z1487⟩,⟨Z2217,Z6719,Z2217,Z2217⟩,⟨Z3425,(R Z7696 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z888,(R (R (R (R Z4769 u14 14) u78 78) u87 87) u91 91),Z888,Z888⟩,⟨(R u1 Z1666 1),Z5557,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2582 u52 52),(R Z7006 u47 47),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3674,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z899,(R (R (R Z4775 u14 14) u78 78) u87 87),Z899,Z899⟩,⟨(R u65 Z1698 65),(R Z5573 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2611 u122 122),(R Z7023 u46 46),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z175,Z3866,Z175,Z175⟩,⟨Z1098,(R (R (R Z4861 u14 14) u78 78) u112 112),Z1098,Z1098⟩,⟨(R u117 Z1903 117),Z6050,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2817 53),(R Z7245 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4045 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1299,Z5087,Z1299,Z1299⟩,⟨Z2036,(R Z6492 u64 64),Z2036,Z2036⟩,⟨Z3198,(R Z7574 u46 46),Z3198,Z3198⟩⟩,⟨⟨(R Z621 u14 14),(R Z4498 u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1499,(R Z5317 u91 91),Z1499,Z1499⟩,⟨Z2226,(R Z6747 u64 64),Z2226,Z2226⟩,⟨Z3443,(R Z7704 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3721,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z941,(R (R Z4793 u14 14) u78 78),Z941,Z941⟩,⟨Z1760,(R (R Z5725 u109 109) u112 112),Z1760,Z1760⟩,⟨(R u53 Z2724 53),Z7086,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z228,(R (R Z3974 u14 14) u78 78),Z228,Z228⟩,⟨Z1120,(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),Z1120,Z1120⟩,⟨Z1957,Z6146,Z1957,Z1957⟩,⟨(R u57 Z2914 57),(R Z7279 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4096 u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1328,(R Z5176 u112 112),Z1328,Z1328⟩,⟨Z2083,Z6538,Z2083,Z2083⟩,⟨Z3247,(R Z7620 u47 47),Z3247,Z3247⟩⟩,⟨⟨(R u16 Z710 16),(R Z4656 u112 112),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5393 u109 109) u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2267 u60 60),(R Z6877 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3503,(R Z7756 u47 47),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3761,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1805,(R (R (R Z5819 u109 109) u112 112) u120 120),Z1805,Z1805⟩,⟨(R u117 Z2742 117),(R Z7141 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z301,(R (R (R Z3992 u14 14) u78 78) u91 91),Z301,Z301⟩,⟨Z1153,(R (R Z4903 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1976,Z6262,Z1976,Z1976⟩,⟨(R u121 Z2944 121),(R Z7352 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z517,(R (R Z4194 u87 87) u91 91),Z517,Z517⟩,⟨(R u32 Z1395 32),(R (R Z5212 u87 87) u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2158 u46 46),Z6578,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3339,Z7647,Z3339,Z3339⟩⟩,⟨⟨(R Z753 u80 80),(R (R Z4739 u14 14) u78 78),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u32 Z1563 32),(R Z5430 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),Z6920,(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3575,(R (R Z7791 u46 46) u47 47),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3823,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z4842 u14 14) u78 78) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1853 68),Z5868,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2760 53),Z7215,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4023 u14 14) u78 78) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5019,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2016,Z6418,Z2016,Z2016⟩,⟨(R u124 Z3097 124),(R Z7508 u46 46),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4298 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1471,(R Z5275 u87 87),Z1471,Z1471⟩,⟨(R Z2186 u122 122),(R Z6662 u47 47),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3385,(R Z7677 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4757 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R Z5505 u91 91) u120 120),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6979 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3619,(R (R Z7843 u46 46) u47 47),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3682,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z913,(R (R (R Z4779 u14 14) u78 78) u87 87),Z913,Z913⟩,⟨Z1712,(R Z5656 u112 112),Z1712,Z1712⟩,⟨Z2639,(R Z7030 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z186 1),Z3875,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1104,(R (R Z4866 u14 14) u78 78),Z1104,Z1104⟩,⟨(R Z1919 u109 109),Z6062,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2821 53),(R Z7254 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4050,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1307,(R Z5111 u120 120),Z1307,Z1307⟩,⟨Z2047,Z6497,Z2047,Z2047⟩,⟨(R Z3205 u122 122),(R Z7584 u46 46),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z637,(R Z4538 u120 120),Z637,Z637⟩,⟨(R u32 Z1504 32),(R Z5333 u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2236 u123 123),Z6807,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3470,(R Z7720 u47 47),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3727,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u91 91),(R (R Z4798 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1764,(R (R Z5734 u112 112) u120 120),Z1764,Z1764⟩,⟨(R u53 Z2728 53),Z7107,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z3980 u14 14) u78 78),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1124,(R (R (R Z4884 u14 14) u78 78) u112 112),Z1124,Z1124⟩,⟨Z1964,Z6170,Z1964,Z1964⟩,⟨(R u57 Z2920 57),(R (R Z7287 u46 46) u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z470,(R Z4122 u87 87),Z470,Z470⟩,⟨(R Z1338 u122 122),Z5185,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u57 Z2097 57),Z6545,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3260 u123 123),(R (R Z7629 u46 46) u64 64),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z717,(R Z4669 u112 112),Z717,Z717⟩,⟨(R Z1551 u78 78),(R Z5401 u112 112),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u124 Z2278 124),(R Z6898 u47 47),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3531,(R (R Z7765 u46 46) u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3776,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R (R Z4817 u14 14) u78 78),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1815,(R (R Z5834 u109 109) u120 120),Z1815,Z1815⟩,⟨(R u117 Z2747 117),(R Z7164 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z309,(R (R Z3996 u14 14) u78 78),Z309,Z309⟩,⟨(R u32 Z1184 32),Z4916,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z1998 u47 47),Z6358,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2953 57),(R Z7369 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4214 u87 87),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1405 32),(R Z5229 u87 87),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2163,Z6602,Z2163,Z2163⟩,⟨Z3353,Z7654,Z3353,Z3353⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R (R (R Z4743 u14 14) u78 78) u109 109),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1567,(R (R Z5460 u91 91) u120 120),Z1567,Z1567⟩,⟨Z2444,(R Z6928 u46 46),Z2444,Z2444⟩,⟨Z3585,(R Z7802 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3829,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),(R (R Z4847 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5966,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u117 Z2784 117),(R Z7226 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4027 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1244 57),(R Z5040 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2022,Z6450,Z2022,Z2022⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7525,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4334 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1475,(R (R (R Z5285 u87 87) u109 109) u112 112),Z1475,Z1475⟩,⟨Z2191,(R Z6674 u46 46),Z2191,Z2191⟩,⟨Z3413,(R (R Z7682 u46 46) u47 47),Z3413,Z3413⟩⟩,⟨⟨Z864,(R (R (R Z4761 u14 14) u78 78) u112 112),Z864,Z864⟩,⟨(R u32 Z1617 32),(R Z5535 u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6989 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3688,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R (R Z4784 u14 14) u78 78) u91 91),Z917,Z917⟩,⟨Z1735,(R Z5687 u112 112),Z1735,Z1735⟩,⟨(R u124 (R u116 Z2694 116) 124),Z7041,(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3879,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1110,(R (R Z4870 u14 14) u78 78),Z1110,Z1110⟩,⟨Z1931,(R Z6098 u64 64),Z1931,Z1931⟩,⟨(R u117 Z2846 117),(R Z7262 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4066,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1315,Z5133,Z1315,Z1315⟩,⟨Z2056,Z6510,Z2056,Z2056⟩,⟨Z3211,(R Z7594 u47 47),Z3211,Z3211⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4566,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1511 32),Z5352,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2241 u123 123),(R Z6828 u64 64),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3488,(R (R Z7729 u46 46) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1787,(R Z5749 u120 120),Z1787,Z1787⟩,⟨(R u53 Z2734 53),(R Z7114 u46 46),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z270,(R (R (R Z3984 u14 14) u78 78) u87 87),Z270,Z270⟩,⟨Z1128,(R (R (R Z4890 u14 14) u78 78) u120 120),Z1128,Z1128⟩,⟨Z1968,Z6202,Z1968,Z1968⟩,⟨(R u57 Z2927 57),Z7332,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4142,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1347,(R Z5196 u87 87),Z1347,Z1347⟩,⟨(R u121 Z2117 121),Z6552,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7638,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z745,(R Z4714 u120 120),Z745,Z745⟩,⟨(R u32 Z1555 32),(R Z5408 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6905,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3539,(R Z7781 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3784,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R (R Z4821 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u4 Z1822 4),(R Z5846 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2752 117),Z7176,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z328 u87 87),(R (R Z4010 u14 14) u78 78),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u32 Z1197 32),(R (R Z4962 u91 91) u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2007,Z6378,Z2007,Z2007⟩,⟨(R u57 Z3010 57),(R (R Z7392 u46 46) u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4230 u87 87),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5251 u87 87) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2169,(R Z6626 u64 64),Z2169,Z2169⟩,⟨Z3372,(R Z7659 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z811,(R (R (R Z4747 u14 14) u78 78) u120 120),Z811,Z811⟩,⟨Z1571,(R Z5476 u91 91),Z1571,Z1571⟩,⟨(R (R Z2448 u109 109) u112 112),Z6960,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3593,(R Z7826 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3833,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1084,(R (R (R Z4851 u14 14) u78 78) u109 109),Z1084,Z1084⟩,⟨Z1871,Z5990,Z1871,Z1871⟩,⟨(R u117 Z2788 117),Z7232,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4033 u14 14) u78 78) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R (R Z5065 u87 87) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2026,Z6458,Z2026,Z2026⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7535 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4362 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1481,(R (R Z5293 u87 87) u112 112),Z1481,Z1481⟩,⟨(R Z2212 u47 47),(R (R Z6690 u46 46) u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3420,Z7691,Z3420,Z3420⟩⟩,⟨⟨Z882,(R (R Z4766 u14 14) u78 78),Z882,Z882⟩,⟨(R (R u32 Z1628 32) u64 64),Z5549,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2579,(R Z6998 u47 47),Z2579,Z2579⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z930,(R (R Z4789 u14 14) u78 78),Z930,Z930⟩,⟨Z1744,(R Z5704 u120 120),Z1744,Z1744⟩,⟨(R u124 (R u116 Z2707 116) 124),(R Z7050 u47 47),(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3883,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1116,(R (R Z4875 u14 14) u78 78),Z1116,Z1116⟩,⟨(R Z1948 u46 46),Z6126,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2882 u52 52),Z7272,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u65 Z431 65),Z4086,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1320,Z5152,Z1320,Z1320⟩,⟨(R Z2079 u120 120),(R Z6532 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7602 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z705,(R Z4606 u120 120),Z705,Z705⟩,⟨Z1531,(R Z5369 u120 120),Z1531,Z1531⟩,⟨Z2249,(R Z6847 u64 64),Z2249,Z2249⟩,⟨Z3495,(R Z7740 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3741,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1791,Z5781,Z1791,Z1791⟩,⟨(R u117 Z2738 117),(R Z7127 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z3988 u14 14) u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1137,(R (R Z4896 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1972,Z6246,Z1972,Z1972⟩,⟨(R u121 Z2940 121),(R Z7339 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z493,(R Z4174 u120 120),Z493,Z493⟩,⟨Z1363,(R Z5203 u87 87),Z1363,Z1363⟩,⟨(R Z2131 u109 109),(R Z6566 u64 64),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3331,Z7643,Z3331,Z3331⟩⟩,⟨⟨Z749,(R (R (R Z4734 u14 14) u78 78) u87 87),Z749,Z749⟩,⟨(R u32 Z1559 32),Z5417,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R Z2321 u47 47),Z6911,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3568,(R Z7786 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3792,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),(R (R Z4838 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1833 4),Z5855,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2756 53),(R Z7184 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z333 u87 87),(R (R (R Z4018 u14 14) u78 78) u109 109),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R Z5005 u112 112),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨Z2011,Z6409,Z2011,Z2011⟩,⟨(R u57 Z3014 57),Z7501,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4250 u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1455,(R Z5263 u87 87),Z1455,Z1455⟩,⟨Z2177,(R Z6642 u47 47),Z2177,Z2177⟩,⟨Z3378,(R Z7669 u46 46),Z3378,Z3378⟩⟩,⟨⟨Z833,(R (R Z4752 u14 14) u78 78),Z833,Z833⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z5490 u91 91) u112 112) u120 120),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨(R u16 Z2472 16),Z6973,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3613,(R Z7833 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3840,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1093,(R (R Z4857 u14 14) u78 78),Z1093,Z1093⟩,⟨(R u53 Z1885 53),Z6010,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2807 53),(R Z7237 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4041 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),(R Z5072 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2030,(R Z6478 u46 46),Z2030,Z2030⟩,⟨(R Z3180 u64 64),(R (R Z7565 u47 47) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z615,(R Z4406 u120 120),Z615,Z615⟩,⟨Z1495,(R (R Z5303 u87 87) u120 120),Z1495,Z1495⟩,⟨Z2219,Z6725,Z2219,Z2219⟩,⟨Z3427,Z7699,Z3427,Z3427⟩⟩,⟨⟨Z889,(R (R (R Z4770 u14 14) u78 78) u87 87),Z889,Z889⟩,⟨Z1680,(R (R Z5562 u109 109) u120 120),Z1680,Z1680⟩,⟨Z2585,(R Z7008 u64 64),Z2585,Z2585⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3675,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z901,(R (R (R (R Z4776 u14 14) u78 78) u87 87) u109 109),Z901,Z901⟩,⟨(R u65 Z1700 65),(R Z5582 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z7024 u47 47),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z176 1),Z3868,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1100,(R (R Z4862 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u117 Z1907 117),Z6054,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2818 53),(R Z7247 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4046 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1300,(R Z5092 u91 91),Z1300,Z1300⟩,⟨Z2038,Z6493,Z2038,Z2038⟩,⟨Z3199,(R Z7577 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R Z622 u14 14),Z4506,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1500,(R Z5318 u91 91),Z1500,Z1500⟩,⟨Z2228,(R Z6763 u64 64),Z2228,Z2228⟩,⟨Z3445,(R Z7711 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z947,(R (R Z4794 u14 14) u78 78),Z947,Z947⟩,⟨Z1761,(R (R Z5728 u109 109) u120 120),Z1761,Z1761⟩,⟨(R u53 Z2725 53),Z7087,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z3976 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1121,(R (R (R Z4881 u14 14) u78 78) u109 109),Z1121,Z1121⟩,⟨Z1959,Z6150,Z1959,Z1959⟩,⟨(R u57 Z2916 57),(R Z7280 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4104,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1331,(R Z5177 u112 112),Z1331,Z1331⟩,⟨(R u57 Z2086 57),Z6540,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3257,(R Z7622 u64 64),Z3257,Z3257⟩⟩,⟨⟨(R u16 Z711 16),(R (R Z4660 u112 112) u120 120),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R Z1548 u96 96),(R Z5397 u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2268 u60 60),(R (R Z6878 u46 46) u47 47),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3505,(R Z7758 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3762,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R (R Z4814 u14 14) u78 78),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1808,(R (R Z5828 u109 109) u120 120),Z1808,Z1808⟩,⟨(R u117 Z2743 117),(R Z7142 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z302,(R (R Z3993 u14 14) u78 78),Z302,Z302⟩,⟨Z1154,(R Z4904 u87 87),Z1154,Z1154⟩,⟨Z1977,Z6270,Z1977,Z1977⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z7361 u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z523,(R Z4198 u87 87),Z523,Z523⟩,⟨Z1396,(R (R (R Z5218 u87 87) u91 91) u120 120),Z1396,Z1396⟩,⟨(R Z2159 u46 46),Z6581,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3341,(R Z7648 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4740 u14 14) u78 78),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1564,(R Z5452 u91 91),Z1564,Z1564⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6921,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3577,(R (R Z7793 u46 46) u64 64),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3826,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1058 117),(R (R Z4843 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z5871 u120 120),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u53 Z2761 53),Z7220,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4024 u14 14) u78 78) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,(R Z5022 u112 112),Z1235,Z1235⟩,⟨Z2018,Z6426,Z2018,Z2018⟩,⟨(R u124 (R u116 Z3098 116) 124),(R Z7511 u64 64),(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4314 u91 91),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1472,(R (R Z5277 u87 87) u109 109),Z1472,Z1472⟩,⟨(R Z2187 u122 122),(R Z6669 u64 64),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3386,(R Z7678 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4758 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 (R u16 Z1609 16) 32),Z5521,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6981 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3620,(R (R Z7845 u46 46) u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3683,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z914,(R (R (R (R Z4780 u14 14) u78 78) u87 87) u120 120),Z914,Z914⟩,⟨Z1726,Z5657,Z1726,Z1726⟩,⟨(R u116 Z2646 116),(R (R Z7031 u46 46) u47 47),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u1 Z192 1),Z3876,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1105,(R (R Z4867 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1924,Z6070,Z1924,Z1924⟩,⟨(R u53 Z2822 53),(R Z7256 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4054 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1310,Z5113,Z1310,Z1310⟩,⟨Z2050,Z6498,Z2050,Z2050⟩,⟨(R Z3206 u122 122),(R Z7587 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z639,Z4546,Z639,Z639⟩,⟨Z1505,(R Z5336 u120 120),Z1505,Z1505⟩,⟨(R Z2238 u123 123),Z6818,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3471,(R Z7722 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R (R Z4799 u14 14) u78 78) u91 91),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1765,(R Z5736 u112 112),Z1765,Z1765⟩,⟨(R u53 Z2729 53),Z7108,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z257,(R (R (R Z3981 u14 14) u78 78) u87 87),Z257,Z257⟩,⟨Z1125,(R (R (R (R Z4885 u14 14) u78 78) u112 112) u120 120),Z1125,Z1125⟩,⟨Z1965,Z6184,Z1965,Z1965⟩,⟨(R u57 Z2921 57),(R (R Z7289 u46 46) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z476,(R Z4124 u87 87),Z476,Z476⟩,⟨(R Z1339 u122 122),Z5186,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u57 Z2100 57),Z6546,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3261,Z7633,Z3261,Z3261⟩⟩,⟨⟨Z742,(R Z4671 u112 112),Z742,Z742⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5404 u120 120),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u124 Z2282 124),(R Z6900 u64 64),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3534,(R (R Z7767 u47 47) u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3778,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z4818 u14 14) u78 78) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1816,(R Z5841 u112 112),Z1816,Z1816⟩,⟨(R u117 Z2748 117),(R (R Z7167 u46 46) u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z311,(R (R Z4004 u14 14) u78 78),Z311,Z311⟩,⟨Z1186,(R Z4926 u87 87),Z1186,Z1186⟩,⟨(R Z2001 u47 47),Z6361,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2954 57),(R Z7382 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z541,(R Z4218 u87 87),Z541,Z541⟩,⟨(R Z1418 u60 60),(R (R Z5231 u87 87) u120 120),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2164,Z6606,Z2164,Z2164⟩,⟨Z3355,Z7655,Z3355,Z3355⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R (R (R Z4744 u14 14) u78 78) u112 112),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z1568,(R Z5462 u91 91),Z1568,Z1568⟩,⟨Z2445,(R Z6929 u47 47),Z2445,Z2445⟩,⟨Z3586,(R Z7804 u46 46),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3830,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1076,(R (R Z4848 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u68 Z1862 68),Z5974,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2785 117),Z7227,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z4029 u14 14) u78 78),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u57 Z1248 57),(R Z5052 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2023,Z6453,Z2023,Z2023⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7527 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4342 u91 91) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1476,(R (R Z5287 u87 87) u109 109),Z1476,Z1476⟩,⟨Z2197,(R Z6677 u47 47),Z2197,Z2197⟩,⟨Z3415,(R (R Z7684 u46 46) u64 64),Z3415,Z3415⟩⟩,⟨⟨Z875,(R (R Z4762 u14 14) u78 78),Z875,Z875⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z5538 u120 120),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6991 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R (R Z4785 u14 14) u78 78),Z922,Z922⟩,⟨Z1736,Z5696,Z1736,Z1736⟩,⟨(R u124 (R u116 Z2700 116) 124),Z7042,(R u124 (R u116 Z2700 116) 124),(R u124 (R u116 Z2700 116) 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3880,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1113,(R (R Z4871 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1937,(R Z6100 u64 64),Z1937,Z1937⟩,⟨(R (R Z2857 u87 87) u120 120),(R Z7264 u64 64),(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4074,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1316,(R Z5134 u120 120),Z1316,Z1316⟩,⟨Z2060,Z6514,Z2060,Z2060⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7596 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4574 u120 120),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1513 32),(R Z5356 u112 112),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2242,Z6833,Z2242,Z2242⟩,⟨Z3489,(R (R Z7731 u47 47) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3737,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1788,(R (R Z5764 u109 109) u120 120),Z1788,Z1788⟩,⟨(R u53 Z2735 53),(R Z7117 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z3985 u14 14) u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1132,(R (R Z4892 u14 14) u78 78),Z1132,Z1132⟩,⟨Z1969,Z6210,Z1969,Z1969⟩,⟨(R u57 Z2928 57),Z7333,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z490,Z4150,Z490,Z490⟩,⟨Z1349,(R Z5197 u87 87),Z1349,Z1349⟩,⟨(R u121 Z2119 121),(R Z6553 u46 46),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3317,(R Z7639 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z746,(R Z4718 u120 120),Z746,Z746⟩,⟨(R u32 Z1556 32),Z5410,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6906,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3540,Z7782,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3786,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1825 4),(R (R Z5848 u112 112) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2753,Z7177,Z2753,Z2753⟩⟩,⟨⟨Z329,(R (R Z4013 u14 14) u78 78),Z329,Z329⟩,⟨(R u32 Z1200 32),(R Z4964 u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2008,Z6382,Z2008,Z2008⟩,⟨(R u57 Z3011 57),(R (R Z7394 u46 46) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z546,(R Z4236 u87 87),Z546,Z546⟩,⟨Z1447,(R Z5256 u87 87),Z1447,Z1447⟩,⟨Z2171,Z6630,Z2171,Z2171⟩,⟨Z3373,(R Z7663 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4749 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1572,(R (R Z5477 u91 91) u120 120),Z1572,Z1572⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6967 u46 46),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3594,(R (R Z7827 u46 46) u47 47),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3835,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1087,(R (R (R Z4852 u14 14) u78 78) u112 112),Z1087,Z1087⟩,⟨(R u53 Z1874 53),Z5992,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2789 117),Z7233,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4034 u14 14) u78 78) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R (R Z5066 u87 87) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2027,Z6462,Z2027,Z2027⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7553 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4364 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1484,(R (R (R Z5294 u87 87) u112 112) u120 120),Z1484,Z1484⟩,⟨(R Z2215 u47 47),(R (R Z6698 u46 46) u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3422,Z7692,Z3422,Z3422⟩⟩,⟨⟨Z885,(R (R Z4767 u14 14) u78 78),Z885,Z885⟩,⟨Z1659,Z5553,Z1659,Z1659⟩,⟨Z2580,(R Z7000 u64 64),Z2580,Z2580⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,(R (R Z4790 u14 14) u78 78),Z935,Z935⟩,⟨Z1746,(R Z5710 u112 112),Z1746,Z1746⟩,⟨(R (R u116 Z2715 116) u120 120),(R Z7052 u64 64),(R (R u116 Z2715 116) u120 120),(R (R u116 Z2715 116) u120 120)⟩⟩,⟨⟨(R u65 Z218 65),Z3884,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1117,(R (R (R (R Z4876 u14 14) u78 78) u109 109) u112 112),Z1117,Z1117⟩,⟨Z1952,Z6129,Z1952,Z1952⟩,⟨(R Z2883 u64 64),(R Z7274 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z436,(R Z4090 u109 109),Z436,Z436⟩,⟨Z1322,(R Z5161 u120 120),Z1322,Z1322⟩,⟨(R (R Z2080 u112 112) u120 120),Z6533,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R Z3237 u47 47),(R Z7604 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u16 Z706 16),(R (R Z4622 u109 109) u112 112),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1533,(R Z5375 u112 112),Z1533,Z1533⟩,⟨Z2253,(R Z6868 u64 64),Z2253,Z2253⟩,⟨Z3496,(R Z7747 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1796,(R Z5784 u120 120),Z1796,Z1796⟩,⟨(R u117 Z2739 117),Z7128,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R (R Z3989 u14 14) u78 78) u91 91),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1143,(R (R Z4897 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1973,Z6253,Z1973,Z1973⟩,⟨(R u121 Z2941 121),(R Z7340 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z512,Z4182,Z512,Z512⟩,⟨Z1364,(R Z5206 u87 87),Z1364,Z1364⟩,⟨Z2136,(R Z6567 u64 64),Z2136,Z2136⟩,⟨Z3333,Z7644,Z3333,Z3333⟩⟩,⟨⟨Z750,(R (R Z4735 u14 14) u78 78),Z750,Z750⟩,⟨(R u32 Z1560 32),(R Z5420 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2391,(R Z6913 u46 46),Z2391,Z2391⟩,⟨Z3570,(R Z7787 u46 46),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3801,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1039 53),(R (R Z4839 u14 14) u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1836 4),Z5856,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2757 53),(R Z7185 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z334,(R (R (R Z4020 u14 14) u78 78) u109 109),Z334,Z334⟩,⟨(R (R Z1231 u87 87) u120 120),(R Z5008 u120 120),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2012,Z6410,Z2012,Z2012⟩,⟨(R u57 Z3015 57),Z7502,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4254 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1464,(R (R Z5264 u87 87) u120 120),Z1464,Z1464⟩,⟨Z2180,Z6654,Z2180,Z2180⟩,⟨Z3380,(R Z7672 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R Z5492 u91 91) u112 112),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6976,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3614,(R (R Z7837 u46 46) u47 47),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3841,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1095,(R (R Z4858 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u53 Z1888 53),(R Z6026 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2808 53),Z7239,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4042 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1282 u91 91),(R Z5081 u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2032,(R Z6489 u64 64),Z2032,Z2032⟩,⟨(R (R Z3181 u46 46) u64 64),Z7567,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z618,Z4414,Z618,Z618⟩,⟨Z1496,(R Z5305 u87 87),Z1496,Z1496⟩,⟨Z2220,(R Z6730 u64 64),Z2220,Z2220⟩,⟨Z3428,Z7700,Z3428,Z3428⟩⟩,⟨⟨Z890,(R (R (R Z4772 u14 14) u78 78) u87 87),Z890,Z890⟩,⟨(R u65 Z1689 65),(R Z5564 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2598 116),(R Z7013 u47 47),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35888 ok35888)
